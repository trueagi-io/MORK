use log::trace;
use pathmap::arena_compact::{ACTMmapZipper};
use pathmap::PathMap;
use pathmap::zipper::*;
use mork_expr::{byte_item, destruct, item_byte, serialize, Expr, Tag};
use mork_expr::macros::SerializableExpr;

pub enum ResourceRequest {
    BTM(&'static [u8]),
    ACT(&'static str),
    Z3(&'static str)
}

pub(crate) enum Resource<'trie, 'path> {
    BTM(ReadZipperUntracked<'trie, 'path, ()>),
    ACT(ACTMmapZipper<'trie, ()>),
    Z3(ReadZipperOwned<()>)
}

pub(crate) trait Source {
    // step 1: parsing the source
    fn new(e: Expr) -> Self;
    // step 2: request access to resources before running
    fn request(&self) -> impl Iterator<Item=ResourceRequest>;
    // step 3: create the factor in the product/the (virtual) zipper for the source
    fn source<'trie, 'path, It : Iterator<Item=Resource<'trie, 'path>>>(&self, it: It) -> AFactor<'trie, ()> where 'path : 'trie;
}

struct CompatSource {
    e: Expr
}
impl Source for CompatSource {
    fn new(e: Expr) -> Self {
        Self { e }
    }

    fn request(&self) -> impl Iterator<Item=ResourceRequest> {
        std::iter::once(ResourceRequest::BTM([].as_slice()))
    }

    fn source<'trie, 'path, It: Iterator<Item=Resource<'trie, 'path>>>(&self, mut it: It) -> AFactor<'trie, ()> where 'path : 'trie {
        let Resource::BTM(rz) = it.next().unwrap() else { unreachable!() };
        AFactor::CompatSource(rz)
    }
}

struct BTMSource {
    e: Expr
}
impl Source for BTMSource {
    fn new(e: Expr) -> Self {
        BTMSource { e }
    }

    fn request(&self) -> impl Iterator<Item=ResourceRequest> {
        std::iter::once(ResourceRequest::BTM([].as_slice()))
    }

    fn source<'trie, 'path, It: Iterator<Item=Resource<'trie, 'path>>>(&self, mut it: It) -> AFactor<'trie, ()> where 'path : 'trie {
        // (I (BTM <pat1>) (ACT <filename> <pat2>)
        //    --factor1--  -----factor2---------
        // prefix: '[2] BTM'
        static PREFIX: [u8; 5] = [item_byte(Tag::Arity(2)), item_byte(Tag::SymbolSize(3)), b'B', b'T', b'M'];
        let Resource::BTM(rz) = it.next().unwrap() else { unreachable!() };
        let rz = PrefixZipper::new(&PREFIX[..], rz);
        AFactor::PosSource(rz)
    }
}

struct ACTSource {
    e: Expr,
    act: &'static str
}
impl Source for ACTSource {
    fn new(e: Expr) -> Self {
        destruct!(e, ("ACT" {act: &str} se), {
            return ACTSource{ e, act }
        }, _err => { panic!("act not the right shape") });
    }

    fn request(&self) -> impl Iterator<Item=ResourceRequest> {
        std::iter::once(ResourceRequest::ACT(self.act))
    }

    fn source<'trie, 'path, It: Iterator<Item=Resource<'trie, 'path>>>(&self, mut it: It) -> AFactor<'trie, ()> where 'path : 'trie {
        // prefix: '[3] ACT <filename>'
        static CONSTANT_PREFIX: [u8; 5] = [item_byte(Tag::Arity(3)), item_byte(Tag::SymbolSize(3)), b'A', b'C', b'T'];
        let Resource::ACT(rz) = it.next().unwrap() else { unreachable!() };
        let mut prefix = vec![];
        prefix.extend_from_slice(&CONSTANT_PREFIX[..]);
        prefix.push(item_byte(Tag::SymbolSize( (self.act.size() as u8) - 1)));
        prefix.extend_from_slice(self.act.as_bytes());
        trace!(target: "source", "act prefix {}", serialize(&prefix[..]));
        let rz = PrefixZipper::new(prefix, rz);
        AFactor::ACTSource(rz)
    }
}

#[cfg(feature = "z3")]
struct Z3Source {
    e: Expr,
    ins: &'static str
}
#[cfg(feature = "z3")]
impl Source for Z3Source {
    fn new(e: Expr) -> Self {
        destruct!(e, ("z3" {instance: &str} se), {
            return Z3Source{ e, ins: instance }
        }, _err => { panic!("z3 not the right shape {:?}", e) });
    }

    fn request(&self) -> impl Iterator<Item=ResourceRequest> {
        std::iter::once(ResourceRequest::Z3(self.ins))
    }

    fn source<'trie, 'path, It: Iterator<Item=Resource<'trie, 'path>>>(&self, mut it: It) -> AFactor<'trie, ()> where 'path : 'trie {
        // prefix: '[3] z3 <instance name>'
        static CONSTANT_PREFIX: [u8; 4] = [item_byte(Tag::Arity(3)), item_byte(Tag::SymbolSize(2)), b'z', b'3'];
        let Resource::Z3(rz) = it.next().unwrap() else { unreachable!() };
        let mut prefix = vec![];
        prefix.extend_from_slice(&CONSTANT_PREFIX[..]);
        prefix.push(item_byte(Tag::SymbolSize( (self.ins.size() as u8) - 1)));
        prefix.extend_from_slice(self.ins.as_bytes());
        trace!(target: "source", "z3 prefix {}", serialize(&prefix[..]));
        let rz = PrefixZipper::new(prefix, rz);
        AFactor::Z3Source(rz)
    }
}


/// The comparators of a [CmpSource]: `(<comparator> <lhs> <rhs>)`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Comparator { Eq, Ne, Lt, Le, Gt, Ge }

impl Comparator {
    const ALL: [Comparator; 6] = [Comparator::Eq, Comparator::Ne, Comparator::Lt, Comparator::Le, Comparator::Gt, Comparator::Ge];

    fn symbol(self) -> &'static [u8] {
        match self {
            Comparator::Eq => b"==",
            Comparator::Ne => b"!=",
            Comparator::Lt => b"<",
            Comparator::Le => b"<=",
            Comparator::Gt => b">",
            Comparator::Ge => b">=",
        }
    }

    /// The start of `(<comparator> <lhs> <rhs>)`: the arity and the comparator's symbol
    fn prefix(self) -> Vec<u8> {
        let symbol = self.symbol();
        let mut prefix = vec![item_byte(Tag::Arity(3)), item_byte(Tag::SymbolSize(symbol.len() as u8))];
        prefix.extend_from_slice(symbol);
        prefix
    }

    /// The comparator of `e`, if `e` is `(<comparator> <lhs> <rhs>)`
    fn of(e: Expr) -> Option<Self> {
        unsafe {
            if *e.ptr != item_byte(Tag::Arity(3)) { return None }
            Self::ALL.into_iter().find(|cmp| {
                let symbol = cmp.symbol();
                *e.ptr.add(1) == item_byte(Tag::SymbolSize(symbol.len() as u8))
                    && std::slice::from_raw_parts(e.ptr.add(2), symbol.len()) == symbol
            })
        }
    }
}

/// `(<comparator> <lhs> <rhs>)` over the expressions in the space: every pair that the comparator
/// relates.  `==` and `!=` relate equal and different expressions.  `<`, `<=`, `>` and `>=` relate
/// them by the order of their paths, which is the order the space iterates in: byte by byte over
/// the encoding, so symbols sort by length first and then by their bytes
///
/// Limitation: except for `==`, the right-hand side is not shifted past the variables that the
/// left-hand side introduces.  If both sides are expressions with variables, a repeated variable on
/// the right refers to a variable on the left: `(g $a)` next to `(f $x $x)` reads `(f $x $a)`
struct CmpSource {
    e: Expr,
    cmp: Comparator
}

type CmpPayload = (Comparator, PathMap<()>);
type CmpPolicy<Z> = for<'a> fn(CmpPayload, &'a [u8], usize) -> (CmpPayload, Option<Z>);

impl CmpSource {
    fn policy(ctx: CmpPayload, p: &[u8], c: usize) -> (CmpPayload, Option<ReadZipperOwned<()>>) {
        let (cmp, map) = ctx;
        if c == 0 {
            if cmp == Comparator::Eq {
                trace!(target: "source", "== enrolling at {}", serialize(p));
                // bug: de bruijn levels broken, easy fix: shift the copy of p by introductions(p)
                let e = Expr{ ptr: p.as_ptr().cast_mut() };
                let mut qv = p.to_vec();
                e.shift(e.newvars() as _, &mut mork_expr::ExprZipper::new(Expr{ ptr: qv.as_mut_ptr() }));
                ((cmp, map), Some(PathMap::single(&qv[..], ()).into_read_zipper(&[])))
            } else if cmp == Comparator::Ne {
                let mut cloned = map.clone();
                let present = cloned.remove(p).is_some();
                trace!(target: "source", "!= enrolling (present {:?}) at {}", present, serialize(p));
                ((cmp, map), Some(cloned.into_read_zipper(&[])))
            } else {
                unreachable!()
            }
        } else {
            ((cmp, map), None)
        }
    }

    /// The right-hand sides for the left-hand side `p` of an ordering comparator: the part of the
    /// space that sorts after `p`, or before it
    fn ord_policy(ctx: CmpPayload, p: &[u8], c: usize) -> (CmpPayload, Option<BoundedZipper<'static, ReadZipperOwned<()>>>) {
        let (cmp, map) = ctx;
        if c != 0 {
            return ((cmp, map), None)
        }
        trace!(target: "source", "{:?} enrolling at {}", cmp, serialize(p));
        let rz = map.clone().into_read_zipper(&[]);
        let rhs = match cmp {
            Comparator::Lt => BoundedZipper::above(rz, p.to_vec(), false),
            Comparator::Le => BoundedZipper::above(rz, p.to_vec(), true),
            Comparator::Gt => BoundedZipper::below(rz, p.to_vec(), false),
            Comparator::Ge => BoundedZipper::below(rz, p.to_vec(), true),
            Comparator::Eq | Comparator::Ne => unreachable!(),
        };
        ((cmp, map), Some(rhs))
    }
}

impl Source for CmpSource {
    fn new(e: Expr) -> Self {
        let Some(cmp) = Comparator::of(e) else { panic!("comparator not implemented") };
        // trace!(target: "source", "cmp {cmp:?} source");
        CmpSource { e, cmp }
    }

    fn request(&self) -> impl Iterator<Item=ResourceRequest> {
        std::iter::once(ResourceRequest::BTM([].as_slice()))
    }

    fn source<'trie, 'path, It: Iterator<Item=Resource<'trie, 'path>>>(&self, mut it: It) -> AFactor<'trie, ()> where 'path : 'trie {
        let Resource::BTM(rz) = it.next().unwrap() else { unreachable!() };
        let map = rz.try_make_map().unwrap();
        match self.cmp {
            Comparator::Eq | Comparator::Ne => {
                let rz = DependentProductZipperG::new_enroll(rz, (self.cmp, map), CmpSource::policy as CmpPolicy<_>);
                AFactor::CmpSource(PrefixZipper::new(self.cmp.prefix(), rz))
            }
            Comparator::Lt | Comparator::Le | Comparator::Gt | Comparator::Ge => {
                let rz = DependentProductZipperG::new_enroll(rz, (self.cmp, map), CmpSource::ord_policy as CmpPolicy<_>);
                AFactor::OrdSource(PrefixZipper::new(self.cmp.prefix(), rz))
            }
        }
    }
}


pub enum ASource { PosSource(BTMSource), ACTSource(ACTSource), CmpSource(CmpSource), CompatSource(CompatSource),
    #[cfg(feature = "z3")]
    Z3Source(Z3Source)
}

#[derive(PolyZipper)]
pub enum AFactor<'trie, V: Clone + Send + Sync + Unpin + 'static = ()> {
    CompatSource(ReadZipperUntracked<'trie, 'trie, V>),
    PosSource(PrefixZipper<'trie, ReadZipperUntracked<'trie, 'trie, V>>),
    ACTSource(PrefixZipper<'trie, ACTMmapZipper<'trie, V>>),
    CmpSource(PrefixZipper<'trie, DependentProductZipperG<'trie, ReadZipperUntracked<'trie, 'trie, V>,
        ReadZipperOwned<V>, V, CmpPayload, CmpPolicy<ReadZipperOwned<V>>>>),
    OrdSource(PrefixZipper<'trie, DependentProductZipperG<'trie, ReadZipperUntracked<'trie, 'trie, V>,
        BoundedZipper<'static, ReadZipperOwned<V>>, V, CmpPayload, CmpPolicy<BoundedZipper<'static, ReadZipperOwned<V>>>>>),
    #[cfg(feature = "z3")]
    Z3Source(PrefixZipper<'trie, ReadZipperOwned<V>>),
}

impl ASource {
    pub fn compat(e: Expr) -> Self {
        ASource::CompatSource(CompatSource::new(e))
    }
}

impl Source for ASource {
    fn new(e: Expr) -> Self {
        if unsafe { *e.ptr == item_byte(Tag::Arity(2)) && *e.ptr.offset(1) == item_byte(Tag::SymbolSize(3)) && *e.ptr.offset(2) == b'B' && *e.ptr.offset(3) == b'T' && *e.ptr.offset(4) == b'M' } {
            ASource::PosSource(BTMSource::new(e))
        } else if unsafe { *e.ptr == item_byte(Tag::Arity(3)) && *e.ptr.offset(1) == item_byte(Tag::SymbolSize(3)) && *e.ptr.offset(2) == b'A' && *e.ptr.offset(3) == b'C' && *e.ptr.offset(4) == b'T' } {
            ASource::ACTSource(ACTSource::new(e))
        } else if unsafe { *e.ptr == item_byte(Tag::Arity(3)) && *e.ptr.offset(1) == item_byte(Tag::SymbolSize(2)) && *e.ptr.offset(2) == b'z' && *e.ptr.offset(3) == b'3' } {
            #[cfg(feature = "z3")]
            return ASource::Z3Source(Z3Source::new(e));
            #[cfg(not(feature = "z3"))]
            panic!("MORK was not built with the z3 feature, yet trying to call {:?}", e);
        } else if Comparator::of(e).is_some() {
            ASource::CmpSource(CmpSource::new(e))
        } else {
            unreachable!()
        }
    }

    fn request(&self) -> impl Iterator<Item=ResourceRequest> {
        gen move {
            match self {
                ASource::PosSource(s) => { for i in s.request().into_iter() { yield i } }
                ASource::ACTSource(s) => { for i in s.request().into_iter() { yield i } }
                ASource::CmpSource(s) => { for i in s.request().into_iter() { yield i } }
                ASource::CompatSource(s) => { for i in s.request().into_iter() { yield i } }
                #[cfg(feature = "z3")]
                ASource::Z3Source(s) => { for i in s.request().into_iter() { yield i } }
            }
        }
    }

    fn source<'trie, 'path, It: Iterator<Item=Resource<'trie, 'path>>>(&self, mut it: It) -> AFactor<'trie, ()> where 'path : 'trie {
        match self {
            ASource::PosSource(s) => { s.source(it) }
            ASource::ACTSource(s) => { s.source(it) }
            ASource::CmpSource(s) => { s.source(it) }
            ASource::CompatSource(s) => { s.source(it) }
            #[cfg(feature = "z3")]
            ASource::Z3Source(s) => { s.source(it) }
        }
    }
}
