//! Answers a single pattern over ground facts by walking the trie directly, without the product zipper, unification
//! and template application of [`Space::query_multi`](crate::space::Space::query_multi).
//!
//! Between two ground expressions matching is equality of bytes, so constants descend, a new variable enumerates the
//! expressions below the focus, and a repeated one descends along the bytes it was bound to. The walk visits the trie
//! in the order of `coreferential_transition`. It stops at the first variable stored where the pattern still has
//! something to match; the caller then answers the query the general way.

use mork_expr::{byte_item, Expr, Tag};
use pathmap::utils::{BitMask, ByteMask};
use pathmap::zipper::*;
use pathmap::PathMap;
use crate::space::{ARITIES, SIZES, VARS};

struct StoredVariable;

/// Take the first item (a tag, with its bytes when it is a symbol) off an encoded expression.
fn split_item<'e>(e: &mut &'e [u8]) -> Option<(Tag, &'e [u8])> {
    let tag = byte_item(*e.first()?);
    let (item, rest) = e.split_at(if let Tag::SymbolSize(size) = tag { 1 + size as usize } else { 1 });
    *e = rest;
    Some((tag, item))
}

/// Every reference in the pattern is to an earlier variable of it, and the template has no variables of its own.
fn walkable(pattern: Expr, template: Expr) -> bool {
    let vars = pattern.newvars();
    vars <= 64 && pattern.forward_references(0) == 0
        && template.newvars() == 0 && template.forward_references(vars as u8) == 0
}

fn ground_children<Z : Zipper>(z: &Z) -> Result<ByteMask, StoredVariable> {
    let m = z.child_mask();
    if m.and(&ByteMask(VARS)).is_empty_mask() { Ok(m) } else { Err(StoredVariable) }
}

/// Descend along a ground expression, or a part of one. The focus is left anywhere below when it is not there.
fn descend_ground<Z : ZipperMoving>(z: &mut Z, mut e: &[u8]) -> Result<bool, StoredVariable> {
    while let Some((_, item)) = split_item(&mut e) {
        ground_children(z)?;
        if !z.descend_to_check(item) { return Ok(false) }
    }
    Ok(true)
}

struct Walk<'q, F> {
    template: &'q [u8],
    /// Where on the path the expression bound to each variable lies.
    bound: Vec<(usize, usize)>,
    buffer: Vec<u8>,
    rows: usize,
    emit: F
}

impl <'q, F : FnMut(&[u8])> Walk<'q, F> {
    /// Match what is left of the pattern below the focus.
    fn pattern<Z : ZipperMoving + ZipperPath + ZipperIteration>(&mut self, z: &mut Z, mut rest: &'q [u8]) -> Result<(), StoredVariable> {
        let base = z.path().len();
        loop {
            let found = match split_item(&mut rest) {
                None => { self.row(z.path()); break }
                Some((Tag::NewVar, _)) => { self.variable(z, rest, 1, z.path().len())?; break }
                Some((Tag::VarRef(i), _)) => {
                    let (from, to) = self.bound[i as usize];
                    let e = z.path()[from..to].to_vec();
                    descend_ground(z, &e)?
                }
                Some((_, item)) => { descend_ground(z, item)? }
            };
            if !found { break }
        }
        z.ascend(z.path().len() - base);
        Ok(())
    }

    /// Enumerate the expressions a variable takes: `pending` are still to be read, the first began at `from`.
    fn variable<Z : ZipperMoving + ZipperPath + ZipperIteration>(&mut self, z: &mut Z, rest: &'q [u8], pending: usize, from: usize) -> Result<(), StoredVariable> {
        if pending == 0 {
            self.bound.push((from, z.path().len()));
            self.pattern(z, rest)?;
            self.bound.pop();
            return Ok(())
        }
        let m = ground_children(z)?;
        for b in m.and(&ByteMask(SIZES)).iter() {
            let Tag::SymbolSize(size) = byte_item(b) else { unreachable!() };
            z.descend_to_byte(b);
            let mut found = z.descend_first_k_path(size as _);
            while found {
                self.variable(z, rest, pending - 1, from)?;
                found = z.to_next_k_path(size as _);
            }
            z.ascend_byte();
        }
        for b in m.and(&ByteMask(ARITIES)).iter() {
            let Tag::Arity(arity) = byte_item(b) else { unreachable!() };
            z.descend_to_byte(b);
            self.variable(z, rest, pending - 1 + arity as usize, from)?;
            z.ascend_byte();
        }
        Ok(())
    }

    fn row(&mut self, path: &[u8]) {
        self.buffer.clear();
        let mut template = self.template;
        while let Some((tag, item)) = split_item(&mut template) {
            self.buffer.extend_from_slice(match tag {
                Tag::VarRef(i) => { let (from, to) = self.bound[i as usize]; &path[from..to] }
                _ => { item }
            });
        }
        self.rows += 1;
        (self.emit)(&self.buffer)
    }
}

/// Emit the template for every match, in the order of the general path, and return the number of matches.
/// `Err` holds the number of matches emitted before the walk had to give up; they are the first of the full answer.
pub(crate) fn walk<F : FnMut(&[u8])>(btm: &PathMap<()>, pattern: Expr, template: Expr, emit: F) -> Result<usize, usize> {
    // `no_search` enumerates in the order of the trie's bytes instead.
    if cfg!(feature = "no_search") || !walkable(pattern, template) { return Err(0) }
    let (pattern, template) = unsafe { (&*pattern.span(), &*template.span()) };
    let mut walk = Walk { template, bound: vec![], buffer: vec![], rows: 0, emit };
    match walk.pattern(&mut btm.read_zipper(), pattern) {
        Ok(()) => { Ok(walk.rows) }
        Err(StoredVariable) => { Err(walk.rows) }
    }
}

#[cfg(test)]
mod tests {
    use mork_expr::Expr;
    use crate::space::Space;
    use super::walk;

    /// The rows of the general path, of `dump_sexpr`, and what the walk alone returned.
    fn answers(s: &mut Space, pattern: &str, template: &str) -> ((usize, String), (usize, String), Result<usize, usize>) {
        // one expression, so that the template can name the variables of the pattern
        let mut buf = vec![0u8; 4096];
        let (e, _) = s.parse_sexpr(format!("({pattern} {template})").as_bytes(), buf.as_mut_ptr()).unwrap();
        let mut args = vec![];
        mork_expr::ExprEnv::new(0, e).args(&mut args);
        let (p, t): (Expr, Expr) = (args[0].subsexpr(), args[1].subsexpr());
        let (mut general, mut dumped) = (vec![], vec![]);
        let ng = s.dump_sexpr_general(p, t, &mut general, 0);
        let nd = s.dump_sexpr(p, t, &mut dumped);
        let alone = walk(&s.btm, p, t, |_| {});
        ((ng, String::from_utf8(general).unwrap()), (nd, String::from_utf8(dumped).unwrap()), alone)
    }

    const QUERIES: &[(&str, &str)] = &[
        ("$x", "$x"), ("$x", "same"), ("(in $s $f)", "($f $s)"), ("(in s1 $f)", "$f"),
        ("(in $s (rel $p $a $b))", "($p $a $b)"), ("(in s1 (rel $p e3 $b))", "(rel $p e3 $b)"),
        ("(in s1 (rel $p $a e4))", "($a $p)"), ("(in s1 (rel p3 e1 $b))", "$b"), ("(in s1 (rel p3 $a $b))", "()"),
        ("(in s1 (rel $p $a $a))", "($p $a)"), ("(in s1 (rel $p $a $b))", "($b ($a $b) () (x ($p)))"),
        ("(in s1 (pair $f $f))", "$f"), ("(in s1 (pair (g $x) $y))", "($y $x)"), ("(in s1 (pair $f (g $f)))", "$f"),
        ("(in s1 (pair $x (g $y $x)))", "($x $y)"), ("(in $s (weight (rel $p $a $b) $w))", "($w (rel $p $a $b))"),
        ("(in s1 (weight $f $w))", "($f $w)"), ("(in s1 (deep $x))", "$x"), ("(in s1 (deep (((($x))))))", "$x"),
        ("(in s1 ())", "yes"), ("(in s1 (isa () $x))", "$x"), ("(in s1 (isa $x ()))", "$x"), ("(in $s ())", "$s"),
        ("()", "yes"), ("bare", "yes"), ("(in s1 ($h $x))", "($h $x)"), ("($a $b $c)", "($c $b $a)"),
        ("(in s1 (missing $x))", "$x"), ("(in s1 (rel p1 e1 nowhere))", "yes"), ("(in s1 (rel p0 e0 e0))", "yes"),
        // left to the general path: the template has a variable of its own
        ("(in s1 (deep $x))", "($x $new)"), ("(in s1 (rel $p $a $b))", "($new $p $new)"),
    ];

    fn ground_facts() -> String {
        let mut facts = String::from("bare\n()\n(in s2 ())\n(in s1 ())\n(in s1 (isa () x))\n(in s1 (isa x ()))\n(in s1 (isa () ()))\n");
        for i in 0..70usize {
            let (p, a, b) = (i * 5 % 13, i * 7 % 17, i * 13 % 19);
            let long = "x".repeat(i % 63 + 1);
            facts += &format!("(in s1 (rel p{p} e{a} e{b}))\n(in s2 (rel p{p} (e {a}) e{b}))\n(in s1 (rel p{p} e{a} e{a}))\n");
            facts += &format!("(in s1 (rel {long} (f e{a} ({p})) (f e{b} ({p}))))\n(in s1 (rel {long} (f e{a} ({p})) (f e{a} ({p}))))\n");
            facts += &format!("(in s1 (weight (rel p{p} e{a} e{b}) 0.{i}))\n(in s1 (weight {long} {i}))\n(in s1 (deep ((((d{i}))))))\n(in s1 (deep d{i}))\n");
            facts += &format!("(in s1 (pair (g {a}) (g {a})))\n(in s1 (pair (g {a}) (g {b})))\n(in s1 (pair {a} (g {a})))\n(in s1 (pair {a} (g {b} {a})))\n");
        }
        facts
    }

    #[test]
    fn ground_facts_are_answered_as_in_general() {
        let mut s = Space::new();
        s.add_all_sexpr(ground_facts().as_bytes()).unwrap();
        let mut rows = 0;
        for (p, t) in QUERIES {
            let (general, dumped, alone) = answers(&mut s, p, t);
            assert_eq!(dumped, general, "{p} {t}");
            #[cfg(not(feature = "no_search"))]
            assert_eq!(alone, if t.contains("$new") { Err(0) } else { Ok(general.0) }, "{p} {t}");
            rows += general.0;
        }
        assert!(rows > 2000, "only {rows} rows compared");
    }

    #[test]
    fn stored_variables_are_answered_as_in_general() {
        // Each of these alone and all of them together, so that the walk gives up at different places:
        // at the root, before, between and after ground matches, and inside of what a variable is bound to.
        let stored = ["$x", "(in $s (rel p1 e1 e1))", "(in s1 $x)", "(in s1 (rel $p e3 e4))", "(in s1 (rel p3 e1 $b))",
            "(in s1 (rel zz $a $a))", "(in s1 (pair (g 3) (g $x)))", "(in s1 (pair (g $x) (g 3)))", "(in s1 (pair $x (g $y $x)))",
            "(in s1 (weight $f 1))", "(in s1 (deep ((($x)))))", "(in s3 (rel p1 $a (f $a $b)))", "($x $x $y)"];
        let facts = ground_facts();
        let mut gave_up_late = 0;
        for extra in stored.iter().map(|e| e.to_string()).chain([stored.join("\n")]) {
            let mut s = Space::new();
            s.add_all_sexpr(facts.as_bytes()).unwrap();
            s.add_all_sexpr(extra.as_bytes()).unwrap();
            for (p, t) in QUERIES {
                let (general, dumped, alone) = answers(&mut s, p, t);
                assert_eq!(dumped, general, "{p} {t} with {extra}");
                gave_up_late += matches!(alone, Err(1..)) as usize;
            }
        }
        #[cfg(not(feature = "no_search"))]
        assert!(gave_up_late > 20, "only {gave_up_late} queries were handed over after some rows");
    }

    #[test]
    fn references_out_of_the_pattern_are_left_to_the_general_path() {
        let mut s = Space::new();
        s.add_all_sexpr(b"(a b) (a (c d))").unwrap();
        let (p, t) = (crate::expr!(s, "[2] a $"), crate::expr!(s, "_2"));
        assert_eq!(walk(&s.btm, p, t, |_| {}), Err(0));
        let (p, t) = (crate::expr!(s, "[2] a _1"), crate::expr!(s, "x"));
        assert_eq!(walk(&s.btm, p, t, |_| {}), Err(0));
    }

    #[test]
    fn an_empty_space_has_no_rows() {
        let mut s = Space::new();
        for (p, t) in QUERIES {
            let (general, dumped, _) = answers(&mut s, p, t);
            assert_eq!((general, dumped), Default::default(), "{p} {t}");
        }
    }
}
