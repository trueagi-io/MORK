#![feature(string_from_utf8_lossy_owned, coroutine_trait)]

use mork::{expr, prefix, sexpr, space};
use mork::space::{act_path, transitions, unifications, writes, Space};
use mork_frontend::bytestring_parser::Parser;
use mork_expr::{item_byte, serialize, SourceItem, Tag};
use pathmap::PathMap;
use pathmap::zipper::{Zipper, ZipperAbsolutePath, ZipperIteration, ZipperMoving, ZipperPath};
use std::collections::{BTreeSet, HashSet};
use std::time::Instant;
use std::ffi::OsStr;
use std::ffi::OsString;
use std::hash::{Hash, Hasher};
use std::io::{self, BufRead, Read, BufReader, BufWriter, Write};
use std::fs::{self, File};
use std::path::Path;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;
use std::ops::Add;
// use std::future::Future;
// use std::task::Poll;
use itertools::Itertools;
use base64::Engine;
use serde::{Serialize, Deserialize};
use clap::{Args, Parser as CLAParser, Subcommand, ValueEnum};
use clap::builder::TypedValueParser;


/*fn main() {
    let mut s = Space::new();
    let t0 = Instant::now();
    let nodesf = std::fs::File::open("/run/media/adam/43323a1c-ad7e-4d9a-b3c0-cf84e69ec61a/awesome-biomedical-kg/ckg_v3-002/results/nodes.json").unwrap();
    let nodesfs = unsafe { memmap2::Mmap::map(&nodesf).unwrap() };
    let loaded = s.load_json(nodesfs.as_ref()).unwrap();
    println!("loaded {} nodes in {} seconds", loaded, t0.elapsed().as_secs());
    let t1 = Instant::now();
    let edgesf = std::fs::File::open("/run/media/adam/43323a1c-ad7e-4d9a-b3c0-cf84e69ec61a/awesome-biomedical-kg/ckg_v3-002/results/edges.json").unwrap();
    let edgesfs = unsafe { memmap2::Mmap::map(&edgesf).unwrap() };
    let loaded = s.load_json(edgesfs.as_ref()).unwrap();
    println!("loaded {} edges in {} seconds", loaded, t1.elapsed().as_secs());
    s.done();
}*/


// fn main() {
//     let mut s = Space::new();
//     let t0 = Instant::now();
//     let nodesf = std::fs::File::open("/run/media/adam/43323a1c-ad7e-4d9a-b3c0-cf84e69ec61a/awesome-biomedical-kg/ckg_v3-002/results/nodes.json").unwrap();
//     let nodesfs = unsafe { memmap2::Mmap::map(&nodesf).unwrap() };
//     let loaded = s.load_json(nodesfs.as_ref()).unwrap();
//     println!("loaded {} nodes in {} seconds", loaded, t0.elapsed().as_secs());
//     let t1 = Instant::now();
//     let edgesf = std::fs::File::open("/run/media/adam/43323a1c-ad7e-4d9a-b3c0-cf84e69ec61a/awesome-biomedical-kg/ckg_v3-002/results/edges.json").unwrap();
//     let edgesfs = unsafe { memmap2::Mmap::map(&edgesf).unwrap() };
//     let loaded = s.load_json(edgesfs.as_ref()).unwrap();
//     println!("loaded {} edges in {} seconds", loaded, t1.elapsed().as_secs());
//     s.done();
// }

fn bench_flybase() {
    let mut s = Space::new();

    let add_gene_name_index_start = Instant::now();
    s.add_all_sexpr("(exec P0 (I (ACT whole_flybase (NKV $x gene_name $y))) (, (gene_name_of $y $x)))".as_bytes());
    s.metta_calculus(0);
    println!("add gene name index took {} ms added {}", add_gene_name_index_start.elapsed().as_millis(), s.btm.val_count());

    // let all_related_to_gene_start = Instant::now();
    // s.transform_multi(&[
    //     expr!(s, "[3] gene_name_of TP73-AS1 $"),
    //     expr!(s, "[4] SPO _1 includes $"),
    //     expr!(s, "[4] SPO _1 transcribed_from $"),
    // ], expr!(s, "[4] res0 _1 _2 _3"));
    // println!("all_related_to_gene_start {}", all_related_to_gene_start.elapsed().as_micros());
    // let mut count = 0;
    // s.query(expr!(s, "[4] res0 $ $ $"), |_, e| {
    //     println!("{}", sexpr!(s, e));
    //     count += 1
    // });
    // println!("res0 count {}", count);
    //
    // let add_exon_chr_index_start = Instant::now();
    // s.transform(expr!(s, "[4] NKV $ chr $"), expr!(s, "[3] chr_of _2 _1"));
    // println!("add exon chr index took {}", add_exon_chr_index_start.elapsed().as_secs());
    // s.statistics();
    //
    // let ops_index_start = Instant::now();
    // s.transform(expr!(s, "[4] SPO $ $ $"), expr!(s, "[4] OPS _3 _2 _1"));
    // println!("add ops index took {}", ops_index_start.elapsed().as_secs());
    // s.statistics();
    //
    // let transitive_chr1_start = Instant::now();
    // s.transform_multi(&[
    //     expr!(s, "[3] chr_of chr1 $"),
    //     expr!(s, "[4] OPS _1 includes $"),
    //     expr!(s, "[4] SPO _2 translates_to $"),
    //     expr!(s, "[4] OPS _3 interacts_with $"),
    // ], expr!(s, "[5] res1 _1 _2 _3 _4"));
    // println!("transitive_chr1 {} ms", transitive_chr1_start.elapsed().as_millis());
    // let mut count = 0;
    // s.query(expr!(s, "[5] res1 $ $ $ $"), |_, e| {
    //     // println!("{}", sexpr!(s, e));
    //     count += 1
    // });
    // println!("res1 count {}", count);
    //
    // let q0_start = Instant::now();
    // s.transform_multi(&[
    //     expr!(s, "[3] gene_name_of BRCA2 $"),
    //     expr!(s, "[4] SPO _1 transcribed_to $"),
    //     expr!(s, "[4] SPO _2 translates_to $"),
    //     expr!(s, "[4] OPS _3 interacts_with $"),
    //     expr!(s, "[4] SPO _1 genes_pathways $"),
    // ], expr!(s, "[6] res2 _1 _2 _3 _4 _5"));
    // println!("q0 {}", q0_start.elapsed().as_micros());
    // let mut count = 0;
    // s.query( expr!(s, "[6] res2 $ $ $ $ $"), |_, e| {
    //     // println!("{}", sexpr!(s, e));
    //     count += 1
    // });
    // println!("res2 count {}", count);

}

const work_mm2: &str = r#"

(exec P1 (, (gene_name_of TP73-AS1 $x)
            (SPO $x includes $y)
            (SPO $x transcribed_from $z)) (,) (, (res0 $x $y $z))))
(exec P1' (,) (, (MICROS $t)) (, (time "all related to gene" $t us)))
(exec P1'' (, (res0 $x $y $z)) (, (COUNT (res0 $x $y $z))) (, (count "query TP73-AS1" $c)))
(exec P1''' (,) (, (MICROS $t)) (, (time "query TP73-AS1" $t us)))

(exec P2 (, (NKV $x chr $y)) (,) (, (chr_of $y $x)))
(exec P2' (,) (, (MICROS $t)) (, (time "add exon chr index" $t us)))

(exec P3 (, (SPO $s $p $o)) (,) (, (OPS $o $p $s)))
(exec P3' (,) (, (MICROS $t)) (, (time "add exon chr index" $t us)))

(exec P4 (, (chr_of chr1 $x)
            (OPS $x includes $y)
            (SPO $y transcribed_from $z)
            (OPS $z transcribed_from $w)) (,) (, (res1 $x $y $z $w))))
(exec P4' (,) (, (MICROS $t)) (, (time "all related to gene" $t us)))
(exec P4'' (, (res1 $x $y $z $w)) (, (COUNT (res1 $x $y $z $w))) (, (count "query chr1" $c)))
(exec P4''' (,) (, (MICROS $t)) (, (time "query chr1" $t us)))

(exec P5 (, (gene_name_of BRCA2 $x)
            (SPO $x transcribed_to $y)
            (SPO $y translates_to $z)
            (OPS $z interacts_with $p)
            (SPO $x genes_pathways $q)) (,) (, (res2 $x $y $z $p $q))))
(exec P5' (,) (, (MICROS $t)) (, (time "all related to gene" $t us)))
(exec P5'' (, (res2 $x $y $z $p $q)) (, (COUNT (res2 $x $y $z $p $q))) (, (count "query BRCA2" $c)))
(exec P5''' (,) (, (MICROS $t)) (, (time "query BRCA2" $t us)))
"#;

fn work_mm2_run() {
    let mut s = Space::new();
    let restore_paths_start = Instant::now();
    println!("restored paths {:?}", s.restore_paths("/dev/shm/combined_ni.paths.gz").unwrap());
    println!("paths restore took {}", restore_paths_start.elapsed().as_secs());
    s.statistics();

    s.metta_calculus(100);

    let backup_paths_start = Instant::now();
    println!("{:?}", s.backup_paths("/run/media/adam/43323a1c-ad7e-4d9a-b3c0-cf84e69ec61a/whole_flybase.paths.gz").unwrap());
    println!("paths backup took {}", backup_paths_start.elapsed().as_secs());
}

/*
paths restore took 135
 978700221 atoms
add gene name index took 8637 ms
 979015756 atoms
query TP73-AS1
 193 µs
 142
add exon chr index took 32 s
 1054962128 atoms
add ops index took 91 s
 1386253656 atoms
query chr1
 7691 ms
 40172978 atoms
query BRCA2
 33295 µs
 151956 atoms
 */

fn set_from_newlines(input : &str) -> BTreeSet<&str> {
    BTreeSet::from_iter(input.split('\n').filter(|s| !s.is_empty()))
}

fn peano(x: usize) -> String {
    if x == 0 { "Z".to_string() }
    else { format!("(S {})", peano(x - 1)) }
}

fn basic() {
    let mut s = Space::new();

    const space: &str = r#"
(Straight 1 2)
(Straight 2 3)

(exec P1 (, (Straight $x $y) (Straight $y $z)) (, (Transitive $x $z)))

(exec P2 (, (Transitive $x $y)) (, (Line $x $q)))
(exec P2 (, (Transitive $x $y)) (, (Line $q $y)))

"#;
    // (exec (P0 reverse) (, (Straight $x $y) (exec (P0 reverse) $P $T)) (, (Reverse $y $x) (pexec (P0 reverse) $P $T)))
    //
    // (exec P1 (, (Straight $x $y) (Straight $y $z)) (, (Transitive $x $z)))
    //

    s.add_sexpr(space.as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    s.metta_calculus(100);

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "$"), expr!(s, "_1"), &mut v);

    println!("out {}", String::from_utf8_lossy_owned(v));


}

fn process_calculus_bench(steps: usize, x: usize, y: usize) {
    let mut s = Space::new();

    // note 'idle' MM2-like statement that can be activated by moving it to the exec space
    let space_exprs = format!(r#"
(exec (IC 0 1 {})
               (, (exec (IC $x $y (S $c)) $sp $st)
                  ((exec $x) $p $t))
               (, (exec (IC $y $x $c) $sp $st)
                  (exec (R $x) $p $t)))

((exec 0)
      (, (petri (? $channel $payload $body))
         (petri (! $channel $payload)) )
      (, (petri $body)))
((exec 1)
      (, (petri (| $lprocess $rprocess)))
      (, (petri $lprocess)
         (petri $rprocess)))

(petri (? (add $ret) ((S $x) $y) (| (! (add (PN $x $y)) ($x $y))
                                    (? (PN $x $y) $z (! $ret (S $z)))  )  ))
(petri (? (add $ret) (Z $y) (! $ret $y)))
(petri (! (add result) ({} {})))
    "#, peano(steps), peano(x), peano(y));

    s.add_sexpr(space_exprs.as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    let t0 = Instant::now();
    let mcalc_steps = s.metta_calculus(1000000000000000); // big number to show the MM2 inference control working
    let elapsed = t0.elapsed();

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    // We're only interested in the petri dish (not the state of exec), and specifically everything that was outputted `!` to `result`
    s.dump_sexpr(expr!(s, "[2] petri [3] ! result $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("{x}+{y} ({} steps) in {} µs result: {res}", steps, elapsed.as_micros());
    assert_eq!(res, format!("{}\n", peano(x+y)));
    println!("unifications {}, instructions {}, max unify {}", unsafe { unifications }, unsafe { transitions }, unsafe { mork_expr::max_unify_iterations });
    // (badbad)
    // 200+200 (1000 steps) in 42716559 µs
}

fn process_calculus_source_sink_bench(steps: usize, x: usize, y: usize) {
    let mut s = Space::new();

    // note 'idle' MM2-like statement that can be activated by moving it to the exec space
    let space_exprs = format!(r#"
(exec (IC 0 1 {})
               (, (exec (IC $x $y (S $c)) $sp $st)
                  ((exec $x) $p $t))
               (, (exec (IC $y $x $c) $sp $st)
                  (exec (R $x) $p $t)))

((exec 0)
      (I (== (petri (? $channel $payload $body)) $recv)
         (== (petri (! $channel $payload)) $send) )
      (O (+ (petri $body)) (- $recv) (- $send) ))
((exec 1)
      (I (== (petri (| $lprocess $rprocess)) $par) )
      (O (+ (petri $lprocess))
         (+ (petri $rprocess))
         (- $par)
         ))

(petri (? (add $ret) ((S $x) $y) (| (! (add (PN $x $y)) ($x $y))
                                    (? (PN $x $y) $z (! $ret (S $z)))  )  ))
(petri (? (add $ret) (Z $y) (! $ret $y)))
(petri (! (add result) ({} {})))
    "#, peano(steps), peano(x), peano(y));

    s.add_sexpr(space_exprs.as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    let t0 = Instant::now();
    let mcalc_steps = s.metta_calculus(1000000000000000); // big number to show the MM2 inference control working
    let elapsed = t0.elapsed();

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    // We're only interested in the petri dish (not the state of exec), and specifically everything that was outputted `!` to `result`
    s.dump_sexpr(expr!(s, "[2] petri [3] ! result $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("{x}+{y} ({} steps) in {} µs result: {res}", steps, elapsed.as_micros());
    assert_eq!(res, format!("{}\n", peano(x+y)));
    println!("unifications {}, instructions {}, max unify {}", unsafe { unifications }, unsafe { transitions }, unsafe { mork_expr::max_unify_iterations });
    // (badbad)
    // 200+200 (1000 steps) in 42716559 µs
}


fn process_calculus_reverse() {
    let mut s = Space::new();

    // note 'idle' MM2-like statement that can be activated by moving it to the exec space
    const SPACE_EXPRS: &str = r#"
(exec (IC 0 1  (S (S (S (S (S (S (S (S (S (S Z)))))))))) )
               (, (exec (IC $x $y (S $c)) $sp $st)
                  ((exec $x) $p $t))
               (, (exec (IC $y $x $c) $sp $st)
                  (exec (R $x) $p $t)))

((exec 0)
      (, (petri (! $channel $payload))
         (petri (? $channel $payload $body)) )
      (, (petri $body)))
((exec 1)
      (, (petri (| $lprocess $rprocess)))
      (, (petri $lprocess)
         (petri $rprocess)))

(petri (? (add $ret) ((S $x) $y) (| (! (add (PN $x $y)) ($x $y))
                                    (? (PN $x $y) $z (! $ret (S $z)))  )  ))
(petri (? (add $ret) (Z $y) (! $ret $y)))
(petri (! (add result) ( (S (S Z)) (S (S Z)) )))
    "#;

    s.add_sexpr(SPACE_EXPRS.as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    let steps = s.metta_calculus(1000000000000000); // big number to show the MM2 inference control working

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] petri [3] ! result $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(S (S (S (S Z))))\n");
}

fn variable_priority() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(A Z)
(exec $p
      (, (A $x))
      (, (B $x)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(B Z)\n"));
}

fn variables_in_priority() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(A Z)
(exec (0 $p)
      (, (A $x))
      (, (B $x)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(B Z)\n"));
}

fn lookup() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something (very specific))) (, MATCHED))

(Something (very specific))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

/// `$b` is bound by `(q $b)` and then meets the variable of `(id $x $x)`. The factor after it must
/// still be looked up by its own prefix, so atoms it cannot match must not add any work.
fn bound_variable_meets_data_variable() {
    let run = |noise: usize| {
        let mut s = Space::new();
        let mut src = String::from("(q 0) (q 1) (id $x $x) (last 0 zero) (last 1 one)\n");
        for i in 0..noise { src.push_str(&format!("(noise {i} {i})\n")) }
        src.push_str("(exec 0 (, (q $a) (id $a $b) (last $b $c)) (, (found $a $c)))");
        s.add_all_sexpr(src.as_bytes()).unwrap();
        let before = unsafe { transitions };
        s.metta_calculus(1);
        let used = unsafe { transitions } - before;
        let mut v = vec![];
        s.dump_all_sexpr(&mut v).unwrap();
        let res = String::from_utf8_lossy_owned(v);
        assert!(res.contains("(found 0 zero)\n") && res.contains("(found 1 one)\n"));
        assert_eq!(res.matches("(found ").count(), 2);
        used
    };
    assert_eq!(run(0), run(1000));
}

fn positive() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something $unspecific)) (, MATCHED))

(Something (very specific))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

fn positive_equal() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something $repeated $repeated)) (, MATCHED))

(Something (very specific) (very specific))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

fn negative() {
    let mut s = Space::new();

    // note 'idle' MM2-like statement that can be activated by moving it to the exec space
    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something (very specific))) (, MATCHED))

(Something $unspecific)

    "#;

    s.add_sexpr(SPACE_EXPRS.as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000); // big number to show the MM2 inference control working
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

fn negative_equal() {
    let mut s = Space::new();

    // note 'idle' MM2-like statement that can be activated by moving it to the exec space
    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something (very specific) (very specific))) (, MATCHED))

(Something $repeated $repeated)

    "#;

    s.add_sexpr(SPACE_EXPRS.as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000); // big number to show the MM2 inference control working
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

fn bipolar() {
    let mut s = Space::new();

    // note 'idle' MM2-like statement that can be activated by moving it to the exec space
    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something (very $unspecific))) (, MATCHED))

(Something ($unspecific specific))

    "#;

    s.add_sexpr(SPACE_EXPRS.as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000); // big number to show the MM2 inference control working
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

fn bipolar_equal() {
    let mut s = Space::new();

    // note 'idle' MM2-like statement that can be activated by moving it to the exec space
    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something ($x Y $x Y))) (, MATCHED))

(Something (X $y X $y))

    "#;

    s.add_sexpr(SPACE_EXPRS.as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000); // big number to show the MM2 inference control working
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

fn two_positive_equal() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something $x $x) (Else $y $y)) (, MATCHED))

(Something (foo bar) (foo bar))
(Else (bar baz) (bar baz))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

fn two_positive_equal_crossed() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something $x $y) (Else $x $y)) (, MATCHED))

(Something (foo bar) (bar baz))
(Else (foo bar) (bar baz))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
}

fn two_bipolar_equal_crossed() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something $x $y) (Else $x $y)) (, (MATCHED $x $y)))

(Something (foo $x) (foo $x))
(Else ($x bar) ($x bar))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(MATCHED (foo bar) (foo bar))\n"));
}

fn roman_disjoin_initial() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(set 1 a) (set 1 b) (set 1 c)
(set 2 d) (set 2 e) (set 2 f)
(set 3 a) (set 3 b)

(neq 1 2) (neq 1 3) (neq 2 3)

(neq Nil a) (neq a Nil)
(neq Nil b) (neq b Nil)
(neq Nil c) (neq c Nil)
(neq Nil d) (neq d Nil)
(neq Nil e) (neq e Nil)
(neq Nil f) (neq f Nil)

(mcmp $e $e $e)
(mcmp $e $f Nil)

(exec 0
    (, (set $a $ae) (set $b $be) (neq $a $b) (mcmp $ae $be $e))
    (, (intersection $a $b $e) ) )

(exec 2
    (, (intersection $a $b Nil) (neq Nil $e2) (intersection $a $b $e2)  )
    (O (- (intersection $a $b Nil) ) ) )
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[4] intersection $ $ $"), expr!(s, "[4] intersection _1 _2 _3"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(intersection 1 2 Nil)
(intersection 1 3 a)
(intersection 1 3 b)
(intersection 2 3 Nil)
"));
}


fn roman_disjoin_final() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(set 1 a) (set 1 b) (set 1 c)
(set 2 d) (set 2 e) (set 2 f)
(set 3 a) (set 3 b)

(lt 1 2) (lt 1 3) (lt 2 3)

(exec 0 (, (set $a $ea))
        (, (elementOf $ea $a)))

(exec 0 (, (set $a $ea))
        (, (sets $a)))

(exec 0 (, (lt $a $b))
        (, (disjoint $a $b)))

(exec 0 (, (elementOf $ea $a) (elementOf $ea $b) )
        (O (- (disjoint $a $b))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] disjoint $ $"), expr!(s, "[3] disjoint _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(disjoint 1 2)
(disjoint 2 3)
"));
}

fn func_type_unification() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(a (: $a A))
(b (: f (-> A)))
(exec 0 (, (a (: ($f) A))
           (b (: $f (-> A))))
        (, (c OK)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(c OK)\n"));
}

fn coref_absorbed_by_data_varref() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(f $a $a y)
(exec 0 (, (f $w (g $x) $x)) (, (RESULT $w $x)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let steps = s.metta_calculus(1000000000000000);

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("coref_absorbed_by_data_varref steps {} result:\n{res}", steps);
    assert!(res.contains("(RESULT (g y) y)\n"));
}

fn data_varref_absorbs_query_compound_newvars() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(→ $a $a)
(h y)
(exec 0
      (, (→ $w (g $x))
         (h $x))
      (, OK))
"#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.metta_calculus(1000000000000000);

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    assert!(res.contains("OK\n"));
}

fn issue_43() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(data (0 1))
(l $a $a)
(((. $a) $a) lp 0 1)
(exec 2 (, (((. (lp $a)) $a) lp 0 1)) (, T))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(!res.contains("\nT\n"));
}

fn top_level_match() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
($f)
f
(exec 0 (, ($f) $f) (, OK))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    s.btm.iter().for_each(|(p, k)| println!("{p:?}"));

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("OK\n"));
}

/// A bare top-level SYMBOL conjunct is an existence check on that atom: the body fires when the
/// symbol is present and never when it is absent. It is also a shape the leapfrog join declines
/// (no arity, so no columns to seek), so this covers the fallback under either feature setting.
fn top_level_symbol() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(e a b)
(e b c)
present
(exec 0 (, (e $x $y) present) (, (yes $x $y)))
(exec 1 (, (e $x $y) absent) (, (no $x $y)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    // `present` is in the space, so the conjunct holds and every edge fires.
    assert!(res.contains("(yes a b)\n"), "present symbol must let the body fire");
    assert!(res.contains("(yes b c)\n"), "present symbol must let the body fire");
    // `absent` is not, so that body never fires despite its other conjunct matching.
    assert!(!res.contains("(no "), "absent symbol must block the body");
}

fn bench_lr() {
    let mut s = Space::new();

    let GRAMMAR = r#"
    (S → E eof)
    (E → E * B)
    (E → E + B)
    (E → B)
    (B → 0)
    (B → 1)
    "#;

    let PARSER_GENERATOR = r#"
    (move () ($x) ($x) ())
    (move () ($x $y) ($x) ($y)) (move ($x) ($y) ($x $y) ())
    (move () ($x $y $z) ($x) ($y $z)) (move ($x) ($y $z) ($x $y) ($z)) (move ($x $y) ($z) ($x $y $z) ())

    (exec (0 0) (, (grammar ($x → $y)) ) (, (expr $x) (symbol $y) (line Z $x () ($y)) ))
    (exec (0 1) (, (grammar ($x → $y $z)) ) (, (expr $x) (symbol $y) (symbol $z) (line Z $x () ($y $z)) ))
    (exec (0 2) (, (grammar ($x → $y $z $w)) ) (, (expr $x) (symbol $y) (symbol $z) (symbol $w) (line Z $x () ($y $z $w)) ))
    (exec (0 3) (, (expr $x) ) (O (- (symbol $x)) ))
    "#;

    let PARSER = r#"
(0 0 1) (0 1 2) (0 E 3) (0 B 4)
(1 * 4) (1 + 4) (1 0 4) (1 1 4) (1 $ 4)
(2 * 5) (2 + 5) (2 0 5) (2 1 5) (2 $ 5)
(3 * 5) (3 * 6) (3 $ acc)
(4 * 3) (4 + 3) (4 0 3) (4 1 3) (4 $ 3)
(5 0 1) (5 1 2) (5 B 7)
(6 0 1) (6 1 2) (6 B 8)
(7 * 1) (7 + 1) (7 0 1) (7 1 1) (7 $ 1)
(8 * 2) (8 + 2) (8 0 2) (8 1 2) (8 $ 2)
    "#;

    let PARSING = r#"
    (exec 0
    (, (state $s $k) (input $k $c) (parser ($s $c $s')) )
    (, (out $s'))
    )

    (state 0 0)
    "#;

    let INPUT = r#"
    (input 0 1)
    (input 1 +)
    (input 2 1)
    (input 3 $)
    "#;

    // s.load_sexpr(GRAMMAR.as_bytes(), expr!(s, "$"), expr!(s, "[2] grammar _1")).unwrap();
    s.add_sexpr(PARSER.as_bytes(), expr!(s, "$"), expr!(s, "[2] parser _1")).unwrap();
    // s.load_all_sexpr(PARSER.as_bytes()).unwrap();
    s.add_all_sexpr(PARSING.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    // s.dump_sexpr(expr!(s, "[3] state $ [3] REG 3 $"), expr!(s, "[2] _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("{res}");
}

fn pattern_mining() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(destruct () 0 A0)

(destruct ($x) 0 A1)
(destruct ($x) 1 $x)

(destruct ($x $y) 0 A2)
(destruct ($x $y) 1 $x)
(destruct ($x $y) 2 $y)

(destruct ($x $y $z) 0 A3)
(destruct ($x $y $z) 1 $x)
(destruct ($x $y $z) 2 $y)
(destruct ($x $y $z) 3 $z)

(arg
   (test (foo 1))
)

(exec 0 (, (arg $a) (destruct $a $i $c))
        (, (peel $c $i) ))

(exec 1 (, (peel A0 0)) (, (res ()) ))
(exec 1 (, (peel A1 0) (peel $a1 1)) (, (res ($a1)) ))
(exec 1 (, (peel A2 0) (peel $a1 1) (peel $a2 2)) (, (res ($a1 $a2)) ))
(exec 1 (, (peel A3 0) (peel $a1 1) (peel $a2 2) (peel $a3 3)) (, (res ($a1 $a2 $a3)) ))

    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    s.btm.iter().for_each(|(p, k)| println!("{}", serialize(&p[..])));

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());
    s.btm.iter().for_each(|(p, k)| println!("{}", serialize(&p[..])));

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] res $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(test (foo 1))\n");
}

fn sink_pure_basic() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(A 0 123)
(A 1 racecar)
(A 2 "nipson anomemata me monan opsin")

(exec 0 (, (A $i $s))
        (O (pure (B $i $rs) $rs (reverse_symbol $s))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] B $ $"), expr!(s, "[3] B _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(B 0 321)\n(B 1 racecar)\n(B 2 \"nispo nanom em atamemona nospin\")\n");
}

fn sink_pure_basic_nested() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(A 0 123)
(A 1 racecar)
(A 2 "nipson anomemata me monan opsin")

(exec 0 (, (A $i $s))
        (O (pure (B $i $rs) $rs (reverse_symbol (reverse_symbol $s)))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] B $ $"), expr!(s, "[3] B _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(B 0 123)\n(B 1 racecar)\n(B 2 \"nipson anomemata me monan opsin\")\n");
}

fn sink_pure_roman_validation() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(pair 0.329 1.230)
(func max_f32)
(func min_f32)
(func sub_f32)
(func div_f32)
(func sum_f32)
(func product_f32)

(exec 0 (, (pair $x $y) (func $func))
        (O (pure (result $func $z) $z (f32_to_string ($func (f32_from_string $x) (f32_from_string $y))) )))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] result $ $"), expr!(s, "[3] result _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(result div_f32 0.26747966)
(result max_f32 1.23)
(result min_f32 0.329)
(result sub_f32 -0.901)
(result sum_f32 1.559)
(result product_f32 0.40467)
");
}

fn sink_pure_dynamic_subformula() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(inputfile 0 (arg 1390) (arg 0.9257))
(inputfile 1 (arg 3490) (arg 1.2329))

(normalize $e (div_f64 (sum_f64 (f64_from_string 1.0) $e) (f64_from_string 10.0)))


(exec 0
  (, (inputfile $i (arg $x) (arg $y)) (normalize
        (product_f64 (i64_as_f64 (i64_from_string $x)) (f64_from_string $y))
        $normalized
    ))
  (O (pure (result $i $res) $res (f64_to_string
     $normalized
  )))
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] result $ $"), expr!(s, "[3] result _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(result 0 128.7723)\n(result 1 430.3821000000001)\n");
}

fn sink_pure_quoted_variable_identity() {
    let mut s = Space::new();

    // #135. Quotation is not the culprit: `item_source` yields `VarRef(r)` verbatim and
    // `ExprSink::write` writes the byte back verbatim. What went wrong is that eval
    // preserves the numbering of the expression it was handed, so a variable introduced
    // inside the call comes back carrying its index in the sink expression's namespace
    // rather than one relative to the result. Splicing that as if it were standalone
    // left the repeated reference pointing past the end, and a dangling reference prints
    // as a fresh variable -- `($a $a)` came out as `($a $b)`.
    //
    // exec 0 is the issue's own program. exec 1 puts two more binders ahead of the call,
    // so a base wrong by any amount other than exactly two reads differently from exec 0.
    const SPACE_EXPRS: &str = r#"
(exec 0 (,) (O (pure $r $r (tuple R (' ($a $a))))))
(exec 1 (,) (O (pure (K $x $y $r) $r (tuple T (' ($a $a))))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    // The execs are consumed, so the whole space is the emitted set. Sorted, because the
    // space is a set and dump order is not what this pins down.
    let mut v = vec![];
    s.dump_sexpr(expr!(s, "$"), expr!(s, "_1"), &mut v);
    let dumped = String::from_utf8_lossy_owned(v);
    let mut lines: Vec<&str> = dumped.lines().filter(|l| !l.is_empty()).collect();
    lines.sort();
    let res = lines.join("\n");

    println!("result: {res}");
    assert_eq!(res, "(K $a $b (T ($c $c)))\n(R ($a $a))");
}

fn sink_pure_quote_collapse_symbol() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(mysym foo)

(exec 0 (, (mysym $x))
        (O (pure (myconcat $i) $i (collapse_symbol ('(_ $x _ bar)) )))
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] myconcat $"), expr!(s, "[2] myconcat _1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(myconcat _foo_bar)\n");
}

fn sink_pure_multiple_quotes() {
    let mut s = Space::new();

    // A quote copies its argument into the sink, and the evaluator has to step over that
    // argument as well. When it doesn't, whatever follows the quote is read from inside the
    // quoted term: a quoted symbol gets read a second time in place of its sibling (exec 0, 2
    // and 3), and a quoted list gets evaluated as a call to its own head, which fails and
    // drops the result (exec 1). A quote in last position hid this, as nothing is read after it.
    const SPACE_EXPRS: &str = r#"
(exec 0 (,) (O (pure $r $r (tuple Q0 (' a) (' b)))))
(exec 1 (,) (O (pure $r $r (tuple Q1 (' (x y)) (' z)))))
(exec 2 (,) (O (pure $r $r (tuple Q2 (tuple (' a)) b))))
(exec 3 (,) (O (pure $r $r (tuple Q3 (' a) (reverse_symbol cb)))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "$"), expr!(s, "_1"), &mut v);
    let dumped = String::from_utf8_lossy_owned(v);
    let mut lines: Vec<&str> = dumped.lines().filter(|l| !l.is_empty()).collect();
    lines.sort();
    let res = lines.join("\n");

    println!("result: {res}");
    assert_eq!(res, "(Q0 a b)\n(Q1 (x y) z)\n(Q2 (a) b)\n(Q3 a bc)");
}

fn sink_pure_explode_collapse_ident() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(mysym foo)

(exec 0 (, (mysym $x))
        (O (pure (result $i) $i (collapse_symbol (explode_symbol $x)) ))
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] result $"), expr!(s, "[2] result _1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(result foo)\n");
}

fn sink_pure_ignored_guard_addressing() {
    let mut s = Space::new();

    // The NewVar ("ignored") arm moved to the absolute template path without cutting it
    // down to the write root, so it emitted root ++ template. That is only visible when
    // the root is shorter than the template, i.e. when the template holds a variable:
    // exec 0 came out as `(tag (tag $a))`. With a constant template the surplus bytes
    // trail a complete expression and dump reads the leading part, so exec 1 looked
    // right either way and is here to keep that case pinned once the root moves.
    const SPACE_EXPRS: &str = r#"
(exec 0 (,) (O (pure (tag $q) $ (reverse_symbol 123))))
(exec 1 (,) (O (pure ignored $ (reverse_symbol 123))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    // The execs are consumed, so the whole space is the emitted set. Sorted, because the
    // space is a set and dump order is not what this pins down.
    let mut v = vec![];
    s.dump_sexpr(expr!(s, "$"), expr!(s, "_1"), &mut v);
    let dumped = String::from_utf8_lossy_owned(v);
    let mut lines: Vec<&str> = dumped.lines().filter(|l| !l.is_empty()).collect();
    lines.sort();
    let res = lines.join("\n");

    println!("result: {res}");
    assert_eq!(res, "(tag $a)\nignored");
}

fn sink_pure_compound_capture() {
    let mut s = Space::new();

    // #136: a compound capture pattern destructures the call's result, so the template
    // sees the tuple's fields rather than the whole tuple. The second exec nests the
    // pattern one level deeper.
    const SPACE_EXPRS: &str = r#"
(exec 0 (,) (O (pure (R $x $y) ($x $y) (tuple 1 2))))
(exec 1 (,) (O (pure (S $a $b) (($a) ($b)) (tuple (tuple 3) (tuple 4)))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] R $ $"), expr!(s, "[3] R _1 _2"), &mut v);
    s.dump_sexpr(expr!(s, "[3] S $ $"), expr!(s, "[3] S _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(R 1 2)\n(S 3 4)\n");
}

fn sink_pure_pattern_rejection() {
    let mut s = Space::new();

    // A result that does not unify with the pattern emits nothing: a ground element
    // mismatch (3 vs 1), then a repeated variable against unequal fields. The third
    // exec is the accepting control for the repeated-variable shape.
    const SPACE_EXPRS: &str = r#"
(exec 0 (,) (O (pure (R a $y) (3 $y) (tuple 1 2))))
(exec 1 (,) (O (pure (R b $x) ($x $x) (tuple 1 2))))
(exec 2 (,) (O (pure (R c $x) ($x $x) (tuple 7 7))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] R $ $"), expr!(s, "[3] R _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(R c 7)\n");
}

fn sink_pure_symbol_guard() {
    let mut s = Space::new();

    // A ground symbol pattern is a pure guard: only the body match whose call result
    // equals the symbol emits. reverse_symbol(123) is 321; reverse_symbol(456) is not.
    const SPACE_EXPRS: &str = r#"
(A 123)
(A 456)

(exec 0 (, (A $i))
        (O (pure (ok $i) 321 (reverse_symbol $i))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] ok $"), expr!(s, "[2] ok _1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(ok 123)\n");
}

fn sink_pure_compound_multiplicity() {
    let mut s = Space::new();

    // One capture per body match: the instantiated pattern carries the match's own
    // ground value next to the capture variable, so each match destructures its own
    // result and the ground position is checked per firing.
    const SPACE_EXPRS: &str = r#"
(N 1)
(N 2)
(N 3)

(exec 0 (, (N $n))
        (O (pure (P $n $a) ($a $n) (tuple 5 $n))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] P $ $"), expr!(s, "[3] P _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(P 1 5)\n(P 2 5)\n(P 3 5)\n");
}

fn sink_pure_capture_keeps_variables() {
    // A call result shares variables with the template and the pattern, exactly as when
    // the result is stored first and matched by a second exec.
    for (pure, expected) in [
        ("(R $r) (R2 $r) (tuple R2 (' ($a $a)))", "(R ($a $a))\n"),
        ("(R $z $x) (a $x) (' (a (f $z)))", "(R $a (f $a))\n"),
        ("(R $z $x) (a $x) (' (a ($z $w $w)))", "(R $a ($a $b $b))\n"),
        ("(R $z) (a $z) (' (a (g $z)))", ""),
        // a cycle through two bindings rejects whether or not the template reaches it
        ("(R $x) ($x $y) (' ((f $y) (f $x)))", ""),
        ("ok ($x $y) (' ((f $y) (f $x)))", ""),
        // a bare capture of a variable the template only introduces later
        ("(R $r $z) $r (' (f $z))", "(R (f $a) $a)\n"),
        // functions that drop an argument which introduces a variable
        ("(R $r) $r (ifnz (u8_zeros) then (' $u) else (' ($b $b)))", "(R ($a $a))\n"),
        ("(R $r) $r (ifnz (hash_expr (' $u)) then (' ($b $b)))", "(R ($a $a))\n"),
        ("(R $r) $r (tuple (ifnz (u8_zeros) then (' $u) else x) (' ($b $b)))", "(R (x ($a $a)))\n"),
        ("(R $x $r) $r (tuple (' $a) (ifnz (u8_zeros) then (' $u) else (' ($b $x $b))) (' ($a $c $c)))",
         "(R $a ($b ($c $a $c) ($b $d $d)))\n"),
        // a pattern variable that the call uses
        ("ok $r (' $r)", "ok\n"),
        ("ok $r (reverse_symbol $r)", ""),
    ] {
        let mut s = Space::new();
        s.add_all_sexpr(format!("(exec 0 (,) (O (pure {pure})))").as_bytes()).unwrap();
        s.metta_calculus(1000000000000000);

        let mut v = vec![];
        s.dump_all_sexpr(&mut v).unwrap();
        assert_eq!(String::from_utf8(v).unwrap(), expected, "(pure {pure})");
    }
}

fn sink_pure_guard_uses_the_result() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
; The selected pair has the same variable in both positions. It cannot match 1 and 2.
(exec 0 (,) (O (pure fail-repeated (1 2)
  (ifnz (u8_zeros) then (' $unused) else (' ($z $z))))))
(exec 1 (,) (O (pure pass-repeated (1 1)
  (ifnz (u8_zeros) then (' $unused) else (' ($z $z))))))
; Removing the unused variable from the other branch must leave the rejection unchanged.
(exec 2 (,) (O (pure control-repeated (1 2)
  (ifnz (u8_zeros) then unused else (' ($z $z))))))

; The equation $r = (f $r) has no finite solution, even if the template is constant.
(exec 3 (,) (O (pure fail-cycle $r (' (f $r)))))
(exec 4 (,) (O (pure pass-acyclic $r (' (f a)))))
; Wrapping both sides in a singleton tuple must preserve rejection.
(exec 5 (,) (O (pure control-cycle ($r) (' ((f $r))))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.metta_calculus(1000000000000000);

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8(v).unwrap();
    let mut lines: Vec<&str> = res.lines().collect();
    lines.sort();
    assert_eq!(lines, ["pass-acyclic", "pass-repeated"]);
}

fn sink_pure_patterns_sharing_a_template() {
    let mut s = Space::new();

    // The body instantiates the pattern to `$a`, `$b` and `(1 $c)` under one template;
    // every one of them has to emit.
    const SPACE_EXPRS: &str = r#"
(P $a $b $a)
(P $a $b $b)
(P $a $b (1 $c))
(exec 0 (, (P $x $y $p)) (O (pure (ok $x $y) $p (tuple 1 2))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.metta_calculus(1000000000000000);

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] ok $ $"), expr!(s, "[3] ok _1 _2"), &mut v);
    let res = String::from_utf8(v).unwrap();
    let mut lines: Vec<&str> = res.lines().collect();
    lines.sort();
    assert_eq!(lines, ["(ok $a $b)", "(ok $a (1 2))", "(ok (1 2) $a)"]);
}

fn sink_pure_rows_sharing_a_template_and_pattern() {
    // Rows that only differ in their call are split once: each one still has to be evaluated
    // against clean bindings, and a `$` pattern emits once whether it is written or matched.
    for (pure, expected) in [
        ("(R $r) $r (reverse_symbol $n)", "(R 21)\n(R 31)\n(R 41)\n"),
        ("(R $r) ($r 13) (tuple x $n)", "(R x)\n"),
        ("(R $a $b) ($a $b) (tuple $n (' ($q $n $q)))", "(R 12 ($a 12 $a))\n(R 13 ($a 13 $a))\n(R 14 ($a 14 $a))\n"),
        ("(R x) $ (reverse_symbol $n)", "(R x)\n"),
        ("(R x) $v (reverse_symbol $n)", "(R x)\n"),
        ("(R x) $r (tuple $r (' (f $n)))", ""),
        ("(R x) $r (' (f $n $r))", ""),
    ] {
        let mut s = Space::new();
        s.add_all_sexpr(format!("(N 12 $x) (N 13 $x) (N 14 $x) (exec 0 (, (N $n $v)) (O (pure {pure})))").as_bytes()).unwrap();
        s.metta_calculus(1000000000000000);

        let mut v = vec![];
        s.dump_all_sexpr(&mut v).unwrap();
        let res = String::from_utf8(v).unwrap();
        let mut lines: Vec<&str> = res.lines().filter(|l| l.starts_with("(R")).collect();
        lines.sort();
        assert_eq!(lines, expected.lines().collect::<Vec<_>>(), "(pure {pure})");
    }
}

fn sink_bass64url_ident() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(mysym foo)

(exec 0 (, (mysym $x))
        (O (pure (result $i) $i (decode_base64url (encode_base64url $x)) ))
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] result $"), expr!(s, "[2] result _1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(result foo)\n");
}

fn sink_hex_ident() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(mysym foo)

(exec 0 (, (mysym $x))
        (O (pure (result $i) $i (decode_hex (encode_hex $x)) ))
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] result $"), expr!(s, "[2] result _1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(result foo)\n");
}

fn sink_hash_expr() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(myexpr (foo $q $q (bar baz)))
(myexpr symbols)

(exec 0 (, (myexpr $x))
        (O (pure (result $i) $i (encode_base64url (i128_as_i64 (hash_expr (' $x))))))
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] result $"), expr!(s, "[2] result _1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(result -Egab4rQ3Nc)\n(result ru8oOBGFlq0)\n");
}

fn sink_even_half() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(xs 0 10)
(xs 1 11)
(xs 2 12)
(xs 3 13)
(xs 4 14)

(exec 0 (, (xs $i $v))
        (O (pure (half $i $h) $h
          (ifnz (u8_xnor (mod_i8 (i8_from_string $v) (i8_from_string 2)) (u8_zeros))
           then (i8_to_string (div_i8 (i8_from_string $v) (i8_from_string 2))))
        ))
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] half $ $"), expr!(s, "[3] half _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(half 0 5)\n(half 1 5)\n(half 2 6)\n(half 3 6)\n(half 4 7)\n");
}

fn ip_sudoku() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
;     0  1  2  3
;   +-----+-----+
; 0 |  |  | 3|  |
; 1 |  | 4|  |  |
;   +-----+-----+
; 2 |  |  | 2|  |
; 3 |  |  |  | 1|
;   +-----+-----+
(dim 2)
(pos 0) (pos 1) (pos 2) (pos 3)
(val 1) (val 2) (val 3) (val 4)
(exec 0 (, (dim $b) (pos $c) (pos $r))
        (O (+ (row $r ($r $c)))
           (+ (col $c ($r $c)))
           (pure (box $c $co) $co ; (b*(i/b) + j/b), (b*(i%b) + j%b)
             (tuple (i8_to_string (sum_i8 (product_i8 (i8_from_string $b) (div_i8 (i8_from_string $c) (i8_from_string $b)))  (div_i8 (i8_from_string $r) (i8_from_string $b))  ))
                    (i8_to_string (sum_i8 (product_i8 (i8_from_string $b) (mod_i8 (i8_from_string $c) (i8_from_string $b)))  (mod_i8 (i8_from_string $r) (i8_from_string $b))  ))  )
           )
        )
)
(known (0 2) 3)
(known (1 1) 4)
(known (2 2) 2)
(known (3 3) 1)

(exec 1 (, (pos $c) (pos $r))
        (O (pure (cell ($c $r) $iv) $iv
             (i8_from_string 15))
        )
)

(exec 2 (, (known $co $tv))
        (O (pure (incomming $co $v) $v
             (u8_andn (i8_from_string 15) (i8_from_string $tv)))
        )
)

(exec 3 (, (cell $c $v) (incomming $c $i))
        (O (pure (cell $c $nv) $nv
             (ifnz (u32_xnor (u8_count_ones $i) (i32_one))
              then (u8_andn $v $i)))
           (- (cell $c $v))
        )
)

(exec 4 (, (row $r $x) (cell $x $xv) (row $r $y)) (, (incomming $y $xv)))
(exec 4 (, (col $c $x) (cell $x $xv) (col $c $y)) (, (incomming $y $xv)))
(exec 4 (, (box $b $x) (cell $x $xv) (box $b $y)) (, (incomming $y $xv)))

(exec 5 (, (cell $c $v) (incomming $c $i))
        (O (pure (cell $c $nv) $nv
             (ifnz (u32_xnor (u8_count_ones $i) (i32_one))
              then (u8_andn $v $i)))
           (- (cell $c $v))
        )
)

(exec 1000 (, (cell $co $tv))
        (O (pure (readout $co $v) $v
             (i8_to_string $tv))
        )
)

    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(100);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] readout $ $"), expr!(s, "[3] result _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    // assert_eq!(res, "(result 45MpKkzURPU)\n(result YcLaBp-nAmo)\n");
}

fn formula_execution() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(= (car ($x)) $x) (= (cdr ($x)) ())
(= (car ($x $y)) $x) (= (cdr ($x $y)) ($y)) (= (cadr ($x $y)) $y)
(= (car ($x $y $z)) $x) (= (cdr ($x $y $z)) ($y $z)) (= (cadr ($x $y $z)) $y)
(= (car ($x $y $z $w)) $x) (= (cdr ($x $y $z $w)) ($y $z $w)) (= (cadr ($x $y $z $w)) $y)

(= (reverse ()) ())
(= (reverse ($x)) ($x))
(= (reverse ($x $y)) ($y $x))
(= (reverse ($x $y $z)) ($z $y $x))
(= (reverse ($x $y $z $w)) ($w $z $y $x))

(= (length ()) 0)
(= (length ($a)) 1)
(= (length ($a $b)) 2)
(= (length ($a $b $c)) 3)
(= (length ($a $b $c $d)) 4)

(= (explode foo) (f o o))
(= (explode bar) (b a r))
(= (implode (f o o)) foo)
(= (implode (b a r)) bar)
(= (implode (o f)) of)

(eval (implode (cdr (reverse (explode foo)))))

; sg ($x + $y) (, (eval $x) (eval $y)) (, (res $x) (res $y)) (O (pure ($x + $y)))

; delimit (reverse ($x $y $z)) (reverse (a b c))
; (reverse ($x b c)) $x
; (reverse (a $y c)) $y
; (reverse (a b $z)) $z

(lensOf ($f $x) $x $i ($f $i))
(lensOf ($f $x $y) $x $i ($f $i $y))
(lensOf ($f $x $y) $y $i ($f $x $i))
(lensOf ($f $x $y $z) $x $i ($f $i $y $z))
(lensOf ($f $x $y $z) $y $i ($f $x $i $z))
(lensOf ($f $x $y $z) $z $i ($f $x $y $i))
(lensOf ($f $x $y $z $w) $x $i ($f $i $y $z $w))
(lensOf ($f $x $y $z $w) $y $i ($f $x $i $z $w))
(lensOf ($f $x $y $z $w) $z $i ($f $x $y $i $w))
(lensOf ($f $x $y $z $w) $w $i ($f $x $y $z $i))


(exec (0 0) (, (eval $x)) (, ((peel 10) $x $y (result $y)) ))
(exec (1 10)
  (, (exec (1 $l) $ps $ts) (pred $l $nl))
  (, (exec (1 $nl) $ps $ts)
;     (exec (1 1) (, ((peel $l) $e $yc $xc )) (O (- ((peel $l) $e $yc $xc))))
     (exec (1 0) (, ((peel $l) $e $yc $xc ) (lensOf $e $se $y $yc))
                 (, ((peel $nl) $se $y $xc)))))

(exec (2 0)
  (, ((peel $p) $x $fx $yc))
  (, (exec $p (, (= $x $fx)) (, (res $yc)))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr((0..10).map(|i| format!("(pred {} {})", i+1, i)).join(" ").as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());
    s.btm.iter().for_each(|(p, k)| println!("{}", serialize(&p[..])));

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
}

fn pattern_mining_lensy() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(data (Outer (Inner "capybara")))
(data (Outer (Inner "piranha")))

(lensOf ($x) $x $i ($i))
(lensOf ($x $y) $x $i ($i $y))
(lensOf ($x $y) $y $i ($x $i))
(lensOf ($x $y $z) $x $i ($i $y $z))
(lensOf ($x $y $z) $y $i ($x $i $z))
(lensOf ($x $y $z) $z $i ($x $y $i))

(exec 0 (, (data $e) (lensOf $e $se $x $xc))
        (, (peel0 $se $x $xc) ))

(exec 1 (, (peel0 $e $yc $xc) (lensOf $e $se $y $yc))
        (, (peel1 $se $y $xc) ))

(exec 2 (, (peel1 $x $x $y))
        (, (rest $y) ))

(exec 3 (, (peel1 "capybara" "capybara" $y))
        (, (found_capybara $y) ))

(exec 4 (, (peel0 (Inner $x) $q $y))
        (O (count (found Inner $y $c) $c $x)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    s.btm.iter().for_each(|(p, k)| println!("{}", serialize(&p[..])));

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());
    s.btm.iter().for_each(|(p, k)| println!("{}", serialize(&p[..])));

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(rest (Outer (Inner \"piranha\")))\n"));
    assert!(res.contains("(rest (Outer (Inner \"capybara\")))\n"));
    assert!(res.contains("(found_capybara (Outer (Inner \"capybara\")))\n"));
    assert!(res.contains("(found Inner (Outer $a) 2)\n"));
}

fn bench_pattern_mining_lensy() {
    let mut s = Space::new();

    // constituency-agreed/jourals/corr$ cat abs-1811-12819
    // (S (NP (DT This)) (VP (VBZ corroborates) (NP (NP (DT the) (NN validity)) (PP (IN of) (NP (NP (DT the) (JJ nonlinear) (NN model)) (CC and) (NP (DT the) (NN control) (NN scheme)))))) (. .))

    // language="sh"
    const SPACE_EXPRS: &str = r#"
(lensOf ($f $x) $x $i ($f $i))
(lensOf ($f $x $y) $x $i ($f $i $y))
(lensOf ($f $x $y) $y $i ($f $x $i))
(lensOf ($f $x $y $z) $x $i ($f $i $y $z))
(lensOf ($f $x $y $z) $y $i ($f $x $i $z))
(lensOf ($f $x $y $z) $z $i ($f $x $y $i))
(lensOf ($f $x $y $z $w) $x $i ($f $i $y $z $w))
(lensOf ($f $x $y $z $w) $y $i ($f $x $i $z $w))
(lensOf ($f $x $y $z $w) $z $i ($f $x $y $i $w))
(lensOf ($f $x $y $z $w) $w $i ($f $x $y $z $i))

(exec (0 0) (, (data $x)) (, ((peel 0) $x $y (data $y)) ))
(exec (1 0)
   (, (exec (1 $l) $ps $ts) (succ $l $nl))
   (, (exec (1 $nl) $ps $ts)
      (exec (1 0) (, ((peel $l) $e $yc $xc ) (lensOf $e $se $y $yc))
                  (, ((peel $nl) $se $y $xc)))))


(exec (2 0) (, ((peel $_) (NP (DT the) (VBN proposed) (NN $x)) $q $y))
        (, (found the_proposed $x $y)))
    "#;

    use std::os::unix::fs::MetadataExt;
    let dir = std::fs::read_dir("/mnt/data/scholarly-trees-main/constituency-agreed/jourals/corr/").unwrap();
    for file in dir {
        let filen = file.unwrap();
        if filen.metadata().unwrap().size() == 0 { continue}
        let mut data = std::fs::File::open(filen.path()).unwrap();
        let mut v = vec![];
        data.read_to_end(&mut v).unwrap();
        match s.add_sexpr(&v[..],expr!(s, "$"), expr!(s, "[2] data _1")) {
            Ok(_) => {}
            Err(err) => {
                println!("err {:?}", err);
                println!("file {:?}: {}", filen.file_name(), std::str::from_utf8(&v[..]).unwrap());
            }
        }
    }

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr((0..10).map(|i| format!("(succ {} {})", i, i+1)).join(" ").as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    // s.dump_sexpr(expr!(s, "[4] [2] peel $ $ $ $"), expr!(s, "[3] _2 -> _4"), &mut v);
    s.dump_sexpr(expr!(s, "[4] found the_proposed $ $"), expr!(s, "[3] _1 -> _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result:\n{res}");
    // assert!(res.contains("OK\n"));
}

fn meta_ana() {
    let mut s = Space::new();

    let input = "(branch (branch (leaf 11) (leaf 12)) (leaf 2))";
    let desired_output = "(value (cons nil R) 2)\n(value (cons (cons nil L) L) 11)\n(value (cons (cons nil L) R) 12)\n";

    let SPACE = r#"
; (coalg $pattern $templates)
; initial step: lift seed into folding context
(tree-to-space lift-tree (coalg (tree $tree) (, (ctx $tree nil) )))
; bulk steps: explode expression in context into two expressions in context (location in the trie)
(tree-to-space explode-tree (coalg (ctx (branch $left $right) $path) (, (ctx $left  (cons $path L))
                                                                        (ctx $right (cons $path R)) )))
; final steps: drop the resulting expressions in context into output results
(tree-to-space drop-tree (coalg (ctx (leaf $value) $path) (, (value $path $value) )))

; prepare the seed in the space
(exec (0 0) (, (tree-example $e)) (, (tmp (tree $e))))

; host the coalgebra in a fixed point rewriting system
(has changed)
(rulify $name (, $p0) (, $t0 ) (, (tmp $p0)) (O (- (tmp $p0)) (+ (tmp $t0)) (+ (has changed)) ))
(rulify $name (, $p0) (, $t0 $t1 ) (, (tmp $p0)) (O (- (tmp $p0)) (+ (tmp $t0)) (+ (tmp $t1)) (+ (has changed)) ))
(exec (1 system) (, (tree-to-space $name (coalg $p $ts)) (rulify $name (, $p) $ts $ruleps $rulets) (has changed) (exec (1 system) $sps $sts) )
                 (O (+ (exec (0 $name) $ruleps $rulets)) (- (has changed)) (+ (exec (1 system) $sps $sts)) ))

; extract the result from the space
(exec (2 0) (, (tmp $value)) (O (+ (space-example $value)) (- (tmp $value)) ))
    "#;

    s.add_sexpr(input.as_bytes(), expr!(s, "$"), expr!(s, "[2] tree-example _1")).unwrap();
    s.add_all_sexpr(SPACE.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] space-example $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("{res}");
    assert_eq!(res, desired_output);
}

fn meta_ana_exec() {
    let mut s = Space::new();

    let input = "(branch (branch (branch (leaf 111) (leaf 112)) (leaf 12)) (branch (leaf 21) (leaf 22)))";
    let desired_output = r#"(value (cons (cons nil L) R) 12)
(value (cons (cons nil R) L) 21)
(value (cons (cons nil R) R) 22)
(value (cons (cons (cons nil L) L) L) 111)
(value (cons (cons (cons nil L) L) R) 112)
"#;

    let space = r#"
    T

    (tree-to-space (ctx (branch $left $right) $path) (ctx $left  (cons $path L)))
    (tree-to-space (ctx (branch $left $right) $path) (ctx $right (cons $path R)))

    (ana (tree-example $tree) (ctx $tree nil) $p (tree-to-space $p $t) $t (ctx (leaf $value) $path) (space-example (value $path $value)))

    (exec 0
      (,
        (ana $cx $x $p $cpt $t $y $cy)
        $cx
        $cpt
      )
      (,
        (exec 0
          (, (lookup $x $px $tx) )
          (, (exec (0 $x) $px $tx) )
        )

        (lookup $p
          (, (lookup $t $px $tx) )
          (, (exec (0 $t) $px $tx ) )
        )

        (lookup $y
          (, T)
          (, $cy )
        )
      )
    )
    "#;

    s.add_sexpr(input.as_bytes(), expr!(s, "$"), expr!(s, "[2] tree-example _1")).unwrap();
    s.add_all_sexpr(space.as_bytes()).unwrap();
    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] space-example $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("{res}");
    assert_eq!(res, desired_output);
}

fn bench_tile_puzzle_states() {
    let mut s = Space::new();

    let space = r#"
(move (___ $_2 $_3
       $_4 $_5 $_6
       $_7 $_8 $_9) R ($_2 ___ $_3
                       $_4 $_5 $_6
                       $_7 $_8 $_9))
(move (___ $_2 $_3
       $_4 $_5 $_6
       $_7 $_8 $_9) D ($_4 $_2 $_3
                       ___ $_5 $_6
                       $_7 $_8 $_9))
(move ($_1 ___ $_3
       $_4 $_5 $_6
       $_7 $_8 $_9) L (___ $_1 $_3
                       $_4 $_5 $_6
                       $_7 $_8 $_9))
(move ($_1 ___ $_3
       $_4 $_5 $_6
       $_7 $_8 $_9) R ($_1 $_3 ___
                       $_4 $_5 $_6
                       $_7 $_8 $_9))
(move ($_1 ___ $_3
       $_4 $_5 $_6
       $_7 $_8 $_9) D ($_1 $_5 $_3
                       $_4 ___ $_6
                       $_7 $_8 $_9))
(move ($_1 $_2 ___
       $_4 $_5 $_6
       $_7 $_8 $_9) L ($_1 ___ $_2
                       $_4 $_5 $_6
                       $_7 $_8 $_9))
(move ($_1 $_2 ___
       $_4 $_5 $_6
       $_7 $_8 $_9) D ($_1 $_2 $_6
                       $_4 $_5 ___
                       $_7 $_8 $_9))
(move ($_1 $_2 $_3
       ___ $_5 $_6
       $_7 $_8 $_9) U (___ $_2 $_3
                       $_1 $_5 $_6
                       $_7 $_8 $_9))
(move ($_1 $_2 $_3
       ___ $_5 $_6
       $_7 $_8 $_9) R ($_1 $_2 $_3
                       $_5 ___ $_6
                       $_7 $_8 $_9))
(move ($_1 $_2 $_3
       ___ $_5 $_6
       $_7 $_8 $_9) D ($_1 $_2 $_3
                       $_7 $_5 $_6
                       ___ $_8 $_9))
(move ($_1 $_2 $_3
       $_4 ___ $_6
       $_7 $_8 $_9) U ($_1 ___ $_3
                       $_4 $_2 $_6
                       $_7 $_8 $_9))
(move ($_1 $_2 $_3
       $_4 ___ $_6
       $_7 $_8 $_9) L ($_1 $_2 $_3
                       ___ $_4 $_6
                       $_7 $_8 $_9))
(move ($_1 $_2 $_3
       $_4 ___ $_6
       $_7 $_8 $_9) R ($_1 $_2 $_3
                       $_4 $_6 ___
                       $_7 $_8 $_9))
(move ($_1 $_2 $_3
       $_4 ___ $_6
       $_7 $_8 $_9) D ($_1 $_2 $_3
                       $_4 $_8 $_6
                       $_7 ___ $_9))
(move ($_1 $_2 $_3
       $_4 $_5 ___
       $_7 $_8 $_9) U ($_1 $_2 ___
                       $_4 $_5 $_3
                       $_7 $_8 $_9))
(move ($_1 $_2 $_3
       $_4 $_5 ___
       $_7 $_8 $_9) L ($_1 $_2 $_3
                       $_4 ___ $_5
                       $_7 $_8 $_9))
(move ($_1 $_2 $_3
       $_4 $_5 ___
       $_7 $_8 $_9) D ($_1 $_2 $_3
                       $_4 $_5 $_9
                       $_7 $_8 ___))
(move ($_1 $_2 $_3
       $_4 $_5 $_6
       ___ $_8 $_9) U ($_1 $_2 $_3
                       ___ $_5 $_6
                       $_4 $_8 $_9))
(move ($_1 $_2 $_3
       $_4 $_5 $_6
       ___ $_8 $_9) R ($_1 $_2 $_3
                       $_4 $_5 $_6
                       $_8 ___ $_9))
(move ($_1 $_2 $_3
       $_4 $_5 $_6
       $_7 ___ $_9) U ($_1 $_2 $_3
                       $_4 ___ $_6
                       $_7 $_5 $_9))
(move ($_1 $_2 $_3
       $_4 $_5 $_6
       $_7 ___ $_9) L ($_1 $_2 $_3
                       $_4 $_5 $_6
                       ___ $_7 $_9))
(move ($_1 $_2 $_3
       $_4 $_5 $_6
       $_7 ___ $_9) R ($_1 $_2 $_3
                       $_4 $_5 $_6
                       $_7 $_9 ___))
(move ($_1 $_2 $_3
       $_4 $_5 $_6
       $_7 $_8 ___) U ($_1 $_2 $_3
                       $_4 $_5 ___
                       $_7 $_8 $_6))
(move ($_1 $_2 $_3
       $_4 $_5 $_6
       $_7 $_8 ___) L ($_1 $_2 $_3
                       $_4 $_5 $_6
                       $_7 ___ $_8))

(1 != 2) (1 != 3) (1 != 4) (1 != 5) (1 != 6) (1 != 7) (1 != 8) (2 != 1) (2 != 3) (2 != 4) (2 != 5) (2 != 6) (2 != 7) (2 != 8) (3 != 1) (3 != 2) (3 != 4) (3 != 5) (3 != 6) (3 != 7) (3 != 8) (4 != 1) (4 != 2) (4 != 3) (4 != 5) (4 != 6) (4 != 7) (4 != 8) (5 != 1) (5 != 2) (5 != 3) (5 != 4) (5 != 6) (5 != 7) (5 != 8) (6 != 1) (6 != 2) (6 != 3) (6 != 4) (6 != 5) (6 != 7) (6 != 8) (7 != 1) (7 != 2) (7 != 3) (7 != 4) (7 != 5) (7 != 6) (7 != 8) (8 != 1) (8 != 2) (8 != 3) (8 != 4) (8 != 5) (8 != 6) (8 != 7)
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 1 (___ $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8) )
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 2 ($_1 ___ $_2 $_3 $_4 $_5 $_6 $_7 $_8) )
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 3 ($_1 $_2 ___ $_3 $_4 $_5 $_6 $_7 $_8) )
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 4 ($_1 $_2 $_3 ___ $_4 $_5 $_6 $_7 $_8) )
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 5 ($_1 $_2 $_3 $_4 ___ $_5 $_6 $_7 $_8) )
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 6 ($_1 $_2 $_3 $_4 $_5 ___ $_6 $_7 $_8) )
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 7 ($_1 $_2 $_3 $_4 $_5 $_6 ___ $_7 $_8) )
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 8 ($_1 $_2 $_3 $_4 $_5 $_6 $_7 ___ $_8) )
(empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 9 ($_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 ___) )
(square 1) (square 2) (square 3) (square 4) (square 5) (square 6) (square 7) (square 8) (square 9)
    "#;

    s.add_all_sexpr(space.as_bytes()).unwrap();

    s.add_all_sexpr(r"
(exec 0
  (, ($_1 != $_2)
     ($_2 != $_3) ($_3 != $_1)
     ($_3 != $_4) ($_4 != $_2) ($_4 != $_1)
     ($_4 != $_5) ($_5 != $_3) ($_5 != $_2) ($_5 != $_1)
     ($_5 != $_6) ($_6 != $_4) ($_6 != $_3) ($_6 != $_2) ($_6 != $_1)
     ($_6 != $_7) ($_7 != $_5) ($_7 != $_4) ($_7 != $_3) ($_7 != $_2) ($_7 != $_1)
     ($_7 != $_8) ($_8 != $_6) ($_8 != $_5) ($_8 != $_4) ($_8 != $_3) ($_8 != $_2) ($_8 != $_1)
     (empty $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8 $x $state)
  )
  (, (state1 $state))
)
".as_bytes()).unwrap();
    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());


    s.add_all_sexpr(r"
((step 0) (, (new $state) (move $state $a $new_state) )
          (O (+ (new_reachable $new_state)) (+ (state2 $state)) (- (new $state)) (- (some todo)) ))

((step 1) (, (new_reachable $state) (state2 $state) )
          (O (- (new_reachable $state)) ))

((step 2) (, (new_reachable $state) )
          (O (+ (new $state)) (+ (some todo)) ))

(new (___ 1  2
       3  4  5
       6  7  8 ))
(some todo)
(exec fixpoint
        (, (some todo) ((step $x) $p0 $t0)
           (exec fixpoint $p1 $t1) )
        (, (exec $x $p0 $t0)
           (exec fixpoint $p1 $t1) ))
".as_bytes()).unwrap();
    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v1 = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] state1 $"), expr!(s, "_1"), &mut v1);
    let res1 = String::from_utf8(v1).unwrap();

    let mut v2 = vec![];
    // s.dump_all_sexpr(&mut v2).unwrap();
    s.dump_sexpr(expr!(s, "[2] state2 $"), expr!(s, "_1"), &mut v2);
    let res2 = String::from_utf8(v2).unwrap();

    println!("State enumeration {}", res1.as_bytes().into_iter().filter(|c| **c == b'\n').count());
    println!("State exploration {}", res2.as_bytes().into_iter().filter(|c| **c == b'\n').count());
    // println!("{res2}");
    // assert_eq!(res1, res2);
}

fn source_space_two_bipolar_equal_crossed() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (I (BTM (Something $x $y)) (BTM (Else $x $y))) (, (MATCHED $x $y) ))

(Something (foo $x) (foo $x))
(Else ($x bar) ($x bar))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(MATCHED (foo bar) (foo bar))\n"));
}

fn source_act_two_bipolar_equal_crossed() {
    {
        let mut act_s = Space::new();

        const SPACE_EXPRS: &str = r#"
(Something (foo $x) (foo $x))
(Else ($x bar) ($x bar))
    "#;

        act_s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
        act_s.backup_tree(act_path("two_bipolar_equal_crossed")).unwrap();
    };

    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (I (ACT two_bipolar_equal_crossed (Something $x $y)) (ACT two_bipolar_equal_crossed (Else $x $y))) (, (MATCHED $x $y) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(MATCHED (foo bar) (foo bar))\n"));
}

fn source_space_act_two_bipolar_equal_crossed() {
    {
        let mut act_s = Space::new();

        const SPACE_EXPRS: &str = r#"
(Else ($x bar) ($x bar))
    "#;

        act_s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
        act_s.backup_tree(act_path("space_two_bipolar_equal_crossed")).unwrap();
    };

    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (I (BTM (Something $x $y)) (ACT space_two_bipolar_equal_crossed (Else $x $y))) (, (MATCHED $x $y) ))
(Something (foo $x) (foo $x))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(MATCHED (foo bar) (foo bar))\n"));
}

fn source_cmp_eq() {
    let mut s = Space::new();

    // Δ : x -> x,x
    const SPACE_EXPRS: &str = r#"
(LHS (foo $y))
(RHS ($x bar))
(exec 0 (I (BTM (LHS $p)) (== (RHS $p) $o) ) (, (REM $o) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(REM (RHS ($a bar)))\n"));
}

fn source_sink_cmp_eq_remove() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(LHS (foo $y))
(RHS ($x bar))
(exec 0 (I (BTM (LHS $p)) (== (RHS $p) $o) ) (O (- $o) (+ (RES $p)) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(RES (foo bar))\n"));
    assert!(!res.contains("(RHS ($x bar))\n"));
}

fn source_sink_cmp_eq_remove_both() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(LHS (foo $y))
(RHS ($x bar))
(exec 0 (I (== (LHS $p) $lhs) (== (RHS $p) $rhs) ) (O (- $lhs) (- $rhs) (+ (RES $p)) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(RES (foo bar))\n"));
    assert!(!res.contains("(RHS ($x bar))\n"));
    assert!(!res.contains("(LHS (foo $x))\n"));
}

fn source_sink_annihilate() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
((+) (foo $x) (continue $x))
((-) ($x bar) SUCCESS)
(exec 0 (I (== ((+) $loc $repos)
               $l)
           (== ((-) $loc $lepos)
               $r) )
        (O (- $l)
           (- $r)
           (+ $repos)
           (+ $lepos) )
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(continue bar)\n"));
    assert!(res.contains("SUCCESS\n"));
    assert!(!res.contains("((+) (foo $x) (continue $x))\n"));
    assert!(!res.contains("((-) ($x bar) SUCCESS)\n"));
}

fn source_cmp_eq_var_constraint() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(E ($x $x $x))
(exec 0 (I (== (E ($x $x $x)) $e)) (, (show $e) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    // assert!(res.contains("(REM (RHS ($a bar)))\n"));
}

fn source_cmp_ne() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(VAL X) (VAL Y) (VAL Z)
(exec 0 (I (!= (VAL $x) (VAL $y) ) ) (, (OUT ($x != $y)) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] OUT $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(X != Y)
(X != Z)
(Y != X)
(Y != Z)
(Z != X)
(Z != Y)
"));
}

fn source_cmp_rel() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(VAL X) (VAL Y) (VAL Z)
(exec 0 (I (!= (VAL $x) (VAL $y) ) ) (, (rel $x $y !=) ))
(exec 0 (, (VAL $x) (VAL $x) ) (, (rel $x $x ==) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    // s.dump_sexpr(expr!(s, "[2] OUT $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(rel X X ==)
(rel X Y !=)
(rel X Z !=)
(rel Y X !=)
(rel Y Y ==)
(rel Y Z !=)
(rel Z X !=)
(rel Z Y !=)
(rel Z Z ==)
"));
}

/// The ordering comparators relate expressions by the order of their paths, which sorts symbols by
/// length first and then by their bytes: `a < c < bb`
fn source_cmp_order() {
    let cases = [
        ("<",  "(a c)\n(a bb)\n(c bb)"),
        ("<=", "(a a)\n(a c)\n(a bb)\n(c c)\n(c bb)\n(bb bb)"),
        (">",  "(c a)\n(bb a)\n(bb c)"),
        (">=", "(a a)\n(c a)\n(c c)\n(bb a)\n(bb c)\n(bb bb)"),
    ];
    for (cmp, expected) in cases {
        let mut s = Space::new();
        let space = format!("(VAL a) (VAL bb) (VAL c) (OTHER b)\n(exec 0 (I ({cmp} (VAL $x) (VAL $y))) (, (OUT ($x $y))))");
        s.add_all_sexpr(space.as_bytes()).unwrap();
        s.metta_calculus(1000000000000000);

        let mut v = vec![];
        s.dump_sexpr(expr!(s, "[2] OUT $"), expr!(s, "_1"), &mut v);
        let res = String::from_utf8_lossy_owned(v);

        println!("{cmp} result: {res}");
        assert_eq!(set_from_newlines(&res), set_from_newlines(expected), "comparator {cmp}");
    }
}

/// An ordering comparator next to other sources: after them, to keep the edges that ascend, and
/// before them, to look only for edges that descend
fn source_cmp_order_join() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(node a) (node b) (node c) (node d)
(edge a b) (edge b a) (edge b c) (edge c b) (edge a c) (edge c a)
(exec 0 (I (BTM (edge $x $y)) (< (node $x) (node $y))) (, (up $x $y)))
(exec 0 (I (> (node $x) (node $y)) (BTM (edge $x $y))) (, (down $x $y)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.metta_calculus(1000000000000000);

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] up $ $"), expr!(s, "[3] up _1 _2"), &mut v);
    s.dump_sexpr(expr!(s, "[3] down $ $"), expr!(s, "[3] down _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(set_from_newlines(&res), set_from_newlines("(up a b)\n(up a c)\n(up b c)\n(down b a)\n(down c a)\n(down c b)"));
}

/// [roman_disjoin_final] without the `lt` facts: the sets are paired up by their order in the space
fn source_cmp_order_disjoin() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(set 1 a) (set 1 b) (set 1 c)
(set 2 d) (set 2 e) (set 2 f)
(set 3 a) (set 3 b)

(exec 0 (, (set $a $ea))
        (, (elementOf $ea $a)))

(exec 0 (, (set $a $ea))
        (, (sets $a)))

(exec 1 (I (< (sets $a) (sets $b)))
        (, (disjoint $a $b)))

(exec 2 (, (elementOf $ea $a) (elementOf $ea $b) )
        (O (- (disjoint $a $b))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.metta_calculus(1000000000000000);

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] disjoint $ $"), expr!(s, "[3] disjoint _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(disjoint 1 2)\n(disjoint 2 3)\n");
}

fn source_map_reverse() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(triple X Y Z)
(triple P Q R)
(exec 0 (I (reverse ($z $y $x triple) ) ) (, (res $z) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(res Z) (res R)
"));
}

fn source_map_oom() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(num 103904)
(num 293)
(exec 0 (I (oom $oom $x (num $x) ) ) (, (oom_of $x $oom) ))
    "#;

    // destruct((oom {v:var|lit} {v:var} e), query(e, |p| subst(v, floor(log10(p))))

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(oom_of 103904 6) (oom_of 293 3)
"));
}

fn sink_two_bipolar_equal_crossed() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something $x $y) (Else $x $y)) (O (+ (MATCHED $x $y))))

(Something (foo $x) (foo $x))
(Else ($x bar) ($x bar))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(MATCHED (foo bar) (foo bar))\n"));
}

fn sink_two_positive_equal_crossed() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(exec 0 (, (Something $x $y) (Else $x $y)) (O (+ MATCHED) (- (Something $x $y))))

(Something (foo bar) (bar baz))
(Else (foo bar) (bar baz))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("MATCHED\n"));
    assert!(!res.contains("(Something (foo bar) (bar baz))\n"));
}

fn sink_add_remove() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
A
(exec a (, A) (O (- A) (+ B)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(!res.contains("A\n"));
    assert!(res.contains("B\n"));
}

fn sink_remove_many() {
    let mut s = Space::new();

    // language="common lisp"
    const SPACE_EXPRS: &str = r#"
(row 1 2 3)
(col 3 4 5)
(remove (tuple-concat $x $y $z))
(remove (col $x $y $z))
(remove (column-index $x))
(remove (exec $x $y $z $w))
(exec 0 (, (remove $x) $x) (O (- $x)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
}

fn cross_join_tuple() {
    let mut s = Space::new();

    // language="common lisp"
    const SPACE_EXPRS: &str = r#"
(concat (, $x $y $z) (, $a $b) (, $x $y $z $a $b))

(WIKI (, Name EmpId DeptName) (, Harry 3415 Finance))
(WIKI (, Name EmpId DeptName) (, Cheat 3489 Marketing))

(OTHER (, X Y) (, 1 2))
(OTHER (, X Y) (, 10 20))

(exec 0
    (, (WIKI $h0 $v0) (OTHER $h1 $v1) (concat $h0 $h1 $h) (concat $v0 $v1 $v) )
    (, (CROSSJOIN $h $v) )
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] CROSSJOIN $ $"), expr!(s, "_2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, r#"(, Cheat 3489 Marketing 1 2)
(, Cheat 3489 Marketing 10 20)
(, Harry 3415 Finance 1 2)
(, Harry 3415 Finance 10 20)
"#)
}


fn cross_join_dict() {
    let mut s = Space::new();

    // language="common lisp"
    const SPACE_EXPRS: &str = r#"

(WIKI header (Name EmpId DeptName))
(WIKI data 0 Name Harry)
(WIKI data 0 EmpId 3415)
(WIKI data 0 DeptName Finance)
(WIKI data 1 Name Chear)
(WIKI data 1 EmpId 3489)
(WIKI data 1 DeptName Marketing)

(OTHER header (X Y))
(OTHER data 0 X 1)
(OTHER data 0 Y 2)
(OTHER data 1 X 10)
(OTHER data 1 Y 20)

(exec 0
    (, (WIKI data $i0 $f0 $v0) (OTHER data $i1 $f1 $v1) )
    (, (CROSSJOIN data ($i0 $i1) $f0 $v0) (CROSSJOIN data ($i0 $i1) $f1 $v1) )
)
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    // s.dump_sexpr(expr!(s, "[3] CROSSJOIN $ $"), expr!(s, "_2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
//     assert_eq!(res, r#"(, Cheat 3489 Marketing 1 2)
// (, Cheat 3489 Marketing 10 20)
// (, Harry 3415 Finance 1 2)
// (, Harry 3415 Finance 10 20)
// "#)
}


fn sink_add_remove_var() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"#
(foo a)
(exec 0
  (, (foo $x))
  (O (- (foo $x))
     (+ (bar $x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(!res.contains("(foo a)\n"));
    assert!(res.contains("(bar a)\n"));
}

fn sink_in_place_move() {
    let mut s = Space::new();
    s.add_all_sexpr(br#"
        (src a one) (src a two) (src b three) (dst b) keep
        (exec 0 (I (BTM (src $key $value)))
                (O (-I (src $key $value)) (+I (dst $key)) (-I missing)))
    "#).unwrap();
    assert_eq!(s.metta_calculus(1), 1);

    let mut output = Vec::new();
    s.dump_all_sexpr(&mut output).unwrap();
    assert_eq!(
        set_from_newlines(std::str::from_utf8(&output).unwrap()),
        set_from_newlines("(dst a)\n(dst b)\nkeep"),
    );
}

fn sink_in_place_order() {
    let mut s = Space::new();
    s.add_all_sexpr(br#"
        start
        (exec 0 (, start)
                (O (+ keep) (-I keep)
                   (- drop) (+I drop)
                   (-I on) (+I on)
                   (+I off) (-I off)))
    "#).unwrap();
    assert_eq!(s.metta_calculus(1), 1);

    let mut output = Vec::new();
    s.dump_all_sexpr(&mut output).unwrap();
    assert_eq!(
        set_from_newlines(std::str::from_utf8(&output).unwrap()),
        set_from_newlines("start\nkeep\non"),
    );
}

fn sink_odd_even_sort() {
    let mut s = Space::new();
    const SPACE_EXPRS: &str = r#"
(lt A B) (lt A C) (lt A D) (lt A E) (lt B C) (lt B D) (lt B E) (lt C D) (lt C E) (lt D E)
(succ 0 1) (succ 1 2) (succ 2 3) (succ 3 4) (succ 4 5)
(parity 0 even) (parity 1 odd) (parity 2 even) (parity 3 odd) (parity 4 even)

(A 0 B)
(A 1 A)
(A 2 E)
(A 3 C)
(A 4 D)

((phase $p)  (, (parity $i $p) (succ $i $si) (A $i $e) (A $si $se) (lt $se $e))
             (O (- (A $i $e)) (- (A $si $se)) (+ (A $i $se)) (+ (A $si $e))))
(phase 0 odd) (phase 1 even)
(exec repeat (, (A $k $_) (phase $kp $phase) ((phase $phase) $p0 $t0))
             (, (exec ($k $kp) $p0 $t0)))
    "#;

    // let mut SUCCS: String = (0..5).map(|x| format!("(succ {x} {})\n", x+1)).collect();
    // s.add_all_sexpr(SUCCS.as_bytes()).unwrap();
    // let mut PARITY: String = (0..5).map(|x| format!("(parity {x} {})\n", if x % 2 == 0 { "even" } else { "odd" })).collect();
    // s.add_all_sexpr(PARITY.as_bytes()).unwrap();
    // let mut ORDER: String = (b'A'..=b'E').flat_map(|x| (b'A'..x).map(move |y| format!("(lt {} {})\n", y as char, x as char))).collect();
    // s.add_all_sexpr(ORDER.as_bytes()).unwrap();

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] A $ $"), expr!(s, "_2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result:\n{res}");
    assert_eq!(res, "A\nB\nC\nD\nE\n");
}

/// [sink_odd_even_sort] without the `lt` facts: the elements are compared by their order in the space
fn sink_odd_even_sort_cmp_source() {
    let mut s = Space::new();
    const SPACE_EXPRS: &str = r#"
(elem A) (elem B) (elem C) (elem D) (elem E)
(succ 0 1) (succ 1 2) (succ 2 3) (succ 3 4) (succ 4 5)
(parity 0 even) (parity 1 odd) (parity 2 even) (parity 3 odd) (parity 4 even)

(A 0 B)
(A 1 A)
(A 2 E)
(A 3 C)
(A 4 D)

((phase $p)  (I (BTM (parity $i $p)) (BTM (succ $i $si)) (BTM (A $i $e)) (BTM (A $si $se)) (< (elem $se) (elem $e)))
             (O (- (A $i $e)) (- (A $si $se)) (+ (A $i $se)) (+ (A $si $e))))
(phase 0 odd) (phase 1 even)
(exec repeat (, (A $k $_) (phase $kp $phase) ((phase $phase) $p0 $t0))
             (, (exec ($k $kp) $p0 $t0)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] A $ $"), expr!(s, "_2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result:\n{res}");
    assert_eq!(res, "A\nB\nC\nD\nE\n");
}

fn sink_unify() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(set 0 (a $y))
(set 0 ($x b))

(set 1 (foo $x $y $y $y (bar baz) (expr) $_ ))
(set 1 (foo $x $y $z $z (bar baz) $e (one $e $_) ))
(set 1 (foo $x $z $y $z (bar baz) $e (one $_ (some $e)) ))


(exec 0 (, (set 0 $e)) (O (U (out 0 $e))))
(exec 0 (, (set 1 $e)) (O (U (out 1 $e))))

    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] out $ $"), expr!(s, "[2] _1 _2"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(0 (a b))\n(1 (foo $a $b $b $b (bar baz) (expr) (one (expr) (some (expr)))))\n")
}

fn sink_anti_unify() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(set 0 (a a))
(set 0 (b b))

(set 1 (foo a $x $x $y $y (bar baz) (expr) (one) ))
(set 1 (foo a $x $x $y $y (bar baz) E (one two) ))
(set 1 (foo b $x $x $y $z (bar baz) E (one two three) ))


(exec 0 (, (set 0 $e)) (O (AU (out 0 $e))))
(exec 0 (, (set 1 $e)) (O (AU (out 1 $e))))

    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] out $ $"), expr!(s, "[2] _1 _2"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(0 ($a $a))\n(1 (foo $a $b $b $c $d (bar baz) $e $f))\n")
}

fn sink_head() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(bar x) (bar y)
(baz P) (baz Q) (baz R)
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (head 7 (cux $z $y $x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[4] cux $ $ $"), expr!(s, "[3] _3 _2 _1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(1 x P)\n(2 x P)\n(3 x P)\n(1 y P)\n(2 y P)\n(3 y P)\n(1 x Q)\n")
}

fn sink_tail() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(bar x) (bar y)
(baz P) (baz Q) (baz R)
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (tail 7 (cux $z $y $x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[4] cux $ $ $"), expr!(s, "[3] _3 _2 _1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8(v).unwrap();

    println!("result: {res}");
    assert_eq!(res, "(3 y Q)\n(1 x R)\n(2 x R)\n(3 x R)\n(1 y R)\n(2 y R)\n(3 y R)\n")
}

fn head_tail_sink_results(sink: &str, max: usize, xs: &[&str], ys: &[&str], zs: &[&str]) -> Vec<String> {
    let mut s = Space::new();
    let mut space_exprs = String::new();

    for (name, values) in [("foo", xs), ("bar", ys), ("baz", zs)] {
        for value in values {
            space_exprs.push_str(&format!("({name} {value})\n"));
        }
    }

    let sink_expr = match sink {
        "+" => "(+ (cux $z $y $x))".to_string(),
        "head" | "tail" => format!("({sink} {max} (cux $z $y $x))"),
        _ => unreachable!("unknown sink {sink}"),
    };
    space_exprs.push_str(&format!("(exec 0 (, (foo $x) (bar $y) (baz $z)) (O {sink_expr}))\n"));

    s.add_all_sexpr(space_exprs.as_bytes()).unwrap();
    s.metta_calculus(1000000000000000);

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[4] cux $ $ $"), expr!(s, "[3] _3 _2 _1"), &mut v);
    String::from_utf8(v).unwrap().lines().map(str::to_owned).collect()
}

fn sink_head_tail_generated() {
    let cases: [(&[&str], &[&str], &[&str]); 3] = [
        (&["1", "2", "3"], &["x", "y"], &["P", "Q", "R"]),
        (&["e", "a", "b"], &["y", "x"], &["R", "P"]),
        (&["4", "1", "3", "2"], &["m", "k", "n"], &["B", "A"]),
    ];

    for (xs, ys, zs) in cases {
        let all = head_tail_sink_results("+", 0, xs, ys, zs);
        let mut maxima = vec![1, 2, 3, 7, all.len(), all.len() + 1];
        maxima.sort_unstable();
        maxima.dedup();

        for max in maxima {
            let expected_head: Vec<String> = all.iter().take(max).cloned().collect();
            let expected_tail: Vec<String> = all.iter().skip(all.len().saturating_sub(max)).cloned().collect();

            assert_eq!(
                head_tail_sink_results("head", max, xs, ys, zs),
                expected_head,
                "head {max} failed for generated case {xs:?} {ys:?} {zs:?}",
            );
            assert_eq!(
                head_tail_sink_results("tail", max, xs, ys, zs),
                expected_tail,
                "tail {max} failed for generated case {xs:?} {ys:?} {zs:?}",
            );
        }
    }
}

fn sink_count_literal() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(bar x) (bar y)
(baz P) (baz Q) (baz R)
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (count (all eighteen) 18 (cux $z $y $x))))
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (count (all sixteen) 16 (cux $z $y $x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] all $"), expr!(s, "_1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "eighteen\n")
}

fn sink_sum_literal() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(exec 0 (, (foo $x)) (O (sum (correct) 6 $x)))
(exec 0 (, (foo $x)) (O (sum (incorrect) 5 $x)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("correct"));
    assert!(!res.contains("incorrect"));
}

fn sink_sum_sets() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(set ten 5) (set ten 3) (set ten 2)
(set five 0) (set five 4) (set five 1)
(set three 2) (set three 1)

(exec 0 (, (set $s $x))
        (O (sum (set $s contains $c elements) $c $x)  ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[5] set $ contains $ elements"), expr!(s, "[2] _1 _2"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(ten 10)\n(five 5)\n(three 3)\n");
}

fn sink_count_constant() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(bar x) (bar y)
(baz P) (baz Q) (baz R)
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (count (all stupid) $k (cux $z $y $x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] all $"), expr!(s, "_1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "stupid\n")
}


fn sink_float_reduce() {
    let mut s = Space::new();

    const SPACE_EXPRS : &str = r#"
(exec (1)
    (, (n $x))
    (O
        (fmin (min $c) $c $x)
        (fmax (max $c) $c $x)
        (fsum (sum $c) $c $x)
        (fprod (prod $c) $c $x)
    )
)
(exec (2)
    (, (n $x))
    (O (- (n $x) ) )
)

; result:
; (max 990.2)
; (min -889.2)
; (sum 18208.30559999999)
; (prod 103014739461697900000000000000000)




(n  151.1 )  (n  7.9   )  (n  8.9   )  (n  3.6   )
(n  9.6   )  (n  6.5   )  (n  6.2   )  (n  7.8   )
(n  3.4   )  (n  9.2   )  (n  21.8  )  (n  224.0 )
(n  22.4  )  (n  6.5   )  (n  5.8   )  (n  3.2   )
(n  3.1   )  (n  7.3   )  (n  3.5   )  (n  6.7   )
(n  8.5   )  (n  8.8   )  (n  3.6   )  (n  8.3   )
(n  5.8   )  (n  9.6   )  (n  5.4   )  (n  61.0  )
(n  210.3 )  (n  558.7 )  (n  15.4  )  (n  769.2 )
(n  143.9 )  (n  5.0   )  (n  39.9  )  (n  19.4  )
(n  96.1  )  (n  66.1  )  (n  7.5   )  (n  83.8  )
(n  25.4  )  (n  9.9   )  (n  7.1   )  (n  5.4   )
(n  7.2   )  (n  5.4   )  (n  77.7  )  (n  932.2 )
(n  26.3  )  (n  400.2 )  (n  770.0 )  (n  0.3122)
(n  0.3778)  (n  0.9580)  (n  0.9313)  (n  0.5041)
(n  0.8517)  (n  0.4501)  (n  0.6245)  (n  0.3882)
(n  0.8825)  (n  0.5114)  (n  0.888 )  (n  0.58  )
(n  0.9669)  (n  0.1753)  (n  0.142 )  (n  0.7323)
(n  0.4724)  (n  0.7212)  (n  0.5104)  (n  0.4632)
(n  0.7358)  (n  0.3966)  (n  0.1568)  (n  0.1829)
(n  0.4390)  (n  0.3620)  (n  0.7744)  (n  0.1928)
(n  0.5766)  (n  0.3550)  (n  0.6945)  (n  0.5649)
(n  0.9863)  (n  0.2553)  (n  0.6131)  (n  0.8674)
(n  0.2835)  (n  0.179 )  (n  0.5859)  (n  0.8096)
(n  0.553 )  (n  0.4605)  (n  0.2616)  (n  0.5882)
(n  0.8526)  (n  0.8660)  (n  0.7674)  (n  0.5318)
(n  0.3886)  (n  0.8477)  (n  0.7209)  (n  0.484 )
(n  0.4015)  (n  0.3010)  (n  0.6340)  (n  0.5433)
(n  0.6747)  (n  0.6307)  (n  0.2702)  (n  0.2662)
(n  0.8636)  (n  0.9712)  (n  0.853 )  (n  0.9860)
(n  0.4093)  (n  0.9523)  (n  0.252 )  (n  0.4970)
(n  0.6238)  (n  0.9407)  (n  0.7759)  (n  0.4820)
(n  587.4 )  (n  20.1  )  (n  13.9  )  (n  25.5  )
(n  12.1  )  (n  37.1  )  (n  71.8  )  (n  85.3  )
(n  83.3  )  (n  12.8  )  (n  14.6  )  (n  29.1  )
(n  12.3  )  (n  49.5  )  (n  61.4  )  (n  66.3  )
(n  12.4  )  (n  19.9  )  (n  14.7  )  (n  99.4  )
(n  18.6  )  (n  8.4   )  (n  3.0   )  (n  2.9   )
(n  3.2   )  (n  5.0   )  (n  3.5   )  (n  13.3  )
(n  983.9 )  (n  205.2 )  (n  442.7 )  (n  2.7   )
(n  3.7   )  (n  2.2   )  (n  0.5   )  (n  8.3   )
(n  7.3   )  (n  4.5   )  (n  0.2   )  (n  8.1   )
(n  0.3   )  (n  7.3   )  (n  4.7   )  (n  0.6   )
(n  1.2   )  (n  8.5   )  (n  83.6  )  (n  606.2 )
(n  92.2  )  (n  757.5 )  (n  669.5 )  (n  51.5  )
(n  612.7 )  (n  214.9 )  (n -139.7 )  (n -857.9 )
(n -428.2 )  (n -554.6 )  (n -889.2 )  (n -450.4 )
(n -466.8 )  (n  174.2 )  (n  44.9  )  (n  884.7 )
(n  877.4 )  (n  76.9  )  (n  1.0   )  (n  2.0   )
(n  8.1   )  (n  7.7   )  (n  8.5   )  (n  7.1   )
(n  3.5   )  (n  5.7   )  (n  55.1  )  (n  636.9 )
(n  649.7 )  (n  711.1 )  (n  391.8 )  (n  48.2  )
(n  202.1 )  (n  850.3 )  (n  79.9  )  (n  91.9  )
(n  47.2  )  (n  87.5  )  (n  72.4  )  (n  23.2  )
(n  18.0  )  (n  64.2  )  (n  23.7  )  (n  56.8  )
(n  27.3  )  (n  49.4  )  (n  59.3  )  (n  69.7  )
(n  76.6  )  (n  70.5  )  (n  43.6  )  (n  54.5  )
(n  47.1  )  (n  33.2  )  (n  96.5  )  (n  53.9  )
(n  23.5  )  (n  14.9  )  (n  63.6  )  (n  20.9  )
(n  79.3  )  (n -71.0  )  (n -68.4  )  (n -64.3  )
(n -58.5  )  (n -76.1  )  (n -81.6  )  (n -83.2  )
(n -11.4  )  (n -15.1  )  (n  6.9   )  (n  96.1  )
(n  64.3  )  (n  94.0  )  (n  3.2   )  (n  69.3  )
(n  52.8  )  (n  67.9  )  (n  56.3  )  (n  35.2  )
(n  11.1  )  (n  13.6  )  (n  60.2  )  (n  19.8  )
(n  94.7  )  (n  79.9  )  (n  81.5  )  (n  8.8   )
(n -90.2  )  (n -16.2  )  (n -61.3  )  (n -72.6  )
(n -48.1  )  (n -75.3  )  (n -34.4  )  (n -27.2  )
(n -86.0  )  (n  4.0   )  (n  6.3   )  (n  5.5   )
(n  4.5   )  (n  4.7   )  (n  1.0   )  (n  8.0   )
(n  2.5   )  (n  4.0   )  (n  9.3   )  (n  53.2  )
(n  658.4 )  (n  990.2 )  (n  559.9 )  (n  39.8  )
(n  -2.0  )  (n  -9.6  )  (n  -4.8  )  (n  -3.4  )
(n  -6.7  )  (n  -2.9  )  (n  -1.9  )  (n  -8.5  )
(n  -3.8  )  (n  -7.2  )  (n  -8.5  )  (n  -7.7  )
(n  -8.5  )  (n  -9.4  )  (n  -1.6  )  (n  2.1   )
(n  710.8 )  (n  394.0 )  (n  824.5 )

    "#;

        s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(100);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "$"), expr!(s, "_1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "(max 990.2)
(min -889.2)
(sum 18208.30559999999)
(prod 103014739461697900000000000000000)\n")
}

fn sink_count() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(bar x) (bar y)
(baz P) (baz Q) (baz R)
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (count (all $k) $k (cux $z $y $x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] all $"), expr!(s, "_1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "18\n")
}

fn sink_exec_remove_trigger() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(state ready)

(exec 0
  (, (state ready))
  (O (- (state ready))
     (+ (trigger x))))

(exec 1
  (, (trigger x))
  (O (+ (error x))
     (- (trigger x))))

(exec 2
  (, (trigger x))
  (O (+ (add x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("error"));
    assert!(!res.contains("add"));
}

fn sink_act_readback() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(bar x) (bar y)
(baz P) (baz Q) (baz R)
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (ACT sink_act_readback (cux $z $y $x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    {
        let mut s = Space::new();
        s.restore_tree(act_path("sink_act_readback")).unwrap();
        let mut v = vec![];
        s.dump_all_sexpr(&mut v).unwrap();
        let res = String::from_utf8_lossy_owned(v);

        println!("result: {res}");
        assert_eq!(res.bytes().filter(|b| *b == b'\n').count(), 18)
    }
}

fn sink_act_mixed_readback() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(bar x) (bar y)
(baz P) (baz Q) (baz R)
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (+ (cux $z $y $x)) (ACT sink_act_mixed_readback (cuux $z $y $x)) (+ (cuuux $z $y $x))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    {
        let mut s = Space::new();
        s.restore_tree(act_path("sink_act_mixed_readback")).unwrap();
        let mut v = vec![];
        s.dump_all_sexpr(&mut v).unwrap();
        let res = String::from_utf8_lossy_owned(v);

        println!("result: {res}");
        assert_eq!(res.bytes().filter(|b| *b == b'\n').count(), 18)
    }
}

fn source_sink_act_readback() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(foo 1) (foo 2) (foo 3)
(bar x) (bar y)
(baz P) (baz Q) (baz R)
(exec 0 (, (foo $x) (bar $y) (baz $z)) (O (+ (cux $z $y $x)) (ACT source_sink_act_readback (cuux $z $y $x))))
(exec 1 (I (ACT source_sink_act_readback (cuux $x $y $z))) (, (cuux $x $y $z)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[4] cuux $ $ $"), expr!(s, "[4] cuux _1 _2 _3"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res.bytes().filter(|b| *b == b'\n').count(), 18)
}

fn sink_count_double() {
    // https://github.com/trueagi-io/MORK/issues/37
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(item a)
(item b)
(item c)
(item2 a)
(item2 b)
(item2 c)
(item2 d)

(exec 0
  (, (item $x) (item2 $y))
  (O (count (count-1 $k) $k $x)
     (count (count-2 $j) $j $y)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_sexpr(expr!(s, "[2] all $"), expr!(s, "_1"), &mut v);
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("count-1 3"));
    assert!(res.contains("count-2 4"));
}

fn sink_count_double_repeated() {
    // https://github.com/trueagi-io/MORK/issues/37
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(item a)
(item b)
(item c)
(item2 a)
(item2 b)
(item2 c)
(item2 d)

(exec 0
  (, (item $x) (item2 $y))
  (O (count (count-1 $k) $k $x)
     (count (count-2 $k) $k $y)))
    "#;
    
    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_sexpr(expr!(s, "[2] all $"), expr!(s, "_1"), &mut v);
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("count-1 3"));
    assert!(res.contains("count-2 4"));
}

fn sink_hash_spaces() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(set 1 (a b))
(set 1 (a c))
(set 1 ($x $x))
(set 2 1)
(set 2 2)
(set 3 (my (nested expr)))

(exec 0
  (, (set $x $e))
  (O (hash (space-hash $x $k) $k $e) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] all $"), expr!(s, "_1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    // assert!(res.contains("count-1 3"));
    // assert!(res.contains("count-2 4"));
}

fn sink_hash_properties() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(set 1 (a b))
(set 1 (a c))
(set 1 ($x $x))
(set 2 1)
(set 2 2)
(set 3 (my (nested expr)))

(exec 0
  (, (set $x $e))
  (O (hash (space-hash $x $k) $k $e) ))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    use mork_expr::*;
    let mut result = eval_ffi::ExprSink::new(vec![]);
    result.write(SourceItem::Tag(Tag::Arity(2)));
    result.write(SourceItem::Symbol(b"space-hash"));
    result.write(SourceItem::Symbol(b"\xBB}4\xD3Z;\xD7\xEA\x8D\xB35nv\xB1\xA9y"));
    s.dump_sexpr(result.expr(), result.expr(), &mut v);
    assert!(v.len() != 0);
    // s.dump_all_sexpr(&mut v).unwrap();
    // let res = String::from_utf8_lossy_owned(v);
    //
    // println!("result: {res}");
    // assert!(res.contains("count-1 3"));
    // assert!(res.contains("count-2 4"));
}

fn sink_hexlife_symbolic() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(neighbors ($q $r (S $s)) ($q (S $r) $s))
(neighbors ($q $r (S $s)) ((S $q) $r $s))
(neighbors ($q (S $r) $s) ((S $q) $r $s))
(neighbors ($q (S $r) $s) ($q $r (S $s)))
(neighbors ((S $q) $r $s) ($q (S $r) $s))
(neighbors ((S $q) $r $s) ($q $r (S $s)))

(cell dies 0)
(cell dies 1)
(cell lives 2)
(cell dies 3)
(cell dies 4)
(cell dies 5)
(cell dies 6)

(alive ((S (S Z)) (S Z) (S Z)))
(alive ((S Z) (S (S Z)) (S Z)))
(alive ((S Z) (S (S (S Z))) Z))

(exec 0 (, (alive $co) (neighbors $co $nco) (alive $nco))
        (O (count (anbs $co $k) $k $nco)))
(exec 0 (, (alive $co) (neighbors $co $nco) (neighbors $nco $nnco) (alive $nnco))
        (O (count (adnbs $nco $k) $k $nnco)))

(exec 1 (, (alive $co)) (, (anbs $co 0)))
(exec 1 (, (anbs $co $k1) (adnbs $co $k2)) (O (- (adnbs $co $k2))))

(exec 2 (, (anbs $co $c) (cell dies $c)) (O (- (alive $co))))
(exec 3 (, (adnbs $co $c) (cell lives $c)) (O (+ (alive $co))))

(exec 4 (, (anbs $co $c)) (O (- (anbs $co $c))))
(exec 4 (, (adnbs $co $c)) (O (- (adnbs $co $c))))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_sexpr(expr!(s, "[2] all $"), expr!(s, "_1"), &mut v);
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    // assert_eq!(res, "stupid\n")
}

fn transform_io_many_arguments() {
    let mut s = Space::new();

    s.add_all_sexpr(b"
        (in a)
        (in b)
        (exec 0 (I (BTM (in $x)))
                (O
                    (pure (out (! $a)) $a (' $x))
                    (pure (out (? $b)) $b (' $x))
                )
        )
    ");
    s.metta_calculus(100);
    let mut out = String::new();
    s.dump_all_sexpr(unsafe { out.as_mut_vec() });

    assert_eq!("(in a)\n(in b)\n(out (! a))\n(out (! b))\n(out (? a))\n(out (? b))\n", &out);
}


fn bench_sink_hexlife_axial() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(neighbors ++ ==)
(neighbors ++ --)
(neighbors == --)
(neighbors -- ==)
(neighbors -- ++)
(neighbors == ++)

(cell dies 0)
(cell dies 1)
(cell lives 2)
(cell dies 3)
(cell dies 4)
(cell dies 5)
(cell dies 6)

(alive 2 1)
(alive 1 2)
(alive 1 3)

(exec (0 0) (, (generations $n) (exec (0 0) $ps $ts) (offset $n -- $pn) )
            (, () )


(exec 0 (, (alive $q $r) (neighbors $dq $dr) (offset $q $dq $nq) (offset $r $dr $nr) (alive $nq $nr) )
        (O (count (anbs $q $r $k) $k ($nq $nr))))
(exec 0 (, (alive $q $r)
           (neighbors $dq $dr) (offset $q $dq $nq) (offset $r $dr $nr)
           (neighbors $ddq $ddr) (offset $nq $ddq $nnq) (offset $nr $ddr $nnr)
           (alive $nnq $nnr))
        (O (count (adnbs $nq $nr $k) $k ($nnq $nnr))))

(exec 1 (, (alive $q $r)) (, (anbs $q $r 0)))
(exec 1 (, (anbs $q $r $k1) (adnbs $q $r $k2)) (O (- (adnbs $q $r $k2))))

(exec 2 (, (anbs $q $r $c) (cell dies $c)) (O (- (alive $q $r))))
(exec 3 (, (adnbs $q $r $c) (cell lives $c)) (O (+ (alive $q $r))))

(exec 4 (, (anbs $q $r $c)) (O (- (anbs $q $r $c))))
(exec 4 (, (adnbs $q $r $c)) (O (- (adnbs $q $r $c))))
    "#;

    let mut numbers = String::new();
    for i in -1000..=1000 {
        numbers.push_str(format!("(offset {i} ++ {})\n", i+1).as_str());
        numbers.push_str(format!("(offset {i} == {})\n", i).as_str());
        numbers.push_str(format!("(offset {i} -- {})\n", i-1).as_str());
    }
    s.add_all_sexpr(numbers.as_bytes()).unwrap();
    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] alive $ $"), expr!(s, "[3] alive _1 _2"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    // assert_eq!(res, "stupid\n")
}

fn sink_z3_basic() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"

(z3-declare (declare-const a Int))
(z3-declare (declare-const b Int))

(z3-assert (assert (> a 0)))
(z3-assert (assert (< b 0)))

(exec 0 (, (z3-declare $s))
        (O (z3 ins $s)))
(exec 1 (, (z3-assert $s))
        (O (z3 ins $s)))

(exec 2 (I (z3 ins (define-fun a $_ Int $v)))
        (, (out $v)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] out $"), expr!(s, "_1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "1\n");
}

fn sink_z3_basic_multi() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"

(z3-declare (declare-const a Int))
(z3-declare (declare-const b Int))

(z3-assert (assert (> a 0)))
(z3-assert (assert (< b 0)))

(exec 0 (, (z3-declare $s))
        (O (z3 ins $s)))
(exec 1 (, (z3-assert $s))
        (O (z3 ins $s)))

(exec 2 (I (z3 ins (define-fun a $_ Int $v)))
        (O (z3 ins (assert (not (= a $v))))))

(exec 3 (I (z3 ins (define-fun a $_ Int $v)))
        (, (out $v)))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] out $"), expr!(s, "_1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, "2\n");
}

fn sink_wasm_add() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(wasm add
    (if (i32.and (i32.and
            (i32.eq (i32.load8_u 0 (i32.const 0)) (i32.const 0x02))
            (i32.eq (i32.load8_u 0 (i32.const 1)) (i32.const 0xc4)))
            (i32.eq (i32.load8_u 0 (i32.const 6)) (i32.const 0xc4)))
      (then
        (i32.store 1 (i32.const 0) (i32.const 0xc4))
        (i32.store 1 (i32.const 1) (call 0 (i32.add
            (call 0 (i32.load 0 (i32.const 2)))
            (call 0 (i32.load 0 (i32.const 7))))))
      )
      (else unreachable)
    )
)

(exec 0 (, (wasm add $f)) (,
  (exec 1 (, (xs $i $x) (ys $i $y))
          (O (wasm $f ($x $y))))
))
    "#; // (zs $i $z) $z
    let nargs = 1_000_000;
    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    let mut args = vec![];
    let options = ["x", "y"];
    for (k, a) in options.iter().enumerate() {
        for i in 0i32..nargs {
            let mut e = vec![item_byte(Tag::Arity(3)), item_byte(Tag::SymbolSize(2)), a.as_bytes()[0], b's'];
            let is = i.to_string();
            e.push(item_byte(Tag::SymbolSize(is.len() as _)));
            e.extend_from_slice(is.as_bytes());
            e.push(item_byte(Tag::SymbolSize(4)));
            e.extend_from_slice(((options.len() as i32)*i + (k as i32)).to_be_bytes().as_slice());
            s.btm.insert(&e[..], ());
        }
    }
    s.add_all_sexpr(&args[..]).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    // let mut v = vec![];
    // s.dump_sexpr(expr!(s, "[4] cux $ $ $"), expr!(s, "[3] _3 _2 _1"), &mut v);
    // s.dump_all_sexpr(&mut v).unwrap();
    // let res = String::from_utf8_lossy_owned(v);

    // println!("result: {res}");
    // assert_eq!(res, "(1 x P)\n(2 x P)\n(3 x P)\n(1 y P)\n(2 y P)\n(3 y P)\n(1 x Q)\n")
}

fn bench_trie_move() {
    use std::fmt::Write as _;

    let mut input = String::new();
    let mut expected = String::new();
    for group in 0..1024 {
        for key in 0..256 {
            writeln!(input, "(src {group:03x} {key:02x})").unwrap();
            writeln!(expected, "(dst {group:03x} {key:02x})").unwrap();
            if key % 2 == 0 {
                writeln!(input, "(dst {group:03x} {key:02x})").unwrap();
            }
        }
    }
    let expected = set_from_newlines(&expected);

    for (remove, add) in [("-", "+"), ("-", "+I"), ("-I", "+"), ("-I", "+I")] {
        let mut s = Space::new();
        s.add_all_sexpr(input.as_bytes()).unwrap();
        let rule = format!("(exec 0 (, (src $g $k)) (O ({remove} (src $g $k)) ({add} (dst $g $k))))");
        s.add_all_sexpr(rule.as_bytes()).unwrap();

        let start = Instant::now();
        let steps = s.metta_calculus(1);
        let elapsed = start.elapsed();
        assert_eq!(steps, 1);
        let mut output = Vec::new();
        s.dump_all_sexpr(&mut output).unwrap();
        assert!(set_from_newlines(std::str::from_utf8(&output).unwrap()) == expected, "wrong space for {remove} {add}");
        println!("move {remove} {add} in {} µs", elapsed.as_micros());
    }
}

/// How [bench_sink_odd_even_sort] compares two elements
#[derive(Clone, Copy, PartialEq, Eq)]
enum OddEvenOrder {
    /// A pattern that looks up one of the `lt` facts, of which there is one for every pair
    LtFacts,
    /// The same facts, read as a source
    LtFactsSource,
    /// The order of the elements in the space, through the `<` source
    CmpSource,
}

fn bench_sink_odd_even_sort(elements: usize, order: OddEvenOrder) {
    let mut s = Space::new();
    let body = match order {
        OddEvenOrder::LtFacts => "(, (parity $i $p) (succ $i $si) (A $i $e) (A $si $se) (lt $se $e))",
        OddEvenOrder::LtFactsSource => "(I (BTM (parity $i $p)) (BTM (succ $i $si)) (BTM (A $i $e)) (BTM (A $si $se)) (BTM (lt $se $e)))",
        OddEvenOrder::CmpSource => "(I (BTM (parity $i $p)) (BTM (succ $i $si)) (BTM (A $i $e)) (BTM (A $si $se)) (< (elem $se) (elem $e)))",
    };
    let space_exprs = format!(r#"
((phase $p)  {body}
             (O (- (A $i $e)) (- (A $si $se)) (+ (A $i $se)) (+ (A $si $e))))
(phase 0 odd) (phase 1 even)
(exec repeat (, (A $k $_) (phase $kp $phase) ((phase $phase) $p0 $t0))
             (, (exec ($k $kp) $p0 $t0)))
    "#);
    let mut arr: Vec<_> = (0..elements).map(|i| { let mut hs = std::hash::DefaultHasher::new(); i.hash(&mut hs); base64::engine::general_purpose::STANDARD_NO_PAD.encode((hs.finish() as u32).to_be_bytes()) }).collect();
    let mut ARRAY: String = (0..elements).map(|x| format!("(A {x} {})\n", arr[x])).collect();
    // println!("array {ARRAY}");
    s.add_all_sexpr(ARRAY.as_bytes()).unwrap();
    let mut SUCCS: String = (0..elements).map(|x| format!("(succ {x} {})\n", x+1)).collect();
    s.add_all_sexpr(SUCCS.as_bytes()).unwrap();
    let mut PARITY: String = (0..elements).map(|x| format!("(parity {x} {})\n", if x % 2 == 0 { "even" } else { "odd" })).collect();
    s.add_all_sexpr(PARITY.as_bytes()).unwrap();
    arr.sort();
    let arr_ptr = &arr;
    let t_load = Instant::now();
    if order == OddEvenOrder::CmpSource {
        let mut ELEMS: String = arr.iter().map(|x| format!("(elem {x})\n")).collect();
        s.add_all_sexpr(ELEMS.as_bytes()).unwrap();
    } else {
        let mut ORDER: String = (0..elements).flat_map(|x| (0..x).map(move |y| format!("(lt {} {})\n", arr_ptr[y], arr_ptr[x]))).collect();
        s.add_all_sexpr(ORDER.as_bytes()).unwrap();
    }
    s.add_all_sexpr(space_exprs.as_bytes()).unwrap();
    println!("order loaded in {} ms, size {}", t_load.elapsed().as_millis(), s.btm.val_count());

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] A $ $"), expr!(s, "_2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    // println!("result:\n{res}");
    assert_eq!(res[..res.len()-1], arr.iter().map(|i| i.to_string()).join("\n"));
}

#[derive(Debug,Clone, Copy)]
struct QueryLhsCount { line : u32, found : u32, expected : u32 }
fn query_lhs_range_from_big_metta(range : [usize;2]) -> Result< Vec<QueryLhsCount>, Vec<QueryLhsCount>>  {
    if range[1]-range[0] == 0 {return Result::Ok( Vec::new());}
    core::assert!(range[0] <= range[1]);
    core::assert!(range[1] <= 100001);
    
    let mut lhs_range = range;
    let mut rhs_range = [0,100000];

    let manefest = std::path::PathBuf::from(env!("CARGO_WORKSPACE_DIR"));
    
    let mut s = Space::new();

    let mut buf = String::with_capacity(10000000);
    macro_rules! load {() => {{
            s.add_all_sexpr(buf.as_bytes());
            buf.clear();
    }};}
    
    std::fs::File::open(manefest.join("kernel/resources/big_enumerated.metta")).unwrap().read_to_string(&mut buf);
    load!();

    std::fs::File::open(manefest.join("kernel/resources/big_enumerated_unification_results_oracle.metta")).unwrap().read_to_string(&mut buf);
    load!();

    std::fmt::write(&mut buf, std::format_args!("(bounds (lhs ({} .. {})) (rhs ({} .. {})))", lhs_range[0], lhs_range[1], rhs_range[0], rhs_range[1]));
    load!();

    for each in lhs_range[0]..lhs_range[1] { std::fmt::write(&mut buf, std::format_args!("(lhs {})", each)); }
    load!();

    for each in rhs_range[0]..rhs_range[1] { std::fmt::write(&mut buf, std::format_args!("(rhs {})", each)); }
    load!();

    s.add_all_sexpr(b"\n\
        (exec 0 (,  (lhs $lhs)  (rhs $rhs)  (line $lhs $a)  (line $rhs $a)                         ) (,  (result $lhs $rhs)  )                                       )\n\
        (exec 1 (,  (bounds $l ($r $rhs_b))  (result $lhs $rhs)                                    ) (O  (count (count (query_lhs $lhs $rhs_b) $n) $n ($lhs $rhs)) ) )\n\
        (exec 2 (,  (bounds $l ($r $rhs_b))  (lhs $lhs)                                            ) (,  (count (query_lhs $lhs $rhs_b) 0)  )                        )\n\
        (exec 3 (,  (count (query_lhs $lhs $rhs_b) $n)                                             ) (O  (+ (non-zero-count $n) )  (- (non-zero-count  0) )  )       )\n\
        (exec 4 (,  (non-zero-count $n)  (count (query_lhs $lhs $rhs_b) $n)                        ) (O  (- (count (query_lhs $lhs $rhs_b) 0) )  )                   )\n\
        (exec 5 (,  (bounds ($l $lhs_b) ($r $rhs_b))  (lhs $lhs)  (rhs $rhs)  (unifies $lhs $rhs)  ) (O  (count (count (oracle $lhs $rhs_b) $n) $n ($lhs $rhs)) )    )\n\
        (exec 6 (,  (count (query_lhs $lhs $rhs_b) $found)  (count (oracle $lhs $rhs_b) $expected) ) (O  (+ (out $lhs $found $expected) ))                           )\n\
        "
    );
    s.metta_calculus(1000000000);

    buf.clear();
    s.dump_sexpr(expr!(s,"[4] out $ $ $"), expr!(s, "[4] out _1 _2 _3"), unsafe { buf.as_mut_vec() });

    // println!("{}", buf);

    let mut out_ctor : fn(_)->_ = Result::Ok;
    let mut out_vec = Vec::with_capacity(range[1]-range[0]);
    for line in  buf.split_terminator('\n') {
        let mut l    = line.as_bytes().strip_prefix(b"(out ").unwrap().strip_suffix(b")").unwrap();
        let mut nums = l.split(|&c|c==b' ').flat_map(str::from_utf8).flat_map(str::parse::<u32>);
        let line     = nums.next().unwrap();
        let found    = nums.next().unwrap();
        let expected = nums.next().unwrap();
        assert!(nums.next().is_none());

        if found != expected { out_ctor = Result::Err }

        out_vec.push(QueryLhsCount { line, found, expected });
    }

    out_ctor(out_vec)
}

fn logic_query_ranges() {
    query_lhs_range_from_big_metta([0,10]).unwrap();
}

fn logic_query() {
    // return;
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
; (exec 0 (, (axiom $x) (axiom $x)) (, (combined $x)))
(exec 0 (, (axiom (= $lhs $rhs)) (axiom (= $rhs $lhs))) (, (reversed $lhs $rhs)))
    "#;

    const AXIOM_EXPRS: &str = r#"
(= (L $x $y $z) (R $x $y $z))
(= (L 1 $x $y) (R 1 $x $y))
(= (R $x (L $x $y $z) $w) $x)
(= (R $x (R $x $y $z) $w) $x)
(= (R $x (L $x $y $z) $x) (L $x (L $x $y $z) $x))

(= (L $x $y (\ $y $z)) (L $x $y $z))
(= (L $x $y (* $z $y)) (L $x $y $z))
(= (L $x $y (\ $z 1)) (L $x $z $y))
(= (L $x $y (\ $z $y)) (L $x $z $y))
(= (L $x 1 (\ $y 1)) (L $x $y 1))

(= (T $x (L $x $y $z)) $x)
(= (T $x (R $x $y $z)) $x)
(= (T $x (a $x $y $z)) $x)
(= (T $x (\ (a $x $y $z) $w)) (T $x $w))
(= (T $x (* $y $y)) (T $x (\ (a $x $z $w) (* $y $y))))

(= (R (/ 1 $x) $x (\ $x 1)) (\ $x 1))
(= (\ $x 1) (/ 1 (L $x $x (\ $x 1))))
(= (L $x $x $x) (* (K $x (\ $x 1)) $x))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_sexpr(AXIOM_EXPRS.as_bytes(),expr!(s, "$"), expr!(s, "[2] axiom _1")).unwrap();

    let steps = s.metta_calculus(1000000000000000);

    assert_eq!(s.btm.val_count(), 79);
}
const PROJECT_PATH: &str = env!("CARGO_MANIFEST_DIR");
fn bench_logic_query() {
    use std::io::Read;
    let mut s = Space::new();

    let mut expr_buf = vec![];
    std::fs::File::open(format!("{PROJECT_PATH}/resources/big.metta")).unwrap().read_to_end(&mut expr_buf).unwrap();
    s.add_all_sexpr(&expr_buf[..]).unwrap();
    let axiom_count = s.btm.val_count();

    let mut t0 = Instant::now();
    s.add_all_sexpr(b"(exec 0 (, (axiom $x) (axiom $x)) (, (combined $x)))").unwrap();
    s.metta_calculus(1);
    println!("combined elapsed {} ms size {}",
        t0.elapsed().as_millis(), s.btm.val_count() - axiom_count);

    let mut t1 = Instant::now();
    s.add_all_sexpr(b"(exec 0 (, (axiom (= $lhs $rhs)) (axiom (= $rhs $lhs))) (, (reversed $lhs $rhs)))").unwrap();
    s.metta_calculus(1);
    println!("reversed elapsed {} ms size {}",
        t1.elapsed().as_millis(), s.btm.val_count() - axiom_count);
    
    // yikes, this is much slower than the old bidirectional transition in `server`?
    // combined elapsed 236156 ms size 1677208
    // reversed elapsed 435670 ms size 3348972
}

fn bench_logic_query_act() {
    use std::io::Read;
    let mut s = Space::new();

    // let mut expr_buf = vec![];
    // std::fs::File::open(format!("{PROJECT_PATH}/resources/big.act")).unwrap().read_to_end(&mut expr_buf).unwrap();
    std::fs::copy(format!("{PROJECT_PATH}/resources/big.act"), act_path("big")).unwrap();

    let mut t0 = Instant::now();
    s.add_all_sexpr(b"(exec 0 (I (ACT big (axiom $x)) (ACT big (axiom $x))) (, (combined $x)))").unwrap();
    s.metta_calculus(1);
    println!("combined elapsed {} ms size {}", t0.elapsed().as_millis(), s.btm.val_count());

    let mut t1 = Instant::now();
    s.add_all_sexpr(b"(exec 0 (I (ACT big (axiom (= $lhs $rhs))) (ACT big (axiom (= $rhs $lhs)))) (, (reversed $lhs $rhs)))").unwrap();
    s.metta_calculus(1);
    println!("reversed elapsed {} ms size {}", t1.elapsed().as_millis(), s.btm.val_count());
}

fn bc0() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
    ((step base)
      (, (goal (: $proof $conclusion)) (kb (: $proof $conclusion)))
      (, (ev (: $proof $conclusion) ) ))

    ((step abs)
      (, (goal (: $proof $conclusion)))
      (, (goal (: $lhs (-> $synth $conclusion)) ) ))

    ((step rev)
      (, (ev (: $lhs (-> $a $r)))  (goal (: $k $r)) )
      (, (goal (: $rhs $a) ) ))

    ((step app)
      (, (ev (: $lhs (-> $a $r)))  (ev (: $rhs $a))  )
      (, (ev (: (@ $lhs $rhs) $r) ) ))

    (exec zealous
            (, ((step $x) $p0 $t0)
               (exec zealous $p1 $t1) )
            (, (exec $x $p0 $t0)
               (exec zealous $p1 $t1) ))
    "#;

    const KB_EXPRS: &str = r#"
    (kb (: a A))
    (kb (: ab (R A B)))
    (kb (: bc (R B C)))
    (kb (: MP (-> (R $p $q) (-> $p $q))))

    (goal (: $proof C))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr(KB_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(50);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(ev (: (@ (@ MP bc) (@ (@ MP ab) a)) C))\n"));
}

fn bc1() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
    ((step base)
      (, (goal (: $proof $conclusion)) (kb (: $proof $conclusion)))
      (, (ev (: $proof $conclusion) ) ))

    ((step rec)
      (, (goal (: (@ $lhs $rhs) $conclusion)))
      (, (goal (: $lhs (-> $synth $conclusion))) (goal (: $rhs $synth))))

    ((step app)
      (, (ev (: $lhs (-> $a $r)))  (ev (: $rhs $a))  )
      (, (ev (: (@ $lhs $rhs) $r) ) ))

    (exec zealous
            (, ((step $x) $p0 $t0)
               (exec zealous $p1 $t1) )
            (, (exec $x $p0 $t0)
               (exec zealous $p1 $t1) ))
    "#;

    const KB_EXPRS: &str = r#"
    (kb (: a A))
    (kb (: ab (R A B)))
    (kb (: bc (R B C)))
    (kb (: cd (R C D)))
    (kb (: MP (-> (R $p $q) (-> $p $q))))

    (goal (: $proof C))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr(KB_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(100);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(ev (: (@ (@ MP cd) (@ (@ MP bc) (@ (@ MP ab) a))) D))\n"));
}

fn bc2() {
    let mut s = Space::new();

    /*
    ((step rec)
      (, (goal (: (@ $lhs $rhs) $conclusion)))
      (, (goal (: $lhs (-> $synth $conclusion))) (goal (: $rhs $synth))))

    ((step rec2)
      (, (goal (: (@ $f $a $b) $conclusion)))
      (, (goal (: $f (-> $syntha $synthb $conclusion))) (goal (: $a $syntha)) (goal (: $b $synthb)) ))
    
     */
    const SPACE_EXPRS: &str = r#"
    ((step base)
      (, (goal (: $proof $conclusion)) (kb (: $proof $conclusion)))
      (, (ev (: $proof $conclusion) ) ))

    ((step abs)
      (, (goal (: $proof $conclusion)))
      (, (goal (: $lhs (-> $synth $conclusion)) ) ))

    ((step rev)
      (, (ev (: $lhs (-> $a $r)))  (goal (: $k $r)) )
      (, (goal (: $rhs $a) ) ))

    ((step abs2)
      (, (goal (: $proof $conclusion)))
      (, (goal (: $lhs (-> $syntha $synthb $conclusion)) ) ))

    ((step rev2)
      (, (ev (: $lhs (-> $a $b $r)))  (goal (: $k $r)) )
      (, (goal (: $ap $a)) (goal (: $bp $b)) ))

    ((step app)
      (, (ev (: $lhs (-> $a $r)))  (ev (: $rhs $a))  )
      (, (ev (: (@ $lhs $rhs) $r) ) ))
      
    ((step app2)
      (, (ev (: $f (-> $a $b $r)))  (ev (: $ap $a)) (ev (: $bp $b))  )
      (, (ev (: (@ $f $ap $bp) $r) ) ))

    (exec zealous
            (, ((step $x) $p0 $t0)
               (exec zealous $p1 $t1) )
            (, (exec $x $p0 $t0)
               (exec zealous $p1 $t1) ))
    "#;

    const KB_EXPRS: &str = r#"
    (kb (: ax-mp (-> $𝜑 (→ $𝜑 $𝜓) $𝜓)))
    (kb (: ax-1 (→ $𝜑 (→ $𝜓 $𝜑))))
    (kb (: ax-2 (→ (→ $𝜑 (→ $𝜓 $𝜒)) (→ (→ $𝜑 $𝜓) (→ $𝜑 $𝜒)))))
    (kb (: ax-3 (→ (→ (¬ $𝜑) (¬ $𝜓)) (→ $𝜓 $𝜑))))

    (kb (: mp2b.1 𝜑))
    (kb (: mp2b.2 (→ 𝜑 𝜓)))
    (kb (: mp2b.3 (→ 𝜓 𝜒)))

    (goal (: $proof 𝜒))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr(KB_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(30);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] ev [3] : $ 𝜒"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("proof of 𝜒: {res}");
    assert!(res.contains("(@ ax-mp (@ ax-mp mp2b.1 mp2b.2) mp2b.3)\n"));
}

fn bc3() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
    ((step (0 base) $ts)
      (, (goal $ts (: $proof $conclusion)) (kb (: $proof $conclusion)))
      (, (ev (: $proof $conclusion) ) ))

    ((step (1 abs) $ts)
      (, (goal $k (: $proof $conclusion)))
      (, (goal (S $ts) (: $lhs (-> $synth $conclusion)) ) ))

    ((step (2 rev) $ts)
      (, (ev (: $lhs (-> $a $r)))  (goal $k (: $k $r)) )
      (, (goal (S $ts) (: $rhs $a) ) ))

    ((step (3 app) $ts)
      (, (ev (: $lhs (-> $a $r)))  (ev (: $rhs $a))  )
      (, (ev (: (@ $lhs $rhs) $r) ) ))

    (exec (clocked Z)
            (, ((step $x $ts) $p0 $t0)
               (exec (clocked $ts) $p1 $t1) )
            (, (exec (a $x) $p0 $t0)
               (exec (clocked (S $ts)) $p1 $t1) ))
    "#;

    const KB_EXPRS: &str = r#"
    (kb (: a A))
    (kb (: ab (R A B)))
    (kb (: bc (R B C)))
    (kb (: MP (-> (R $p $q) (-> $p $q))))

    (goal Z (: $proof C))
    "#;


    // (kb (: a A))
    //     (kb (: ab (-> A B)))
    //
    //     (goal Z (: $proof B))


    // (kb (: b B))
    //     (kb (: ab_c (-> A (-> B C))))
    //     (kb (: uncurry (-> (-> $a (-> $b $c)) (-> (* $a $b) $c))))
    // (kb (: sym (-> (* $a $b) (* $b $a))))
    // (kb (: . (-> (-> $b $c) (-> (-> $a $b) (-> $a $c)))))
    // (kb (: curry (-> (-> (* $a $b) $c) (-> $a (-> $b $c)))))
    //
    // (goal Z (: $proof (-> A C)))


    // P1:  (exec $p (, pat) (, (- temp) (+ x)))
    // add subtracts to SUB space, and remove them at the end
    // could not remove patterns under bindings
    // P2:  (exec $p (, (take pat) ) (, temp x)
    // only remove original patterns
    // P3:  (exec $p (, pat ) (, (subtract pat) (subtract temp)) (, temp x)
    //

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr(KB_EXPRS.as_bytes()).unwrap();


    // let mut t0 = Instant::now();
    // println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(60);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] ev [3] : $ C"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("proof: {res}");


    // for i in 0..14 {
    //     println!("GEN {i}");
    //     let steps = s.metta_calculus(1);
    //     let mut v = vec![];
    //     s.dump_all_sexpr(&mut v).unwrap();
    //     // s.dump_sexpr(expr!(s, "[2] ev [3] : $ C"), expr!(s, "_1"), &mut v).unwrap();
    //     let res = String::from_utf8_lossy_owned(v);
    //
    //     println!("result: {res}");
    //
    // }

    // assert!(res.contains("(@ (@ . (@ uncurry ab_c)) (@ (@ curry sym) b))\n"));
}

fn bench_cm0(to_copy: usize) {
    let mut s = Space::new();
    
    // Follow along https://en.wikipedia.org/wiki/Counter_machine#Program
    
    // non-peano csv version see cm1
    /*
    s.load_csv(INSTRS_CSV.as_bytes(), expr!(s, "$"), expr!(s, "[2] program _1"), b',').unwrap();
    s.load_csv(REGS_CSV.as_bytes(), expr!(s, "[2] $ $"), expr!(s, "[3] state 0 [3] REG _1 _2"), b',').unwrap();
    JZ,2,5\nDEC,2,2INC,3,3\nINC,1,4\nJZ,0,0\nJZ,1,9\nDEC,1,7\nINC,2,8\nJZ,0,5\nH,0,0
     */
    let SPACE_MACHINE = format!(r#"
    (program Z (JZ 2 (S (S (S (S (S Z))))) ))
    (program (S Z) (DEC 2))
    (program (S (S Z)) (INC 3))
    (program (S (S (S Z))) (INC 1))
    (program (S (S (S (S Z)))) (JZ 0 Z))
    (program (S (S (S (S (S Z))))) (JZ 1 (S (S (S (S (S (S (S (S (S Z)))))))))))
    (program (S (S (S (S (S (S Z)))))) (DEC 1))
    (program (S (S (S (S (S (S (S Z))))))) (INC 2))
    (program (S (S (S (S (S (S (S (S Z)))))))) (JZ 0 (S (S (S (S (S Z)))))))
    (program (S (S (S (S (S (S (S (S (S Z))))))))) H)
    (state Z (REG 0 Z))
    (state Z (REG 1 Z))
    (state Z (REG 2 {}))
    (state Z (REG 3 Z))
    (state Z (REG 4 Z))
    (state Z (IC Z))
    (if (S $n) $x $y $x)
    (if Z $x $y $y)
    (0 != 1) (0 != 2) (0 != 3) (0 != 4)
    (1 != 0) (1 != 2) (1 != 3) (1 != 4)
    (2 != 1) (2 != 0) (2 != 3) (2 != 4)
    (3 != 1) (3 != 2) (3 != 0) (3 != 4)
    (4 != 1) (4 != 2) (4 != 0) (4 != 3)

    ((step JZ $ts)
      (, (state $ts (IC $i)) (program $i (JZ $r $j)) (state $ts (REG $r $v)) (if $v (S $i) $j $ni) (state $ts (REG $k $kv)))
      (, (state (S $ts) (IC $ni)) (state (S $ts) (REG $k $kv))))

    ((step INC $ts)
      (, (state $ts (IC $i)) (program $i (INC $r)) (state $ts (REG $r $v)) ($r != $o) (state $ts (REG $o $ov)))
      (, (state (S $ts) (IC (S $i))) (state (S $ts) (REG $r (S $v))) (state (S $ts) (REG $o $ov))))

    ((step DEC $ts)
      (, (state $ts (IC $i)) (program $i (DEC $r)) (state $ts (REG $r (S $v))) ($r != $o) (state $ts (REG $o $ov)))
      (, (state (S $ts) (IC (S $i))) (state (S $ts) (REG $r $v)) (state (S $ts) (REG $o $ov))))  

    (exec (clocked Z)
            (, (exec (clocked $ts) $p1 $t1) 
               (state $ts (IC $_))
               ((step $k $ts) $p0 $t0))
            (, (exec ($k $ts) $p0 $t0)
               (exec (clocked (S $ts)) $p1 $t1)))
    "#, peano(to_copy));

    s.add_all_sexpr(SPACE_MACHINE.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v_ts = vec![];
    s.dump_sexpr(expr!(s, "[3] state $ $"), expr!(s, "_1"), &mut v_ts);
    let last_ts_tmp = String::from_utf8(v_ts).unwrap(); 
    let last_ts = last_ts_tmp.split("\n").max_by_key(|x| x.len()).unwrap();
    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] state $ [3] REG 3 $"), expr!(s, "[2] _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);
    
    // println!("{res}");
    assert!(res.contains(format!("({} {})", last_ts, peano(to_copy)).as_str()));
}

/*fn match_case() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
(unify $x $x)

(exec 0
      (, (Apply $x)
         (Match $c $p $t))
      (, (exec (M $c)
               (, (unify $x $p) (exec (M $c) $Mp $Mt))
               (, (res $t)
                  (- (exec (M $c) $Mp $Mt)) ))))

(Match 0 (foo $x) (Inner Foo $x))
(Match 1 (bar $x) (Inner Bar $x))
(Match 2 $x (Fallback $x))

(Apply (foo $x))
    "#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
}*/

const ROCKET_KRIPKE_MODEL: &str = r#"
(t 1 1) (t 1 2) (t 1 5) (t 1 6)
(t 2 2) (t 2 3) (t 2 6)
(t 3 3) (t 3 4)
(t 4 4) (t 4 1)
(t 5 5) (t 5 6) (t 5 1) (t 5 2)
(t 6 6) (t 6 2) (t 6 7)
(t 7 7) (t 7 8) (t 7 11) (t 7 12)
(t 8 8) (t 8 5) (t 8 12)
(t 9 9) (t 9 10)
(t 10 10) (t 10 11)
(t 11 11) (t 11 7) (t 11 8) (t 11 12)
(t 12 12) (t 12 8) (t 12 9)

(eval 1 roL) (eval 1 nofuel) (eval 1 caL)
(eval 2 roL) (eval 2 fuelOK) (eval 2 caL)
(eval 3 roP) (eval 3 nofuel) (eval 3 caL)
(eval 4 roP) (eval 4 fuelOK) (eval 4 caL)
(eval 5 roL) (eval 5 nofuel) (eval 5 caR)
(eval 6 roL) (eval 6 fuelOK) (eval 6 caR)
(eval 7 roP) (eval 7 nofuel) (eval 7 caR)
(eval 8 roP) (eval 8 fuelOK) (eval 8 caR)
(eval 9 roL) (eval 9 nofuel) (eval 9 caP)
(eval 10 roL) (eval 10 fuelOK) (eval 10 caP)
(eval 11 roP) (eval 11 nofuel) (eval 11 caP)
(eval 12 roP) (eval 12 fuelOK) (eval 12 caP)
"#;

fn ctl() {
    let mut s = Space::new();

    const FULL: &str = r#"
;==========================================================
;                   CTL MODEL CHECKING
;==========================================================
; By Anneline Daggelinckx


; Overview of the code
; 1. Arithmetic Operations                                  (data)
; 2. Preprocessing: build a dependency graph of todos       (exec (0 ...))
; 3. Unfold derived CTL operators into basic-operator todos (exec (1 ...))
; 4. Generate execution statements from todos using CTL operator algorithms    (exec (2 ...))
; 5. CTL operator model-checking algorithms                 (data)


;----------------------------------------------------------
; 1. ARITHMETIC OPERATIONS
;----------------------------------------------------------

(succ 0 1) (succ 1 2) (succ 2 3) (succ 3 4) (succ 4 5) (succ 5 6) (succ 6 7) (succ 7 8) (succ 8 9) (succ 9 10) (succ 10 11)
(succ 11 12) (succ 12 13) (succ 13 14) (succ 14 15) (succ 15 16) (succ 16 17) (succ 17 18) (succ 18 19) (succ 19 20)


(arith (1 - 0 = 1)) (arith (1 - 1 = 0))
(arith (2 - 0 = 2)) (arith (2 - 1 = 1)) (arith (2 - 2 = 0))
(arith (3 - 0 = 3)) (arith (3 - 1 = 2)) (arith (3 - 2 = 1)) (arith (3 - 3 = 0))
(arith (4 - 0 = 4)) (arith (4 - 1 = 3)) (arith (4 - 2 = 2)) (arith (4 - 3 = 1)) (arith (4 - 4 = 0))
(arith (5 - 0 = 5)) (arith (5 - 1 = 4)) (arith (5 - 2 = 3)) (arith (5 - 3 = 2)) (arith (5 - 4 = 1)) (arith (5 - 5 = 0))
(arith (6 - 0 = 6)) (arith (6 - 1 = 5)) (arith (6 - 2 = 4)) (arith (6 - 3 = 3)) (arith (6 - 4 = 2)) (arith (6 - 5 = 1)) (arith (6 - 6 = 0))
(arith (7 - 0 = 7)) (arith (7 - 1 = 6)) (arith (7 - 2 = 5)) (arith (7 - 3 = 4)) (arith (7 - 4 = 3)) (arith (7 - 5 = 2)) (arith (7 - 6 = 1)) (arith (7 - 7 = 0))
(arith (8 - 0 = 8)) (arith (8 - 1 = 7)) (arith (8 - 2 = 6)) (arith (8 - 3 = 5)) (arith (8 - 4 = 4)) (arith (8 - 5 = 3)) (arith (8 - 6 = 2)) (arith (8 - 7 = 1)) (arith (8 - 8 = 0))
(arith (9 - 0 = 9)) (arith (9 - 1 = 8)) (arith (9 - 2 = 7)) (arith (9 - 3 = 6)) (arith (9 - 4 = 5)) (arith (9 - 5 = 4)) (arith (9 - 6 = 3)) (arith (9 - 7 = 2)) (arith (9 - 8 = 1)) (arith (9 - 9 = 0))
(arith (10 - 0 = 10)) (arith (10 - 1 = 9)) (arith (10 - 2 = 8)) (arith (10 - 3 = 7)) (arith (10 - 4 = 6)) (arith (10 - 5 = 5)) (arith (10 - 6 = 4)) (arith (10 - 7 = 3)) (arith (10 - 8 = 2)) (arith (10 - 9 = 1)) (arith (10 - 10 = 0))


;----------------------------------------------------------
; 2. PREPROCESSING
; Number each layer of the CTL formula so we can work inside → outside.
; Example: model check ((fuelOK) EU (~caR))
;   (todo (0 0) (caR))
;   (todo (1 0) (fuelOK))
;   (todo (1 0) (~(caR)))
;   (todo (2 0) ((fuelOK) EU (~(caR))))
;----------------------------------------------------------
; 2.0 Initialize dependency graph               (wanted ...)
; 2.1 Expand dependency graph iteratively       (wanted ...)
; 2.2 Count the number of layers of the dependency graph    (total ...)
; 2.3 Turn the dependency graph upside down because we want to work inside → outside (todo ...)
;----------------------------------------------------------


; initialize dependency graph
; (to_check ((fuelOK) EU (~(caR)))) -> (wanted 1 ((fuelOK) EU (~(caR))))
(exec (0 0 0 0) (, (to_check $f)) (, (wanted 1 $f)))

; (wanted 1 ((fuelOK) EU (~(caR))))
;          |
;          v
; (wanted 1 ((fuelOK) EU (~(caR))))
; (wanted 2 (fuelOK)) (wanted 2 (~(caR)))
; (wanted 3 (caR))
(exec (0 1 0 1)     ; iterative exec statement
	(, (exec (0 1 0 $d) $ps $ts) (succ $d $e) (wanted $d $_))
	(,
		(exec (0 1 0 0) (, (wanted $d ($o $x))) (, (wanted $e $x)))
		(exec (0 1 0 0) (, (wanted $d ($x $o $y))) (, (wanted $e $x) (wanted $e $y)))
		(exec (0 1 0 $e) $ps $ts)
	)
)

; count the number of layers such that we can use it to turn the graph upside down
(exec (0 2 0 0)
	(, (wanted $i $_))
	(O (count (total $c) $c $i))
)

; Re-index layers so evaluation proceeds inside → outside
; Use tuples such that we can insert todos when unfolding derived operators
; (wanted 1 ((fuelOK) EU (~(caR))))
; (wanted 2 (fuelOK)) (wanted 2 (~(caR)))
; (wanted 3 (caR))
;           |
;           v
; (todo (0 0) (caR))
; (todo (1 0) (fuelOK)) (todo (1 0) (~(caR)))
; (todo (2 0) ((fuelOK) EU (~(caR))))
(exec (0 3 0 0)
	(, (wanted $i $p) (total $t) (arith ($t - $i = $j)))
	(O (+ (todo ($j 0) $p)) (- (wanted $i $p)) (- (total $t)))
)


;----------------------------------------------------------
; 3. UNFOLD DERIVED CTL OPERATORS INTO BASIC OPERATORS
; Example:
;   (todo (5 0) (AX(p)))
;           |
;           v
;   (todo (5 0) (~p))
;   (todo (5 1) (EX(~p)))
;   (todo (5 2) (~(EX(~p))))
;   (todo (5 3) (AX(p)))
;----------------------------------------------------------

; p -> q ≡ (~p) v q
(exec (1 0 0 0)
    (,
        (todo ($x1 $x2) ($p -> $q))
        (succ $x2 $x21)
		(succ $x21 $x22)
		(succ $x22 $x23)
    )
    (O
        (+ (todo ($x1 $x21) (~ $p)))
        (+ (todo ($x1 $x22) ((~ $p) v $q)))
        (- (todo ($x1 $x2) ($p -> $q)))
        (+ (todo ($x1 $x23) ($p -> $q)))
    )
)

; EF(p) ≡ E[true U p]
(exec (1 0 0 0) (, (todo ($x1 0) (EF $p)))
	(O
		(+ (todo ($x1 0) ((true) EU $p)))
		(- (todo ($x1 0) (EF $p)))
		(+ (todo ($x1 1) (EF $p)))
	)
)

; AX(p) ≡ ~(EX(~p))
(exec (1 0 0 0)
	(,
		(todo ($x1 $x2) (AX $p))
		(succ $x2 $x21)
		(succ $x21 $x22)
		(succ $x22 $x23)
	)
	(O
		(- (todo ($x1 $x2) (AX $p)))
		(+ (todo ($x1 $x2) (~ $p)))
		(+ (todo ($x1 $x21) (EX(~ $p))))
		(+ (todo ($x1 $x22) (~ (EX(~ $p)))))
		(+ (todo ($x1 $x23) (AX $p)))
	)
)


; AF(p) ≡ ~(EG(~p))
(exec (1 0 0 0)
	(,
		(todo ($x1 $x2) (AF $p))
		(succ $x2 $x21)
		(succ $x21 $x22)
		(succ $x22 $x23)
	)
	(O
		(- (todo ($x1 $x2) (AF $p)))
		(+ (todo ($x1 $x2) (~ $p)))
		(+ (todo ($x1 $x21) (EG(~ $p))))
		(+ (todo ($x1 $x22) (~ (EG(~ $p)))))
		(+ (todo ($x1 $x23) (AF $p)))
	)
)

; AG(p) ≡ ~E[trueU~p]
(exec (1 0 0 0)
	(,
		(todo ($x1 $x2) (AG $p))
		(succ $x2 $x21)
		(succ $x21 $x22)
		(succ $x22 $x23)
	)
	(O
		(- (todo ($x1 $x2) (AG $p)))
		(+ (todo ($x1 $x2) (~ $p)))
		(+ (todo ($x1 $x21) ((true) EU (~ $p))))
		(+ (todo ($x1 $x22) (~ ((true) EU (~ $p)))))
		(+ (todo ($x1 $x23) (AG $p)))
	)
)


; A[pUq] ≡ ~E[~qU((~p)&(~q))]&(~EG(~q))
(exec (1 0 0 0)
	(,
		(todo ($x1 $x2) ($p AU $q))
		(succ $x2 $x21)
		(succ $x21 $x22)
		(succ $x22 $x23)
		(succ $x23 $x24)
		(succ $x24 $x25)
	)
	(O
		(- (todo ($x1 $x2) ($p AU $q)))
		(+ (todo ($x1 $x2) (~ $p)))
		(+ (todo ($x1 $x2) (~ $q)))
		(+ (todo ($x1 $x21) ((~ $p)&(~ $q))))
		(+ (todo ($x1 $x21) (EG(~ $q))))
		(+ (todo ($x1 $x22) ((~q) EU ((~ p)&(~ q)))))
		(+ (todo ($x1 $x22) (~ (EG(~ $q)))))
		(+ (todo ($x1 $x23) (~ ((~$q) EU ((~ $p)&(~ $q))))))
		(+ (todo ($x1 $x24) ((~ ((~$q) EU ((~ $p)&(~ $q)))) & (~ (EG(~ $q))))))
		(+ (todo ($x1 $x25) ($p AU $q)))
	)
)

;----------------------------------------------------------
; 4. TURN TODOS INTO EXEC STATEMENTS
; Generate execution statements from todos using the (check ...) statements from section 5
;----------------------------------------------------------

; in all states true is true
(exec (2 0 0 0) (, (eval $s $_)) (, (true (true) $s)))

; propositions
(exec (2 0 0 0)
	(, (todo ($x1 $x2) ($p)) ((check ($p) ($x1 $x2)) $ps $ts))
	(O (+ (exec (3 $x1 $x2 0) $ps $ts)) (- (todo ($x1 $x2) ($p))))
)

; unary operators
(exec (2 0 0 0)
	(, (todo ($x1 $x2) ($o $p)) ((check ($o $p) ($x1 $x2)) $ps $ts))
	(O (+ (exec (3 $x1 $x2 0) $ps $ts)) (- (todo ($x1 $x2) ($o $p))))
)

; binary operators
(exec (2 0 0 0)
	(, (todo ($x1 $x2) ($p1 $o $p2)) ((check ($p1 $o $p2) ($x1 $x2)) $ps $ts))
	(O (+ (exec (3 $x1 $x2 0) $ps $ts)) (- (todo ($x1 $x2) ($p1 $o $p2))))
)


;----------------------------------------------------------
; 5. CTL OPERATOR MODEL-CHECKING ALGORITHMS
;----------------------------------------------------------
; 5.1 Basic operators
; 5.2 Derived operators
;----------------------------------------------------------


;-- BASIC OPERATORS --------------------------------------

; PROPOSITION
; Sat(p)={s∣p∈eval(s)}

((check ($p) $x)
	(, (eval $s $p))
	(, (true ($p) $s))
)

; NEGATION
; Sat(~ψ)=S∖Sat(ψ)

((check (~ $p) ($x1 $x2))
	(, (eval $s1 $_))
	(O
		(+ (true (~ $p) $s1))
		(+ (exec (0 0 0 0)      ; Ensure removal of invalidated states takes priority
			(, (true $p $s2))
			(O (- (true (~ $p) $s2))))
		)
	)
)


; CONJUNCTION
; Sat(ψ1&ψ2)=Sat(ψ1)∩Sat(ψ2)

((check ($p1 & $p2) $x)
	(, (true $p1 $s) (true $p2 $s))
	(, (true ($p1 & $p2) $s))
)


; DISJUNCTION
; (this is strictly speaking not a basic operator, but easy to define)
((check ($p1 v $p2) ($x1 $x2))
	(, (true $p1 $s1) (true $p2 $s2))
	(, (true ($p1 v $p2) $s1) (true ($p1 v $p2) $s2))
)


; EX
; Sat(EXψ)={s1∣∃s2:(s1,s2)∈R&s2∈Sat(ψ)}

((check (EX $p) $x)
	(, (t $s1 $s2) (true $p $s2))
	(, (true (EX $p) $s1))
)


; EU
; Least fixpoint computation:
;   W0 = Sat(p2)
;   W(i+1) = Wi ∪ { s | s ∈ Sat(p1) ∧ ∃s' ∈ Wi : (s,s') ∈ R }
; Stops when no new states are added.


; iteration stop criterion -> no new states added!

((check ($p1 EU $p2) ($x1 $x2))
	(, (true $p2 $t))
	(,
		(true ($p1 EU $p2) $t)
		(new ($p1 EU $p2) $t)
		(exec (3 $x1 $x2 1)
			(,
				(exec (3 $x1 $x2 1) $ps $ts)
				(true $p1 $s) (t $s $sp) (true ($p1 EU $p2) $sp)
				(true ($p1 EU $p2) $v) (new ($p1 EU $p2) $_))
			(O
				(+ (true ($p1 EU $p2) $s))
				(+ (new ($p1 EU $p2) $s))
				(- (new ($p1 EU $p2) $v))
				(+ (exec (3 $x1 $x2 1) $ps $ts))
			)
		)
	)
)


; EG
; W0=Sat(ψ)
; W(i+1)={s∈Wi∣∃s′∈Wi:(s,s′)∈R}

((check (EG $p) ($x1 $x2))
	(, $_)
	(,
		(WIP (EG $p))
        (exec (3 $x1 0 0) (, (true $p $s)) (, (temp Z (EG $p) $s)))
		(exec (3 $x1 1 Z)
            (, (exec (3 $x1 1 $l) $ps $ts) (temp $l (EG $p) $s) (temp $l (EG $p) $t) (t $s $t) (WIP (EG $p)))
            (,
                (temp (S $l) (EG $p) $s)
                (exec (3 $x1 0 1) (, (temp (S $l) (EG $p) $s1)) (O (hash (h (S $l) (EG $p) $h) $h $s1)))
                (exec (3 $x1 0 2) (, (temp $l (EG $p) $s2)) (O (hash (h $l (EG $p) $h) $h $s2)))
                (exec (3 $x1 0 3) (, (h (S $l) (EG $p) $h1) (h $l (EG $p) $h1)) (O (- (WIP (EG $p)))
                                    (+ (exec (3 0 0 0) (, (temp $l (EG $p) $s5)) (, (true (EG $p) $s5))))
                                    (+ (exec (3 0 0 1) (, (h $x (EG $p) $y) (temp $m (EG $p) $v)) (O (- (h $x (EG $p) $y)) (- (temp $m (EG $p) $v)))))))
                (exec (3 $x1 1 (S $l)) $ps $ts)
            )
        )
	)
)



;-- Derived operators -------------------------------------
; p -> q ≡ ~p v q
((check ($p -> $q) ($x1 $x2))
	(, (true ((~ $p) v $q) $s))
	(, (true ($p -> $q) $s))
)


; EFp≡E[true U p]
((check (EF $p) ($x1 $x2))
	(, (true ((true) EU $p) $s))
	(, (true (EF $p) $s))
)

; -> AX(p)≡~(EX(~p))
((check (AX $p) ($x1 $x2))
	(, (true (~ (EX(~ $p))) $s))
	(, (true (AX $p) $s))
)


; -> AFp≡~(EG(~p))
((check (AF $p) ($x1 $x2))
	(, (true (~ (EG(~ $p))) $s))
	(, (true (AF $p) $s))
)

; -> AGp≡~E[trueU~p]
((check (AG $p) ($x1 $x2))
	(, (true (~ ((true) EU (~ $p))) $s))
	(, (true (AG $p) $s))
)


; A[p1Up2]≡ ~E[~p2U(~p1&~p2)]&~EG~p2
((check ($p AU $q) ($x1 $x2))
	(, (true ((~ ((~$q) EU ((~ $p)&(~ $q)))) & (~ (EG(~ $q)))) $s))
	(, (true ($p AU $q) $s))
)
    "#;

    const ROCKET_TESTS: &str = r#"
(to_check (caR))
(solution (caR) 5)
(solution (caR) 6)
(solution (caR) 7)
(solution (caR) 8)

(to_check (~(caR)))			; 1, 2, 3, 4, 9, 10, 11, 12
(solution (~(caR)) 1)
(solution (~(caR)) 2)
(solution (~(caR)) 3)
(solution (~(caR)) 4)
(solution (~(caR)) 9)
(solution (~(caR)) 10)
(solution (~(caR)) 11)
(solution (~(caR)) 12)

(to_check (~(nevertrue)))		; all
(solution (~(nevertrue)) 1)
(solution (~(nevertrue)) 2)
(solution (~(nevertrue)) 3)
(solution (~(nevertrue)) 4)
(solution (~(nevertrue)) 5)
(solution (~(nevertrue)) 6)
(solution (~(nevertrue)) 7)
(solution (~(nevertrue)) 8)
(solution (~(nevertrue)) 9)
(solution (~(nevertrue)) 10)
(solution (~(nevertrue)) 11)
(solution (~(nevertrue)) 12)


(to_check ((caR) & (fuelOK)))		; 6, 8
(solution ((caR) & (fuelOK)) 6)
(solution ((caR) & (fuelOK)) 8)


(to_check (EX(caR)))			; 1, 2, 5, 6, 7, 8, 11, 12
(solution (EX(caR)) 1)
(solution (EX(caR)) 2)
(solution (EX(caR)) 5)
(solution (EX(caR)) 6)
(solution (EX(caR)) 7)
(solution (EX(caR)) 8)
(solution (EX(caR)) 11)
(solution (EX(caR)) 12)

(to_check ((fuelOK) EU (caR)))		; 2, 5, 6, 7, 8, 12
(solution ((fuelOK) EU (caR)) 2)
(solution ((fuelOK) EU (caR)) 5)
(solution ((fuelOK) EU (caR)) 6)
(solution ((fuelOK) EU (caR)) 7)
(solution ((fuelOK) EU (caR)) 8)
(solution ((fuelOK) EU (caR)) 12)

(to_check ((caR) EU (caL)))		; 1, 2, 3, 4, 5, 6, 7, 8
(solution ((caR) EU (caL)) 1)
(solution ((caR) EU (caL)) 2)
(solution ((caR) EU (caL)) 3)
(solution ((caR) EU (caL)) 4)
(solution ((caR) EU (caL)) 5)
(solution ((caR) EU (caL)) 6)
(solution ((caR) EU (caL)) 7)
(solution ((caR) EU (caL)) 8)


(to_check (EG(fuelOK)))		; 2, 4, 6, 8, 10, 12
(solution (EG(fuelOK)) 2)
(solution (EG(fuelOK)) 4)
(solution (EG(fuelOK)) 6)
(solution (EG(fuelOK)) 8)
(solution (EG(fuelOK)) 10)
(solution (EG(fuelOK)) 12)


(to_check (EF(caR)))			; all
(solution (EF(caR)) 1)
(solution (EF(caR)) 2)
(solution (EF(caR)) 3)
(solution (EF(caR)) 4)
(solution (EF(caR)) 5)
(solution (EF(caR)) 6)
(solution (EF(caR)) 7)
(solution (EF(caR)) 8)
(solution (EF(caR)) 9)
(solution (EF(caR)) 10)
(solution (EF(caR)) 11)
(solution (EF(caR)) 12)

(to_check (AX(roL)))			; 1, 5, 9
(solution (AX(roL)) 1)
(solution (AX(roL)) 5)
(solution (AX(roL)) 9)

(to_check (AF(caR)))			; 5, 6, 7, 8
(solution (AF(caR)) 5)
(solution (AF(caR)) 6)
(solution (AF(caR)) 7)
(solution (AF(caR)) 8)

(to_check (AG((roL) v (caL))))	; none

(to_check (AG((roL) v (roP))))	; all
(solution (AG((roL) v (roP))) 1)
(solution (AG((roL) v (roP))) 2)
(solution (AG((roL) v (roP))) 3)
(solution (AG((roL) v (roP))) 4)
(solution (AG((roL) v (roP))) 5)
(solution (AG((roL) v (roP))) 6)
(solution (AG((roL) v (roP))) 7)
(solution (AG((roL) v (roP))) 8)
(solution (AG((roL) v (roP))) 9)
(solution (AG((roL) v (roP))) 10)
(solution (AG((roL) v (roP))) 11)
(solution (AG((roL) v (roP))) 12)


(to_check ((roL) -> (caL)))         ; 1, 2, 3, 4, 7, 8, 11, 12
(solution ((roL) -> (caL)) 1)
(solution ((roL) -> (caL)) 2)
(solution ((roL) -> (caL)) 3)
(solution ((roL) -> (caL)) 4)
(solution ((roL) -> (caL)) 7)
(solution ((roL) -> (caL)) 8)
(solution ((roL) -> (caL)) 11)
(solution ((roL) -> (caL)) 12)


; checks whether each EG is handled independently!
(to_check ((EG(roL)) & (EG(caR))))
(solution ((EG (roL)) & (EG (caR))) 5)
(solution ((EG (roL)) & (EG (caR))) 6)



(to_check ((fuelOK) EU ((caR) & (EX(caP)))))    ; 2, 6, 7, 8, 12
(solution ((fuelOK) EU ((caR) & (EX(caP)))) 2)
(solution ((fuelOK) EU ((caR) & (EX(caP)))) 6)
(solution ((fuelOK) EU ((caR) & (EX(caP)))) 7)
(solution ((fuelOK) EU ((caR) & (EX(caP)))) 8)
(solution ((fuelOK) EU ((caR) & (EX(caP)))) 12)


(to_check (AG((caR) -> (AF(caP)))))         ; none

(to_check (AG((~(fuelOK)) -> (EF(fuelOK))))) ; all
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 1)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 2)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 3)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 4)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 5)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 6)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 7)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 8)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 9)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 10)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 11)
(solution (AG((~(fuelOK)) -> (EF(fuelOK)))) 12)


(exec (6 0 0 0)
	(, (to_check $p1) (true $p1 $s1))
	(O (+ (MISTAKE $p1 $s1)))
)

(exec (6 0 0 0)
	(, (to_check $p1) (solution $p1 $s1))
	(O (+ (MISTAKE $p1 $s1)))
)

(exec (6 1 0 0)
	(, (to_check $p) (true $p $s) (solution $p $s))
	(O (- (MISTAKE $p $s)))
)
    "#;

    s.add_all_sexpr(ROCKET_KRIPKE_MODEL.as_bytes()).unwrap();
    s.add_all_sexpr(FULL.as_bytes()).unwrap();
    s.add_all_sexpr(ROCKET_TESTS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    // println!("result: {res}");
    assert!(!res.contains("MISTAKE\n"));
}

fn lens_aunt() {
    let mut s = Space::new();
    /*
    Tom x Pam
     |   \
    Liz  Bob
         / \
      Ann   Pat
             |
            Jim
     */
    let SPACE = r#"
    (exec QA (, (aunt $xc $x $y $yt) (data $xc) (exec QA $P $T)
                (parent $p $x) (parent $gp $p) (parent $gp $y)
                (female $y) ($p != $y))
             (, (data $yt) (exec QA $P $T)))

    (data (poi Jim)) (data (poi Ann))
    (aunt (poi $x) $x $y (result ($y aunt of $x)))

    (parent Tom Bob)
    (parent Pam Bob)
    (parent Tom Liz)
    (parent Bob Ann)
    (parent Bob Pat)
    (parent Pat Jim)
    (female Pam) (female Liz) (female Pat) (female Ann)
    (male Tom) (male Bob) (male Jim)

    (Pam == Pam) (Pam != Liz) (Pam != Pat) (Pam != Ann) (Pam != Tom) (Pam != Bob) (Pam != Jim)
    (Liz != Pam) (Liz == Liz) (Liz != Pat) (Liz != Ann) (Liz != Tom) (Liz != Bob) (Liz != Jim)
    (Pat != Pam) (Pat != Liz) (Pat == Pat) (Pat != Ann) (Pat != Tom) (Pat != Bob) (Pat != Jim)
    (Ann != Pam) (Ann != Liz) (Ann != Pat) (Ann == Ann) (Ann != Tom) (Ann != Bob) (Ann != Jim)
    (Tom != Pam) (Tom != Liz) (Tom != Pat) (Tom != Ann) (Tom == Tom) (Tom != Bob) (Tom != Jim)
    (Bob != Pam) (Bob != Liz) (Bob != Pat) (Bob != Ann) (Bob != Tom) (Bob == Bob) (Bob != Jim)
    (Jim != Pam) (Jim != Liz) (Jim != Pat) (Jim != Ann) (Jim != Tom) (Jim != Bob) (Jim == Jim)
    "#;

    s.add_all_sexpr(SPACE.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] data [2] result $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("{res}");
    assert_eq!(res, "(Ann aunt of Jim)\n(Liz aunt of Ann)\n");
}

fn lens_composition() {
    let mut s = Space::new();

    let SPACE = r#"
    (exec LC (, (compose $l0 $l1)
                (lens ($l0 $xc0 $x0 $y0 $yt0))
                (lens ($l1 $x0 $x1 $y1 $y0)) )
             (, (lens (($l0 o $l1) $xc0 $x1 $y1 $yt0))))

    (lens (aunt (poi $x) $x $y (result ($y aunt of $x))))
    (lens (ns (users (adam (experiments $x))) $x $y (users (adam (experiments $y)))))
    (compose ns aunt)
    "#;

    s.add_all_sexpr(SPACE.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);

    println!("{res}");
    assert!(res.contains("(lens ((ns o aunt) (users (adam (experiments (poi $a)))) $a $b (users (adam (experiments (result ($b aunt of $a)))))))"));
}

fn bench_transitive_no_unify(nnodes: usize, nedges: usize) {
    use rand::{rngs::StdRng, SeedableRng, Rng};
    let mut rng = StdRng::from_seed([0; 32]);
    let mut s = Space::new();

    let mut edges = String::new();

    for k in 0..nedges {
        let i = rng.random_range(0..nnodes);
        let j = rng.random_range(0..nnodes);
        edges.push_str(format!("(edge {i} {j})\n").as_str());
    }

    s.add_all_sexpr(edges.as_bytes()).unwrap();
    println!("constructed {} nodes {} edges", nnodes, nedges);

    let t0 = Instant::now();
    s.interpret(expr!(s, "[4] exec 0 [3] , [3] edge $ $ [3] edge _2 $ [2] , [3] trans _1 _3"));
    println!("trans elapsed {} µs", t0.elapsed().as_micros());

    let t1 = Instant::now();
    s.interpret(expr!(s, "[4] exec 0 [4] , [3] edge $ $ [3] edge _2 $ [3] edge _1 _3 [2] , [4] dtrans _1 _2 _3"));
    println!("detect trans elapsed {} µs", t1.elapsed().as_micros());


    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] trans $ $"), expr!(s, "[2] _1 _2"), &mut v);
    let ntrans: usize = v.iter().map(|c| if *c == b'\n' { 1 } else { 0 }).sum();
    v.clear();
    s.dump_sexpr(expr!(s, "[4] dtrans $ $ $"), expr!(s, "[3] _1 _2 _3"), &mut v);
    let ndtrans: usize = v.iter().map(|c| if *c == b'\n' { 1 } else { 0 }).sum();
    println!("trans {} detected trans {}", ntrans, ndtrans);

    // (badbad)
    // constructed 50000 nodes 1000000 edges
    // trans elapsed 17391765 µs
    // detect trans elapsed 11928710 µs
    // trans 19917429 detected trans 8716
}


/// Counts cliques in a graph whose edges are stored in both directions, by asking for the nodes
/// of a clique in ascending order with the `<` source.  For comparison, the same graph is also
/// stored the way [bench_clique_no_unify] does, with every edge already pointing from the lower
/// to the higher node, and queried with and without sources
fn bench_clique_node_order(nnodes: usize, nedges: usize, max_clique: usize) {
    fn clique_vars(k: usize) -> String {
        (0..k).map(|i| format!(" $x{}", i)).collect()
    }
    fn edge_pairs(k: usize) -> impl Iterator<Item=(usize, usize)> {
        (1..k).flat_map(|j| (0..j).map(move |i| (i, j)))
    }
    /// One pattern per edge of the clique
    fn query_plain(k: usize) -> String {
        format!("(exec 0 (,{}) (, ({k}-clique{})))",
            edge_pairs(k).map(|(i, j)| format!(" (edge $x{i} $x{j})")).collect::<String>(), clique_vars(k))
    }
    /// The same, as sources
    fn query_sources(k: usize) -> String {
        format!("(exec 0 (I{}) (, ({k}-clique{})))",
            edge_pairs(k).map(|(i, j)| format!(" (BTM (edge $x{i} $x{j}))")).collect::<String>(), clique_vars(k))
    }
    /// The same, with each node required to sort after the one before it
    fn query_node_order(k: usize) -> String {
        let mut sources = String::new();
        for j in 1..k {
            for i in 0..j {
                sources.push_str(&format!(" (BTM (edge $x{i} $x{j}))"));
            }
            sources.push_str(&format!(" (< (node $x{}) (node $x{j}))", j - 1));
        }
        format!("(exec 0 (I{sources}) (, ({k}-clique{})))", clique_vars(k))
    }

    use rand::{rngs::StdRng, SeedableRng, Rng};
    let mut rng = StdRng::from_seed([0; 32]);
    let mut edges: HashSet<(usize, usize)> = HashSet::new();
    while edges.len() < nedges {
        let i = rng.random_range(0..nnodes);
        let j = rng.random_range(0..nnodes);
        if i == j { continue }
        edges.insert((i.min(j), i.max(j)));
    }
    let ascending: String = edges.iter().map(|(i, j)| format!("(edge {i} {j})\n")).collect();
    let both_ways: String = edges.iter().map(|(i, j)| format!("(edge {i} {j})\n(edge {j} {i})\n")).collect();
    let nodes: String = (0..nnodes).map(|i| format!("(node {i})\n")).collect();
    println!("constructed {} nodes {} edges", nnodes, nedges);

    let run = |name: &str, data: &[&str], query: fn(usize) -> String| -> Vec<usize> {
        let mut s = Space::new();
        for d in data {
            s.add_all_sexpr(d.as_bytes()).unwrap();
        }
        (3..(max_clique + 1)).map(|k| {
            let t0 = Instant::now();
            let query = query(k);
            s.add_sexpr(query.as_bytes(), expr!(s, "$"), expr!(s, "_1"));
            s.metta_calculus(1);
            let nkcliques: usize = s.btm.read_zipper_at_path([item_byte(Tag::Arity((k+1) as _))]).val_count();
            println!("{name}: found {nkcliques} {k}-cliques in {} µs", t0.elapsed().as_micros());
            nkcliques
        }).collect()
    };
    let plain = run("ascending edges, patterns", &[&ascending], query_plain);
    let sources = run("ascending edges, sources", &[&ascending], query_sources);
    let node_order = run("edges both ways, < source", &[&both_ways, &nodes], query_node_order);
    assert_eq!(plain, sources);
    assert_eq!(plain, node_order);
}

/// How the comparison sources scale: with the number of expressions they relate, with what else
/// is in the space, and with the size of the space when only single pairs are asked for.
/// Matches are counted without doing anything with them
fn bench_cmp_source_scaling() {
    use std::collections::HashMap;
    fn count(s: &Space, pat: mork_expr::Expr) -> (usize, f64) {
        let t0 = Instant::now();
        let mut matches = 0usize;
        Space::query_multi_i(false, &mut HashMap::new(), &mut HashMap::new(), &s.btm, pat, |_, _| { matches += 1; true });
        (matches, t0.elapsed().as_secs_f64())
    }
    fn vals(s: &mut Space, n: usize) {
        s.add_all_sexpr((0..n).map(|i| format!("(VAL {i})\n")).collect::<String>().as_bytes()).unwrap();
    }
    let report = |what: &str, n: usize, (matches, secs): (usize, f64)| {
        println!("{what:<34} n={n:<8} matches={matches:<10} {:>9.2} ms {:>8.1} ns/match", secs * 1e3, secs * 1e9 / matches.max(1) as f64);
    };

    println!("-- every pair of n values");
    for n in [500, 1000, 2000, 4000] {
        let mut s = Space::new();
        vals(&mut s, n);
        report("(< (VAL $x) (VAL $y))", n, count(&s, expr!(s, "[2] I [3] < [2] VAL $ [2] VAL $")));
        report("(>= (VAL $x) (VAL $y))", n, count(&s, expr!(s, "[2] I [3] >= [2] VAL $ [2] VAL $")));
        report("(!= (VAL $x) (VAL $y))", n, count(&s, expr!(s, "[2] I [3] != [2] VAL $ [2] VAL $")));
    }

    println!("-- every pair of n values, as lt facts");
    for n in [500, 1000, 2000] {
        let mut s = Space::new();
        s.add_all_sexpr((0..n).flat_map(|i| (0..i).map(move |j| format!("(lt {j} {i})\n"))).collect::<String>().as_bytes()).unwrap();
        report("(BTM (lt $x $y))", n, count(&s, expr!(s, "[2] I [2] BTM [3] lt $ $")));
        let t0 = Instant::now();
        let mut matches = 0usize;
        Space::query_multi(&s.btm, expr!(s, "[2] , [3] lt $ $"), |_, _| { matches += 1; true });
        report("(, (lt $x $y))", n, (matches, t0.elapsed().as_secs_f64()));
    }

    println!("-- every pair of n values, in a space with 500000 other expressions");
    for n in [500, 1000, 2000] {
        let mut s = Space::new();
        vals(&mut s, n);
        s.add_all_sexpr((0..500_000).map(|i| format!("(noise {i} {})\n", i % 977)).collect::<String>().as_bytes()).unwrap();
        report("(< (VAL $x) (VAL $y))", n, count(&s, expr!(s, "[2] I [3] < [2] VAL $ [2] VAL $")));
    }

    println!("-- the values above one value out of n");
    for n in [1_000, 10_000, 100_000, 1_000_000] {
        let mut s = Space::new();
        vals(&mut s, n);
        s.add_all_sexpr(format!("(from {})", n / 2).as_bytes()).unwrap();
        report("(BTM (from $x)) (< (VAL $x) (VAL $y))", n, count(&s, expr!(s, "[3] I [2] BTM [2] from $ [3] < [2] VAL _1 [2] VAL $")));
    }

    println!("-- 20000 single pairs out of n values");
    for n in [1_000, 10_000, 100_000, 1_000_000] {
        use rand::{rngs::StdRng, SeedableRng, Rng};
        let mut rng = StdRng::from_seed([0; 32]);
        let mut s = Space::new();
        vals(&mut s, n);
        let pairs: HashSet<(usize, usize)> = (0..20_000).map(|_| (rng.random_range(0..n), rng.random_range(0..n))).collect();
        s.add_all_sexpr(pairs.iter().map(|(i, j)| format!("(pair {i} {j})\n")).collect::<String>().as_bytes()).unwrap();
        let (_, base) = count(&s, expr!(s, "[2] I [2] BTM [3] pair $ $"));
        let (matches, secs) = count(&s, expr!(s, "[3] I [2] BTM [3] pair $ $ [3] < [2] VAL _1 [2] VAL _2"));
        println!("{:<34} n={n:<8} matches={matches:<10} {:>9.2} ms {:>8.1} ns/check ({} checks)", "(BTM (pair $x $y)) (< ..)", secs * 1e3, (secs - base) * 1e9 / pairs.len() as f64, pairs.len());
    }
}

fn bench_clique_no_unify(nnodes: usize, nedges: usize, max_clique: usize) {
    fn binom_as_f64(n: u64, k: u64) -> f64 {
        if k > n { return 0.0; }
        let k = std::cmp::min(k, n - k);
        let mut res = 1.0f64;
        for i in 1..=k {
            res *= (n - k + i) as f64;
            res /= i as f64;
        }
        res
    }

    fn expected_fraction_kclique_gne(n: u64, e: u64, k: u64) -> f64 {
        assert!(n >= 2, "n >= 2");
        let m = n * (n - 1) / 2; // total possible edges
        assert!(e <= m, "E must be <= C(n,2)");
        let kk = k * (k - 1) / 2; // number of edges inside a k-clique
        if kk == 0 { return 1.0; } // k=0 or 1
        if e < kk { return 0.0; }  // not enough edges to cover a clique
        let mut num = 1.0f64;
        let mut den = 1.0f64;
        for i in 0..kk {
            num *= (e - i) as f64;
            den *= (m - i) as f64;
        }
        num / den
    }

    fn expected_num_kclique_gne(n: u64, e: u64, k: u64) -> f64 {
        binom_as_f64(n, k) * expected_fraction_kclique_gne(n, e, k)
    }

    fn clique_query(k: usize) -> String {
        format!("(exec 0 (,{}) (, ({}-clique{})))",
            (0..k).flat_map(|i| ((i + 1)..k).map(move |j| format!(" (edge $x{} $x{})", i, j))).collect::<String>(),
            k,
            (0..k).map(|i| format!(" $x{}", i)).collect::<String>()
        )
    }

    use rand::{rngs::StdRng, SeedableRng, Rng};
    let mut rng = StdRng::from_seed([0; 32]);
    let mut s = Space::new();

    let mut edges: HashSet<String> = HashSet::new();

    // irreflexive degeneracy ordered graph
    while edges.len() < nedges {
        let i = rng.random_range(0..nnodes);
        let j = rng.random_range(0..nnodes);
        if i == j { continue }
        if i < j { edges.insert(format!("(edge {i} {j})\n")); }
        else { edges.insert(format!("(edge {j} {i})\n")); }
    }

    s.add_all_sexpr(edges.into_iter().collect::<String>().as_bytes()).unwrap();
    println!("constructed {} nodes {} edges", nnodes, nedges);

    for k in 3..(max_clique+1) {
        let query = clique_query(k);
        println!("executing query {}", query);
        let t0 = Instant::now();
        s.add_sexpr(query.as_bytes(), expr!(s, "$"), expr!(s, "_1"));
        s.metta_calculus(1);
        let nkcliques: usize = s.btm.read_zipper_at_path([item_byte(Tag::Arity((k+1) as _))]).val_count();
        println!("found {} {k}-cliques (expected {}) in {} µs", nkcliques, expected_num_kclique_gne(nnodes as _, nedges as _, k as _).round(), t0.elapsed().as_micros());
    }
    // constructed 200 nodes 3600 edges
    // executing query (exec 0 (, (edge $x0 $x1) (edge $x0 $x2) (edge $x1 $x2)) (, (3-clique $x0 $x1 $x2)))
    // found 7824 3-cliques (expected 7770) in 39910 µs
    // executing query (exec 0 (, (edge $x0 $x1) (edge $x0 $x2) (edge $x0 $x3) (edge $x1 $x2) (edge $x1 $x3) (edge $x2 $x3)) (, (4-clique $x0 $x1 $x2 $x3)))
    // found 2320 4-cliques (expected 2260) in 1096909 µs
    // executing query (exec 0 (, (edge $x0 $x1) (edge $x0 $x2) (edge $x0 $x3) (edge $x0 $x4) (edge $x1 $x2) (edge $x1 $x3) (edge $x1 $x4) (edge $x2 $x3) (edge $x2 $x4) (edge $x3 $x4)) (, (5-clique $x0 $x1 $x2 $x3 $x4)))
    // found 102 5-cliques (expected 94) in 24705340 µs
    // executing query (exec 0 (, (edge $x0 $x1) (edge $x0 $x2) (edge $x0 $x3) (edge $x0 $x4) (edge $x0 $x5) (edge $x1 $x2) (edge $x1 $x3) (edge $x1 $x4) (edge $x1 $x5) (edge $x2 $x3) (edge $x2 $x4) (edge $x2 $x5) (edge $x3 $x4) (edge $x3 $x5) (edge $x4 $x5)) (, (6-clique $x0 $x1 $x2 $x3 $x4 $x5)))
    // found 0 6-cliques (expected 1) in <1288009964 µs
}

fn bench_finite_domain(terms: usize) {
    use rand::{rngs::StdRng, SeedableRng, Rng};
    let mut rng = StdRng::from_seed([0; 32]);
    const DS: usize = 64;
    const SYM: [&'static str; 64] = ["0","1","2","3","4","5","6","7","8","9","?","@","A","B","C","D","E","F","G","H","I","J","K","L","M","N","O","P","Q","R","S","T","U","V","W","X","Y","Z","a","b","c","d","e","f","g","h","i","j","k","l","m","n","o","p","q","r","s","t","u","v","w","x","y","z"];
    // const SYM: [&'static str; 64] = ["À", "Á", "Â", "Ã", "Ä", "Å", "Æ", "Ç", "È", "É", "Ê", "Ë", "Ì", "Í", "Î", "Ï", "Ð", "Ñ", "Ò", "Ó", "Ô", "Õ", "Ö", "×", "Ø", "Ù", "Ú", "Û", "Ü", "Ý", "Þ", "ß", "à", "á", "â", "ã", "ä", "å", "æ", "ç", "è", "é", "ê", "ë", "ì", "í", "î", "ï", "ð", "ñ", "ò", "ó", "ô", "õ", "ö", "÷", "ø", "ù", "ú", "û", "ü", "ý", "þ", "ÿ"];
    // const SYM: [&'static str; 64] = ["䷁","䷗","䷆","䷒","䷎","䷣","䷭","䷊","䷏","䷲","䷧","䷵","䷽","䷶","䷟","䷡","䷇","䷂","䷜","䷻","䷦","䷾","䷯","䷄","䷬","䷐","䷮","䷹","䷞","䷰","䷛","䷪","䷖","䷚","䷃","䷨","䷳","䷕","䷑","䷙","䷢","䷔","䷿","䷥","䷷","䷝","䷱","䷍","䷓","䷩","䷺","䷼","䷴","䷤","䷸","䷈","䷋","䷘","䷅","䷉","䷠","䷌","䷫","䷀"];

    fn uop<F : Fn(usize) -> usize>(sym: &str, f: F) -> String {
        let mut s = String::new();
        for x in 0..DS {
            let z = f(x);
            if z == usize::MAX { continue }
            s.push_str(format!("({} {} = {})\n", sym, SYM[x], SYM[z]).as_str());
        }
        s
    }

    fn bop<F : Fn(usize, usize) -> usize>(sym: &str, f: F) -> String {
        let mut s = String::new();
        for x in 0..DS {
            for y in 0..DS {
                let z = f(x, y);
                if z == usize::MAX { continue }
                s.push_str(format!("({} {} {} = {})\n", SYM[x], sym, SYM[y], SYM[z]).as_str());
            }
        }
        s
    }

    let mut s = Space::new();

    let sq = uop("²", |x| (x * x) % DS);
    let sqrt = uop("√", |x| x.isqrt());

    let add = bop("+", |x, y| (x + y) % DS);
    let sub = bop("-", |x, y| ((DS + x) - y) % DS);
    let mul = bop("*", |x, y| (x * y) % DS);
    let div = bop("/", |x, y| if y == 0 { usize::MAX } else { x / y });
    let join = bop("\\/", |x, y| x.max(y));
    let meet = bop("/\\", |x, y| x.min(y));

    let adds = bop("+s", |x, y| if x + y < DS { x + y } else { DS - 1 });
    let muls = bop("*s", |x, y| if x * y < DS { x * y } else { DS - 1 });

    let ops = [sq, sqrt, add, sub, mul, div, join, meet, adds, muls].concat();

    s.add_sexpr(ops.as_bytes(), expr!(s, "$"), expr!(s, "_1"));

    let mut args = String::new(); // e.g. (args ䷽ ䷣ ䷜ ䷣)
    for i in 0..10_000 {
        let x0 = rng.random_range(0..DS);
        let x1 = rng.random_range(0..DS);
        let y0 = rng.random_range(0..DS);
        let y1 = rng.random_range(0..DS);
        args.push_str(format!("(args {} {} {} {})", SYM[x0], SYM[x1], SYM[y0], SYM[y1]).as_str())
    }
    s.add_sexpr(args.as_bytes(), expr!(s, "$"), expr!(s, "_1"));

    s.add_sexpr(r"(exec 0 (, (args $x0 $y0 $x1 $y1) ($x0 /\ $x1 = $xl) ($x0 \/ $x1 = $xh) ($y0 /\ $y1 = $yl) ($y0 \/ $y1 = $yh) ($xh - $xl = $dx) ($yh - $yl = $dy) (² $dx = $dx2) (² $dy = $dy2) ($dx2 + $dy2 = $d2) (√ $d2 = $d)) (, (res $d)))".as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();
    let t0 = Instant::now();
    s.metta_calculus(1);
    let t1 = Instant::now();

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[2] res $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("{}", s.btm.val_count());
    println!("{res} ({terms} inputs) in {} µs", t1.duration_since(t0).as_micros());
    // (badbad)
    // (10_000 inputs) in 85833 µs
}

#[cfg(all(feature = "nightly"))]
fn json_upaths_smoke() {
    let test = r#"{
"first_name": "John",
"last_name": "Smith",
"is_alive": true,
"age": 27,
"address": {
  "street_address": "21 2nd Street",
  "city": "New York",
  "state": "NY",
  "postal_code": "10021-3100"},
"phone_numbers": [
  {"type": "home", "number": "212 555-1234"},
  {"type": "office", "number": "646 555-4567"}],
"children": ["Catherine", "Thomas", "Trevor"],
"spouse": null}"#;
    let mut cv = vec![];

    let mut s = Space::new();
    // let written = s.load_json(test.as_bytes()).unwrap();
    let written = s.json_to_paths(test.as_bytes(), &mut cv).unwrap();
    // println!("{:?}", pathmap::path_serialization::serialize_paths_(btm.read_zipper(), &mut cv));
    println!("written {written}");
    pathmap::paths_serialization::deserialize_paths(s.btm.write_zipper(), &cv[..], ()).unwrap();

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);
    println!("res {res}");
    assert_eq!(res, r#"(age 27)
(spouse null)
(address (city New York))
(address (state NY))
(address (postal_code 10021-3100))
(address (street_address 21 2nd Street))
(children (0 Catherine))
(children (1 Thomas))
(children (2 Trevor))
(is_alive true)
(last_name Smith)
(first_name John)
(phone_numbers (0 (type home)))
(phone_numbers (0 (number 212 555-1234)))
(phone_numbers (1 (type office)))
(phone_numbers (1 (number 646 555-4567)))
"#);
}

/// Read one expression at a time through the existing parser over an mmap.
fn for_each_mm2(input: &Path, mut visit: impl FnMut(&[u8]) -> io::Result<()>) -> io::Result<()> {
    use mork_frontend::bytestring_parser::{Context, ParserError};
    let file = File::open(input)?;
    let mmap = if file.metadata()?.len() == 0 {
        None
    } else {
        Some(unsafe { memmap2::Mmap::map(&file)? })
    };
    let bytes = mmap.as_deref().unwrap_or(&[]);
    // Reserve address space for the parser's unchecked writes, but only commit
    // pages actually touched by an expression. Inline encoding is at most 2x.
    // A mapped slice is at most isize::MAX bytes, so doubling fits in usize.
    let capacity = (bytes.len() * 2).max(1);
    let mut buffer = memmap2::MmapOptions::new().len(capacity).no_reserve_swap().map_anon()?;
    let symbols = mork_interning::SharedMapping::new();
    let mut parser = mork::space::ParDataParser::new(&symbols);
    let mut context = Context::new(bytes);
    #[cfg(unix)]
    let mut released = 0;
    loop {
        let mut zipper = mork_expr::ExprZipper::new(mork_expr::Expr { ptr: buffer.as_mut_ptr() });
        let parsed = parser.sexpr(&mut context, &mut zipper);
        context.variables.clear();
        // Discard completed input pages in aligned batches; subsequent parsing
        // only touches the suffix. The input file must stay unchanged.
        #[cfg(unix)]
        {
            let end = context.loc / (8 * 1024 * 1024) * (8 * 1024 * 1024);
            if end > released {
                unsafe {
                    mmap.as_ref().unwrap().unchecked_advise_range(
                        memmap2::UncheckedAdvice::DontNeed, released, end - released,
                    )?;
                }
                released = end;
            }
        }
        match parsed {
            Ok(()) => visit(&buffer[..zipper.loc])?,
            Err(ParserError::InputFinished) if zipper.loc == 0 => return Ok(()),
            Err(error) => return Err(io::Error::new(io::ErrorKind::InvalidData,
                format!("mm2 byte {}: {error:?}", context.loc))),
        }
    }
}

fn upaths_to_paths(
    input: &Path,
    output: &Path,
    memory: usize,
    temp_dir: &Path,
) -> io::Result<usize> {
    let target = tempfile::NamedTempFile::new_in(output.parent().unwrap_or(Path::new(".")))?;
    let stats = {
        let mut writer = BufWriter::new(target.as_file());
        let stats = pathmap::paths_serialization::sort_paths(
            BufReader::new(File::open(input)?),
            &mut writer,
            memory,
            temp_dir,
        )?;
        writer.flush()?;
        stats
    };
    target.persist(output).map_err(|e| e.error)?;
    Ok(stats.path_count)
}

fn paths_to_act(input: &Path, output: &Path, memory: usize) -> io::Result<usize> {
    let target = tempfile::NamedTempFile::new_in(output.parent().unwrap_or(Path::new(".")))?;
    // Fingerprint/offset entries are 16 bytes; allow room for table capacity and metadata.
    // Decoder and ACT writer buffers are additional.
    let mut builder = pathmap::arena_compact::ACTOutputStream::with_cache_limit(
        target.path(), memory / 64,
    )?;
    let stats = pathmap::paths_serialization::for_each_deserialized_path(
        BufReader::new(File::open(input)?),
        |_, path| builder.push(path),
    )?;
    drop(builder.finish()?);
    target.persist(output).map_err(|e| e.error)?;
    Ok(stats.path_count)
}

fn json_upaths(input: &Path, output: &Path) -> io::Result<usize> {
    let file = File::open(input)?;
    let mmap = unsafe { memmap2::Mmap::map(&file)? };
    let target = tempfile::NamedTempFile::new_in(output.parent().unwrap_or(Path::new(".")))?;
    let count = {
        let mut writer = BufWriter::new(target.as_file());
        let count = Space::new().json_to_paths(&mmap, &mut writer).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        writer.flush()?;
        count
    };
    target.persist(output).map_err(|e| e.error)?;
    Ok(count)
}

#[cfg(all(feature = "nightly"))]
fn jsonl_upaths<IPath: AsRef<std::path::Path>, OPath : AsRef<std::path::Path>>(jsonl_path: IPath, upaths_path: OPath) {
    println!("mmapping JSONL file {:?}", jsonl_path.as_ref().as_os_str());
    println!("writing out unordered .paths file {:?}", upaths_path.as_ref().as_os_str());
    let json_file = std::fs::File::open(jsonl_path).unwrap();
    let json_mmap = unsafe { memmap2::Mmap::map(&json_file).unwrap() };
    let upaths_file = std::fs::File::create_new(upaths_path).unwrap();
    let mut upaths_bufwriter = std::io::BufWriter::new(upaths_file);

    let mut s = Space::new();
    let t0 = Instant::now();
    let (lines, written) = s.jsonl_to_paths(&*json_mmap, &mut upaths_bufwriter).unwrap();
    println!("written {written} ({lines} lines) in {} ms", t0.elapsed().as_millis());
    // (zephy)
}

/// Based on Anneline's instantiation of PDDL domains
fn pddl_ts<IPath: AsRef<std::path::Path>>(ts_path: IPath) {
    let mut s = Space::new();
    for mde in std::fs::read_dir(ts_path).unwrap() {
        let de = mde.unwrap();
        let file_name = de.file_name();
        let name = file_name.to_str().unwrap();
        let metta_file = std::fs::File::open(de.path()).unwrap();
        let metta_mmap = unsafe { memmap2::Mmap::map(&metta_file).unwrap() };
        s.add_sexpr(&*metta_mmap, expr!(s, "$"), expr!(s, format!("[3] U {} _1", &name[..name.len()-6]).as_str())).unwrap();
    }

    let SPACE = r#"
    (exec (action 0) (, (U $d (transition $s (drop $obj $room $gripper) $t))
                        (U $d (value (carry $obj $gripper) T $s))
                        (U $d (value (at-robby $room) T $s))
                        (U $d (value (at $obj $room) T $t))
                        (U $d (value (free $gripper) T $t))
                        (U $d (value (carry $obj) F $t)))
                     (, ((C 0) $d ($s $obj $room $gripper $t))))

    (exec (action 1) (, (U $d (transition $s (move $from $to) $t))
                        (U $d (value (at-robby $from) T $s))
                        (U $d (value (at-robby $from) F $t))
                        (U $d (value (at-robby $to) T $t)))
                     (, ((C 1) $d ($s $from $to $t))))

    (exec (action 2) (, (U $d (transition $s (pick $obj $room $gripper) $t))
                        (U $d (value (at $obj $room) T $s))
                        (U $d (value (at-robby $room) T $s))
                        (U $d (value (free $gripper) T $s))
                        (U $d (value (carry $obj $gripper) T $t))
                        (U $d (value (free $gripper) F $t))
                        (U $d (value (at $obj $room) F $t)))
                     (, ((C 2) $d ($s $obj $room $gripper $t))))
    "#;
    s.add_all_sexpr(SPACE.as_bytes()).unwrap();

    s.metta_calculus(3);

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    // s.dump_sexpr(expr!(s, "[3] U p-3-0 $"), expr!(s, "_1"), &mut v);
    s.dump_sexpr(expr!(s, "[3] [2] C $ p-3-0 $"), expr!(s, "[2] _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    /*
       WIP
     */
}

fn stv_roman() {
    let mut s = Space::new();
    let SPACE = r#"
    (exec (step (0 cpu))
      (, (goal (CPU $f $arg $res)) (fun ($f $arg ($b1 $b2) $res)) (fun $b1) (fun $b2))
      (, (ev $res)))

    (fun (mp-formula ((STV $sa $ca) (STV $sb $cb)) ((mul ($sa $sb) $so) (mul ($ca $cb) $co)) (STV $so $co)))

    (goal (CPU mp-formula ((STV 0.5 0.5) (STV 0.5 0.5)) $res))
    "#;
    s.add_all_sexpr(SPACE.as_bytes()).unwrap();
    // let mut math_expr_buf = vec![];
    // std::fs::File::open("/home/adam/Downloads/math_relations.metta").unwrap().read_to_end(&mut math_expr_buf).unwrap();
    // s.add_sexpr(&math_expr_buf[..], expr!(s, "$"), expr!(s, "_1")).unwrap();
    s.add_sexpr("(fun (mul (0.5 0.5) 0.2))".as_bytes(), expr!(s, "$"), expr!(s, "_1")).unwrap();

    s.metta_calculus(1);

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[2] ev $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);
    println!("result: {res}");
}

fn large_statement() {
    let mut s = Space::new();
    let SPACE = r#"
(exec (2 2) (, $x)
    (,
        (exec (1 0)
          (, (recipe $product1 (numIngredients 1))
             (recipe $product1 (ingredients 0 $xitem1))
             (inventory $xitem1)
             (recipe $product1 (result (id $productname1))))
          (, (inventory $productname1))
        )

        (exec (1 1)
          (, (recipe $product2 (numIngredients 1))
             (recipe $product2 (result (id $productname2)))
             (recipe $product2 (pattern 0 $x2))
             (recipe $product2 (key ($x2 $xitem2)))
             (inventory $xitem2))
          (, (inventory $productname2))
        )

        (exec (1 2)
          (, (recipe $product3 (numIngredients 2))
             (recipe $product3 (result (id $productname3)))
             (recipe $product3 (pattern 0 $x3)) (recipe $product3 (key ($x3 $xitem3)))
             (recipe $product3 (pattern 1 $y3)) (recipe $product3 (key ($y3 $yitem3)))
             (inventory $xitem3)
             (inventory $yitem3))
          (, (inventory $productname3))
        )
    )
)
    "#;
    s.add_all_sexpr(SPACE.as_bytes()).unwrap();
    s.metta_calculus(0);

    let mut v = vec![];
    s.dump_all_sexpr(&mut v);
    let res = String::from_utf8_lossy_owned(v);
    println!("result: {res}");
    assert_eq!(res, "(exec (1 0) (, (recipe $a (numIngredients 1)) (recipe $a (ingredients 0 $b)) (inventory $b) (recipe $a (result (id $c)))) (, (inventory $c)))
(exec (1 1) (, (recipe $a (numIngredients 1)) (recipe $a (result (id $b))) (recipe $a (pattern 0 $c)) (recipe $a (key ($c $d))) (inventory $d)) (, (inventory $b)))
(exec (1 2) (, (recipe $a (numIngredients 2)) (recipe $a (result (id $b))) (recipe $a (pattern 0 $c)) (recipe $a (key ($c $d))) (recipe $a (pattern 1 $e)) (recipe $a (key ($e $f))) (inventory $d) (inventory $f)) (, (inventory $b)))
");
}

fn exponential(max_steps: usize) {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
((step app)
 (, (num $1) )
 (, (num (M $1))
    (num (W $1)) ))

((step app)
 (, (num (M $1))
    (num (W $1)) )
 (, (num (C $1)) ))

(num Z)

(exec metta
      (, ((step $x) $p0 $t0)
         (exec metta $p1 $t1) )
      (, (exec $x $p0 $t0)
         (exec metta $p1 $t1) ))
"#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(max_steps);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());
}

fn exponential_fringe(steps: usize) {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
((step meet $k)
 (, (num $k $1) (succ $k $sk) )
 (, (num $sk (M $1))
    (num $sk (W $1)) ))

((step join $k)
 (, (num $k (M $1)) (succ $k $sk)
    (num $k (W $1)) )
 (, (num $sk (C $1)) ))

(num 0 Z)

(exec (metta 0)
      (, (exec (metta $k) $p1 $t1) (succ $k $sk)
         ((step $x $k) $p0 $t0) )
      (, (exec (0 $x) $p0 $t0)
         (exec (metta $sk) $p1 $t1) ))
"#;

    let mut SUCCS: String = (0..steps).map(|x| format!("(succ {x} {})\n", x+1)).collect();

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr(SUCCS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    // let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    // let res = String::from_utf8_lossy_owned(v);
    //
    // println!("result: {res}");
}

fn linear_fringe_alternating(steps: usize) {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
((step meet $k)
 (, (num $k $1) )
 (, (tojoin $k (M $1))
    (tojoin $k (W $1)) ))

((step join $k)
 (, (tojoin $k (M $1)) (succ $k $sk)
    (tojoin $k (W $1)) )
 (, (num $sk (C $1)) ))

(num 0 Z)

(exec (metta 0)
      (, (exec (metta $k) $p1 $t1) (succ $k $sk)
         ((step meet $k) $p0 $t0) ((step join $k) $p2 $t2) )
      (, (exec (0 meet) $p0 $t0) (exec (1 join) $p2 $t2)
         (exec (metta $sk) $p1 $t1) ))
"#;

    let mut SUCCS: String = (0..steps).map(|x| format!("(succ {x} {})\n", x+1)).collect();

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr(SUCCS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    // let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    // let res = String::from_utf8_lossy_owned(v);
    //
    // println!("result: {res}");
}


fn linear_alternating(steps: usize) {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
((step meet)
 (, (num $1) )
 (, (tojoin (M $1))
    (tojoin (W $1)) ))

((step join)
 (, (tojoin (M $1))
    (tojoin (W $1)) )
 (, (num (C $1)) ))

(num Z)

(exec (metta 0)
      (, (exec (metta $k) $p1 $t1) (succ $k $sk)
         ((step meet) $p0 $t0) ((step join) $p2 $t2) )
      (, (exec (0 meet) $p0 $t0) (exec (1 join) $p2 $t2)
         (exec (metta $sk) $p1 $t1) ))
"#;

    let mut SUCCS: String = (0..steps).map(|x| format!("(succ {x} {})\n", x+1)).collect();

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    s.add_all_sexpr(SUCCS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    // let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    // let res = String::from_utf8_lossy_owned(v);
    //
    // println!("result: {res}");
}

fn bench_taxi_lts() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
; (taxi-at $x $y)
; (at-passenger $loc)
; (in-taxi)
; (destination $loc)
; (adjacent $x1 $y1 $x2 $y2)
(prepend $x (, $a) (, $x $a))
(prepend $x (, $a $b) (, $x $a $b))
(prepend $x (, $a $b $c) (, $x $a $b $c))
(prepend $x (, $a $b $c $d) (, $x $a $b $c $d))
(prepend $x (, $a $b $c $d $e) (, $x $a $b $c $d $e))

; " ".join([f"(direction northoff ({x} {y + 1}) ({x} {y}))" for x in range(5) for y in range(4)])
(direction northoff (0 1) (0 0)) (direction northoff (0 2) (0 1)) (direction northoff (0 3) (0 2)) (direction northoff (0 4) (0 3)) (direction northoff (1 1) (1 0)) (direction northoff (1 2) (1 1)) (direction northoff (1 3) (1 2)) (direction northoff (1 4) (1 3)) (direction northoff (2 1) (2 0)) (direction northoff (2 2) (2 1)) (direction northoff (2 3) (2 2)) (direction northoff (2 4) (2 3)) (direction northoff (3 1) (3 0)) (direction northoff (3 2) (3 1)) (direction northoff (3 3) (3 2)) (direction northoff (3 4) (3 3)) (direction northoff (4 1) (4 0)) (direction northoff (4 2) (4 1)) (direction northoff (4 3) (4 2)) (direction northoff (4 4) (4 3))

; " ".join([f"(direction southoff ({x} {y}) ({x} {y + 1}))" for x in range(5) for y in range(4)])
(direction southoff (0 0) (0 1)) (direction southoff (0 1) (0 2)) (direction southoff (0 2) (0 3)) (direction southoff (0 3) (0 4)) (direction southoff (1 0) (1 1)) (direction southoff (1 1) (1 2)) (direction southoff (1 2) (1 3)) (direction southoff (1 3) (1 4)) (direction southoff (2 0) (2 1)) (direction southoff (2 1) (2 2)) (direction southoff (2 2) (2 3)) (direction southoff (2 3) (2 4)) (direction southoff (3 0) (3 1)) (direction southoff (3 1) (3 2)) (direction southoff (3 2) (3 3)) (direction southoff (3 3) (3 4)) (direction southoff (4 0) (4 1)) (direction southoff (4 1) (4 2)) (direction southoff (4 2) (4 3)) (direction southoff (4 3) (4 4))

; " ".join([f"(direction eastoff ({x} {y}) ({x + 1} {y}))" for x in range(4) for y in range(5)])
(direction westoff (1 0) (0 0)) (direction westoff (1 1) (0 1)) (direction westoff (1 2) (0 2)) (direction westoff (1 3) (0 3)) (direction westoff (1 4) (0 4)) (direction westoff (2 0) (1 0)) (direction westoff (2 1) (1 1)) (direction westoff (2 2) (1 2)) (direction westoff (2 3) (1 3)) (direction westoff (2 4) (1 4)) (direction westoff (3 0) (2 0)) (direction westoff (3 1) (2 1)) (direction westoff (3 2) (2 2)) (direction westoff (3 3) (2 3)) (direction westoff (3 4) (2 4)) (direction westoff (4 0) (3 0)) (direction westoff (4 1) (3 1)) (direction westoff (4 2) (3 2)) (direction westoff (4 3) (3 3)) (direction westoff (4 4) (3 4))

; " ".join([f"(direction westoff ({x + 1} {y}) ({x} {y}))" for x in range(4) for y in range(5)])
(direction eastoff (0 0) (1 0)) (direction eastoff (0 1) (1 1)) (direction eastoff (0 2) (1 2)) (direction eastoff (0 3) (1 3)) (direction eastoff (0 4) (1 4)) (direction eastoff (1 0) (2 0)) (direction eastoff (1 1) (2 1)) (direction eastoff (1 2) (2 2)) (direction eastoff (1 3) (2 3)) (direction eastoff (1 4) (2 4)) (direction eastoff (2 0) (3 0)) (direction eastoff (2 1) (3 1)) (direction eastoff (2 2) (3 2)) (direction eastoff (2 3) (3 3)) (direction eastoff (2 4) (3 4)) (direction eastoff (3 0) (4 0)) (direction eastoff (3 1) (4 1)) (direction eastoff (3 2) (4 2)) (direction eastoff (3 3) (4 3)) (direction eastoff (3 4) (4 4))

(loc R (0 0))
(loc G (4 0))
(loc Y (0 4))
(loc B (3 4))
;   0 1 2 3 4
;  +---------+
;0 |R: | : :G|
;1 | : | : : |
;2 | : : : : |
;3 | | : | : |
;4 |Y| : |B: |
;  +---------+


(wall (0 3) (1 3))
(wall (0 4) (1 4))
(wall (1 0) (2 0))
(wall (1 1) (2 1))
(wall (2 3) (3 3))
(wall (2 4) (3 4))


(pre (north $l1 $l2) $s (, (state $s (taxi-at $l1))
                           (direction northoff $l1 $l2)))
(pos-eff (north $l1 $l2) (taxi-at $l2))
(neg-eff (north $l1 $l2) (taxi-at $l1))

(pre (south $l1 $l2) $s (, (state $s (taxi-at $l1))
                           (direction southoff $l1 $l2)))
(pos-eff (south $l1 $l2) (taxi-at $l2))
(neg-eff (south $l1 $l2) (taxi-at $l1))

(pre (east $l1 $l2) $s (, (state $s (taxi-at $l1))
                           (direction eastoff $l1 $l2)))
(pos-eff (east $l1 $l2) (taxi-at $l2))
(neg-eff (east $l1 $l2) (taxi-at $l1))

(pre (west $l1 $l2) $s (, (state $s (taxi-at $l1))
                           (direction westoff $l1 $l2)))
(pos-eff (west $l1 $l2) (taxi-at $l2))
(neg-eff (west $l1 $l2) (taxi-at $l1))

(pre (pick-up $l) $s (, (state $s (taxi-at $l)) (state $s (passenger-at $l))))
(pos-eff (pick-up $l) (in-taxi))
(neg-eff (pick-up $l) (passenger-at $l))

(pre (drop-off $l) $s (, (state $s (taxi-at $l)) (state $s (in-taxi)) (loc $c $l)))
(pos-eff (drop-off $l) (passenger-at $l))
(neg-eff (drop-off $l) (in-taxi))

(state (init A) (taxi-at (0 0)))
(state (init A) (passenger-at (4 0)))
(state (init A) (destination R))

(state (init B) (taxi-at (0 0)))
(state (init B) (passenger-at (4 0)))
(state (init B) (destination G))

(state (init C) (taxi-at (0 0)))
(state (init C) (passenger-at (4 0)))
(state (init C) (destination Y))

(state (init D) (taxi-at (0 0)))
(state (init D) (passenger-at (4 0)))
(state (init D) (destination B))



(exec 0 (, (wall $l1 $l2) (direction $d $l1 $l2)) (O (- (direction $d $l1 $l2))))
(exec 0 (, (wall $l2 $l1) (direction $d $l1 $l2)) (O (- (direction $d $l1 $l2))))



(exec 0 (, (state (init $n) $prop)) (O (hash (hash (init $n) $h) $h $prop)))
(exec 1 (, (hash (init $n) $h) (state (init $n) $prop)) (, (state $h $prop) (new $h)))



; step 0
; our state space contains: (state $s $prop1) (state $s $prop2)
; and match precondition (pre $a $s0 (, (state $s0 $prop1) (state $s0 $prop2)))
; step 1
; (action $a applies to $s)
; define new (temporary) state (temp ($s act $a) $prop)  (with same properties)
; step 2
; remove all positive effects, and add all negative effects
; step 3
; calculate the hash of our new states' properties (hash ($s act $a) $h)
; step 4
; make a new state identified by the hash, with the properties of the temporary state
; step 5
; make an edge from old to new labeled by action
; step 6
; clean up our mess
(any new)
(exec 9 (, (exec 9 $ps $ts) (any new))
        (, (exec 0 (, (any new)) (O (- (any new))))
           (exec 0 (, (pre $a $s $q) (prepend (new $s) $q $q_) )
                   (, (exec 0 $q_ (, (action $a applies to $s)))))
           (exec 1 (, (action $a applies to $s) (state $s $prop)) (, (temp ($s act $a) $prop)))
           (exec 2 (, (temp ($s act $a) $_) (pos-eff $a $pe)) (, (temp ($s act $a) $pe)))
           (exec 2 (, (temp ($s act $a) $_) (neg-eff $a $ne)) (O (- (temp ($s act $a) $ne))))
           (exec 3 (, (temp ($s act $a) $prop)) (O (hash (hash ($s act $a) $h) $h $prop)))
           (exec 4 (, (hash ($s act $a) $h)) (, (t $s $a $h)))
           (exec 5 (, (hash ($s act $a) $h)) (, (new $h)))
           (exec 6 (, (new $t) (state $t $_)) (O (- (new $t))))
           (exec 7 (, (new $h)) (, (any new)))
           (exec 7 (, (hash ($s act $a) $h) (temp ($s act $a) $prop)) (, (state $h $prop)))
           (exec 8 (, (temp ($s act $a) $prop)) (O (- (temp ($s act $a) $prop))))
           (exec 8 (, (hash ($s act $a) $h)) (O (- (hash ($s act $a) $h))))
           (exec 8 (, (action $a applies to $s)) (O (- (action $a applies to $s))))
           (exec 9 $ps $ts)
    ))


(exec 10 (, (state $h $prop)) (O (count (TOTAL $c) $c $h)))
"#;
    // (exec 11 (, (timing (exec $p $ps $ts) $i $t)) (O (sum (time $p $s) $s $t)))

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    // s.timing = true;
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v).unwrap();
    s.dump_sexpr(expr!(s, "[3] time $ $"), expr!(s, "[3] time _1 _2"), &mut v);
    s.dump_sexpr(expr!(s, "[2] TOTAL $"), expr!(s, "[2] TOTAL _1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert!(res.contains("(TOTAL 504)"));
}

fn test_memory_size() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
; Terms: M, N ::= 1 | M[s] | λM | M N
; Substitutions: s, t ::= id | ↑ | M . s | s ◦ t

; beta (λM) N → M[N . id]
(rule beta ((lambda $M) @ $N) (clos $M ($N . id)))

; clos-var 1[M . s] → M
(rule clos-var (clos 1 ($M . $s)) $M)

; clos-clos M[s][t] → M[s ◦ t]
(rule clos-clos (clos (clos $M $s) $t) (clos $M ($s o $t)))

; clos-lam (λM)[s] → λ(M[1 . (s ◦ ↑)])
(rule clos-lam (clos (lambda $M) $s) (lambda (clos $M (1 . ($s o ^)))))

; clos-app (M N)[s] → M[s] N[s]
(rule clos-app (clos ($M @ $N) $s) ((clos $M $s) @ (clos $N $s)))

; clos-var-id 1[id] → 1
(rule clos-var-id (clos 1 id) 1)

; comp-id-L id ◦ s → s
(rule comp-id-L (id o $s) $s)

; comp-shift-id ↑ ◦ id → ↑
(rule comp-shift-id (^ o id) ^)

; comp-shift ↑ ◦ (M . s) → s
(rule comp-shift (^ o ($M . $s)) $s)

; comp-cons (M . s) ◦ t → M[t] . (s ◦ t)
(rule comp-cons (($M . $s) o $t) ((clos $M $t) . ($s o $t)))

; comp-comp (s1 ◦ s2) ◦ s3 → s1 ◦ (s2 ◦ s3)
(rule comp-comp (($s1 o $s2) o $s3) ($s1 o ($s2 o $s3)))

(succ 0 1) (succ 1 2) (succ 2 3) (succ 3 4)
(step 0 ((lambda 1) @ A)) ; A

(exec 10 (, (rule $a $lhs $middle) (rule $b $middle $rhs))
         (, (rule ($a $b) $lhs $rhs))  ) ; only if lhs -> rhs is reducing "is a rewiring in our case"
(exec 11 (, (rule $a $lhs $middle) (rule $b $middle $rhs))
         (, (rule ($a $b) $lhs $rhs))  ) ; only if lhs -> rhs is reducing "is a rewiring in our case"
(exec 12 (, (rule $a $lhs $middle) (rule $b $middle $rhs))
         (, (rule ($a $b) $lhs $rhs))  ) ;  only if lhs -> rhs is reducing "is a rewiring in our case"
;(exec 13 (, (rule $a $lhs $middle) (rule $b $middle $rhs))
;         (, (rule ($a $b) $lhs $rhs))  )

; find the rules that just concern themselves with substitution and compose them into "macro substitution steps"
(exec 15 (, (rule (((beta $x) $y) beta) $_ $_) (rule ($x $y) $right_after_beta $right_before_next_beta))
         (, (rule inter_beta $right_after_beta $right_before_next_beta))  )

(exec 20 (, (rule $r $lhs $rhs) (step $i $lhs) (succ $i $si)) (, (step $si $rhs)))
(exec 21 (, (rule $r $lhs $rhs) (step $i $lhs) (succ $i $si)) (, (step $si $rhs)))
(exec 22 (, (rule $r $lhs $rhs) (step $i $lhs) (succ $i $si)) (, (step $si $rhs)))
(exec 23 (, (rule $r $lhs $rhs) (step $i $lhs) (succ $i $si)) (, (step $si $rhs)))

(exec 30 (, (rule $which $lhs $rhs)) (, (which $lhs $rhs)))
"#;

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[3] which $ $"), expr!(s, "[3] which _1 _2"), &mut v);
    let res = String::from_utf8_lossy_owned(v);
    //
    s.backup_tree("/home/adam/Projects/MORK/rules.act").unwrap();
    s.backup_paths("/home/adam/Projects/MORK/rules.paths").unwrap();

    println!("result size: {}", res.bytes().len());
    println!("result number: {}", res.bytes().filter(|b| *b == b'\n').count());
}

fn mm1_forward() {
    // Program: universe, typed constructors, axioms (curried), tiny pipeline, and final assembly.
    const P: &str = r#"
(kb (: (+) (-> (term) (-> (term) (term)))))
(kb (: (=) (-> (term) (-> (term) (wff)))))
(kb (: (t) (term)))
(kb (: (0) (term)))

(kb (: (tpl) (-> (: $x (term)) (-> (: $y (term))
                      (: ((+) $x $y) (term))))))
(kb (: (weq) (-> (: $x (term)) (-> (: $y (term))
                      (: ((=) $x $y) (wff))))))
(kb (: (wim) (-> (: $P (wff)) (-> (: $Q (wff))
                      (: ((->) $P $Q) (wff))))))

(kb (: (a2-curry) (-> (: $a (term))
                  (: ((=) ((+) $a (0)) $a) (|-)))))
(kb (: (a1-curry) (-> (: $a (term)) (-> (: $b (term)) (-> (: $c (term))
                  (: ((->) ((=) $a $b) ((->) ((=) $a $c) ((=) $b $c))) (|-)))))))
(kb (: (mp-curry) (-> (: $P (wff)) (-> (: $Q (wff))
                  (-> (: $P (|-)) (-> (: ((->) $P $Q) (|-)) (: $Q (|-))))))))

(kb (: (a2) (-> (: $a (term)) (: ((=) ((+) $a (0)) $a) (|-)))))
(kb (: (a1) (-> (: $a (term)) (: $b (term)) (: $c (term)) (: ((->) ((=) $a $b) ((->) ((=) $a $c) ((=) $b $c))) (|-)))))
(kb (: (mp) (-> (: $P (wff)) (: $Q (wff)) (: $P (|-)) (: ((->) $P $Q) (|-)) (: $Q (|-)))))

(exec (0 lift) (, (kb (: $t $T))) (, (ev (: $t $T))))

(exec (1 tpl-apply)
  (, (ev (: $x (term)))
     (ev (: $y (term))))
  (, (ev (: ((+) $x $y) (term)))))

(exec (1 weq-apply)
  (, (ev (: $a (term)))
     (ev (: $b (term))))
  (, (ev (: ((=) $a $b) (wff)))))

(exec (1 wim-apply)
  (, (ev (: $P (wff)))
     (ev (: $Q (wff))))
  (, (ev (: ((->) $P $Q) (wff)))))

(exec (1 a2-instantiate-t)
  (, (ev (: $a (term))))
  (, (ev (: ((=) ((+) $a (0)) $a) (|-)))))

(exec (1 a1-instantiate-PtoQ)
  (, (ev (: $a (term)))
     (ev (: $b (term)))
     (ev (: $c (term))))
  (, (ev (: ((->) ((=) $a $b)
               ((->) ((=) $a $c)
                       ((=) $b $c))) (|-)))))

(exec (2 derive-P-to-Q-direct3)
  (, (ev (: $P (wff)))
     (ev (: $P (|-)))
     (ev (: ((->) $P $IMP) (|-)))
     (ev (: $IMP (wff))))
  (, (ev (: $IMP (|-)))))

(exec (3 assemble-final-proof-direct)
  (, (ev (: $P (wff)))
     (ev (: $P (|-)))
     (ev (: ((->) $P $Q) (|-)))
     (ev (: $Q (wff))))
  (, (ev (: $Q (|-)))))
"#;


    let mut s = Space::new();
    let t0 = Instant::now();
    s.add_all_sexpr(P.as_bytes()).unwrap();

    // Targets (kept identical to mm1())
    let want_ev_term_tplus0    = "(ev (: ((+) (t) (0)) (term)))";
    let want_ev_wff_p          = "(ev (: ((=) ((+) (t) (0)) (t)) (wff)))";
    let want_ev_wff_q          = "(ev (: ((=) (t) (t)) (wff)))";
    let want_ev_proof_p        = "(ev (: ((=) ((+) (t) (0)) (t)) (|-)))";
    let want_ev_proof_ptoq     = "(ev (: ((->) ((=) ((+) (t) (0)) (t)) ((=) (t) (t))) (|-)))";
    let want_ev_proof_ptoptoq  = "(ev (: ((->) ((=) ((+) (t) (0)) (t)) ((->) ((=) ((+) (t) (0)) (t)) ((=) (t) (t)))) (|-)))";
    let want_final_evidence    = "(ev (: ((=) (t) (t)) (|-))";

    println!("=== MM1 (forward): Proving ⊢ (t = t) ===");

    let mut ticks = 0usize;
    loop {
        ticks += 1;
        let t1 = Instant::now();
        let n = s.metta_calculus(1);
        println!("executing step {} took {} ms (unifications {}, writes {}, transitions {}, max unify {})", ticks, t1.elapsed().as_millis(), unsafe { unifications }, unsafe { writes }, unsafe { transitions }, unsafe { mork_expr::max_unify_iterations });

        if n == 1 { continue } // comment out if you want the analysis at every step

        println!("space size {}", s.btm.val_count());
        let total_t = t0.elapsed();

        let mut tmut = Vec::new();
        // trying to get: (ev (: ((=) ((+) (t) (0)) (t)) (|-)))
        s.dump_sexpr(
            expr!(s, "[2] ev [3] : [3] (=) $ $ (|-)"),  // Pattern
            expr!(s, "[2] ev [3] : [3] (=) _1 _2 (|-)"),  // Template: full reconstruction
            &mut tmut
        );

        let result = String::from_utf8(tmut).unwrap();
        println!("Query result (tick {}): {}", ticks, result);

        for line in result.lines() {
            let trimmed = line.trim();
            if trimmed == want_ev_proof_p {
                println!("✅ EXACT MATCH found at tick {}: {}", ticks, trimmed);
                break;
            }
        }

        let mut proof_ptoq_check = Vec::new();
        s.dump_sexpr(
            expr!(s, "[2] ev [3] : [3] (->) [3] (=) [3] (+) (t) (0) (t) [3] (=) (t) (t) (|-)"),  // Pattern
            expr!(s, "[2] ev [3] : [3] (->) [3] (=) [3] (+) (t) (0) (t) [3] (=) (t) (t) (|-)"),  // Template: return same expression
            &mut proof_ptoq_check
        );

        if !proof_ptoq_check.is_empty() {
            let result = String::from_utf8(proof_ptoq_check).unwrap();
            println!("🎯 Found P→Q proof: {}", result.trim());
        } else {
            println!("P→Q proof not found yet");
        }

        let mut buf = Vec::new();
        s.dump_all_sexpr(&mut buf).unwrap();
        let dump = String::from_utf8_lossy(&buf);

        let line_has = |needle: &str| dump.lines().any(|l| l.trim_start().starts_with(needle));

        let have_tplus0_term  = line_has(want_ev_term_tplus0);
        let have_wff_p_ev     = line_has(want_ev_wff_p);
        let have_wff_q_ev     = line_has(want_ev_wff_q);
        let have_proof_p_ev   = line_has(want_ev_proof_p);
        let have_ptoq_ev      = line_has(want_ev_proof_ptoq);
        let have_ptoptoq_ev   = line_has(want_ev_proof_ptoptoq);
        let have_final        = line_has(want_final_evidence);

        if have_final {
            println!("\n== mm1 (forward): ✅ SUCCESS in {:?} after {} tick(s) ==", total_t, ticks);
            println!("  (+ t 0) : term ............. {}", if have_tplus0_term { "✓" } else { "—" });
            println!("  wff_P (ev) ................. {}", if have_wff_p_ev { "✓" } else { "—" });
            println!("  wff_Q (ev) ................. {}", if have_wff_q_ev { "✓" } else { "—" });
            println!("  proof_P (a2@t, ev) ......... {}", if have_proof_p_ev { "✓" } else { "—" });
            println!("  proof_PtoQ (a1, ev) ........ {}", if have_ptoq_ev { "✓" } else { "—" });
            println!("  proof_PtoPtoQ (a1, ev) ..... {}", if have_ptoptoq_ev { "✓" } else { "—" });

            println!("\n--- Final evidence confirmation ---");
            println!("✅ Successfully derived ⊢ (t = t)");

            println!("\n--- Full Final State Dump ---");
            print!("{dump}");
            break;
        }

        if n == 0 || ticks >= 128 {
            println!("\n== mm1 (forward): — FAILURE in {:?} after {} tick(s) ==", t0.elapsed(), ticks);
            println!("  (+ t 0) : term ............. {}", if have_tplus0_term { "✓" } else { "—" });
            println!("  wff_P (ev) ................. {}", if have_wff_p_ev { "✓" } else { "—" });
            println!("  wff_Q (ev) ................. {}", if have_wff_q_ev { "✓" } else { "—" });
            println!("  proof_P (a2@t, ev) ......... {}", if have_proof_p_ev { "✓" } else { "—" });
            println!("  proof_PtoQ (a1, ev) ........ {}", if have_ptoq_ev { "✓" } else { "—" });
            println!("  proof_PtoPtoQ (a1, ev) ..... {}", if have_ptoptoq_ev { "✓" } else { "—" });

            if !have_final {
                println!("\n❌ Failed to derive ⊢ (t = t)");
            }

            println!("\n--- Full Final State Dump ---");
            print!("{dump}");
            break;
        }
    }
}

fn mm2_bc() {
    // Program: universe, typed constructors, axioms (curried), tiny pipeline, and final assembly.
    const P: &str = r#"
  (kb (: (+) (-> (term) (term) (term))))
  (kb (: (=) (-> (term) (term) (wff))))
  (kb (: (t) (term)))
  (kb (: (0) (term)))
  (kb (: tt (: (t) (term))))

  (kb (: (a2-curry) (-> (: $a (term)) (: ((=) ((+) $a (0)) $a) (|-)))))

  (kb (: (tpl) (-> (: $x (term)) (: $y (term)) (: ((+) $x $y) (term)))))
  (kb (: (weq) (-> (: $x (term)) (: $y (term)) (: ((=) $x $y) (wff)))))
  (kb (: (wim) (-> (: $P (wff)) (: $Q (wff)) (: ((->) $P $Q) (wff)))))
  (kb (: (a2) (-> (: $a (term)) (: ((=) ((+) $a (0)) $a) (|-)))))
  (kb (: (a1) (-> (: $t (term)) (: $r (term)) (: $s (term)) (: ((->) ((=) $t $r) ((->) ((=) $t $s) ((=) $r $s))) (|-)))))
  (kb (: (mp) (-> (: $P (wff)) (: $Q (wff)) (: $P (|-)) (: ((->) $P $Q) (|-)) (: $Q (|-)))))

  (exec (0 lift) (, (kb (: $t $T))) (, (ev (: $t $T))))
((step (0 base))
    (, (goal (: $proof $conclusion)) (kb (: $proof $conclusion)))
    (,
      (ev (: $proof $conclusion))
      (debug base (: $proof $conclusion) found in kb)))

  ((step (1 abs-curry2))
      (, (goal (: $proof $conclusion)))
      (,
        (goal (: $lhs (-> $synth (: $proof $conclusion)) ))
        (debug abs-curry2 (: $proof $conclusion) made (: $lhs (-> $synth (: $proof $conclusion))))))

  ((step (2 rev2-typed))
    (, (ev (: $lhs (-> (: $arg1 $T1) (: $arg2 $T2) $R)))
      (goal (: $_ $R)))
    (, (goal (: $arg1 $T1))
      (goal (: $arg2 $T2))
      (debug rev2-typed need (: $arg1 $T1) and (: $arg2 $T2))))

((step (2 rev2))
    (, (ev (: $name (-> (: $b1 $b2) (: $c1 $c2) (: $d1 $d2))))
       (goal (: $d1 $d2)))
    (, (goal (: $b1 $b2))
       (goal (: $c1 $c2))
       (debug rev2-cl (goal (: $d1 $d2)) )))

  (exec bc
      (, ((step $x) $premises0 $conclusions0)
         (exec bc $premises1 $conclusions1) )
      (, (exec $x $premises0 $conclusions0)
         (exec bc $premises1 $conclusions1) ))

  (goal (: ((=) (t) (0)) (wff)))
    "#;


    let mut s = Space::new();
    let t0 = Instant::now();
    s.add_all_sexpr(P.as_bytes()).unwrap();

    // Targets (kept identical to mm1())
    let want_ev_term_tplus0    = "(ev (: ((+) (t) (0)) (term)))";
    let want_ev_wff_p          = "(ev (: ((=) ((+) (t) (0)) (t)) (wff)))";
    let want_ev_wff_q          = "(ev (: ((=) (t) (t)) (wff)))";
    let want_ev_proof_p        = "(ev (: ((=) ((+) (t) (0)) (t)) (|-)))";
    let want_ev_proof_ptoq     = "(ev (: ((->) ((=) ((+) (t) (0)) (t)) ((=) (t) (t))) (|-)))";
    let want_ev_proof_ptoptoq  = "(ev (: ((->) ((=) ((+) (t) (0)) (t)) ((->) ((=) ((+) (t) (0)) (t)) ((=) (t) (t)))) (|-)))";
    let want_final_evidence    = "(ev (: ((=) (t) (t)) (|-))";

    println!("=== MM2 (bc): Proving ⊢ (t = t) ===");

    let mut ticks = 0usize;
    loop {
        ticks += 1;
        let t1 = Instant::now();
        let n = s.metta_calculus(1);
        println!("executing step {} ({}) took {} ms (unifications {}, writes {}, transitions {}, max unify {})", ticks, n, t1.elapsed().as_millis(), unsafe { unifications }, unsafe { writes }, unsafe { transitions }, unsafe { mork_expr::max_unify_iterations });

        // if n == 1 { continue } // comment out if you want the analysis at every step

        println!("space size {}", s.btm.val_count());
        let total_t = t0.elapsed();

        let mut buf = Vec::new();
        s.dump_all_sexpr(&mut buf).unwrap();
        // s.dump_all_sexpr(&mut buf).unwrap();
        let dump = String::from_utf8_lossy(&buf);

        let line_has = |needle: &str| dump.lines().any(|l| l.trim_start().starts_with(needle));

        let have_tplus0_term  = line_has(want_ev_term_tplus0);
        let have_wff_p_ev     = line_has(want_ev_wff_p);
        let have_wff_q_ev     = line_has(want_ev_wff_q);
        let have_proof_p_ev   = line_has(want_ev_proof_p);
        let have_ptoq_ev      = line_has(want_ev_proof_ptoq);
        let have_ptoptoq_ev   = line_has(want_ev_proof_ptoptoq);
        let have_final        = line_has(want_final_evidence);

        if have_final {
            println!("\n== mm2 (bc): ✅ SUCCESS in {:?} after {} tick(s) ==", total_t, ticks);
            println!("  (+ t 0) : term ............. {}", if have_tplus0_term { "✓" } else { "—" });
            println!("  wff_P (ev) ................. {}", if have_wff_p_ev { "✓" } else { "—" });
            println!("  wff_Q (ev) ................. {}", if have_wff_q_ev { "✓" } else { "—" });
            println!("  proof_P (a2@t, ev) ......... {}", if have_proof_p_ev { "✓" } else { "—" });
            println!("  proof_PtoQ (a1, ev) ........ {}", if have_ptoq_ev { "✓" } else { "—" });
            println!("  proof_PtoPtoQ (a1, ev) ..... {}", if have_ptoptoq_ev { "✓" } else { "—" });

            println!("\n--- Final evidence confirmation ---");
            println!("✅ Successfully derived ⊢ (t = t)");

            println!("\n--- Full Final State Dump ---");
            print!("{dump}");
            break;
        }

        if n == 0 || ticks >= 7 {
            println!("\n== mm2 (bc): — FAILURE in {:?} after {} tick(s) ==", t0.elapsed(), ticks);
            println!("  (+ t 0) : term ............. {}", if have_tplus0_term { "✓" } else { "—" });
            println!("  wff_P (ev) ................. {}", if have_wff_p_ev { "✓" } else { "—" });
            println!("  wff_Q (ev) ................. {}", if have_wff_q_ev { "✓" } else { "—" });
            println!("  proof_P (a2@t, ev) ......... {}", if have_proof_p_ev { "✓" } else { "—" });
            println!("  proof_PtoQ (a1, ev) ........ {}", if have_ptoq_ev { "✓" } else { "—" });
            println!("  proof_PtoPtoQ (a1, ev) ..... {}", if have_ptoptoq_ev { "✓" } else { "—" });

            if !have_final {
                println!("\n❌ Failed to derive ⊢ (t = t)");
            }

            println!("\n--- Full Final State Dump ---");
            print!("{dump}");
            break;
        }
    }
}

fn mm2_bc_v3() {
    // MM2 Backward Chainer: Proving t = t via reflexivity
    // Strategy: Use a1 and a2 axioms with two MP steps
    const P: &str = r#"
  ;; Type signatures for constructors
  (kb (: (+) (-> (term) (term) (term))))  ;; Addition operator
  (kb (: (=) (-> (term) (term) (wff))))   ;; Equality predicate
  (kb (: (t) (term)))                      ;; Constant t
  (kb (: (0) (term)))                      ;; Constant 0
  (kb (: tt (: (t) (term))))               ;; Named proof that t is a term

  ;; Type constructors (used to build wffs and terms)
  (kb (: (tpl) (-> (: $x (term)) (: $y (term)) (: ((+) $x $y) (term)))))
  (kb (: (weq) (-> (: $x (term)) (: $y (term)) (: ((=) $x $y) (wff)))))
  (kb (: (wim) (-> (: $P (wff)) (: $Q (wff)) (: ((->) $P $Q) (wff)))))

  ;; Axioms
  (kb (: (a2) (-> (: $a (term)) (: ((=) ((+) $a (0)) $a) (|-)))))  ;; a + 0 = a
  (kb (: (a1) (-> (: $t (term)) (: $r (term)) (: $s (term))
                  (: ((->) ((=) $t $r) ((->) ((=) $t $s) ((=) $r $s))) (|-)))))  ;; Transitivity

  ;; Modus Ponens inference rule
  (kb (: (mp) (-> (: $P (wff)) (: $Q (wff)) (: $P (|-)) (: ((->) $P $Q) (|-)) (: $Q (|-)))))

  ;; Priority 00: Initial lifting from KB to evidence
  (exec (0000 lift-kb-to-ev)
    (, (kb (: $t $T)))
    (, (ev (: $t $T))))

  ;; Priority 04b: Special MP for contracting P→(P→Q) with P to get P→Q
  ; thread 'main' (1910560) panicked at kernel/src/space.rs:146:124:
  ; index out of bounds: the len is 0 but the index is 0
  ((step (0400 mp-contraction))
    (, (goal (: ((->) $P $Q) (|-)))
      (ev (: $P (|-)))
      (ev (: ((->) $P ((->) $P $Q)) (|-))))
    (, (goal (: $P (wff)))
      (goal (: $Q (wff)))
      (exec (04000 complete-mp-contraction)
        (, (ev (: $P (wff)))
            (ev (: $Q (wff)))
            (ev (: $P (|-)))
            (ev (: ((->) $P ((->) $P $Q)) (|-))))
        (, (ev (: ((->) $P $Q) (|-)))
            (debug mp-contraction completed ((->) $P $Q))))
      (debug mp-contraction trying to prove ((->) $P $Q))))

  ;; same error
  ; ((step (0400 mp-contraction))
    ; (, (goal (: ((->) $P $Q) (|-)))
      ; (ev (: $P (|-)))
      ; (ev (: ((->) $P ((->) $P $Q)) (|-))))
    ; (, (goal (: $P (wff)))
      ; (goal (: $Q (wff)))
      ; (exec (04000 complete-mp-contraction)
        ; (, (ev (: $P (wff)))
            ; (ev (: $Q (wff)))
            ; (ev (: $P (|-)))
            ; (ev (: ((->) $P ((->) $P $Q)) (|-))))
        ; (, (ev (: ((->) $P $Q) (|-)))))))

  ;; Priority 05: Backward chain MP (most specific case)
  ((step (0501 backchain-mp))
    (, (ev (: $name (-> (: $a $Ta) (: $b $Tb) (: $c $Tc) (: $d $Td) (: $result $Tr))))
       (goal (: $result $Tr)))
    (, (goal (: $a $Ta))
       (goal (: $b $Tb))
       (goal (: $c $Tc))
       (goal (: $d $Td))
       (exec (05010 complete-mp)
         (, (ev (: $a $Ta))
            (ev (: $b $Tb))
            (ev (: $c $Tc))
            (ev (: $d $Td))
            (ev (: $name (-> (: $a $Ta) (: $b $Tb) (: $c $Tc) (: $d $Td) (: $result $Tr)))))
         (, (ev (: $result $Tr))
            (debug completed-mp ($name args) -> (: $result $Tr))))
       (debug backchain-mp (: $result $Tr) needs four args)))

;; Remove the old 0501 rule and potentially 0600 if this works better



  ;; Main backward chaining executor
  (exec bc
      (, ((step $x) $premises0 $conclusions0)
         (exec bc $premises1 $conclusions1))
      (, (exec $x $premises0 $conclusions0)
         (exec bc $premises1 $conclusions1)))

  ;; Goal: Prove t = t
  (goal (: ((=) (t) (t)) (|-)))
    "#;


    let mut s = Space::new();
    let t0 = Instant::now();
    s.add_all_sexpr(P.as_bytes()).unwrap();

    println!("=== MM2 (bc v3): Proving ⊢ (t = t) ===");

    let mut ticks = 0usize;
    let multiplier = 5;
    loop {
        ticks += multiplier;
        let t1 = Instant::now();
        let n = s.metta_calculus(multiplier);
        println!("executing step {} ({}) took {} ms (unifications {}, writes {}, transitions {}, max unify {})",
                 ticks, n, t1.elapsed().as_millis(),
                 unsafe { unifications }, unsafe { writes }, unsafe { transitions }, unsafe { mork_expr::max_unify_iterations });

        println!("space size {}", s.btm.val_count());

        let mut buf = Vec::new();
        s.dump_all_sexpr(&mut buf).unwrap();
        let dump = String::from_utf8_lossy(&buf);

        // if n == 0 || ticks >= 50 {
        //     println!("\n== mm2 (bc v3): — ran for {:?} and {} tick(s) ==", t0.elapsed(), ticks);
        //     add_mm2_demo0_query_diagnostics(&mut s, ticks);
        //     add_mm2_demo0_diagnostics(&mut s, ticks);
        //     println!("\n--- Full Final State Dump ---");
        //     print!("{dump}");
        //     break;
        // }
    }
}

fn bfc(size: usize) {
    let mut s = Space::new();

    let mut map = std::collections::HashMap::new();
    // id
    map.insert(5, ("(target 5 (C (> p p) $x))", "(C (> p p) (1 (1 (2 (M (M I))))))\n"));
    // pm2.43
    map.insert(7, ("(target 7 (C (> (> p (> p s)) (> p s)) $x))", "(C (> (> p (> p s)) (> p s)) (1 (2 (M (2 (2 (M (M I))))))))\n"));
    // jarr
    map.insert(13, ("(target 13 (C (> (> (> p s) x) (> s x)) $x))", "(C (> (> (> p s) x) (> s x)) (1 (1 (1 (M (2 (2 (M (M (1 (M (2 (M (M I))))))))))))))\n(C (> (> (> p s) x) (> s x)) (1 (1 (M (1 (2 (1 (M (2 (M (M (2 (M (M I))))))))))))))\n"));
    // imim1
    map.insert(15, ("(target 15 (C (> (> p s) (> (> s x) (> p x))) $x))", "(C (> (> p s) (> (> s x) (> p x))) (1 (1 (2 (1 (M (2 (M (M (2 (M (1 (M (2 (M (M I))))))))))))))))\n"));
    // loowoz
    map.insert(19, ("(target 19 (C (> (> (> p s) (> p x)) (> (> s p) (> s x))) $x))", "(C (> (> (> p s) (> p x)) (> (> s p) (> s x))) (1 (1 (1 (M (2 (2 (M (M (1 (M (2 (M (M (2 (1 (M (2 (M (M I))))))))))))))))))))\n(C (> (> (> p s) (> p x)) (> (> s p) (> s x))) (1 (1 (1 (M (2 (2 (M (M (2 (1 (M (2 (M (M (1 (M (2 (M (M I))))))))))))))))))))\n(C (> (> (> p s) (> p x)) (> (> s p) (> s x))) (1 (1 (M (1 (2 (1 (M (2 (M (M (2 (M (M (2 (1 (M (2 (M (M I))))))))))))))))))))\n"));
    // pm2.83
    map.insert(25, ("(target 25 (C (> (> p (> s x)) (> (> p (> x o)) (> p (> s o)))) $x))", ""));
    // loolin
    map.insert(26, ("(target 26 (C (> (> (> p s) (> s p)) (> s p)) $x))", ""));

    const SPACE_EXPRS: &str = r#"
(axiom 1 (> $p (> $s $p)))
(axiom 2 (> (> $p (> $s $x)) (> (> $p $s) (> $p $x))))
(axiom 3 (> (> (! $p) (! $s)) (> $s $p)))

(exec (2)
    (, (target $mps (C $ta $tx)))
    (, ;; Initialize source
       (sol $mps 1 (C (/ $ta $ta) I))
       ;; Expand one step forward
       (exec (2 $mps)
            (, ;; Capture inner self
               (exec (2 $ski) $ptrn $tplt)
               (dec $ski $ki)
               (gte $ki $hi)
               (inc $hi $shi)
               ;; for each axiom
               (axiom $r $constraint))
            (, ;; Apply current proof to axiom-$r
               (exec (3 $r)
                    (, (sol $ski $shi (C (/ $constraint $b) $f)))
                    (, (sol $ki $hi (C $b ($r $f)))))
               ;; Apply mp^i to current proof
               (exec (4 0)
                    (, (sol $ski $hi (C (/ $b $c) $f)))
                    (, (sol $ki $shi (C (/ (> $a $b) (/ $a $c)) (M $f)))))
               ;; Respawn inner self
               (exec (7 0)
                    (, (lte 0 0))
                    (, (exec (2 $ki) $ptrn $tplt)))))))

;; Unify solution with target when maximum depth and hypotheses count
;; falls to Z.
(exec (3 0 0)
      (, (target $mps (C $ta $tx))
         (sol 0 0 (C $ta $tx)))
      (, (final 0 0 (C $ta $tx))))
"#;

    s.add_all_sexpr(map[&size].0.as_bytes()).unwrap();
    let mut OFF1: String = (1..=26).map(|x| format!("(dec {} {})\n(inc {} {})\n", x, x-1, x-1, x)).collect();
    s.add_all_sexpr(OFF1.as_bytes()).unwrap();
    let mut CMP: String = (0..=26).flat_map(|x| (0..=x).map(move |y| format!("(lte {y} {x})\n(gte {x} {y})\n"))).collect();
    s.add_all_sexpr(CMP.as_bytes()).unwrap();
    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    // s.dump_all_sexpr(&mut v);
    s.dump_sexpr(expr!(s, "[4] final 0 0 $"), expr!(s, "_1"), &mut v);
    let res = String::from_utf8_lossy_owned(v);

    println!("result: {res}");
    assert_eq!(res, map[&size].1);
}

fn parse_csv() {
    let csv_input = "10,123,foo\n11,321,bar\n";
    let reconstruction = "(0 10 123 foo)\n(1 11 321 bar)\n";
    let mut s = Space::new();
    assert_eq!(s.load_csv(csv_input.as_bytes(), expr!(s, "$"), expr!(s, "_1"), b',').unwrap(), 2);
    let mut res = Vec::<u8>::new();
    s.dump_sexpr(expr!(s, "$"), expr!(s, "_1"),&mut res);
    assert_eq!(reconstruction, String::from_utf8(res).unwrap());
}


fn connectome_Floyd_Warshall_dimensionality() {
    let mut s = Space::new();

    const SPACE_EXPRS: &str = r#"
; setup initial distance matrix
(exec (0 0) (, (connection $x $y $t $w)) (, (D $x $y 1) (DT $y $x 1) (neuron $x) (neuron $y) ))
(exec (0 1) (, (neuron $x) (neuron $y)) (, (D $x $y Inf) (DT $y $x Inf) ))
(exec (0 2) (, (D $x $y 1)) (O (- (D $x $y Inf)) (- (DT $y $x Inf)) ))
(exec (0 3) (, (D $x $x $d)) (O (- (D $x $x $d)) (- (DT $x $x $d)) (+ (D $x $x 0)) (+ (DT $x $x 0)) ))

; inplace update Floyd Warshall update "if dist[i][j] > dist[i][k] + dist[k][j] then dist[i][j] = dist[i][k] + dist[k][j]" with k meta-programmed
(exec (1 0)
 (, (neuron $k))
 (, (exec (1 $k)
    (, (neuron $i) (neuron $j) (D $i $j $old) (D $i $k $d) (DT $j $k $dt) (arith ($d + $dt = $via)) (arith ($via < $old)))
    (O (- (D $i $j $old)) (- (DT $j $i $old)) (+ (D $i $j $via)) (+ (DT $j $i $via))))
 )
)

; central node as node with max farness (with farness as row-sum over finite distances)
(exec (2 0)
  (, (neuron $i) (DT $i $j $d) (arith (finite $d)))
  (O (count (farness-dist-cnt $i $d $c) $c $j)))
(exec (2 1)
  (, (farness-dist-cnt $i $d $c))
  (O (pure (farness-product $i $p) $p (i64_to_string (product_i64 (i64_from_string $d) (i64_from_string $c))))))
(exec (2 2)
  (, (farness-product $i $p))
  (O (sum (farness $i $s) $s $p)))
(exec (2 3)
  (, (farness $i $s))
  (O (tail 1 (top-farness $s $i))))

;
(exec (3 0)
  (, (top-farness $s $i) (farness-dist-cnt $i $d $c))
  (, (top-d-c $d $c)))
(exec (3 1)
  (, (top-d-c $d $c) (arith ($d + 1 = $nd)) (top-d-c $nd $nc))
  (O (pure (delta $d = $dr) $dr (f64_to_string (div_f64 (sub_f64 (ln_f64 (f64_from_string $nc)) (ln_f64 (f64_from_string $c)) )
                                                        (sub_f64 (ln_f64 (f64_from_string $nd)) (ln_f64 (f64_from_string $d)) ))))))
    "#;

    let mut expr_buf = vec![];
    // https://www.wormatlas.org/neuronalwiring.html
    // N1: Neuron 1 name
    // N2: Neuron 2 name
    // Type: Type of synapse: S: Send or output (Neuron 1 pre-synaptic to Neuron 2); Sp: Send-poly (Neuron 1 is pre-synaptic to more than one postsynaptic partner.  Neuron 2 is just one of these post-synaptic neurons, see Figure 1 below.  In White et al, 1986, these polyadic synaptic connections were denoted by “m” in the tables of Appendix 1); R: Receive or input (Neuron 1 is post-synaptic to Neuron 2); Rp: Receive-poly (Neuron 1 is one of several post-synaptic partners of Neuron 2.  See Figure 1 and above); EJ: Electric junction; NMJ: Neuromuscular junction (only reconstructed NMJ's are represented).
    // It must be noted that at polyadic synaptic sites, not all “send-poly” were faithfully labeled as such in White et al, 1986. Some pre-synaptic connections were labeled simply as “sends”. Reconciliation of chemical synapses did not previously distinguish between send from send-poly and receive from receive-poly. In this new reconciliation, the total number of send and send-poly is equal to the total number of receive and receive-poly (S+Sp=R+Rp). Every documented synapse is now listed in this Table, both with respect to the sending neuron and with respect to the receiving neuron(s).
    // Nbr: Number of synapses between the given neuron pair.
    std::fs::File::open("resources/NeuronConnectElegans.csv").unwrap().read_to_end(&mut expr_buf).unwrap();
    s.load_csv(&expr_buf[..], expr!(s, "[5] $ $ $ $ $)"), expr!(s, "[5] connection _2 _3 _4 _5"), b',').unwrap();

    s.add_all_sexpr(SPACE_EXPRS.as_bytes()).unwrap();
    let mut FIN: String = (0..=100).map(|x| format!("(arith (finite {}))\n", x)).collect();
    s.add_all_sexpr(FIN.as_bytes()).unwrap();
    let mut ADD: String = (0..=100).flat_map(|x| (0..100).map(move |y| format!("(arith ({} + {} = {}))\n", x, y, x+y))).collect();
    s.add_all_sexpr(ADD.as_bytes()).unwrap();
    let mut ORDER: String = (0..=100).flat_map(|x| (0..x).map(move |y| format!("(arith ({} < {}))\n", y, x))).collect();
    s.add_all_sexpr(ORDER.as_bytes()).unwrap();
    s.add_all_sexpr(b"(arith ($x < Inf))").unwrap();

    let mut t0 = Instant::now();
    let steps = s.metta_calculus(1000000000000000);
    println!("elapsed {} steps {} size {}", t0.elapsed().as_millis(), steps, s.btm.val_count());

    let mut v = vec![];
    s.dump_sexpr(expr!(s, "[4] D $ $ $)"), expr!(s, "_3"),&mut v);
    let k = v.as_slice().split(|x| *x == b'\n').filter(|x| x.len() > 0 && x != &[b'I', b'n', b'f']).map(|x| str::from_utf8(x).unwrap().parse::<u64>().unwrap()).max().unwrap();
    assert_eq!(5, k); // diameter
    v.clear();
    s.dump_sexpr(expr!(s, "[2] neuron $)"), expr!(s, "_1"),&mut v);
    assert_eq!(283, v.as_slice().into_iter().filter(|p| **p == b'\n').count()); // |N|
    v.clear();
    s.dump_sexpr(expr!(s, "[4] D $ $ $)"), expr!(s, "_1 _2"),&mut v);
    assert_eq!(283*283, v.as_slice().into_iter().filter(|p| **p == b'\n').count());
    v.clear();
    s.dump_sexpr(expr!(s, "[3] top-farness $ $"), expr!(s, "[2] _2 _1"),&mut v);
    assert_eq!("(VD08 925)\n", str::from_utf8(&v[..]).unwrap());

    v.clear();
    s.dump_sexpr(expr!(s, "[3] top-d-c $ $"), expr!(s, "[2] _1 _2"),&mut v);
    println!("{}", str::from_utf8(&v[..]).unwrap());
    v.clear();
    s.dump_sexpr(expr!(s, "[4] delta $ = $"), expr!(s, "[2] _1 _2"),&mut v);
    println!("delta {}", str::from_utf8(&v[..]).unwrap());
}

fn parse_json() {
    let json_input = r#"{"first_name": "John", "last_name": "Smith", "is_alive": true, "age": 27, "address": {"street_address": "21 2nd Street", "city": "New York", "state": "NY", "postal_code": "10021-3100"}, "phone_numbers": [{"type": "home", "number": "212 555-1234"}, {"type": "office", "number": "646 555-4567"}], "children": ["Catherine", "Thomas", "Trevor"], "spouse": null}"#;

    let mut s = Space::new();
    s.load_json(json_input.as_bytes());

    let mut v = vec![];
    s.dump_all_sexpr(&mut v).unwrap();
    let res = String::from_utf8_lossy_owned(v);
    
    println!("{}", res);
    assert_eq!(set_from_newlines(SEXPRS0), set_from_newlines(res.as_str()));
}

const SEXPRS0: &str = r#"(first_name John)
(last_name Smith)
(is_alive true)
(age 27)
(address (street_address 21 2nd Street))
(address (city New York))
(address (state NY))
(address (postal_code 10021-3100))
(phone_numbers (0 (type home)))
(phone_numbers (0 (number 212 555-1234)))
(phone_numbers (1 (type office)))
(phone_numbers (1 (number 646 555-4567)))
(children (0 Catherine))
(children (1 Thomas))
(children (2 Trevor))
(spouse null)
"#;


#[derive(Debug, Serialize, Deserialize, Clone)]
enum Format { MeTTa, JSON, CSV, UPaths, Paths, ACT }

#[derive(Debug, CLAParser)] // requires `derive` feature
#[command(name = "mork")]
#[command(about = "MORK CLI", long_about = None)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Debug, Subcommand)]
enum Commands {
    #[command(arg_required_else_help = true)]
    Bench {
        #[arg(default_value = "default")]
        only: String,
    },
    Test {
    },
    #[command(arg_required_else_help = true)]
    Run {
        /// Input format is inferred from .mm2, .metta, .json, .upaths, .paths or .act.
        input_path: String,
        #[arg(long, default_value_t = 1000000000000000)]
        steps: usize,
        #[arg(long, default_value_t = 1)]
        instrumentation: usize,
        #[arg(long, default_value_t = false)]
        timing: bool,
        /// Additional input; each file's extension selects its format.
        #[arg(long)]
        aux_path: Vec<String>,
        /// Output format: .mm2/.metta, .upaths, .paths or .act. No extension or no file means MM2.
        output_path: Option<String>,
    },
    /// Stream expressions through full unification and template application.
    /// MM2/upaths preserve order and duplicates; paths/ACT produce sorted sets.
    #[command(arg_required_else_help = true)]
    Convert {
        #[arg(default_missing_value = "metta")]
        input_format: String,
        #[arg(default_missing_value = "metta")]
        output_format: String,
        /// Expression in [arity] notation, e.g. '[3] p $ $'.
        #[arg(default_missing_value = "$")]
        pattern: String,
        /// Expression in [arity] notation; _1, _2, ... refer to pattern variables.
        #[arg(default_missing_value = "_1")]
        template: String,
        #[arg(long, short='i', default_value_t = 1)]
        instrumentation: usize,
        /// Memory budget in whole GiB for sorting and ACT line reuse.
        /// Decoder paths and runtime overhead are additional.
        #[arg(long, default_value_t = 1)]
        xmx: usize,
        /// Directory for sort runs and conversion intermediates (defaults to the system temporary directory).
        #[arg(long)]
        temp_dir: Option<std::path::PathBuf>,
        input_path: String,
        output_path: Option<String>
    }
}


fn main() {
    env_logger::init();

    let args = Cli::parse();

    match args.command {
        Commands::Bench { only } => {
            #[cfg(debug_assertions)]
            println!("WARNING running in debug, if unintentional, build with --release");
            let mut selected: BTreeSet<&str> = only.split(",").collect();
            if selected.remove("default") { selected.extend(&["taxi_lts", "counter_machine", "transitive", "clique", "finite_domain", "process_calculus", "tile_puzzle_states", "bfc"]) }
            if selected.remove("all") { selected.extend(&["taxi_lts", "counter_machine", "transitive", "clique", "finite_domain", "process_calculus", "exponential", "exponential_fringe", "odd_even_sort", "trie_move", "logic_query", "tile_puzzle_states", "bfc"]) }
            if selected.remove("sinks") { selected.extend(&["taxi_lts", "odd_even_sort", "trie_move"]) }

            for b in selected {
                println!("=== benchmarking {} ===", b);
                match b {
                    "counter_machine" => { bench_cm0(50); }
                    "transitive" => { bench_transitive_no_unify(50000, 1000000); }
                    "clique" => { bench_clique_no_unify(200, 3600, 5); }
                    "finite_domain" => { bench_finite_domain(10_000); }
                    "process_calculus" => { process_calculus_bench(1000, 200, 200); }
                    "exponential" => { exponential(32); }
                    "exponential_fringe" => { exponential_fringe(15); }
                    "odd_even_sort" => { bench_sink_odd_even_sort(2000, OddEvenOrder::LtFacts); }
                    "odd_even_sort_lt_source" => { bench_sink_odd_even_sort(2000, OddEvenOrder::LtFactsSource); }
                    "odd_even_sort_cmp_source" => { bench_sink_odd_even_sort(2000, OddEvenOrder::CmpSource); }
                    "clique_node_order" => { bench_clique_node_order(200, 3600, 4); }
                    "cmp_source_scaling" => { bench_cmp_source_scaling(); }
                    "trie_move" => { bench_trie_move(); }
                    "logic_query" => { bench_logic_query() }
                    "logic_query_act" => { bench_logic_query_act() }
                    "flybase" => { bench_flybase() }
                    "tile_puzzle_states" => { bench_tile_puzzle_states() }
                    "taxi_lts" => { bench_taxi_lts() }
                    "bfc" => { bfc(19) }
                    s => { println!("bench not known: {s}") }
                }
            }
        }
        Commands::Test { .. } => {
            transform_io_many_arguments();

            #[cfg(not(debug_assertions))]
            println!("WARNING running in release or -O3, if unintentional, build without --release and with the alternative .cargo rustflags");
            // variables_in_priority();
            // variable_priority();
            lookup();
            bound_variable_meets_data_variable();
            positive();
            negative();
            bipolar();
            positive_equal();
            negative_equal();
            bipolar_equal();

            two_positive_equal();
            two_positive_equal_crossed();
            two_bipolar_equal_crossed();
            func_type_unification();
            coref_absorbed_by_data_varref();
            data_varref_absorbs_query_compound_newvars();
            top_level_match();
            top_level_symbol();
            large_statement();

            process_calculus_reverse();
            issue_43();
            logic_query_ranges();
            // logic_query(); // possibly faulty test
            meta_ana();
            meta_ana_exec();
            pattern_mining();

            ctl();
            bc0();
            bfc(7);

            source_space_two_bipolar_equal_crossed();
            source_act_two_bipolar_equal_crossed();
            source_space_act_two_bipolar_equal_crossed();
            sink_act_readback();
            sink_act_mixed_readback();
            source_sink_act_readback();
            source_cmp_eq();
            source_cmp_eq_var_constraint();
            source_cmp_ne();
            source_cmp_order();
            source_cmp_order_join();
            source_cmp_order_disjoin();

            sink_two_bipolar_equal_crossed();
            sink_two_positive_equal_crossed();
            sink_odd_even_sort();
            sink_odd_even_sort_cmp_source();
            sink_add_remove();
            sink_add_remove_var();
            sink_in_place_move();
            sink_in_place_order();
            sink_unify();
            sink_anti_unify();
            sink_head();
            sink_tail();
            sink_head_tail_generated();
            sink_count_literal();
            sink_count_constant();
            sink_count();
            sink_sum_literal();
            sink_sum_sets();
            sink_hexlife_symbolic();
            sink_exec_remove_trigger();
            sink_count_double();
            sink_count_double_repeated();
            pattern_mining_lensy();

            sink_pure_basic();
            sink_pure_basic_nested();
            sink_pure_roman_validation();
            sink_pure_dynamic_subformula();
            sink_pure_quoted_variable_identity();
            sink_pure_quote_collapse_symbol();
            sink_pure_multiple_quotes();
            sink_pure_explode_collapse_ident();
            sink_pure_ignored_guard_addressing();
            sink_pure_compound_capture();
            sink_pure_pattern_rejection();
            sink_pure_symbol_guard();
            sink_pure_compound_multiplicity();
            sink_pure_capture_keeps_variables();
            sink_pure_guard_uses_the_result();
            sink_pure_patterns_sharing_a_template();
            sink_pure_rows_sharing_a_template_and_pattern();
            sink_bass64url_ident();
            sink_hex_ident();
            sink_hash_expr();
            sink_even_half();
            sink_float_reduce();

            parse_csv();
            parse_json();

            #[cfg(feature = "z3")]
            sink_z3_basic();
            #[cfg(feature = "z3")]
            sink_z3_basic_multi();
        }
        Commands::Run { input_path, steps, instrumentation, timing, aux_path, output_path } => {
            #[cfg(debug_assertions)]
            println!("WARNING running in debug, if unintentional, build with --release");
            let mut s = Space::new();
            s.timing = timing;
            let output_format = output_path.as_ref().and_then(|p| Path::new(p).extension())
                .and_then(OsStr::to_str).unwrap_or("mm2");
            if !matches!(output_format, "mm2" | "metta" | "upaths" | "paths" | "act") {
                eprintln!("unsupported run output format: {output_format}");
                std::process::exit(1);
            }
            for input_path in std::iter::once(&input_path).chain(&aux_path) {
                let input = Path::new(input_path);
                let format = input.extension().and_then(OsStr::to_str).unwrap_or("mm2");
                let result = (|| -> io::Result<()> {
                    match format {
                        "mm2" | "metta" | "json" => {
                            let file = File::open(input)?;
                            let mmap = if file.metadata()?.len() == 0 { None }
                                else { Some(unsafe { memmap2::Mmap::map(&file)? }) };
                            let bytes = mmap.as_deref().unwrap_or(&[]);
                            match format {
                                "json" => s.load_json(bytes),
                                _ => s.add_all_sexpr(bytes),
                            }.map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
                        }
                        "upaths" | "paths" => {
                            pathmap::paths_serialization::for_each_deserialized_path(
                                BufReader::new(File::open(input)?),
                                |_, path| { s.btm.insert(path, ()); Ok(()) },
                            )?;
                        }
                        "act" => s.restore_tree(input)?,
                        _ => return Err(io::Error::new(io::ErrorKind::InvalidInput,
                            format!("unsupported run input format: {format}"))),
                    }
                    Ok(())
                })();
                if let Err(error) = result {
                    eprintln!("{input_path}: {error}");
                    std::process::exit(1);
                }
            }
            if instrumentation > 0 { println!("loaded {} expressions", s.btm.val_count()) }
            println!("loaded {:?} ; running and outputing to {:?}", &input_path, output_path.as_ref().or(Some(&"stdout".to_string())));
            let t0 = Instant::now();
            let mut performed = s.metta_calculus(steps);
            println!("executing {performed} steps took {} ms (unifications {}, writes {}, transitions {}, max unify {})", t0.elapsed().as_millis(), unsafe { unifications }, unsafe { writes }, unsafe { transitions }, unsafe { mork_expr::max_unify_iterations });
            if instrumentation > 0 { println!("dumping {} expressions", s.btm.val_count()) }
            if output_path.is_none() {
                let mut v = vec![];
                s.dump_all_sexpr(&mut v).unwrap();
                let res = String::from_utf8_lossy_owned(v);
                println!("result:\n{res}");
            } else {
                let result = match output_format {
                    "act" => s.backup_tree(output_path.as_ref().unwrap()),
                    _ => (|| -> io::Result<()> {
                        let mut writer = BufWriter::new(File::create(output_path.as_ref().unwrap())?);
                        match output_format {
                            "upaths" | "paths" => { pathmap::paths_serialization::serialize_paths(s.btm.read_zipper(), &mut writer)?; }
                            _ => { s.dump_all_sexpr(&mut writer).map_err(io::Error::other)?; }
                        }
                        writer.flush()
                    })(),
                };
                if let Err(error) = result {
                    eprintln!("{}: {error}", output_path.as_ref().unwrap());
                    std::process::exit(1);
                }
            }
        }
        Commands::Convert { input_format, output_format, pattern, template, instrumentation, xmx, temp_dir, input_path, output_path } => {
            #[cfg(debug_assertions)]
            println!("WARNING running in debug, if unintentional, build with --release");

            let input_path_extension = input_path.rfind(".").map(|i| &input_path[i+1..]);
            if input_path_extension.unwrap_or("") != input_format.as_str() { println!("input format {} does not coincide with the extension {:?}", input_format, input_path_extension); }
            let some_output_path = output_path.unwrap_or_else(|| std::path::Path::new(&input_path).with_extension(&output_format).to_string_lossy().into_owned());
            let output_path_extension = some_output_path.rfind(".").map(|i| &some_output_path[i+1..]);
            if output_path_extension.unwrap_or("") != output_format.as_str() { println!("output format {} does not coincide with the extension {:?}", output_format, output_path_extension); }

            let result = (|| -> io::Result<usize> {
                use mork_expr::{Expr, ExprEnv, VecSink};
                match (input_format.as_str(), output_format.as_str()) {
                    ("mm2" | "metta" | "json" | "upaths" | "paths" | "act",
                     "mm2" | "metta" | "upaths" | "paths" | "act") => {}
                    _ => return Err(io::Error::new(io::ErrorKind::InvalidInput, "unsupported conversion")),
                }
                if cfg!(feature = "interning") {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput,
                        "streaming conversion requires inline symbols; rebuild without interning"));
                }
                if xmx == 0 {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput, "--xmx must be at least 1 GiB"));
                }
                let memory = xmx.checked_mul(1024 * 1024 * 1024)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "--xmx is too large"))?;
                let input = Path::new(&input_path);
                let output = Path::new(&some_output_path);
                let identity = pattern == "$" && template == "_1";
                let scratch = match (input_format.as_str(), output_format.as_str()) {
                    ("json", _) | (_, "paths" | "act") =>
                        Some(tempfile::tempdir_in(temp_dir.unwrap_or_else(std::env::temp_dir))?),
                    _ => None,
                };
                let scratch_path = scratch.as_ref().map(tempfile::TempDir::path);
                // JSON already has a streaming transcriber; feed its output through
                // the same expression conversion as other serialized paths.
                let json_paths;
                let (format, input) = match input_format.as_str() {
                    "json" => {
                        json_paths = scratch_path.unwrap().join("json.upaths");
                        json_upaths(input, &json_paths)?;
                        ("upaths", json_paths.as_path())
                    }
                    format => (format, input),
                };
                match (format, output_format.as_str()) {
                    ("paths", "act") if identity => return paths_to_act(input, output, memory),
                    ("upaths", "paths") if identity => return upaths_to_paths(input, output, memory, scratch_path.unwrap()),
                    _ => {}
                }
                let space = Space::new();
                let pattern = expr!(space, &*pattern);
                let template = expr!(space, &*template);
                let pat_vars = pattern.newvars() as u8;
                let (mut pairs, mut stack, mut assignments, mut transformed) =
                    (Vec::new(), Vec::new(), Vec::new(), Vec::new());
                let mut stream = |emit: &mut dyn FnMut(&[u8]) -> io::Result<()>| -> io::Result<usize> {
                    let mut count = 0;
                    let mut visit = |path: &[u8]| -> io::Result<()> {
                        #[cfg(debug_assertions)]
                        if !identity || matches!(output_format.as_str(), "mm2" | "metta") {
                            mork_expr::validate_expression(path)?;
                        }
                        if identity {
                            emit(path)?;
                        } else {
                            pairs.clear();
                            pairs.push((ExprEnv::new(0, pattern), ExprEnv::new(1, Expr { ptr: path.as_ptr().cast_mut() })));
                            let Ok(bindings) = mork_expr::unify(&mut pairs) else { return Ok(()) };
                            let Some((oi, ni)) = mork_expr::pattern_cycles_and_intros(
                                pat_vars, &bindings, &mut stack, &mut assignments,
                            ) else { return Ok(()) };
                            transformed.clear();
                            let mut sink = VecSink(&mut transformed);
                            if !mork_expr::apply_e_clears_stacks_and_cycles_check!(
                                0, oi, ni, template, &bindings, sink, stack, assignments
                            ).2 { return Ok(()) }
                            emit(&transformed)?;
                        }
                        count += 1;
                        Ok(())
                    };
                    match format {
                        "mm2" | "metta" => for_each_mm2(input, &mut visit)?,
                        "upaths" | "paths" => {
                            pathmap::paths_serialization::for_each_deserialized_path(
                                BufReader::new(File::open(input)?), |_, path| visit(path),
                            )?;
                        }
                        "act" => {
                            let tree = pathmap::arena_compact::ArenaCompactTree::open_mmap(input)?;
                            let mut zipper = tree.read_zipper();
                            while zipper.to_next_val() { visit(zipper.path())?; }
                        }
                        _ => unreachable!(),
                    }
                    Ok(count)
                };
                let ordered = identity && matches!(format, "paths" | "act");
                let directory = match (output_format.as_str(), ordered) {
                    ("paths", false) | ("act", _) => scratch_path.unwrap(),
                    _ => output.parent().unwrap_or(Path::new(".")),
                };
                let target = tempfile::NamedTempFile::new_in(directory)?;
                let mut writer = BufWriter::new(target.as_file());
                let count = match output_format.as_str() {
                    "mm2" | "metta" => {
                        // The existing text serializer ignores Write errors; serialize one
                        // expression to memory, then propagate the actual file write error.
                        let mut text = Vec::new();
                        stream(&mut |path| {
                            text.clear();
                            Expr { ptr: path.as_ptr().cast_mut() }.serialize2(&mut text,
                                |s| std::str::from_utf8(s).expect("MM2 symbols must be UTF-8"),
                                |i, _| Expr::VARNAMES[i as usize]);
                            text.push(b'\n');
                            writer.write_all(&text)
                        })?
                    }
                    "upaths" | "paths" | "act" => {
                        let mut sink = pathmap::paths_serialization::paths_serialization_sink(&mut writer);
                        stream(&mut |path| {
                            if path.len() > u32::MAX as usize {
                                unreachable!("expression exceeds .paths length limit");
                            }
                            // The sink consumes this slice before yielding and replaces it
                            // before reading again on its next resume.
                            let path = unsafe { std::mem::transmute::<&[u8], &'static [u8]>(path) };
                            if let CoroutineState::Complete(result) = Pin::new(&mut sink).resume(Some(path)) {
                                result?;
                                unreachable!("paths serializer only completes successfully after receiving None");
                            }
                            Ok(())
                        })?;
                        match Pin::new(&mut sink).resume(None) {
                            CoroutineState::Complete(result) => result?.path_count,
                            CoroutineState::Yielded(_) => unreachable!(),
                        }
                    }
                    _ => unreachable!(),
                };
                writer.flush()?;
                drop(writer);
                match (output_format.as_str(), ordered) {
                    ("paths", false) => upaths_to_paths(target.path(), output, memory, scratch_path.unwrap()),
                    ("act", true) => paths_to_act(target.path(), output, memory),
                    ("act", false) => {
                        let sorted = scratch_path.unwrap().join("intermediate.paths");
                        upaths_to_paths(target.path(), &sorted, memory, scratch_path.unwrap())?;
                        drop(target);
                        paths_to_act(&sorted, output, memory)
                    }
                    _ => { target.persist(output).map_err(|e| e.error)?; Ok(count) }
                }
            })();
            match result {
                Ok(count) => if instrumentation > 0 { println!("wrote {count} paths to {some_output_path}"); },
                Err(error) => { eprintln!("conversion failed: {error}"); std::process::exit(1); }
            }
        }
    }
    return;
}
