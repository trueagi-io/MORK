#![feature(gen_blocks)]
#![feature(coroutine_trait)]
#![feature(coroutines)]
#![feature(stmt_expr_attributes)]
#![feature(more_float_constants)]

pub mod space;
/// The worst-case-optimal leapfrog join. Compiled only under the `leapfrog` feature, which is
/// also what routes conjunctive bodies to it; without the feature the engine is unchanged.
#[cfg(feature = "leapfrog")]
pub mod leapfrog;
mod sources;
mod sinks;
mod pure;

pub use sinks::WriteResourceRequest;
pub use sources::ResourceRequest;

#[cfg(test)]
mod tests {
    use super::space::Space;

    #[test]
    fn count_sink_variable_template_uses_write_root_relative_path() {
        let mut s = Space::new();

        s.add_all_sexpr(
            br#"
(foo 1) (foo 2) (foo 3)
(exec 0 (, (foo $x)) (O (count (tag $q) $ (cux $x))))
(exec 1 (, (foo $x)) (O (count (fixed $q) 3 (cux $x))))
            "#,
        ).unwrap();

        s.metta_calculus(1000000000000000);

        let mut output = vec![];
        s.dump_all_sexpr(&mut output).unwrap();
        let output = String::from_utf8(output).unwrap();
        assert!(output.contains("(tag $a)\n"), "output was {output:?}");
        assert!(!output.contains("(tag (tag $a))\n"), "output was {output:?}");
        assert!(output.contains("(fixed $a)\n"), "output was {output:?}");
        assert!(!output.contains("(fixed (fixed $a))\n"), "output was {output:?}");
    }

    #[test]
    fn count_sink_constant_template_uses_only_template_prefix() {
        let mut s = Space::new();

        s.add_all_sexpr(
            br#"
(foo 1) (foo 2) (foo 3)
(exec 0 (, (foo $x)) (O (count (tag constant) $ (cux $x))))
            "#,
        ).unwrap();

        s.metta_calculus(1000000000000000);

        let mut output = vec![];
        s.dump_all_sexpr(&mut output).unwrap();
        assert_eq!(String::from_utf8(output).unwrap(), "(foo 1)\n(foo 2)\n(foo 3)\n(tag constant)\n");

        let expected = crate::expr!(s, "[2] tag constant");
        let expected = unsafe { expected.span().as_ref().unwrap() };
        let paths: Vec<Vec<u8>> = s.btm.iter().map(|(p, _)| p.to_vec()).collect();
        assert!(paths.iter().any(|p| p == expected));
        assert!(!paths.iter().any(|p| p.starts_with(expected) && p.len() > expected.len()));
    }

    #[test]
    fn reduction_sinks_keep_variable_template_paths_root_relative() {
        for sink in [
            "(count (tag $q) $ (cux $x))",
            "(hash (tag $q) $ (cux $x))",
            "(and (tag $q) $ (cux $x))",
            "(sum (tag $q) $ $x)",
            "(fmin (tag $q) $ $x)",
        ] {
            let mut s = Space::new();
            let input = format!(
                "(foo 1) (foo 2) (foo 3)\n(exec 0 (, (foo $x)) (O {sink}))"
            );
            s.add_all_sexpr(input.as_bytes()).unwrap();
            s.metta_calculus(1000000000000000);

            let expected = crate::expr!(s, "[2] tag $");
            let expected = unsafe { expected.span().as_ref().unwrap() };
            let paths: Vec<Vec<u8>> = s.btm.iter().map(|(p, _)| p.to_vec()).collect();
            assert!(paths.iter().any(|p| p == expected), "sink {sink} output {paths:?}");
            assert!(!paths.iter().any(|p| p.starts_with(expected) && p.len() > expected.len()),
                    "sink {sink} output {paths:?}");
        }

        for sink in [
            "(count (tag $q) $ (cux $x))",
            "(hash (tag $q) $ (cux $x))",
            "(and (tag $q) $ (cux $x))",
            "(sum (tag $q) $ $x)",
            "(fmin (tag $q) $ $x)",
        ] {
            let mut s = Space::new();
            let sink = sink.replace("(tag $q)", "(tag constant)");
            let input = format!(
                "(foo 1) (foo 2) (foo 3)\n(exec 0 (, (foo $x)) (O {sink}))"
            );
            s.add_all_sexpr(input.as_bytes()).unwrap();
            s.metta_calculus(1000000000000000);

            let expected = crate::expr!(s, "[2] tag constant");
            let expected = unsafe { expected.span().as_ref().unwrap() };
            let paths: Vec<Vec<u8>> = s.btm.iter().map(|(p, _)| p.to_vec()).collect();
            assert!(paths.iter().any(|p| p == expected), "sink {sink} output {paths:?}");
            assert!(!paths.iter().any(|p| p.starts_with(expected) && p.len() > expected.len()),
                    "sink {sink} output {paths:?}");
        }
    }
}

#[cfg(all(test, feature = "interning"))]
mod interning_tests {
    use super::space::Space;

    fn dump(s: &Space) -> Vec<u8> {
        let mut output = vec![];
        s.dump_all_sexpr(&mut output).unwrap();
        output
    }

    fn sorted_lines(text: &[u8]) -> Vec<&str> {
        let mut lines: Vec<&str> = std::str::from_utf8(text).unwrap().lines().collect();
        lines.sort();
        lines
    }

    #[test]
    fn symbols_of_any_length_round_trip() {
        let mut s = Space::new();
        let mut input = String::new();
        for n in [1, 8, 9, 62, 63, 64, 65, 126, 127, 128, 5000, 100_000] {
            let x = "x".repeat(n - 1);
            // two symbols that differ in the last byte only
            input += &format!("(sym {n} {x}a)\n(sym {n} {x}b)\n");
        }
        input += &format!("(quoted \"{}\")\n", "é (;$ ".repeat(40));
        s.add_all_sexpr(input.as_bytes()).unwrap();
        assert_eq!(s.btm.val_count(), 25);
        assert_eq!(sorted_lines(&dump(&s)), sorted_lines(input.as_bytes()));

        let mut output = vec![];
        s.dump_sexpr(crate::expr!(s, "[3] sym 100000 $"), crate::expr!(s, "[2] got _1"), &mut output);
        let x = "x".repeat(99_999);
        assert_eq!(String::from_utf8(output).unwrap(), format!("(got {x}a)\n(got {x}b)\n"));

        let mut buf = vec![0u8; 4096];
        let (e, _) = s.parse_sexpr(format!("(f {x}a short)").as_bytes(), buf.as_mut_ptr()).unwrap();
        assert_eq!(crate::sexpr!(s, e), format!("(f {x}a short)"));

        s.remove_all_sexpr(input.as_bytes()).unwrap();
        assert!(s.btm.is_empty());
    }

    #[test]
    fn programs_run_over_long_symbols() {
        let mut s = Space::new();
        let (k, l) = ("k".repeat(63), "l".repeat(64));
        let q = format!("\"{}\"", "long text ".repeat(20));
        s.add_all_sexpr(format!(r#"
(name 1 {k}) (name 2 {l}) (name 3 {q}) (name 4 short)
(says {k} a) (says {l} b) (says {q} c) (says short d) (says {l}l e)
(exec 0 (, (name $i $n) (says $n $w)) (, (said $i $n $w)))
(exec 1 (, (says {l} $w)) (, (constant $w)))
(exec 2 (, (says $n $w)) (O (count (speakers $c) $c $n)))
(exec 3 (, (name 4 $n)) (O (pure (reversed $r) $r (reverse_symbol $n))))
(exec 4 (, (name 2 $n)) (O (- (name 2 $n)) (+ (was $n))))
        "#).as_bytes()).unwrap();
        s.metta_calculus(1000);
        let output = dump(&s);
        let expected = format!("(name 1 {k})\n(name 3 {q})\n(name 4 short)\n(was {l})\n(constant b)\n(speakers 5)\n(reversed trohs)\n\
            (says {k} a)\n(says {l} b)\n(says {q} c)\n(says short d)\n(says {l}l e)\n\
            (said 1 {k} a)\n(said 2 {l} b)\n(said 3 {q} c)\n(said 4 short d)\n");
        assert_eq!(sorted_lines(&output), sorted_lines(expected.as_bytes()));
    }

    #[test]
    fn binary_symbols_that_look_interned() {
        // Parsed, they are interned themselves and so come back unchanged.
        let mut s = Space::new();
        s.add_all_sexpr(format!("(long {})", "x".repeat(64)).as_bytes()).unwrap();
        let id = s.btm.iter().next().unwrap().0[7..].to_vec();
        assert_eq!((id.len(), id[0]), (9, 0xFF));
        let input = [b"(raw ", &[0xFF; 9][..], b")\n"].concat();
        s.add_all_sexpr(&input).unwrap();
        assert!(dump(&s).windows(input.len()).any(|w| w == input));

        // Computed, they are not in the table and are written as any other binary symbol, whichever bucket they name.
        for bucket in [0x00u8, 0x7f, 0x80, 0xff] {
            let mut s = Space::new();
            let hex = format!("ff4141{bucket:02x}4141414141");
            s.add_all_sexpr(format!("(exec 0 (, ) (O (pure (raw $x) $x (decode_hex {hex}))))").as_bytes()).unwrap();
            s.metta_calculus(1);
            assert_eq!(dump(&s), [b"(raw ", &[0xFF, 0x41, 0x41, bucket, 0x41, 0x41, 0x41, 0x41, 0x41][..], b")\n"].concat());
        }
    }

    #[test]
    fn long_symbols_load_and_back_up() {
        let long = "z".repeat(100_000);
        let mut s = Space::new();
        s.load_json(format!(r#"{{"key": "{long}", "{long}k": [1, "short"]}}"#).as_bytes()).unwrap();
        s.load_csv(format!("a,{long}\n").as_bytes(), crate::expr!(s, "[3] $ $ $"), crate::expr!(s, "[4] csv _1 _2 _3"), b',').unwrap();
        let output = dump(&s);
        assert_eq!(sorted_lines(&output),
            sorted_lines(format!("(key {long})\n({long}k (0 1))\n({long}k (1 short))\n(csv 0 a {long})\n").as_bytes()));

        let dir = tempfile::tempdir().unwrap();
        s.backup_symbols(dir.path().join("symbols")).unwrap();
        s.backup_paths(dir.path().join("space.paths")).unwrap();
        s.backup_tree(dir.path().join("space.act")).unwrap();
        for act in [false, true] {
            let mut restored = Space::new();
            restored.restore_symbols(dir.path().join("symbols")).unwrap();
            if act { restored.restore_tree(dir.path().join("space.act")).unwrap(); }
            else { restored.restore_paths(dir.path().join("space.paths")).unwrap(); }
            assert_eq!(dump(&restored), output);

            // parsed again, a symbol gets the id it has in the restored data
            restored.add_all_sexpr(format!("(exec 0 (, (key {long}) ({long}k (0 $x))) (, (joined $x)))").as_bytes()).unwrap();
            restored.metta_calculus(1);
            assert!(sorted_lines(&dump(&restored)).contains(&"(joined 1)"));
        }
    }
}
