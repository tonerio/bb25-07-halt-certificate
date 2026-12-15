//! Emits the Tier 0/1/2 and top-level certificate modules.
//! The output uses no sorry, native_decide, axioms or set_option.

use crate::bigint::{Ring3, StridePows};
use crate::cal::{
    Bank, BoundStep, BuiltLevels, Column, EventRow, Hit, Op, K_ACTIVE, P12,
};
use crate::module::{intervals, ModuleBuf};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;

pub const LEAF_CHUNK: usize = 16;

pub fn fmt_col(c: Column) -> String {
    format!("⟨{}, {}⟩", c.far, c.w.to_dec_string())
}

pub fn fmt_cols(cs: &[Column]) -> String {
    let mut s = String::from("[");
    for (i, c) in cs.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&fmt_col(*c));
    }
    s.push(']');
    s
}

pub fn fmt_bank(b: &Bank) -> String {
    format!(
        "⟨{}, {}, {}⟩",
        b.a.to_dec_string(),
        fmt_col(b.root),
        fmt_cols(&b.cols)
    )
}

pub fn fmt_op(o: Op) -> String {
    format!(
        "Op.mk {} {} {}",
        o.c.to_dec_string(),
        o.f.to_dec_string(),
        o.e
    )
}

pub fn fmt_ops(os: &[Op]) -> String {
    let mut s = String::from("[");
    for (i, o) in os.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&fmt_op(*o));
    }
    s.push(']');
    s
}

/// Emit a flat `Vec<Hit>` as a balanced `HTree` with leaf size at most `LEAF_CHUNK` (16).
pub fn write_htree<W: Write>(
    w: &mut W,
    hits: &[Hit],
    sp: &StridePows,
    indent: usize,
) -> std::io::Result<()> {
    if hits.is_empty() {
        write!(w, "HTree.empty")?;
        return Ok(());
    }
    if hits.len() <= LEAF_CHUNK {
        write!(w, "HTree.leaf (")?;
        for h in hits {
            let t_dec = sp.pack_taps(&h.taps);
            write!(w, "HList.cons {} {} {} (", h.edge, h.bor, t_dec)?;
        }
        write!(w, "HList.nil")?;
        for _ in hits {
            write!(w, ")")?;
        }
        write!(w, ")")?;
        return Ok(());
    }
    // Split at a chunk-aligned midpoint to keep the tree balanced.
    let n_chunks = (hits.len() + LEAF_CHUNK - 1) / LEAF_CHUNK;
    let left_chunks = n_chunks / 2;
    let mid = left_chunks * LEAF_CHUNK;
    let pad = " ".repeat(indent);
    writeln!(w, "HTree.node")?;
    write!(w, "{pad}  (")?;
    write_htree(w, &hits[..mid], sp, indent + 2)?;
    writeln!(w, ")")?;
    write!(w, "{pad}  (")?;
    write_htree(w, &hits[mid..], sp, indent + 2)?;
    write!(w, ")")?;
    Ok(())
}

/// Emit `def {name} : HTree := ...`, splitting trees with more than 512 hits into the subtrees
/// `{name}_p0`, `{name}_p1`, ... so that elaboration stays below the default `maxRecDepth`
/// (no `set_option` is needed). The subtrees are public: an exposed definition may not refer
/// to a `private` one.
pub fn write_htree_def<W: Write>(
    w: &mut W,
    name: &str,
    hits: &[Hit],
    sp: &StridePows,
) -> std::io::Result<()> {
    const SUB_MAX: usize = 512;
    if hits.len() <= SUB_MAX {
        writeln!(w, "noncomputable def {name} : HTree :=")?;
        write!(w, "  ")?;
        write_htree(w, hits, sp, 2)?;
        writeln!(w, "\n")?;
        return Ok(());
    }
    let mut part_names = Vec::new();
    for (pi, chunk) in hits.chunks(SUB_MAX).enumerate() {
        let pname = format!("{name}_p{pi}");
        writeln!(w, "noncomputable def {pname} : HTree :=")?;
        write!(w, "  ")?;
        write_htree(w, chunk, sp, 2)?;
        writeln!(w)?;
        part_names.push(pname);
    }
    fn join_names(names: &[String]) -> String {
        if names.len() == 1 {
            return names[0].clone();
        }
        let mid = names.len() / 2;
        format!("HTree.node ({}) ({})", join_names(&names[..mid]), join_names(&names[mid..]))
    }
    writeln!(w, "noncomputable def {name} : HTree := {}\n", join_names(&part_names))?;
    Ok(())
}

/// Emit Tier 0 (intervals 0..29) into the four files `Tier0_Scalar0` through `Tier0_Scalar3`.
pub fn emit_tier0(
    out_dir: &Path,
    events: &[EventRow],
    tier0_steps: &[(usize, Vec<BoundStep>)], // (k, scalar chunks)
) -> std::io::Result<()> {
    let groups: [&[usize]; 4] = [
        &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
        &[24, 25],
        &[26, 27],
        &[28],
    ];
    let step_map: BTreeMap<usize, &Vec<BoundStep>> =
        tier0_steps.iter().map(|(k, v)| (*k, v)).collect();

    for (gi, ks) in groups.iter().enumerate() {
        let mut w = ModuleBuf::new();
        writeln!(w, "import SevenCalBridge")?;
        writeln!(w, "namespace Seven.ShardedCal")?;
        writeln!(w, "open Seven Seven.Counter Seven.Calendar\n")?;

        for &k in *ks {
            let steps = step_map[&k];
            let n_total = events[k + 1].cut - (events[k].cut + 1);
            if steps.len() == 1 {
                // A single direct `checkScalarActive_lifts`.
                writeln!(
                    w,
                    "theorem regular_interval_{k} : Lifts event{k}_post event{k1}_pre :=\n  checkScalarActive_lifts (fuel := 16) (n := {n_total}) (K := {K_ACTIVE}) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n",
                    k = k,
                    k1 = k + 1,
                    n_total = n_total,
                    K_ACTIVE = K_ACTIVE
                )?;
            } else {
                // Multi-chunk `checkScalarBridge` chained with `ScalarSteps.trans`
                for (si, st) in steps.iter().enumerate() {
                    if let BoundStep::Scalar { n, b_in, b_out } = st {
                        if si == 0 {
                            writeln!(w, "private noncomputable def t0_{k}_b0 : Bank := {}", fmt_bank(b_in))?;
                        }
                        writeln!(w, "private noncomputable def t0_{k}_b{} : Bank := {}", si + 1, fmt_bank(b_out))?;
                        writeln!(
                            w,
                            "private theorem t0_{k}_s{si} : checkScalarBridge 16 {n} t0_{k}_b{si} t0_{k}_b{} = true := by decide +kernel",
                            si + 1
                        )?;
                    }
                }
                writeln!(
                    w,
                    "theorem regular_interval_{k} : Lifts event{k}_post event{k1}_pre :=\n  closeInterval_active (K := {K_ACTIVE}) (fun inert _ => by",
                    k = k,
                    k1 = k + 1
                )?;
                writeln!(w, "    have h0 := checkScalarBridge_sound t0_{k}_s0 inert")?;
                for si in 1..steps.len() {
                    writeln!(
                        w,
                        "    have h{si} := h{prev}.trans (checkScalarBridge_sound t0_{k}_s{si} inert)",
                        si = si,
                        prev = si - 1
                    )?;
                }
                writeln!(
                    w,
                    "    exact h{}) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n",
                    steps.len() - 1
                )?;
            }
        }
        writeln!(w, "end Seven.ShardedCal")?;
        w.finish(
            out_dir,
            &format!("Tier0_Scalar{gi}"),
            &format!(
                "Tier 0, {}. Each `regular_interval_k` is checked by stepping the active columns of the \
                 bank through the interval, in one step (`checkScalarActive_lifts`) or in chunks of at \
                 most 4000 cuts (`checkScalarBridge`); the checks are evaluated by `decide +kernel`.",
                intervals(ks)
            ),
        )?;
    }
    Ok(())
}

/// Emit `Tier1_H12` or `Tier2_H12` (calendar levels 0 through 12: the hit trees `H0` to `H12`
/// and the cycle operators `cyc0` to `cyc12`).
pub fn emit_h12_file(
    out_dir: &Path,
    mod_name: &str,
    prefix: &str, // "T1" or "T2"
    levels: &BuiltLevels,
    sp: &StridePows,
) -> std::io::Result<()> {
    let mut w = ModuleBuf::new();
    writeln!(w, "import SevenCalBridge")?;
    writeln!(w, "namespace Seven.ShardedCal")?;
    writeln!(w, "open Seven Seven.Counter Seven.Calendar\n")?;

    writeln!(w, "noncomputable def {prefix}_baseA : Nat := {}", levels.base_a.to_dec_string())?;
    for i in 0..levels.base_cols.len() {
        writeln!(w, "noncomputable def {prefix}_col{i} : Column := {}", fmt_col(levels.base_cols[i]))?;
    }
    writeln!(w)?;
    for d in 0..=12usize {
        let cols_ref: Vec<String> = (0..=d).map(|i| format!("{prefix}_col{i}")).collect();
        writeln!(w, "noncomputable def {prefix}_bc{d} : List Column := [{}]", cols_ref.join(", "))?;
        writeln!(
            w,
            "theorem {prefix}_bw{d} : BaseWf {d} {prefix}_bc{d} := checkBaseWf_sound (by decide +kernel)"
        )?;
        if d > 0 {
            writeln!(
                w,
                "theorem {prefix}_cwf{dm1} : ColWf (3 ^ {dm1}) {prefix}_col{d} := checkColWf_sound (by decide +kernel)",
                dm1 = d - 1
            )?;
        }
    }
    writeln!(w)?;
    for d in 0..=12usize {
        writeln!(w, "noncomputable def {prefix}_cyc{d} : List Op := {}", fmt_ops(&levels.cycs[d]))?;
        writeln!(
            w,
            "theorem {prefix}_sh{d} : ShiftOK {d} {prefix}_bc{d} {prefix}_cyc{d} := checkShiftOK_sound (by decide +kernel)"
        )?;
    }
    writeln!(w)?;
    writeln!(w, "noncomputable def {prefix}_H0 : HTree := H0Tree")?;
    writeln!(w, "theorem {prefix}_H0_v : {prefix}_H0.valid 1 := H0Tree_valid")?;
    writeln!(
        w,
        "theorem {prefix}_H0_tr : TraceOK 0 {prefix}_baseA {prefix}_bc0 (idOps 1) (idOps 1) {prefix}_cyc0 2 ({prefix}_H0.toSpec 1) := H0Tree_trace {prefix}_baseA {prefix}_col0\n"
    )?;

    let mut period = 2u64;
    for d in 0..12usize {
        let d1 = d + 1;
        let next_period = 3 * period;
        let (m1, m2, m3) = levels.step_ms[d];
        write_htree_def(&mut w, &format!("{prefix}_H{d1}"), &levels.hits[d1], sp)?;
        writeln!(w, "private noncomputable def {prefix}_m{d1}_1 : Op := {}", fmt_op(m1))?;
        writeln!(w, "private noncomputable def {prefix}_m{d1}_2 : Op := {}", fmt_op(m2))?;
        writeln!(w, "private noncomputable def {prefix}_m{d1}_3 : Op := {}", fmt_op(m3))?;
        writeln!(
            w,
            "private theorem {prefix}_step{d1}_chk : checkLevelStep {d} {prefix}_baseA {prefix}_bc{d} {prefix}_col{d1} {prefix}_cyc{d} {prefix}_m{d1}_1 {prefix}_m{d1}_2 {prefix}_m{d1}_3 {prefix}_H{d} {prefix}_H{d1} = true := by decide +kernel"
        )?;
        writeln!(
            w,
            "private theorem {prefix}_step{d1}_raw : {prefix}_m{d1}_3.wf ∧ {prefix}_H{d1}.valid {d2} ∧ TraceOK {d1} {prefix}_baseA ({prefix}_bc{d} ++ [{prefix}_col{d1}]) (idOps {d2}) (idOps {d2}) (zipSeq {prefix}_cyc{d} (zipSeq {prefix}_cyc{d} {prefix}_cyc{d}) ++ [{prefix}_m{d1}_3]) {next_period} ({prefix}_H{d1}.toSpec {d2}) :=\n  checkLevelStep_sound (by decide) {prefix}_bw{d} {prefix}_cwf{d} {prefix}_sh{d} {prefix}_H{d}_v {prefix}_H{d}_tr {prefix}_step{d1}_chk",
            d2 = d1 + 1
        )?;
        writeln!(w, "theorem {prefix}_H{d1}_v : {prefix}_H{d1}.valid {} := {prefix}_step{d1}_raw.2.1", d1 + 1)?;
        writeln!(
            w,
            "private theorem {prefix}_cyc{d1}_eq : zipSeq {prefix}_cyc{d} (zipSeq {prefix}_cyc{d} {prefix}_cyc{d}) ++ [{prefix}_m{d1}_3] = {prefix}_cyc{d1} := opsBeqFast_eq (by decide +kernel)"
        )?;
        writeln!(
            w,
            "theorem {prefix}_H{d1}_tr : TraceOK {d1} {prefix}_baseA {prefix}_bc{d1} (idOps {}) (idOps {}) {prefix}_cyc{d1} {next_period} ({prefix}_H{d1}.toSpec {}) := {prefix}_step{d1}_raw.2.2.reops rfl {prefix}_cyc{d1}_eq\n",
            d1 + 1,
            d1 + 1,
            d1 + 1
        )?;
        period = next_period;
    }

    writeln!(w, "end Seven.ShardedCal")?;
    let tier = if prefix == "T1" { 1 } else { 2 };
    w.finish(
        out_dir,
        mod_name,
        &format!(
            "Tier {tier}, calendar levels 0 through 12. Defines the base columns, the cycle operators \
             `{prefix}_cyc0` to `{prefix}_cyc12` and the hit trees `{prefix}_H0` to `{prefix}_H12`, and \
             checks every level step with `checkLevelStep` (`decide +kernel`)."
        ),
    )
}

/// Emit a sequence of `BoundStep`s as defs and theorems that end in `{tag}_steps`, and return the
/// number of steps.
pub fn write_bound_steps<W: Write>(
    w: &mut W,
    tag: &str,
    h12_prefix: &str, // "T1" or "T2"
    steps: &[BoundStep],
) -> std::io::Result<usize> {
    assert!(!steps.is_empty());
    // Emit the checkpoint banks `b0` to `bN`.
    for (si, st) in steps.iter().enumerate() {
        let (b_in, b_out) = match st {
            BoundStep::Scalar { b_in, b_out, .. } => (b_in, b_out),
            BoundStep::Cal { b_in, b_out, .. } => (b_in, b_out),
        };
        if si == 0 {
            writeln!(w, "noncomputable def {tag}_b0 : Bank := {}", fmt_bank(b_in))?;
        }
        writeln!(w, "noncomputable def {tag}_b{} : Bank := {}", si + 1, fmt_bank(b_out))?;
        match st {
            BoundStep::Scalar { n, .. } => {
                writeln!(
                    w,
                    "private theorem {tag}_chk{si} : checkScalarBridge 16 {n} {tag}_b{si} {tag}_b{} = true := by decide +kernel",
                    si + 1
                )?;
            }
            BoundStep::Cal {
                depth,
                q,
                delta,
                res_in,
                res_out,
                active_in,
                active_out,
                ..
            } => {
                let k_bits = 64 - q.leading_zeros().min(63) + 1;
                let k_bits = k_bits.max(1);
                writeln!(w, "private noncomputable def {tag}_ai{si} : List Column := {}", fmt_cols(active_in))?;
                writeln!(w, "private noncomputable def {tag}_ao{si} : List Column := {}", fmt_cols(active_out))?;
                writeln!(
                    w,
                    "private theorem {tag}_chk{si} : checkCalStep {depth} {h12_prefix}_baseA {h12_prefix}_bc{depth} {h12_prefix}_cyc{depth} {k_bits} {q} {delta} {} {} {tag}_ai{si} {tag}_ao{si} {h12_prefix}_H{depth} {tag}_b{si} {tag}_b{} = true := by decide +kernel",
                    res_in.to_dec_string(),
                    res_out.to_dec_string(),
                    si + 1
                )?;
                writeln!(
                    w,
                    "private theorem {tag}_dwf{si} : checkDeepWf (3 ^ {depth}) {tag}_ai{si} = true := by decide +kernel"
                )?;
                writeln!(
                    w,
                    "private theorem {tag}_rm{si} : Nat.beq (Nat.mod {} (3 ^ {depth})) 0 = true := by decide +kernel",
                    res_in.to_dec_string()
                )?;
            }
        }
    }
    let total_steps: u64 = steps
        .iter()
        .map(|s| match s {
            BoundStep::Scalar { n, .. } => *n,
            BoundStep::Cal { depth, .. } => 2u64 * 3u64.pow(*depth as u32),
        })
        .sum();
    let has_cal = steps.iter().any(|s| matches!(s, BoundStep::Cal { .. }));
    let hi_arg = if has_cal { "hi" } else { "_hi" };
    writeln!(
        w,
        "theorem {tag}_steps (inert : List Column) ({hi_arg} : DeepWf {K_ACTIVE} inert) : ScalarSteps {total_steps} ⟨{tag}_b0.a, {tag}_b0.root, {tag}_b0.cols ++ inert⟩ ⟨{tag}_b{n}.a, {tag}_b{n}.root, {tag}_b{n}.cols ++ inert⟩ := by",
        n = steps.len()
    )?;
    for (si, st) in steps.iter().enumerate() {
        let step_expr = match st {
            BoundStep::Scalar { .. } => format!("checkScalarBridge_sound {tag}_chk{si} inert"),
            BoundStep::Cal { depth, .. } => format!(
                "checkCalStep_sound (by decide) {h12_prefix}_bw{depth} {h12_prefix}_sh{depth} (by decide) {h12_prefix}_H{depth}_v {h12_prefix}_H{depth}_tr {tag}_dwf{si} {tag}_rm{si} {tag}_chk{si} inert hi"
            ),
        };
        if si == 0 {
            writeln!(w, "  have h0 := {step_expr}")?;
        } else {
            writeln!(w, "  have h{si} := h{}.trans ({step_expr})", si - 1)?;
        }
    }
    writeln!(w, "  exact h{}\n", steps.len() - 1)?;
    Ok(steps.len())
}

/// Emit Tier 1 (intervals 29..54) into the four files `Tier1_Int0` through `Tier1_Int3`.
pub fn emit_tier1_intervals(
    out_dir: &Path,
    tier1_plans: &[(usize, Vec<BoundStep>)],
) -> std::io::Result<()> {
    let groups: [&[usize]; 4] = [
        &[29, 30, 31, 32, 33, 34, 35],
        &[36, 37, 38, 39, 40, 41],
        &[42, 43, 44, 45, 46, 47],
        &[48, 49, 50, 51, 52, 53],
    ];
    let map: BTreeMap<usize, &Vec<BoundStep>> =
        tier1_plans.iter().map(|(k, v)| (*k, v)).collect();

    for (gi, ks) in groups.iter().enumerate() {
        let mut w = ModuleBuf::new();
        writeln!(w, "import Tier1_H12")?;
        writeln!(w, "namespace Seven.ShardedCal")?;
        writeln!(w, "open Seven Seven.Counter Seven.Calendar\n")?;

        for &k in *ks {
            let steps = map[&k];
            let tag = format!("t1_{k}");
            write_bound_steps(&mut w, &tag, "T1", steps)?;
            writeln!(
                w,
                "theorem regular_interval_{k} : Lifts event{k}_post event{k1}_pre :=\n  closeInterval_active (K := {K_ACTIVE}) {tag}_steps (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n",
                k = k,
                k1 = k + 1
            )?;
        }
        writeln!(w, "end Seven.ShardedCal")?;
        w.finish(
            out_dir,
            &format!("Tier1_Int{gi}"),
            &format!(
                "Tier 1, {}. Each `regular_interval_k` is assembled from boundary steps over the levels \
                 of `Tier1_H12` (`t1_k_steps`).",
                intervals(ks)
            ),
        )?;
    }
    Ok(())
}

/// Data for Tier 2 levels 13 through 21.
#[allow(dead_code)]
pub struct Tier2Meta {
    pub base_a: Ring3,
    pub base_cols: Vec<Column>, // len 22: the root and cols 0..21
    pub cycs: Vec<Vec<Op>>,     // cycs[0..=21]
    pub pref21: Vec<Vec<Op>>,   // pref21[b] = zipRep b cyc21 for b in 0..8
    pub m13: Vec<(Op, Op)>,     // len 3
    pub m14: Vec<(Op, Op)>,     // len 9
    pub m15: Vec<(Op, Op)>,     // len 27
    pub m16: Vec<(Op, Op)>,     // len 81
    pub m17: Vec<(Op, Op)>,     // len 243
    pub m18: Vec<(Op, Op)>,     // len 729
    pub m19: Vec<(Op, Op)>,     // len 2187
    pub m20: Vec<(Op, Op)>,     // len 6561
    pub m21: Vec<(Op, Op)>,     // len 19683
    pub aff15: Vec<Vec<Op>>,    // len 27, each len 16
    pub in15: Vec<Vec<Op>>,     // len 27, each len 16
    pub out15: Vec<Vec<Op>>,    // len 27, each len 16
    pub in19: Vec<Vec<Op>>,     // len 2187 (idx19 = 729*d19 + 243*d18 + 81*d17 + 27*d16 + c), each len 20
    pub out19: Vec<Vec<Op>>,    // len 2187, each len 20
}

/// Emit `Tier2_Common` (columns and cycles of levels 13 through 21, the prefixes `pref21_0` to
/// `pref21_7`, and the BaseWf, ColWf and ShiftOK proofs).
pub fn emit_tier2_common(out_dir: &Path, meta: &Tier2Meta) -> std::io::Result<()> {
    let mut w = ModuleBuf::new();
    writeln!(w, "import Tier2_H12")?;
    writeln!(w, "namespace Seven.ShardedCal")?;
    writeln!(w, "open Seven Seven.Counter Seven.Calendar\n")?;

    for i in 13..=21usize {
        writeln!(w, "noncomputable def T2_col{i} : Column := {}", fmt_col(meta.base_cols[i]))?;
        writeln!(
            w,
            "theorem T2_cwf{im1} : ColWf (3 ^ {im1}) T2_col{i} := checkColWf_sound (by decide +kernel)",
            im1 = i - 1
        )?;
    }
    writeln!(w)?;
    for d in 13..=21usize {
        let dm1 = d - 1;
        writeln!(w, "noncomputable def T2_bc{d} : List Column := T2_bc{dm1} ++ [T2_col{d}]")?;
        writeln!(
            w,
            "theorem T2_bw{d} : BaseWf {d} T2_bc{d} := T2_bw{dm1}.append T2_cwf{dm1}"
        )?;
    }
    writeln!(w)?;
    for d in 13..=21usize {
        writeln!(w, "noncomputable def T2_cyc{d} : List Op := {}", fmt_ops(&meta.cycs[d]))?;
        writeln!(
            w,
            "theorem T2_sh{d} : ShiftOK {d} T2_bc{d} T2_cyc{d} := checkShiftOK_sound (by decide +kernel)"
        )?;
    }
    writeln!(w)?;
    for b in 0..meta.pref21.len() {
        writeln!(w, "noncomputable def T2_pref21_{b} : List Op := {}", fmt_ops(&meta.pref21[b]))?;
        writeln!(
            w,
            "theorem T2_pref21_{b}_sh : ShiftOK 21 T2_bc21 T2_pref21_{b} := checkShiftOK_sound (by decide +kernel)"
        )?;
    }
    writeln!(w, "\nend Seven.ShardedCal")?;
    w.finish(
        out_dir,
        "Tier2_Common",
        &format!(
            "Tier 2, calendar levels 13 through 21. Defines the columns, the base-column lists and the \
             cycle operators of these levels and the prefixes `T2_pref21_0` to `T2_pref21_{}`, each \
             with its `ShiftOK` proof.",
            meta.pref21.len() - 1
        ),
    )
}

/// Emit `Tier2_H15_00` through `Tier2_H15_26` (27 shards, each certifying `T2_H15_c` via
/// `checkLift3`).
pub fn emit_tier2_h15(
    out_dir: &Path,
    meta: &Tier2Meta,
    h15: &[Vec<Hit>],
    sp: &StridePows,
) -> std::io::Result<()> {
    assert_eq!(h15.len(), 27);
    for c in 0..27usize {
        let d13 = c % 3;
        let d14 = (c / 3) % 3;
        let d15 = c / 9;
        let (m13i, m13o) = meta.m13[d13];
        let (m14i, m14o) = meta.m14[3 * d14 + d13];
        let (m15i, m15o) = meta.m15[c];

        let mut w = ModuleBuf::new();
        writeln!(w, "import Tier2_Common")?;
        writeln!(w, "namespace Seven.ShardedCal")?;
        writeln!(w, "open Seven Seven.Counter Seven.Calendar\n")?;

        write_htree_def(&mut w, &format!("T2_H15_{c:02}"), &h15[c], sp)?;

        writeln!(w, "noncomputable def T2_m13i_{c:02} : Op := {}", fmt_op(m13i))?;
        writeln!(w, "noncomputable def T2_m13o_{c:02} : Op := {}", fmt_op(m13o))?;
        writeln!(w, "noncomputable def T2_m14i_{c:02} : Op := {}", fmt_op(m14i))?;
        writeln!(w, "noncomputable def T2_m14o_{c:02} : Op := {}", fmt_op(m14o))?;
        writeln!(w, "noncomputable def T2_m15i_{c:02} : Op := {}", fmt_op(m15i))?;
        writeln!(w, "noncomputable def T2_m15o_{c:02} : Op := {}", fmt_op(m15o))?;

        writeln!(w, "noncomputable def T2_aff15_{c:02} : List Op := {}", fmt_ops(&meta.aff15[c]))?;
        writeln!(w, "noncomputable def T2_in15_{c:02} : List Op := {}", fmt_ops(&meta.in15[c]))?;
        writeln!(w, "noncomputable def T2_out15_{c:02} : List Op := {}", fmt_ops(&meta.out15[c]))?;
        writeln!(
            w,
            "private theorem T2_aff15_{c:02}_eq : zipSeq (shPow T2_cyc14 {d15}) (zipSeq (shPow T2_cyc13 {d14}) (zipSeq (shPow T2_cyc12 {d13}) (idOps 13) ++ [Op.id]) ++ [Op.id]) ++ [Op.id] = T2_aff15_{c:02} := opsBeqFast_eq (by decide +kernel)"
        )?;
        writeln!(
            w,
            "private theorem T2_in15_{c:02}_eq : zipSeq (shPow T2_cyc14 {d15}) (zipSeq (shPow T2_cyc13 {d14}) (zipSeq (shPow T2_cyc12 {d13}) (idOps 13) ++ [T2_m13i_{c:02}]) ++ [T2_m14i_{c:02}]) ++ [T2_m15i_{c:02}] = T2_in15_{c:02} := opsBeqFast_eq (by decide +kernel)"
        )?;
        writeln!(
            w,
            "private theorem T2_out15_{c:02}_eq : zipSeq (shPow T2_cyc14 {d15}) (zipSeq (shPow T2_cyc13 {d14}) (zipSeq (shPow T2_cyc12 {d13}) T2_cyc12 ++ [T2_m13o_{c:02}]) ++ [T2_m14o_{c:02}]) ++ [T2_m15o_{c:02}] = T2_out15_{c:02} := opsBeqFast_eq (by decide +kernel)"
        )?;
        writeln!(
            w,
            "private theorem T2_H15_{c:02}_chk : checkLift3 12 T2_baseA T2_bc12 T2_col13 T2_col14 T2_col15 T2_cyc12 T2_cyc13 T2_cyc14 (idOps 13) {d13} {d14} {d15} T2_m13i_{c:02} T2_m13o_{c:02} T2_m14i_{c:02} T2_m14o_{c:02} T2_m15i_{c:02} T2_m15o_{c:02} T2_H12 T2_H15_{c:02} = true := by decide +kernel"
        )?;
        writeln!(
            w,
            "theorem T2_H15_{c:02}_raw : T2_H15_{c:02}.valid 16 ∧ T2_aff15_{c:02}.length = 16 ∧ (∀ p ∈ T2_aff15_{c:02}, p.wf) ∧ T2_in15_{c:02}.length = 16 ∧ (∀ p ∈ T2_in15_{c:02}, p.wf) ∧ T2_out15_{c:02}.length = 16 ∧ (∀ p ∈ T2_out15_{c:02}, p.wf) ∧ TraceOK 15 T2_baseA T2_bc15 T2_aff15_{c:02} T2_in15_{c:02} T2_out15_{c:02} {P12} (T2_H15_{c:02}.toSpec 16) := by\n  have h := checkLift3_sound (by decide) T2_bw12 T2_cwf12 T2_cwf13 T2_cwf14 T2_sh12 T2_sh13 T2_sh14 (idOps_length 13) (idOps_wf 13) (idOps_length 13) (idOps_wf 13) T2_sh12.1 T2_sh12.2.1 (Op.checkWf_sound (p := T2_m13i_{c:02}) (by decide +kernel)) (Op.checkWf_sound (p := T2_m14i_{c:02}) (by decide +kernel)) (Op.checkWf_sound (p := T2_m15i_{c:02}) (by decide +kernel)) T2_H12_v T2_H12_tr T2_H15_{c:02}_chk\n  dsimp only at h\n  rw [T2_aff15_{c:02}_eq, T2_in15_{c:02}_eq, T2_out15_{c:02}_eq] at h\n  exact h"
        )?;

        writeln!(w, "\nend Seven.ShardedCal")?;
        w.finish(
            out_dir,
            &format!("Tier2_H15_{c:02}"),
            &format!(
                "Tier 2, calendar level 15, branch c = {c} (digits {d13}, {d14}, {d15}). Defines the hit \
                 tree `T2_H15_{c:02}` and the operators of levels 13 to 15 for this branch, and checks \
                 them with `checkLift3`."
            ),
        )?;
    }
    Ok(())
}

/// One scan job over a full `P12` window, recorded during Tier 2.
#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct P12Job {
    pub interval_k: usize,
    pub b: usize,
    pub d21: usize,
    pub d20: usize,
    pub g: usize,
    pub c: usize,
    pub delta: u64,
    pub res_in: Ring3,
    pub res_out: Ring3,
    pub active_in: Vec<Column>,
    pub active_out: Vec<Column>,
    pub bank_in: Bank,
    pub bank_out: Bank,
}

/// One exported contiguous `c_lo..=c_hi` span produced by `Tier2_Work_{g}`.
#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct ExportedSpan {
    pub interval_k: usize,
    pub b: usize,
    pub d21: usize,
    pub d20: usize,
    pub g: usize,
    pub c_lo: usize,
    pub c_hi: usize,
    pub span_id: usize, // index within Tier2_Work_g
    pub total_cuts: u64,
    pub bank_in: Bank,
    pub bank_out: Bank,
}

/// Emit `Tier2_Work_{g:02}` for one `g ∈ 0..81`, returning all exported spans from that shard.
pub fn emit_tier2_work_shard(
    out_dir: &Path,
    meta: &Tier2Meta,
    g: usize,
    jobs_for_g: &[P12Job],
) -> std::io::Result<Vec<ExportedSpan>> {
    let d16 = g % 3;
    let d17 = (g / 3) % 3;
    let d18 = (g / 9) % 3;
    let d19 = g / 27;

    let mut w = ModuleBuf::new();

    // Import only the `Tier2_H15_c` with `c ∈ 0..27` that have at least one job in this shard.
    let mut jobs_by_c: Vec<Vec<&P12Job>> = vec![Vec::new(); 27];
    for j in jobs_for_g {
        jobs_by_c[j.c].push(j);
    }
    for c in 0..27usize {
        if !jobs_by_c[c].is_empty() {
            writeln!(w, "import Tier2_H15_{c:02}")?;
        }
    }
    if jobs_for_g.is_empty() {
        writeln!(w, "import Tier2_Common")?;
    }
    writeln!(w, "namespace Seven.ShardedCal")?;
    writeln!(w, "open Seven Seven.Counter Seven.Calendar\n")?;

    // Group jobs by (b, d21, d20, interval_k) into contiguous runs in `c`, so that the (res, act)
    // defs can be shared.
    let mut by_key: BTreeMap<(usize, usize, usize, usize), Vec<&P12Job>> = BTreeMap::new();
    for j in jobs_for_g {
        by_key
            .entry((j.b, j.d21, j.d20, j.interval_k))
            .or_default()
            .push(j);
    }

    // Build contiguous spans and map `(b, d21, d20, c) -> (span_id, pos_in_span)`.
    let mut spans: Vec<(ExportedSpan, Vec<&P12Job>)> = Vec::new();
    let mut job_loc: BTreeMap<(usize, usize, usize, usize), (usize, usize)> = BTreeMap::new();

    for ((b, d21, d20, interval_k), mut list) in by_key {
        list.sort_by_key(|j| j.c);
        let mut start = 0;
        while start < list.len() {
            let mut end = start;
            while end + 1 < list.len() && list[end + 1].c == list[end].c + 1 {
                end += 1;
            }
            let slice = list[start..=end].to_vec();
            let span_id = spans.len();
            for (pos, j) in slice.iter().enumerate() {
                job_loc.insert((b, d21, d20, j.c), (span_id, pos));
            }
            let c_lo = slice[0].c;
            let c_hi = slice.last().unwrap().c;
            let exp = ExportedSpan {
                interval_k,
                b,
                d21,
                d20,
                g,
                c_lo,
                c_hi,
                span_id,
                total_cuts: (slice.len() as u64) * P12,
                bank_in: slice[0].bank_in.clone(),
                bank_out: slice.last().unwrap().bank_out.clone(),
            };
            spans.push((exp, slice));
            start = end + 1;
        }
    }

    // 1. Emit the shared checkpoint `(res, act)` defs of every span (len + 1 points per span, no
    //    duplication).
    for (exp, slice) in &spans {
        let sid = exp.span_id;
        for (pos, j) in slice.iter().enumerate() {
            if pos == 0 {
                writeln!(w, "private noncomputable def w{g:02}_r{sid}_0 : Nat := {}", j.res_in.to_dec_string())?;
                writeln!(w, "private noncomputable def w{g:02}_a{sid}_0 : List Column := {}", fmt_cols(&j.active_in))?;
            }
            writeln!(w, "private noncomputable def w{g:02}_r{sid}_{} : Nat := {}", pos + 1, j.res_out.to_dec_string())?;
            writeln!(w, "private noncomputable def w{g:02}_a{sid}_{} : List Column := {}", pos + 1, fmt_cols(&j.active_out))?;
        }
    }
    writeln!(w)?;

    // 2. For each `c ∈ 0..27` with jobs, emit `w{g:02}_mbs_{c:02}` and the check `w{g:02}_chk_{c:02}`.
    // The index of each `(b, d21, d20, c)` inside `(mbs_idx, leaf_idx, job_idx)` is recorded too.
    let mut job_path: BTreeMap<(usize, usize, usize, usize), (usize, usize, usize)> = BTreeMap::new();

    for c in 0..27usize {
        if jobs_by_c[c].is_empty() {
            continue;
        }
        let idx16 = 27 * d16 + c;
        let idx17 = 81 * d17 + idx16;
        let idx18 = 243 * d18 + idx17;
        let idx19 = 729 * d19 + idx18;
        let (m16i, m16o) = meta.m16[idx16];
        let (m17i, m17o) = meta.m17[idx17];
        let (m18i, m18o) = meta.m18[idx18];
        let (m19i, m19o) = meta.m19[idx19];

        // Organize jobs_by_c[c] by d20 -> d21 -> sorted by b
        let mut mid_list: Vec<(usize, Vec<(usize, Vec<&P12Job>)>)> = Vec::new();
        for d20 in 0..3usize {
            let mut leaves: Vec<(usize, Vec<&P12Job>)> = Vec::new();
            for d21 in 0..3usize {
                let mut js: Vec<&P12Job> = jobs_by_c[c]
                    .iter()
                    .copied()
                    .filter(|j| j.d20 == d20 && j.d21 == d21)
                    .collect();
                js.sort_by_key(|j| j.b);
                if !js.is_empty() {
                    leaves.push((d21, js));
                }
            }
            if !leaves.is_empty() {
                mid_list.push((d20, leaves));
            }
        }

        writeln!(w, "private noncomputable def w{g:02}_mbs_{c:02} : List MidBranch := [")?;
        for (mi, (d20, leaves)) in mid_list.iter().enumerate() {
            let idx20 = 2187 * d20 + idx19;
            let (m20i, m20o) = meta.m20[idx20];
            writeln!(w, "  ⟨{d20}, {}, {}, [", fmt_op(m20i), fmt_op(m20o))?;
            for (li, (d21, js)) in leaves.iter().enumerate() {
                let idx21 = 6561 * d21 + idx20;
                let (m21i, m21o) = meta.m21[idx21];
                writeln!(w, "    ⟨{d21}, {}, {}, [", fmt_op(m21i), fmt_op(m21o))?;
                for (ji, j) in js.iter().enumerate() {
                    let (sid, pos) = job_loc[&(j.b, *d21, *d20, c)];
                    job_path.insert((j.b, *d21, *d20, c), (mi, li, ji));
                    let comma = if ji + 1 < js.len() { "," } else { "" };
                    writeln!(
                        w,
                        "      ⟨T2_pref21_{}, {}, w{g:02}_r{sid}_{pos}, w{g:02}_r{sid}_{p1}, w{g:02}_a{sid}_{pos}, w{g:02}_a{sid}_{p1}⟩{comma}",
                        j.b,
                        j.delta,
                        p1 = pos + 1
                    )?;
                }
                let comma = if li + 1 < leaves.len() { "," } else { "" };
                writeln!(w, "    ]⟩{comma}")?;
            }
            let comma = if mi + 1 < mid_list.len() { "," } else { "" };
            writeln!(w, "  ]⟩{comma}")?;
        }
        writeln!(w, "]")?;

        writeln!(w, "private noncomputable def w{g:02}_m16i_{c:02} : Op := {}", fmt_op(m16i))?;
        writeln!(w, "private noncomputable def w{g:02}_m16o_{c:02} : Op := {}", fmt_op(m16o))?;
        writeln!(w, "private noncomputable def w{g:02}_m17i_{c:02} : Op := {}", fmt_op(m17i))?;
        writeln!(w, "private noncomputable def w{g:02}_m17o_{c:02} : Op := {}", fmt_op(m17o))?;
        writeln!(w, "private noncomputable def w{g:02}_m18i_{c:02} : Op := {}", fmt_op(m18i))?;
        writeln!(w, "private noncomputable def w{g:02}_m18o_{c:02} : Op := {}", fmt_op(m18o))?;
        writeln!(w, "private noncomputable def w{g:02}_m19i_{c:02} : Op := {}", fmt_op(m19i))?;
        writeln!(w, "private noncomputable def w{g:02}_m19o_{c:02} : Op := {}", fmt_op(m19o))?;

        writeln!(w, "private noncomputable def w{g:02}_in19_{c:02} : List Op := {}", fmt_ops(&meta.in19[idx19]))?;
        writeln!(w, "private noncomputable def w{g:02}_out19_{c:02} : List Op := {}", fmt_ops(&meta.out19[idx19]))?;
        writeln!(
            w,
            "private theorem w{g:02}_in19_{c:02}_eq : zipSeq (shPow T2_cyc18 {d19}) (zipSeq (shPow T2_cyc17 {d18}) (zipSeq (shPow T2_cyc16 {d17}) (zipSeq (shPow T2_cyc15 {d16}) T2_in15_{c:02} ++ [w{g:02}_m16i_{c:02}]) ++ [w{g:02}_m17i_{c:02}]) ++ [w{g:02}_m18i_{c:02}]) ++ [w{g:02}_m19i_{c:02}] = w{g:02}_in19_{c:02} := opsBeqFast_eq (by decide +kernel)"
        )?;
        writeln!(
            w,
            "private theorem w{g:02}_out19_{c:02}_eq : zipSeq (shPow T2_cyc18 {d19}) (zipSeq (shPow T2_cyc17 {d18}) (zipSeq (shPow T2_cyc16 {d17}) (zipSeq (shPow T2_cyc15 {d16}) T2_out15_{c:02} ++ [w{g:02}_m16o_{c:02}]) ++ [w{g:02}_m17o_{c:02}]) ++ [w{g:02}_m18o_{c:02}]) ++ [w{g:02}_m19o_{c:02}] = w{g:02}_out19_{c:02} := opsBeqFast_eq (by decide +kernel)"
        )?;
        writeln!(
            w,
            "private theorem w{g:02}_chk_{c:02} : checkWork6 15 T2_baseA T2_bc15 T2_col16 T2_col17 T2_col18 T2_col19 T2_col20 T2_col21 T2_cyc15 T2_cyc16 T2_cyc17 T2_cyc18 T2_cyc19 T2_cyc20 T2_aff15_{c:02} {d16} {d17} {d18} {d19} w{g:02}_m16i_{c:02} w{g:02}_m16o_{c:02} w{g:02}_m17i_{c:02} w{g:02}_m17o_{c:02} w{g:02}_m18i_{c:02} w{g:02}_m18o_{c:02} w{g:02}_m19i_{c:02} w{g:02}_m19o_{c:02} T2_H15_{c:02} w{g:02}_mbs_{c:02} = true := by decide +kernel"
        )?;
        writeln!(
            w,
            "private theorem w{g:02}_ok_{c:02} : MidBranchesOK 19 T2_baseA T2_bc19 T2_col20 T2_col21 T2_cyc19 T2_cyc20 w{g:02}_in19_{c:02} w{g:02}_out19_{c:02} {P12} w{g:02}_mbs_{c:02} :=\n  (checkWork6_sound (by decide) T2_bw15 T2_cwf15 T2_cwf16 T2_cwf17 T2_cwf18 T2_cwf19 T2_cwf20 T2_sh15 T2_sh16 T2_sh17 T2_sh18 T2_sh19 T2_sh20 T2_H15_{c:02}_raw.2.1 T2_H15_{c:02}_raw.2.2.1 T2_H15_{c:02}_raw.2.2.2.1 T2_H15_{c:02}_raw.2.2.2.2.1 T2_H15_{c:02}_raw.2.2.2.2.2.1 T2_H15_{c:02}_raw.2.2.2.2.2.2.1 (Op.checkWf_sound (p := w{g:02}_m16i_{c:02}) (by decide +kernel)) (Op.checkWf_sound (p := w{g:02}_m17i_{c:02}) (by decide +kernel)) (Op.checkWf_sound (p := w{g:02}_m18i_{c:02}) (by decide +kernel)) (Op.checkWf_sound (p := w{g:02}_m19i_{c:02}) (by decide +kernel)) T2_H15_{c:02}_raw.1 T2_H15_{c:02}_raw.2.2.2.2.2.2.2 w{g:02}_chk_{c:02}).reops w{g:02}_in19_{c:02}_eq w{g:02}_out19_{c:02}_eq\n"
        )?;
    }

    // 2.5. Emit one shared `opsBeqFast` link theorem per distinct `(d20, d21, c)` instead of one
    //      per link.
    let mut needed_links: BTreeMap<(usize, usize, usize), ()> = BTreeMap::new();
    for (exp, slice) in &spans {
        for pos in 1..slice.len() {
            needed_links.insert((exp.d20, exp.d21, slice[pos - 1].c), ());
        }
    }
    for (&(d20, d21, c_prev), _) in &needed_links {
        let c_next = c_prev + 1;
        let idx19_p = 729 * d19 + 243 * d18 + 81 * d17 + 27 * d16 + c_prev;
        let idx20_p = 2187 * d20 + idx19_p;
        let idx21_p = 6561 * d21 + idx20_p;
        let (_, m20o_p) = meta.m20[idx20_p];
        let (_, m21o_p) = meta.m21[idx21_p];

        let idx19_n = idx19_p + 1;
        let idx20_n = 2187 * d20 + idx19_n;
        let idx21_n = 6561 * d21 + idx20_n;
        let (m20i_n, _) = meta.m20[idx20_n];
        let (m21i_n, _) = meta.m21[idx21_n];

        writeln!(
            w,
            "private theorem w{g:02}_lk_{d20}_{d21}_{c_prev:02} : opsBeqFast (zipSeq (shPow T2_cyc20 {d21}) (zipSeq (shPow T2_cyc19 {d20}) w{g:02}_out19_{c_prev:02} ++ [{m20o}]) ++ [{m21o}]) (zipSeq (shPow T2_cyc20 {d21}) (zipSeq (shPow T2_cyc19 {d20}) w{g:02}_in19_{c_next:02} ++ [{m20i}]) ++ [{m21i}]) = true := by decide +kernel",
            m20o = fmt_op(m20o_p),
            m21o = fmt_op(m21o_p),
            m20i = fmt_op(m20i_n),
            m21i = fmt_op(m21i_n)
        )?;
    }
    writeln!(w)?;

    // 3. Emit `span_{g:02}_{sid}`, which chains `c_lo` to `c_hi` internally.
    for (exp, slice) in &spans {
        let sid = exp.span_id;
        let b = exp.b;
        let d21 = exp.d21;
        let d20 = exp.d20;
        writeln!(w, "noncomputable def span_{g:02}_{sid}_in : Bank := {}", fmt_bank(&exp.bank_in))?;
        writeln!(w, "noncomputable def span_{g:02}_{sid}_out : Bank := {}", fmt_bank(&exp.bank_out))?;
        writeln!(
            w,
            "private theorem span_{g:02}_{sid}_dwf0 : checkDeepWf (3 ^ 21) w{g:02}_a{sid}_0 = true := by decide +kernel"
        )?;
        writeln!(
            w,
            "private theorem span_{g:02}_{sid}_rm0 : Nat.beq (Nat.mod w{g:02}_r{sid}_0 (3 ^ 21)) 0 = true := by decide +kernel"
        )?;
        writeln!(
            w,
            "theorem span_{g:02}_{sid} (inert : List Column) (hi : DeepWf {K_ACTIVE} inert) : ScalarSteps {} ⟨span_{g:02}_{sid}_in.a, span_{g:02}_{sid}_in.root, span_{g:02}_{sid}_in.cols ++ inert⟩ ⟨span_{g:02}_{sid}_out.a, span_{g:02}_{sid}_out.root, span_{g:02}_{sid}_out.cols ++ inert⟩ := by",
            exp.total_cuts
        )?;
        writeln!(
            w,
            "  have hact0 : DeepWf 21 w{g:02}_a{sid}_0 := checkDeepWf_sound 21 _ span_{g:02}_{sid}_dwf0"
        )?;
        writeln!(
            w,
            "  have hres0 : w{g:02}_r{sid}_0 % 3 ^ 21 = 0 := (nat_beq_true _ _).mp span_{g:02}_{sid}_rm0"
        )?;

        for (pos, j) in slice.iter().enumerate() {
            let (mi, li, ji) = job_path[&(b, d21, d20, j.c)];
            let mut m_proj = format!("w{g:02}_ok_{:02}", j.c);
            for _ in 0..mi {
                m_proj.push_str(".2");
            }
            m_proj.push_str(".1 (Op.checkWf_sound (by decide +kernel))");
            let mut l_proj = format!("({m_proj})");
            for _ in 0..li {
                l_proj.push_str(".2");
            }
            l_proj.push_str(".1 (Op.checkWf_sound (by decide +kernel))");
            let mut j_proj = format!("({l_proj})");
            for _ in 0..ji {
                j_proj.push_str(".2");
            }
            j_proj.push_str(".1");

            writeln!(
                w,
                "  have ⟨hres{p1}, hact{p1}, hfn{pos}⟩ := scanJobOK_step ({j_proj}) T2_pref21_{b}_sh hact{pos} hres{pos}",
                p1 = pos + 1
            )?;
            if pos == 0 {
                writeln!(w, "  have hacc0 := hfn0 inert hi")?;
                writeln!(
                    w,
                    "  have hacc0 := scalarSteps_rw_left hacc0 (mkBank_eq_active_len (b := span_{g:02}_{sid}_in) T2_bw21 (by decide +kernel) (by decide +kernel) inert)"
                )?;
            } else {
                writeln!(
                    w,
                    "  have hacc{pos} := scalarSteps_chain_ops hacc{prev} (hfn{pos} inert hi) w{g:02}_lk_{d20}_{d21}_{c_prev:02}",
                    prev = pos - 1,
                    c_prev = slice[pos - 1].c
                )?;
            }
        }
        let last = slice.len() - 1;
        writeln!(
            w,
            "  exact scalarSteps_rw_right hacc{last} (mkBank_eq_active_len (b := span_{g:02}_{sid}_out) T2_bw21 (by decide +kernel) (by decide +kernel) inert)\n"
        )?;
    }

    writeln!(w, "end Seven.ShardedCal")?;
    let n_spans = spans.len();
    let description = if n_spans == 0 {
        format!("Tier 2, work shard g = {g}. This shard has no jobs.")
    } else {
        format!(
            "Tier 2, work shard g = {g} (digits {d16}, {d17}, {d18}, {d19}). Scans the {} full `P12` \
             windows (1,062,882 cuts each) of this shard with `checkWork6` and exports the spans \
             `span_{g:02}_0` to `span_{g:02}_{}`.",
            jobs_for_g.len(),
            n_spans - 1
        )
    };
    w.finish(out_dir, &format!("Tier2_Work_{g:02}"), &description)?;
    Ok(spans.into_iter().map(|(e, _)| e).collect())
}

/// Boundary plan for one Tier 2 interval `k ∈ 54..95`.
pub struct Tier2IntervalPlan {
    pub k: usize,
    pub left_steps: Vec<BoundStep>,
    pub right_steps: Vec<BoundStep>,
    pub spans: Vec<(usize, usize)>, // (g, span_id) in chronological order
}

/// Emit `Tier2_Bound0` through `Tier2_Bound7` (8 shards for the boundaries of all Tier 2
/// intervals).
pub fn emit_tier2_bounds(
    out_dir: &Path,
    plans: &[Tier2IntervalPlan],
) -> std::io::Result<Vec<(usize, Vec<usize>)>> {
    // Partition the 41 Tier 2 intervals across 8 shards (5 or 6 intervals per shard).
    let mut groups: Vec<Vec<usize>> = vec![Vec::new(); 8];
    for (idx, p) in plans.iter().enumerate() {
        groups[idx % 8].push(p.k);
    }
    let map: BTreeMap<usize, &Tier2IntervalPlan> = plans.iter().map(|p| (p.k, p)).collect();

    for (gi, ks) in groups.iter().enumerate() {
        let mut w = ModuleBuf::new();
        writeln!(w, "import Tier2_Common")?;
        writeln!(w, "namespace Seven.ShardedCal")?;
        writeln!(w, "open Seven Seven.Counter Seven.Calendar\n")?;

        for &k in ks {
            let p = map[&k];
            if !p.left_steps.is_empty() {
                write_bound_steps(&mut w, &format!("t2l_{k}"), "T2", &p.left_steps)?;
            }
            if !p.right_steps.is_empty() {
                write_bound_steps(&mut w, &format!("t2r_{k}"), "T2", &p.right_steps)?;
            }
        }
        writeln!(w, "end Seven.ShardedCal")?;
        w.finish(
            out_dir,
            &format!("Tier2_Bound{gi}"),
            &format!(
                "Tier 2, boundaries of {}. For each interval, the stretches before the first and after \
                 the last full `P12` window are checked step by step (`t2l_k_steps` and `t2r_k_steps`).",
                intervals(ks)
            ),
        )?;
    }
    Ok(groups.into_iter().enumerate().collect())
}

/// Emit `Tier2_Int0` through `Tier2_Int7`, which assemble the intervals 54..95 from `Tier2_Bound*`
/// and `Tier2_Work_*`.
pub fn emit_tier2_intervals(
    out_dir: &Path,
    plans: &[Tier2IntervalPlan],
    bound_groups: &[(usize, Vec<usize>)],
) -> std::io::Result<()> {
    let map: BTreeMap<usize, &Tier2IntervalPlan> = plans.iter().map(|p| (p.k, p)).collect();

    for (gi, ks) in bound_groups {
        let mut w = ModuleBuf::new();
        writeln!(w, "import Tier2_Bound{gi}")?;
        // Collect distinct work shards `g` referenced by intervals in this group
        let mut gs: Vec<usize> = Vec::new();
        for &k in ks {
            for &(g, _) in &map[&k].spans {
                gs.push(g);
            }
        }
        gs.sort_unstable();
        gs.dedup();
        for g in gs {
            writeln!(w, "import Tier2_Work_{g:02}")?;
        }
        writeln!(w, "namespace Seven.ShardedCal")?;
        writeln!(w, "open Seven Seven.Counter Seven.Calendar\n")?;

        for &k in ks {
            let p = map[&k];
            writeln!(
                w,
                "theorem regular_interval_{k} : Lifts event{k}_post event{k1}_pre :=\n  closeInterval_active (K := {K_ACTIVE}) (fun inert hi => by",
                k = k,
                k1 = k + 1
            )?;
            let mut seg_calls: Vec<String> = Vec::new();
            if !p.left_steps.is_empty() {
                seg_calls.push(format!("t2l_{k}_steps inert hi"));
            }
            for &(g, sid) in &p.spans {
                seg_calls.push(format!("span_{g:02}_{sid} inert hi"));
            }
            if !p.right_steps.is_empty() {
                seg_calls.push(format!("t2r_{k}_steps inert hi"));
            }
            assert!(!seg_calls.is_empty());
            writeln!(w, "    have h0 := {}", seg_calls[0])?;
            for i in 1..seg_calls.len() {
                writeln!(
                    w,
                    "    have h{i} := scalarSteps_chain_bank h{prev} ({call}) (by decide +kernel)",
                    prev = i - 1,
                    call = seg_calls[i]
                )?;
            }
            writeln!(
                w,
                "    exact h{}) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n",
                seg_calls.len() - 1
            )?;
        }
        writeln!(w, "end Seven.ShardedCal")?;
        w.finish(
            out_dir,
            &format!("Tier2_Int{gi}"),
            &format!(
                "Tier 2, {}. Each `regular_interval_k` chains the boundary steps of `Tier2_Bound{gi}` \
                 with the spans exported by the `Tier2_Work_*` modules.",
                intervals(ks)
            ),
        )?;
    }
    Ok(())
}

/// Emit `SevenFullHaltCert`, which combines `regular_interval_0` through `regular_interval_94`
/// with `SevenSplice.splice_halts`.
pub fn emit_master_cert(out_dir: &Path) -> std::io::Result<()> {
    let mut w = ModuleBuf::new();
    writeln!(w, "import SevenSplice")?;
    for i in 0..4 {
        writeln!(w, "import Tier0_Scalar{i}")?;
    }
    for i in 0..4 {
        writeln!(w, "import Tier1_Int{i}")?;
    }
    for i in 0..8 {
        writeln!(w, "import Tier2_Int{i}")?;
    }
    writeln!(w, "\nnamespace Seven")?;
    writeln!(w, "open Seven.ShardedCal\n")?;
    writeln!(w, "theorem all_regular_intervals : regularIntervals :=")?;
    write!(w, "  ")?;
    for k in 0..94 {
        write!(w, "⟨regular_interval_{k}, ")?;
        if (k + 1) % 8 == 0 {
            writeln!(w)?;
            write!(w, "   ")?;
        }
    }
    write!(w, "regular_interval_94")?;
    for _ in 0..94 {
        write!(w, "⟩")?;
    }
    writeln!(w, "\n")?;
    writeln!(
        w,
        "/-- The zipper model of `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) halts from the blank \
         configuration. -/"
    )?;
    writeln!(
        w,
        "theorem bb25_07_blank_halts : Halts sevenTM blankCfg :=\n  splice_halts all_regular_intervals\n"
    )?;
    writeln!(w, "end Seven")?;
    w.finish(
        out_dir,
        "SevenFullHaltCert",
        "The halting certificate. `all_regular_intervals` collects `regular_interval_0` to \
         `regular_interval_94`, and `bb25_07_blank_halts : Halts sevenTM blankCfg` follows from \
         `splice_halts`.",
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bigint::Lo4;

    fn hits(n: usize) -> Vec<Hit> {
        (0..n)
            .map(|i| Hit { edge: i as u64, bor: 0, taps: vec![Lo4::from_u64(i as u64)] })
            .collect()
    }

    fn render(n: usize) -> String {
        let sp = StridePows::new();
        let mut out = Vec::new();
        write_htree_def(&mut out, "H", &hits(n), &sp).unwrap();
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn small_trees_are_one_definition() {
        let s = render(16);
        assert!(s.starts_with("noncomputable def H : HTree :=\n"));
        assert_eq!(s.matches("def ").count(), 1);
        assert!(s.contains("HTree.leaf"));
    }

    #[test]
    fn large_trees_are_split_into_public_subtrees() {
        let s = render(1300);
        assert!(!s.contains("private"));
        for p in ["H_p0", "H_p1", "H_p2"] {
            assert!(s.contains(&format!("noncomputable def {p} : HTree :=")), "missing {p}");
        }
        assert!(!s.contains("H_p3"));
        assert!(s.contains("noncomputable def H : HTree := HTree.node"));
    }

    #[test]
    fn empty_tree() {
        assert!(render(0).contains("HTree.empty"));
    }

    #[test]
    fn lean_syntax_of_columns_and_ops() {
        let c = Column { far: 3, w: Ring3::from_u64(5) };
        assert_eq!(fmt_col(c), "⟨3, 5⟩");
        assert_eq!(fmt_cols(&[c, c]), "[⟨3, 5⟩, ⟨3, 5⟩]");
        assert_eq!(fmt_op(Op::ID), "Op.mk 0 1 0");
        assert_eq!(fmt_ops(&[Op::ID]), "[Op.mk 0 1 0]");
        assert_eq!(fmt_cols(&[]), "[]");
    }

    #[test]
    fn bank_syntax() {
        let b = Bank {
            a: Ring3::from_u64(7),
            root: Column { far: 1, w: Ring3::from_u64(2) },
            cols: vec![Column { far: 0, w: Ring3::from_u64(3) }],
        };
        assert_eq!(fmt_bank(&b), "⟨7, ⟨1, 2⟩, [⟨0, 3⟩]⟩");
    }
}
