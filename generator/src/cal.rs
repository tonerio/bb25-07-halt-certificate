//! Calendar and scalar arithmetic. Must agree with `SevenSpliceSpec.lean`,
//! `SevenCalTheory.lean`, `SevenCalExec.lean` and `SevenCalBridge.lean`.

use crate::bigint::{Lo4, Ring3, BASE, POW3};

pub const TERM_CUT: u64 = 162_377_096_645;
pub const K_ACTIVE: usize = 64; // columns 0..64 (max regular depth observed = 61)
pub const P6: u64 = 1_458;      // 2 * 3^6
pub const P12: u64 = 1_062_882; // 2 * 3^12
pub const P21: u64 = 20_920_706_406; // 2 * 3^21

#[derive(Clone, Debug)]
pub struct EventRow {
    pub cut: u64,
    pub pre: Vec<(u64, u8)>,
    pub post: Vec<(u64, u8)>,
}

pub fn parse_events(src: &str) -> Result<Vec<EventRow>, String> {
    let mut out = Vec::new();
    let mut prev = 0u64;
    for (line_no, line) in src.lines().enumerate() {
        let mut it = line.split_whitespace();
        if it.next() != Some("@") {
            return Err(format!("line {}: missing @", line_no + 1));
        }
        let cut: u64 = it
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| format!("line {}: bad cut", line_no + 1))?;
        if !(prev < cut && cut <= TERM_CUT) {
            return Err(format!("line {}: bad cut order {cut}", line_no + 1));
        }
        prev = cut;
        let pre = parse_bank(&mut it, line_no + 1)?;
        let post = parse_bank(&mut it, line_no + 1)?;
        if it.next().is_some() {
            return Err(format!("line {}: trailing fields", line_no + 1));
        }
        out.push(EventRow { cut, pre, post });
    }
    if out.len() != 96 || out[0].cut != 401 || prev != TERM_CUT {
        return Err(format!("unexpected event file: count={}, last={prev}", out.len()));
    }
    Ok(out)
}

fn parse_bank<'a>(
    it: &mut impl Iterator<Item = &'a str>,
    line_no: usize,
) -> Result<Vec<(u64, u8)>, String> {
    let len: usize = it
        .next()
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| format!("line {line_no}: bad len"))?;
    let mut rows = Vec::with_capacity(len);
    for _ in 0..len {
        let g: u64 = it
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| format!("line {line_no}: bad gap"))?;
        let t: u8 = it
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| format!("line {line_no}: bad trit"))?;
        rows.push((g, t));
    }
    Ok(rows)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Column {
    pub far: u64,
    pub w: Ring3,
}

impl Column {
    #[inline]
    pub fn grow(self) -> Self {
        Self {
            far: self.far + 1,
            w: self.w.double(),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Bank {
    pub a: Ring3,
    pub root: Column,
    pub cols: Vec<Column>,
}

impl Bank {
    /// Exact match to `SevenSpliceSpec.lean` `Bank.ofRows`.
    pub fn from_rows(rows: &[(u64, u8)]) -> Self {
        let n = rows.len();
        let mut far = vec![0u64; n];
        let mut running = 0u64;
        for i in (0..n).rev() {
            far[i] = running;
            running += rows[i].0;
        }
        let root_far = running;
        let mut cols = Vec::with_capacity(n);
        let mut u = Ring3::ZERO;
        for i in 0..n {
            // w = (3^i * 2^far[i]) % MOD3
            let w = Ring3::pow2(far[i]).mul_pow3(i);
            let x = rows[i].1 as u64;
            if x != 0 {
                u = u.add(w.mul_small(x));
            }
            cols.push(Column { far: far[i], w });
        }
        let root_w = Ring3::pow2(root_far);
        let a = u.add(root_w);
        Self {
            a,
            root: Column { far: root_far, w: root_w },
            cols,
        }
    }

    pub fn active_prefix(&self, k: usize) -> Self {
        Self {
            a: self.a,
            root: self.root,
            cols: self.cols[..k].to_vec(),
        }
    }

    pub fn matches(&self, other: &Bank) -> bool {
        self.root == other.root
            && self.cols == other.cols
            && self.a.equiv_mod_pow3(other.a, self.cols.len())
    }

    /// Single scalar regular step on `self` (works identically on active prefix `cols.len() == K_ACTIVE`).
    /// Returns the stopping column depth `i`.
    pub fn scalar_step(&mut self) -> Result<usize, String> {
        let z0 = self.a.lo4();
        let mut acc = self.a.add(self.root.w.mul_small(8));
        let (acc_out, depth) = scan_cols_mut(0, self.root.far + 1, 0, z0, acc, &mut self.cols)?;
        acc = acc_out;
        self.a = acc;
        self.root = self.root.grow().grow();
        Ok(depth)
    }
}

/// Exact match to `SevenSpliceSpec.lean` `scanCols` (starting at `d = 3^start_depth`).
#[inline]
pub fn scan_cols_mut(
    start_depth: usize,
    mut edge: u64,
    mut paid: u64,
    mut z: Lo4,
    mut acc: Ring3,
    cols: &mut [Column],
) -> Result<(Ring3, usize), String> {
    for (idx, c) in cols.iter_mut().enumerate() {
        let depth = start_depth + idx;
        if depth >= 72 {
            return Err(format!("scanCols hit depth >= 72 at {depth}"));
        }
        if edge < c.far + paid {
            return Err(format!("scanCols edge underflow at depth {depth}: edge={edge} < far+paid={}", c.far + paid));
        }
        // Check `z % 3^(depth+1)` against `c.w % 3^(depth+1)`, `0`, and `(2*c.w) % 3^(depth+1)`.
        // Since `z % 3^depth == 0` and `c.w % 3^depth == 0`, we verify both zero-mod-3^depth AND trit `depth`.
        debug_assert!(z.is_zero_mod_pow3(depth));
        let zt = z.trit(depth);
        let cw_lo = c.w.lo4();
        let wt = cw_lo.trit(depth);
        if zt == wt {
            *c = c.grow();
            return Ok((acc, depth));
        } else if zt == 0 {
            acc = acc.add(c.w.mul_small(4));
            let next_edge = c.far;
            *c = c.grow();
            edge = next_edge;
            paid = 0;
        } else if zt == (2 * wt) % 3 && c.far + paid < edge {
            let sub = Ring3::ZERO.sub(c.w).double(); // 2 * (MOD3 - c.w) mod MOD3
            z = z.add(sub.lo4());
            acc = acc.add(sub);
            edge = c.far;
            paid = 1;
        } else {
            return Err(format!("scanCols failure at depth {depth}: zt={zt}, wt={wt}, edge={edge}, far={}, paid={paid}", c.far));
        }
    }
    Err(format!("scanCols exhausted {} active columns starting at {start_depth}", cols.len()))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Op {
    pub c: Ring3,
    pub f: Ring3,
    pub e: u64,
}

impl Op {
    pub const ID: Self = Self {
        c: Ring3::ZERO,
        f: Ring3::ONE,
        e: 0,
    };

    pub fn root() -> Self {
        Self {
            c: Ring3::from_u64(8),
            f: Ring3::from_u64(4),
            e: 2,
        }
    }

    #[inline]
    pub fn seq(self, rhs: Self) -> Self {
        Self {
            c: self.c.add(self.f.mul(rhs.c)),
            f: self.f.mul(rhs.f),
            e: self.e + rhs.e,
        }
    }

    #[inline]
    pub fn pass(self, y: u64) -> Self {
        match y {
            0 => Self {
                c: self.c.add(self.f.mul_small(4)),
                f: self.f.double(),
                e: self.e + 1,
            },
            1 => Self {
                c: self.c,
                f: self.f.double(),
                e: self.e + 1,
            },
            _ => Self {
                c: self.c.sub(self.f.double()),
                f: self.f,
                e: self.e,
            },
        }
    }

    pub fn rep(self, mut n: u64) -> Self {
        let mut acc = Self::ID;
        let mut base = self;
        while n > 0 {
            if n & 1 == 1 {
                acc = base.seq(acc);
            }
            n >>= 1;
            if n > 0 {
                base = base.seq(base);
            }
        }
        acc
    }
}

pub fn id_ops(n: usize) -> Vec<Op> {
    vec![Op::ID; n]
}

pub fn zip_seq(a: &[Op], b: &[Op]) -> Vec<Op> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b.iter()).map(|(&x, &y)| x.seq(y)).collect()
}

pub fn zip_rep(n: u64, ops: &[Op]) -> Vec<Op> {
    ops.iter().map(|&o| o.rep(n)).collect()
}

pub fn sh_pow(cyc: &[Op], d: usize) -> Vec<Op> {
    match d {
        0 => id_ops(cyc.len()),
        1 => cyc.to_vec(),
        _ => zip_seq(cyc, cyc),
    }
}

pub fn shift_col(c: Column, op: Op, delta: u64) -> Column {
    let shift = Ring3::pow2(delta);
    Column {
        far: c.far + op.e + delta,
        w: c.w.mul(op.f).mul(shift),
    }
}

pub fn sum_ops(base_cols: &[Column], ops: &[Op]) -> Ring3 {
    assert_eq!(base_cols.len(), ops.len());
    let mut acc = Ring3::ZERO;
    for (c, o) in base_cols.iter().zip(ops.iter()) {
        acc = acc.add(o.c.mul(c.w));
    }
    acc
}

pub fn mk_bank_active(
    base_a: Ring3,
    base_cols: &[Column],
    ops: &[Op],
    delta: u64,
    res: Ring3,
    active: &[Column],
) -> Bank {
    let shift = Ring3::pow2(delta);
    let a = res.add(base_a.add(sum_ops(base_cols, ops)).mul(shift));
    let root = shift_col(base_cols[0], ops[0], delta);
    let mut cols = Vec::with_capacity(base_cols.len() - 1 + active.len());
    for i in 1..base_cols.len() {
        cols.push(shift_col(base_cols[i], ops[i], delta));
    }
    cols.extend_from_slice(active);
    Bank { a, root, cols }
}

pub fn edge_base(depth: usize, base_cols: &[Column]) -> u64 {
    base_cols.last().unwrap().far + if depth == 0 { 1 } else { 0 }
}

#[derive(Clone, Debug)]
pub struct Hit {
    pub edge: u64,
    pub bor: u64,
    pub taps: Vec<Lo4>,
}

pub fn h0_hits() -> Vec<Hit> {
    vec![
        Hit { edge: 0, bor: 0, taps: vec![Lo4::ZERO] },
        Hit { edge: 2, bor: 0, taps: vec![Lo4::from_u64(8)] },
    ]
}

/// Fast single-branch build; agrees with `kBuildTree` and `buildSpec`.
/// Uses `Lo4` precomputed `(q_const, aff_w)` so it runs at >100M ops/sec in Rust.
pub fn build_hits(
    depth: usize,
    base_a: Ring3,
    base_cols: &[Column],
    c_d: Column,
    aff: &[Op],
    m_in: Op,
    hits: &[Hit],
) -> Result<(Op, Vec<Hit>), String> {
    assert_eq!(base_cols.len(), depth + 1);
    assert_eq!(aff.len(), depth + 1);
    assert!(depth < 24);
    let edge_off = edge_base(depth, base_cols) + aff.last().unwrap().e;
    let q_const = base_a.add(sum_ops(base_cols, aff)).lo4();
    let aff_w: Vec<Lo4> = base_cols
        .iter()
        .zip(aff.iter())
        .map(|(c, o)| o.f.mul(c.w).lo4())
        .collect();
    let cw_lo = c_d.w.lo4();
    let limb_idx = depth / 18;
    let pos_idx = depth % 18;

    let mut m = m_in;
    let mut out = Vec::with_capacity((hits.len() * 2) / 3 + 16);

    // For depth < 18 only limb 0 is needed (a single u128 accumulator mod BASE).
    // For 18 <= depth < 24 limbs 0 and 1 are needed (mod BASE^2 = 3^36).
    let b128 = BASE as u128;
    for h in hits {
        if edge_off + h.edge < c_d.far + m.e + 2 {
            return Err(format!("thin column at depth {depth}"));
        }
        let digit_mod3: u64 = if depth < 18 {
            let mut s0 = q_const.0[0] as u128 + (m.c.0[0] as u128) * (cw_lo.0[0] as u128);
            for k in 0..=depth {
                s0 += (h.taps[k].0[0] as u128) * (aff_w[k].0[0] as u128);
            }
            let r0 = (s0 % b128) as u64;
            if r0 % POW3[depth] != 0 {
                return Err(format!("divisibility failed at depth {depth}"));
            }
            (r0 / POW3[depth]) % 3
        } else {
            let mut s0 = q_const.0[0] as u128 + (m.c.0[0] as u128) * (cw_lo.0[0] as u128);
            let mut s1 = q_const.0[1] as u128
                + (m.c.0[0] as u128) * (cw_lo.0[1] as u128)
                + (m.c.0[1] as u128) * (cw_lo.0[0] as u128);
            for k in 0..=depth {
                let tk = h.taps[k].0;
                let wk = aff_w[k].0;
                s0 += (tk[0] as u128) * (wk[0] as u128);
                s1 += (tk[0] as u128) * (wk[1] as u128) + (tk[1] as u128) * (wk[0] as u128);
            }
            let r0 = (s0 % b128) as u64;
            let r1 = ((s1 + s0 / b128) % b128) as u64;
            if r0 != 0 || r1 % POW3[pos_idx] != 0 {
                return Err(format!("divisibility failed at depth {depth}: r0={r0} r1={r1}"));
            }
            debug_assert_eq!(limb_idx, 1);
            (r1 / POW3[pos_idx]) % 3
        };
        let par = 1 + ((c_d.far + m.e) & 1);
        let y = (digit_mod3 * par) % 3;
        if y != 1 {
            let td = if y == 0 {
                m.c.lo4()
            } else {
                m.c.sub(m.f.double()).lo4()
            };
            let mut taps = Vec::with_capacity(depth + 2);
            taps.extend_from_slice(&h.taps);
            taps.push(td);
            out.push(Hit {
                edge: m.e,
                bor: y / 2,
                taps,
            });
        }
        m = m.pass(y);
    }
    Ok((m, out))
}

/// Exact match to `kMatTree` / `materializeHit`.
pub fn mat_hits(aff: &[Op], hits: &[Hit]) -> Vec<Hit> {
    let e_shift = aff.last().unwrap().e;
    let aff_lo: Vec<(Lo4, Lo4)> = aff.iter().map(|o| (o.c.lo4(), o.f.lo4())).collect();
    hits.iter()
        .map(|h| {
            let taps = h
                .taps
                .iter()
                .zip(aff_lo.iter())
                .map(|(&t, &(oc, of))| t.mul_add(of, oc))
                .collect();
            Hit {
                edge: h.edge + e_shift,
                bor: h.bor,
                taps,
            }
        })
        .collect()
}

/// Exact match to `runScanTree` / `scanHitsSpec`.
pub fn scan_hits(
    depth: usize,
    base_a: Ring3,
    base_cols: &[Column],
    aff: &[Op],
    delta: u64,
    mut res: Ring3,
    active: &mut [Column],
    hits: &[Hit],
) -> Result<(Ring3, usize), String> {
    assert_eq!(base_cols.len(), depth + 1);
    assert_eq!(aff.len(), depth + 1);
    let edge_off = edge_base(depth, base_cols) + aff.last().unwrap().e + delta;
    let shift = Ring3::pow2(delta);
    let q_const = base_a.add(sum_ops(base_cols, aff)).mul(shift).lo4();
    let aff_w: Vec<Lo4> = base_cols
        .iter()
        .zip(aff.iter())
        .map(|(c, o)| o.f.mul(c.w).mul(shift).lo4())
        .collect();
    let mut max_d = depth;
    let b128 = BASE as u128;

    for h in hits {
        let rl = res.lo4();
        let mut s0 = rl.0[0] as u128 + q_const.0[0] as u128;
        let mut s1 = rl.0[1] as u128 + q_const.0[1] as u128;
        let mut s2 = rl.0[2] as u128 + q_const.0[2] as u128;
        let mut s3 = rl.0[3] as u128 + q_const.0[3] as u128;
        for k in 0..=depth {
            let t = h.taps[k].0;
            let w = aff_w[k].0;
            s0 += (t[0] as u128) * (w[0] as u128);
            s1 += (t[0] as u128) * (w[1] as u128) + (t[1] as u128) * (w[0] as u128);
            s2 += (t[0] as u128) * (w[2] as u128)
                + (t[1] as u128) * (w[1] as u128)
                + (t[2] as u128) * (w[0] as u128);
            s3 += (t[0] as u128) * (w[3] as u128)
                + (t[1] as u128) * (w[2] as u128)
                + (t[2] as u128) * (w[1] as u128)
                + (t[3] as u128) * (w[0] as u128);
        }
        let l0 = (s0 % b128) as u64;
        let c1 = s0 / b128;
        let s1 = s1 + c1;
        let l1 = (s1 % b128) as u64;
        let c2 = s1 / b128;
        let s2 = s2 + c2;
        let l2 = (s2 % b128) as u64;
        let c3 = s2 / b128;
        let s3 = s3 + c3;
        let l3 = (s3 % b128) as u64;
        let z = Lo4([l0, l1, l2, l3]);

        let (res_next, d_stop) = scan_cols_mut(depth, edge_off + h.edge, h.bor, z, res, active)?;
        res = res_next;
        if d_stop > max_d {
            max_d = d_stop;
        }
    }
    Ok((res, max_d))
}

/// Build levels `0..=target_depth` (materialized at every level, used for `D = 12`).
pub struct BuiltLevels {
    pub base_a: Ring3,
    pub base_cols: Vec<Column>, // length target_depth + 1
    pub cycs: Vec<Vec<Op>>,     // cycs[d] has length d + 1
    pub hits: Vec<Vec<Hit>>,    // hits[d] has taps of length d + 1
    pub step_ms: Vec<(Op, Op, Op)>, // step_ms[d] = (m1, m2, m3) lifting d -> d + 1
}

pub fn build_levels_materialized(base: &Bank, target_depth: usize) -> Result<BuiltLevels, String> {
    let base_a = base.a;
    let mut base_cols = Vec::with_capacity(target_depth + 1);
    base_cols.push(base.root);
    for i in 0..target_depth {
        base_cols.push(base.cols[i]);
    }
    let mut cycs: Vec<Vec<Op>> = Vec::with_capacity(target_depth + 1);
    let mut hits: Vec<Vec<Hit>> = Vec::with_capacity(target_depth + 1);
    let mut step_ms: Vec<(Op, Op, Op)> = Vec::with_capacity(target_depth);

    cycs.push(vec![Op::root().seq(Op::root())]);
    hits.push(h0_hits());

    for d in 0..target_depth {
        let cyc = &cycs[d];
        let sh1 = cyc.clone();
        let sh2 = zip_seq(cyc, cyc);
        let c_d = base_cols[d + 1];
        let bc_d = &base_cols[..=d];

        let (m1, r0) = build_hits(d, base_a, bc_d, c_d, &id_ops(d + 1), Op::ID, &hits[d])?;
        let (m2, r1) = build_hits(d, base_a, bc_d, c_d, &sh1, m1, &hits[d])?;
        let (m3, r2) = build_hits(d, base_a, bc_d, c_d, &sh2, m2, &hits[d])?;

        let mut aff1 = sh1;
        aff1.push(Op::ID);
        let mut aff2 = sh2;
        aff2.push(Op::ID);

        let mut next_hits = r0;
        next_hits.extend(mat_hits(&aff1, &r1));
        next_hits.extend(mat_hits(&aff2, &r2));

        let mut next_cyc = zip_seq(cyc, &zip_seq(cyc, cyc));
        next_cyc.push(m3);

        // Check ShiftOK(d+1) here as well.
        verify_shift_ok(d + 1, &base_cols[..=(d + 1)], &next_cyc)?;

        step_ms.push((m1, m2, m3));
        cycs.push(next_cyc);
        hits.push(next_hits);
    }

    Ok(BuiltLevels {
        base_a,
        base_cols,
        cycs,
        hits,
        step_ms,
    })
}

pub fn verify_shift_ok(depth: usize, base_cols: &[Column], pref: &[Op]) -> Result<(), String> {
    if pref.len() != depth + 1 || base_cols.len() != depth + 1 {
        return Err(format!("ShiftOK len mismatch at depth {depth}"));
    }
    let s = sum_ops(base_cols, pref);
    if !s.is_zero_mod_pow3(depth) {
        return Err(format!("ShiftOK sumOps != 0 mod 3^{depth}"));
    }
    for k in 0..=depth {
        if pref[k].f != Ring3::pow2(pref[k].e) {
            return Err(format!("ShiftOK f != 2^e at depth {depth} col {k}"));
        }
        if !pref[k].f.mul(base_cols[k].w).equiv_mod_pow3(base_cols[k].w, depth) {
            return Err(format!("ShiftOK fixedMod failed at depth {depth} col {k}"));
        }
        if k > 0 && pref[k].e > pref[k - 1].e {
            return Err(format!("ShiftOK monotoneE failed at depth {depth} col {k}"));
        }
    }
    Ok(())
}

/// Compute `delta` and verify alignment of a bank `b` at `elapsed` cuts after `base` (at depth `d`, given `ops_at` of length `d+1`).
pub fn align_bank(
    base_a: Ring3,
    base_cols: &[Column],
    ops_at: &[Op],
    b: &Bank,
) -> Result<(u64, Ring3), String> {
    let expected_far0 = base_cols[0].far + ops_at[0].e;
    if b.root.far < expected_far0 {
        return Err(format!("align_bank: far0 {} < expected {}", b.root.far, expected_far0));
    }
    let delta = b.root.far - expected_far0;
    let shift = Ring3::pow2(delta);
    for k in 0..base_cols.len() {
        let sc = shift_col(base_cols[k], ops_at[k], delta);
        let got = if k == 0 { b.root } else { b.cols[k - 1] };
        if sc != got {
            return Err(format!("align_bank: col {k} mismatch (got far={}, exp far={})", got.far, sc.far));
        }
    }
    let pred_a = base_a.add(sum_ops(base_cols, ops_at)).mul(shift);
    let res = b.a.sub(pred_a);
    let depth = base_cols.len() - 1;
    if !res.is_zero_mod_pow3(depth) {
        return Err(format!("align_bank: res not divisible by 3^{depth}"));
    }
    Ok((delta, res))
}

/// One step in a boundary climb/descent or Tier-1 interval.
#[derive(Clone, Debug)]
pub enum BoundStep {
    Scalar {
        n: u64,
        b_in: Bank,
        b_out: Bank,
    },
    Cal {
        depth: usize, // 6..=12
        q: u64,
        delta: u64,
        res_in: Ring3,
        res_out: Ring3,
        active_in: Vec<Column>,
        active_out: Vec<Column>,
        b_in: Bank,
        b_out: Bank,
    },
}

/// Plan and execute a climb/descent interval `[elapsed_l, elapsed_r)` relative to `start_cut`,
/// stopping at full `P12` windows (if `defer_p12 == true`, those are returned as `(w_start, w_end)`
/// and executed via a callback or returned to caller).
pub fn run_boundary_segment(
    levels: &BuiltLevels,
    delta: u64,
    elapsed_start: u64,
    elapsed_end: u64,
    mut cur_bank: Bank, // active prefix K_ACTIVE
    allow_p12: bool,
) -> Result<(Vec<BoundStep>, Bank, usize), String> {
    let mut steps = Vec::new();
    let mut cur = elapsed_start;
    let mut max_d = 0usize;

    let run_scalar_chunked = |n_total: u64, cur_b: &mut Bank, steps: &mut Vec<BoundStep>, max_d: &mut usize| -> Result<(), String> {
        let mut rem = n_total;
        while rem > 0 {
            let chunk = rem.min(4_000);
            let b_in = cur_b.clone();
            for _ in 0..chunk {
                let d = cur_b.scalar_step()?;
                if d > *max_d { *max_d = d; }
            }
            let b_out = cur_b.clone();
            steps.push(BoundStep::Scalar { n: chunk, b_in, b_out });
            rem -= chunk;
        }
        Ok(())
    };

    if elapsed_end - cur <= 2_000 {
        run_scalar_chunked(elapsed_end - cur, &mut cur_bank, &mut steps, &mut max_d)?;
        return Ok((steps, cur_bank, max_d));
    }

    // 1. Advance to next P6 boundary
    let rem6 = cur % P6;
    if rem6 != 0 {
        let lead = (P6 - rem6).min(elapsed_end - cur);
        run_scalar_chunked(lead, &mut cur_bank, &mut steps, &mut max_d)?;
        cur += lead;
    }

    // Helper for a single H_d step at `q = cur / P_d`
    let run_cal = |d: usize, cur_t: u64, cur_b: &mut Bank, steps: &mut Vec<BoundStep>, max_d: &mut usize| -> Result<(), String> {
        let p_d = 2u64 * 3u64.pow(d as u32);
        assert_eq!(cur_t % p_d, 0);
        let q = cur_t / p_d;
        let pref = zip_rep(q, &levels.cycs[d]);
        let bc = &levels.base_cols[..=d];
        let (del, res_in) = align_bank(levels.base_a, bc, &pref, cur_b)?;
        assert_eq!(del, delta);
        let active_in = cur_b.cols[d..].to_vec();
        let mut active_work = active_in.clone();
        let (res_out, dm) = scan_hits(d, levels.base_a, bc, &pref, delta, res_in, &mut active_work, &levels.hits[d])?;
        if dm > *max_d { *max_d = dm; }
        let ops_out = zip_seq(&pref, &levels.cycs[d]);
        let b_in = cur_b.clone();
        let b_out = mk_bank_active(levels.base_a, bc, &ops_out, delta, res_out, &active_work);
        assert_eq!(b_in, mk_bank_active(levels.base_a, bc, &pref, delta, res_in, &active_in));
        steps.push(BoundStep::Cal {
            depth: d,
            q,
            delta,
            res_in,
            res_out,
            active_in,
            active_out: active_work,
            b_in,
            b_out: b_out.clone(),
        });
        *cur_b = b_out;
        Ok(())
    };

    // 2. Climb j = 6..=11
    let mut reached_p12 = true;
    for d in 6..=11usize {
        let p_d = 2u64 * 3u64.pow(d as u32);
        let p_next = 3 * p_d;
        while cur % p_next != 0 && cur + p_d <= elapsed_end {
            run_cal(d, cur, &mut cur_bank, &mut steps, &mut max_d)?;
            cur += p_d;
        }
        if cur % p_next != 0 {
            reached_p12 = false;
            break;
        }
    }

    // 3. Full P12 periods (only with `allow_p12`, i.e. in Tier 1).
    if reached_p12 && allow_p12 {
        while cur + P12 <= elapsed_end {
            run_cal(12, cur, &mut cur_bank, &mut steps, &mut max_d)?;
            cur += P12;
        }
    }

    // 4. Descend j = 11 down to 6
    for d in (6..=11usize).rev() {
        let p_d = 2u64 * 3u64.pow(d as u32);
        while cur + p_d <= elapsed_end {
            run_cal(d, cur, &mut cur_bank, &mut steps, &mut max_d)?;
            cur += p_d;
        }
    }

    // 5. Trailing scalar steps (< P6)
    if cur < elapsed_end {
        run_scalar_chunked(elapsed_end - cur, &mut cur_bank, &mut steps, &mut max_d)?;
        cur = elapsed_end;
    }
    assert_eq!(cur, elapsed_end);
    Ok((steps, cur_bank, max_d))
}
