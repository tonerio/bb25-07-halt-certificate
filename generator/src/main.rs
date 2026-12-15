//! Writes the generated Lean modules of the BB(2,5) #07 halting certificate.
//! It replays the 162,377,096,149 regular cuts (95 intervals between 96 events)
//! and emits the data that the Lean kernel checks.

mod bigint;
mod cal;
mod emit;
mod module;

use crate::bigint::StridePows;
use crate::cal::{
    align_bank, build_hits, build_levels_materialized, id_ops, mk_bank_active, parse_events,
    run_boundary_segment, scan_hits, sh_pow, verify_shift_ok, zip_rep, zip_seq, Bank, BoundStep,
    Hit, Op, K_ACTIVE, P12, P21,
};
use crate::emit::{
    emit_h12_file, emit_master_cert, emit_tier0, emit_tier1_intervals, emit_tier2_bounds,
    emit_tier2_common, emit_tier2_h15, emit_tier2_intervals, emit_tier2_work_shard, ExportedSpan,
    P12Job, Tier2IntervalPlan, Tier2Meta,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

const EXPECTED_REGULAR_CUTS: u64 = 162_377_096_149;

const USAGE: &str = "usage: bb25-07-generator --exceptions <file> --out-dir <dir>\n\
                     \x20        [--summary-json <file>] [--only-work <0..81>] [--module-prefix <name>]";

struct CliArgs {
    exceptions: PathBuf,
    out_dir: PathBuf,
    summary_json: Option<PathBuf>,
    only_work: Option<usize>,
    module_prefix: Option<String>,
}

fn parse_args() -> Result<CliArgs, String> {
    let args: Vec<String> = std::env::args().collect();
    let mut exceptions: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut summary_json: Option<PathBuf> = None;
    let mut only_work: Option<usize> = None;
    let mut module_prefix: Option<String> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--exceptions" => {
                i += 1;
                exceptions = Some(PathBuf::from(args.get(i).ok_or("missing --exceptions value")?));
            }
            "--out-dir" => {
                i += 1;
                out_dir = Some(PathBuf::from(args.get(i).ok_or("missing --out-dir value")?));
            }
            "--summary-json" => {
                i += 1;
                summary_json = Some(PathBuf::from(args.get(i).ok_or("missing --summary-json value")?));
            }
            "--only-work" => {
                i += 1;
                let g: usize = args
                    .get(i)
                    .ok_or("missing --only-work value")?
                    .parse()
                    .map_err(|_| "invalid --only-work integer")?;
                if g >= 81 {
                    return Err(format!("--only-work {g} out of range 0..81"));
                }
                only_work = Some(g);
            }
            "--module-prefix" => {
                i += 1;
                let p = args.get(i).ok_or("missing --module-prefix value")?;
                if !module::valid_prefix(p) {
                    return Err(format!("invalid --module-prefix: {p}"));
                }
                module_prefix = Some(p.clone());
            }
            "--help" | "-h" => {
                println!("{USAGE}");
                std::process::exit(0);
            }
            other => return Err(format!("unknown argument: {other}")),
        }
        i += 1;
    }

    Ok(CliArgs {
        exceptions: exceptions.ok_or("missing required --exceptions <path>")?,
        out_dir: out_dir.ok_or("missing required --out-dir <path>")?,
        summary_json,
        only_work,
        module_prefix,
    })
}

fn check_reattached_match(full_start: &Bank, act_end: &Bank, full_target: &Bank, k: usize) -> Result<(), String> {
    let mut cols = act_end.cols.clone();
    cols.extend_from_slice(&full_start.cols[K_ACTIVE..]);
    let full_end = Bank {
        a: act_end.a,
        root: act_end.root,
        cols,
    };
    if !full_end.matches(full_target) {
        return Err(format!(
            "interval {k}: endpoint mismatch: end.root.far={} target.root.far={} cols_eq={} a_equiv={}",
            full_end.root.far,
            full_target.root.far,
            full_end.cols == full_target.cols,
            full_end.a.equiv_mod_pow3(full_target.a, full_end.cols.len())
        ));
    }
    Ok(())
}

fn bound_step_cuts(steps: &[BoundStep]) -> u64 {
    steps
        .iter()
        .map(|s| match s {
            BoundStep::Scalar { n, .. } => *n,
            BoundStep::Cal { depth, .. } => 2u64 * 3u64.pow(*depth as u32),
        })
        .sum()
}

fn bound_step_in(s: &BoundStep) -> &Bank {
    match s {
        BoundStep::Scalar { b_in, .. } => b_in,
        BoundStep::Cal { b_in, .. } => b_in,
    }
}

fn bound_step_out(s: &BoundStep) -> &Bank {
    match s {
        BoundStep::Scalar { b_out, .. } => b_out,
        BoundStep::Cal { b_out, .. } => b_out,
    }
}

fn run() -> Result<(), String> {
    let t0 = Instant::now();
    let cli = parse_args().map_err(|e| format!("{e}\n{USAGE}"))?;
    if let Some(p) = &cli.module_prefix {
        module::set_prefix(p);
    }
    bigint::sanity_check_constants();
    let sp = StridePows::new();

    fs::create_dir_all(&cli.out_dir).map_err(|e| format!("create out_dir: {e}"))?;
    let exc_text = fs::read_to_string(&cli.exceptions).map_err(|e| format!("read exceptions: {e}"))?;
    let events = parse_events(&exc_text)?;

    let total_cuts: u64 = (0..95)
        .map(|k| events[k + 1].cut - (events[k].cut + 1))
        .sum();
    if total_cuts != EXPECTED_REGULAR_CUTS {
        return Err(format!(
            "total regular cuts {total_cuts} != expected {EXPECTED_REGULAR_CUTS}"
        ));
    }
    eprintln!(
        "[init] parsed 96 events ({total_cuts} regular cuts in 95 intervals), {:.2}s",
        t0.elapsed().as_secs_f64()
    );

    let mut global_max_depth = 0usize;

    // Tier 0: intervals 0..29, scalar stepping on 64 columns.
    let t_p0 = Instant::now();
    let mut tier0_steps: Vec<(usize, Vec<BoundStep>)> = Vec::new();
    let mut tier0_cuts = 0u64;
    for k in 0..29usize {
        let full_start = Bank::from_rows(&events[k].post);
        let full_target = Bank::from_rows(&events[k + 1].pre);
        let n_total = events[k + 1].cut - (events[k].cut + 1);
        tier0_cuts += n_total;

        let mut cur = full_start.active_prefix(K_ACTIVE);
        let mut steps = Vec::new();
        let mut rem = n_total;
        while rem > 0 {
            let chunk = rem.min(4_000);
            let b_in = cur.clone();
            for _ in 0..chunk {
                let d = cur.scalar_step()?;
                if d > global_max_depth {
                    global_max_depth = d;
                }
            }
            let b_out = cur.clone();
            steps.push(BoundStep::Scalar { n: chunk, b_in, b_out });
            rem -= chunk;
        }
        check_reattached_match(&full_start, &cur, &full_target, k)?;
        tier0_steps.push((k, steps));
    }
    eprintln!(
        "[tier0] intervals 0..29: {tier0_cuts} cuts checked, max_depth={global_max_depth}, {:.2}s",
        t_p0.elapsed().as_secs_f64()
    );

    // Tier 1: intervals 29..54, calendar depth 12 from the state after event 29.
    let t_p1 = Instant::now();
    let start_cut1 = events[29].cut + 1;
    let base1 = Bank::from_rows(&events[29].post);
    let t1_levels = build_levels_materialized(&base1, 12)?;
    let mut tier1_plans: Vec<(usize, Vec<BoundStep>)> = Vec::new();
    let mut tier1_cuts = 0u64;
    for k in 29..54usize {
        let elapsed_l = (events[k].cut + 1) - start_cut1;
        let elapsed_r = events[k + 1].cut - start_cut1;
        tier1_cuts += elapsed_r - elapsed_l;
        let full_start = Bank::from_rows(&events[k].post);
        let full_target = Bank::from_rows(&events[k + 1].pre);
        let expected_far = base1.root.far + 2 * elapsed_l;
        if full_start.root.far < expected_far {
            return Err(format!("Tier 1 interval {k}: far underflow"));
        }
        let delta_k = full_start.root.far - expected_far;
        let (steps, act_end, md) = run_boundary_segment(
            &t1_levels,
            delta_k,
            elapsed_l,
            elapsed_r,
            full_start.active_prefix(K_ACTIVE),
            true,
        )?;
        if md > global_max_depth {
            global_max_depth = md;
        }
        assert_eq!(bound_step_cuts(&steps), elapsed_r - elapsed_l);
        check_reattached_match(&full_start, &act_end, &full_target, k)?;
        tier1_plans.push((k, steps));
    }
    eprintln!(
        "[tier1] intervals 29..54: {tier1_cuts} cuts checked, H12 hits={}, max_depth={global_max_depth}, {:.2}s",
        t1_levels.hits[12].len(),
        t_p1.elapsed().as_secs_f64()
    );

    // Tier 2: intervals 54..95, calendar depth 21 from the state after event 54.
    let t_p2 = Instant::now();
    let start_cut2 = events[54].cut + 1;
    let base2 = Bank::from_rows(&events[54].post);
    let t2_levels12 = build_levels_materialized(&base2, 12)?;

    let mut base_cols2 = Vec::with_capacity(22);
    base_cols2.push(base2.root);
    for i in 0..21usize {
        base_cols2.push(base2.cols[i]);
    }
    let mut cycs2: Vec<Vec<Op>> = t2_levels12.cycs.clone();

    // Branch lifting from d = 12 to d = 21 without materializing the hit tables
    // (as in checkLift3 and checkWork6).
    let mut cur_hits: Vec<Vec<Hit>> = vec![t2_levels12.hits[12].clone()];
    let mut cur_aff: Vec<Vec<Op>> = vec![id_ops(13)];
    let mut cur_in: Vec<Vec<Op>> = vec![id_ops(13)];
    let mut cur_out: Vec<Vec<Op>> = vec![cycs2[12].clone()];

    let mut m_levels: Vec<Vec<(Op, Op)>> = Vec::new(); // index 0 -> m13, ..., index 8 -> m21
    let mut h15_saved: Vec<Vec<Hit>> = Vec::new();
    let mut aff15_saved: Vec<Vec<Op>> = Vec::new();
    let mut in15_saved: Vec<Vec<Op>> = Vec::new();
    let mut out15_saved: Vec<Vec<Op>> = Vec::new();
    let mut in19_saved: Vec<Vec<Op>> = Vec::new();
    let mut out19_saved: Vec<Vec<Op>> = Vec::new();
    let mut level_hit_counts: Vec<usize> = t2_levels12.hits.iter().map(|h| h.len()).collect();

    for d in 12..21usize {
        let prev_len = cur_hits.len();
        let next_len = 3 * prev_len;
        let mut next_hits: Vec<Vec<Hit>> = Vec::with_capacity(next_len);
        let mut next_aff: Vec<Vec<Op>> = Vec::with_capacity(next_len);
        let mut next_in: Vec<Vec<Op>> = Vec::with_capacity(next_len);
        let mut next_out: Vec<Vec<Op>> = Vec::with_capacity(next_len);
        let mut m_pairs: Vec<(Op, Op)> = Vec::with_capacity(next_len);

        let mut m = Op::ID;
        let mut total_hits_next = 0usize;
        for digit in 0..3usize {
            let sh = sh_pow(&cycs2[d], digit);
            for idx in 0..prev_len {
                let aff_sh = zip_seq(&sh, &cur_aff[idx]);
                let m_in = m;
                let (m_out, h_out) = build_hits(
                    d,
                    base2.a,
                    &base_cols2[..=d],
                    base_cols2[d + 1],
                    &aff_sh,
                    m_in,
                    &cur_hits[idx],
                )?;
                total_hits_next += h_out.len();
                m_pairs.push((m_in, m_out));

                let mut aff_n = aff_sh;
                aff_n.push(Op::ID);
                let mut in_n = zip_seq(&sh, &cur_in[idx]);
                in_n.push(m_in);
                let mut out_n = zip_seq(&sh, &cur_out[idx]);
                out_n.push(m_out);

                next_hits.push(h_out);
                next_aff.push(aff_n);
                next_in.push(in_n);
                next_out.push(out_n);
                m = m_out;
            }
        }

        // Check that consecutive ops chain across every boundary at depth d + 1.
        for i in 0..(next_len - 1) {
            if next_out[i] != next_in[i + 1] {
                return Err(format!("op chain mismatch at level {} idx {i}", d + 1));
            }
        }
        let mut next_cyc = zip_seq(&cycs2[d], &zip_seq(&cycs2[d], &cycs2[d]));
        next_cyc.push(m);
        if next_in[0] != id_ops(d + 2) || next_out[next_len - 1] != next_cyc {
            return Err(format!("period closure mismatch at level {}", d + 1));
        }
        verify_shift_ok(d + 1, &base_cols2[..=(d + 1)], &next_cyc)?;

        cycs2.push(next_cyc);
        m_levels.push(m_pairs);
        level_hit_counts.push(total_hits_next);
        if d + 1 == 15 {
            h15_saved = next_hits.clone();
            aff15_saved = next_aff.clone();
            in15_saved = next_in.clone();
            out15_saved = next_out.clone();
        }
        if d + 1 == 19 {
            in19_saved = next_in.clone();
            out19_saved = next_out.clone();
        }
        eprintln!(
            "[tier2] level {:02}: {} branches, {} hits (ShiftOK and op chains checked)",
            d + 1,
            next_len,
            total_hits_next
        );
        cur_hits = next_hits;
        cur_aff = next_aff;
        cur_in = next_in;
        cur_out = next_out;
    }

    let max_elapsed2 = events[95].cut - start_cut2;
    let num_blocks = (max_elapsed2 / P21) as usize + 1;
    let mut pref21 = Vec::with_capacity(num_blocks);
    for b in 0..num_blocks {
        let p = zip_rep(b as u64, &cycs2[21]);
        verify_shift_ok(21, &base_cols2, &p)?;
        pref21.push(p);
    }

    // Scan the 41 Tier 2 intervals (54..95) in order.
    let t_scan = Instant::now();
    let mut jobs_by_g: Vec<Vec<P12Job>> = vec![Vec::new(); 81];
    let mut raw_plans: Vec<(usize, Vec<BoundStep>, Vec<BoundStep>, u64)> = Vec::new();
    let mut tier2_cuts = 0u64;
    let mut total_p12_jobs = 0usize;
    let mut total_scan_hits = 0u64;
    let mut total_boundary_steps = 0usize;

    for k in 54..95usize {
        let elapsed_l = (events[k].cut + 1) - start_cut2;
        let elapsed_r = events[k + 1].cut - start_cut2;
        let int_cuts = elapsed_r - elapsed_l;
        tier2_cuts += int_cuts;

        let full_start = Bank::from_rows(&events[k].post);
        let full_target = Bank::from_rows(&events[k + 1].pre);
        let expected_far = base2.root.far + 2 * elapsed_l;
        if full_start.root.far < expected_far {
            return Err(format!("Tier 2 interval {k}: far underflow"));
        }
        let delta_k = full_start.root.far - expected_far;
        let mut cur_bank = full_start.active_prefix(K_ACTIVE);

        let t_align_l = ((elapsed_l + P12 - 1) / P12) * P12;
        let t_align_r = (elapsed_r / P12) * P12;

        let mut left_steps = Vec::new();
        let mut right_steps = Vec::new();

        if t_align_l >= t_align_r {
            let (ls, end_b, md) = run_boundary_segment(
                &t2_levels12,
                delta_k,
                elapsed_l,
                elapsed_r,
                cur_bank,
                false,
            )?;
            if md > global_max_depth {
                global_max_depth = md;
            }
            total_boundary_steps += ls.len();
            left_steps = ls;
            cur_bank = end_b;
        } else {
            if elapsed_l < t_align_l {
                let (ls, mid_b, md) = run_boundary_segment(
                    &t2_levels12,
                    delta_k,
                    elapsed_l,
                    t_align_l,
                    cur_bank,
                    false,
                )?;
                if md > global_max_depth {
                    global_max_depth = md;
                }
                total_boundary_steps += ls.len();
                left_steps = ls;
                cur_bank = mid_b;
            }

            let w_start = t_align_l / P12;
            let w_end = t_align_r / P12;
            for w in w_start..w_end {
                let b = (w / 19_683) as usize;
                let rem = (w % 19_683) as usize;
                let c = rem % 27;
                let g = (rem / 27) % 81;
                let d20 = (rem / 2_187) % 3;
                let d21 = rem / 6_561;

                let ops_full_in = zip_seq(&pref21[b], &cur_in[rem]);
                let ops_full_out = zip_seq(&pref21[b], &cur_out[rem]);
                let aff_full = zip_seq(&pref21[b], &cur_aff[rem]);

                let (del, res_in) = align_bank(base2.a, &base_cols2, &ops_full_in, &cur_bank)?;
                if del != delta_k {
                    return Err(format!("interval {k} w={w}: delta mismatch {del} != {delta_k}"));
                }
                let active_in = cur_bank.cols[21..].to_vec();
                let mut active_work = active_in.clone();
                let (res_out, dm) = scan_hits(
                    21,
                    base2.a,
                    &base_cols2,
                    &aff_full,
                    delta_k,
                    res_in,
                    &mut active_work,
                    &cur_hits[rem],
                )?;
                if dm > global_max_depth {
                    global_max_depth = dm;
                }
                total_scan_hits += cur_hits[rem].len() as u64;
                total_p12_jobs += 1;

                let bank_in = cur_bank.clone();
                let bank_out =
                    mk_bank_active(base2.a, &base_cols2, &ops_full_out, delta_k, res_out, &active_work);
                if bank_in != mk_bank_active(base2.a, &base_cols2, &ops_full_in, delta_k, res_in, &active_in) {
                    return Err(format!("interval {k} w={w}: mk_bank_active input mismatch"));
                }

                jobs_by_g[g].push(P12Job {
                    interval_k: k,
                    b,
                    d21,
                    d20,
                    g,
                    c,
                    delta: delta_k,
                    res_in,
                    res_out,
                    active_in,
                    active_out: active_work,
                    bank_in,
                    bank_out: bank_out.clone(),
                });
                cur_bank = bank_out;
            }

            if t_align_r < elapsed_r {
                let (rs, end_b, md) = run_boundary_segment(
                    &t2_levels12,
                    delta_k,
                    t_align_r,
                    elapsed_r,
                    cur_bank,
                    false,
                )?;
                if md > global_max_depth {
                    global_max_depth = md;
                }
                total_boundary_steps += rs.len();
                right_steps = rs;
                cur_bank = end_b;
            }
        }

        check_reattached_match(&full_start, &cur_bank, &full_target, k)?;
        raw_plans.push((k, left_steps, right_steps, int_cuts));
    }

    // Free large depth-21 hit tables immediately before file emission
    drop(cur_hits);
    drop(cur_aff);
    drop(cur_in);
    drop(cur_out);

    assert_eq!(tier0_cuts + tier1_cuts + tier2_cuts, EXPECTED_REGULAR_CUTS);
    eprintln!(
        "[tier2] intervals 54..95: {tier2_cuts} cuts checked, jobs={total_p12_jobs}, scan_hits={total_scan_hits}, bound_steps={total_boundary_steps}, max_depth={global_max_depth}, scan {:.2}s, tier 2 total {:.2}s",
        t_scan.elapsed().as_secs_f64(),
        t_p2.elapsed().as_secs_f64()
    );

    // Write the Lean modules.
    let t_emit = Instant::now();
    let meta = Tier2Meta {
        base_a: base2.a,
        base_cols: base_cols2,
        cycs: cycs2,
        pref21,
        m13: m_levels[0].clone(),
        m14: m_levels[1].clone(),
        m15: m_levels[2].clone(),
        m16: m_levels[3].clone(),
        m17: m_levels[4].clone(),
        m18: m_levels[5].clone(),
        m19: m_levels[6].clone(),
        m20: m_levels[7].clone(),
        m21: m_levels[8].clone(),
        aff15: aff15_saved,
        in15: in15_saved,
        out15: out15_saved,
        in19: in19_saved,
        out19: out19_saved,
    };

    emit_tier0(&cli.out_dir, &events, &tier0_steps).map_err(|e| format!("emit_tier0: {e}"))?;
    emit_h12_file(&cli.out_dir, "Tier1_H12", "T1", &t1_levels, &sp)
        .map_err(|e| format!("emit Tier1_H12: {e}"))?;
    emit_tier1_intervals(&cli.out_dir, &tier1_plans)
        .map_err(|e| format!("emit_tier1_intervals: {e}"))?;
    emit_h12_file(&cli.out_dir, "Tier2_H12", "T2", &t2_levels12, &sp)
        .map_err(|e| format!("emit Tier2_H12: {e}"))?;
    emit_tier2_common(&cli.out_dir, &meta).map_err(|e| format!("emit_tier2_common: {e}"))?;
    emit_tier2_h15(&cli.out_dir, &meta, &h15_saved, &sp)
        .map_err(|e| format!("emit_tier2_h15: {e}"))?;

    let mut total_spans = 0usize;
    let mut work_shards_emitted = 0usize;
    let mut spans_by_k: BTreeMap<usize, Vec<ExportedSpan>> = BTreeMap::new();

    if let Some(only_g) = cli.only_work {
        let exps = emit_tier2_work_shard(&cli.out_dir, &meta, only_g, &jobs_by_g[only_g])
            .map_err(|e| format!("emit Tier2_Work_{only_g:02}: {e}"))?;
        total_spans = exps.len();
        work_shards_emitted = 1;
        eprintln!(
            "[emit] --only-work {only_g}: wrote Tier0, Tier1, Tier2_H12, Tier2_Common, Tier2_H15_00 through Tier2_H15_26 and Tier2_Work_{only_g:02} ({total_spans} spans), {:.2}s",
            t_emit.elapsed().as_secs_f64()
        );
        // Also write Tier2_Bound0 through Tier2_Bound7 so the boundary checks can be timed.
        let dummy_plans: Vec<Tier2IntervalPlan> = raw_plans
            .into_iter()
            .map(|(k, left_steps, right_steps, _)| Tier2IntervalPlan {
                k,
                left_steps,
                right_steps,
                spans: Vec::new(),
            })
            .collect();
        emit_tier2_bounds(&cli.out_dir, &dummy_plans)
            .map_err(|e| format!("emit_tier2_bounds: {e}"))?;
    } else {
        for g in 0..81usize {
            let exps = emit_tier2_work_shard(&cli.out_dir, &meta, g, &jobs_by_g[g])
                .map_err(|e| format!("emit Tier2_Work_{g:02}: {e}"))?;
            total_spans += exps.len();
            work_shards_emitted += 1;
            for e in exps {
                spans_by_k.entry(e.interval_k).or_default().push(e);
            }
        }

        let mut plans: Vec<Tier2IntervalPlan> = Vec::with_capacity(raw_plans.len());
        for (k, left_steps, right_steps, int_cuts) in raw_plans {
            let mut sp_list = spans_by_k.remove(&k).unwrap_or_default();
            // Sort into exact chronological order (w = 19683*b + 6561*d21 + 2187*d20 + 27*g + c_lo)
            sp_list.sort_by_key(|e| (e.b, e.d21, e.d20, e.g, e.c_lo));

            // Check that the banks match across every boundary and span.
            let mut sum_cuts = bound_step_cuts(&left_steps) + bound_step_cuts(&right_steps);
            for e in &sp_list {
                sum_cuts += e.total_cuts;
            }
            if sum_cuts != int_cuts {
                return Err(format!("interval {k}: sum_cuts {sum_cuts} != int_cuts {int_cuts}"));
            }
            if let (Some(ls), Some(first_sp)) = (left_steps.last(), sp_list.first()) {
                if bound_step_out(ls) != &first_sp.bank_in {
                    return Err(format!("interval {k}: left_steps -> first span bank mismatch"));
                }
            }
            for w in sp_list.windows(2) {
                if w[0].bank_out != w[1].bank_in {
                    return Err(format!(
                        "interval {k}: span ({},{}) -> ({},{}) bank mismatch",
                        w[0].g, w[0].span_id, w[1].g, w[1].span_id
                    ));
                }
            }
            if let (Some(last_sp), Some(rs)) = (sp_list.last(), right_steps.first()) {
                if &last_sp.bank_out != bound_step_in(rs) {
                    return Err(format!("interval {k}: last span -> right_steps bank mismatch"));
                }
            }

            let span_refs: Vec<(usize, usize)> = sp_list.iter().map(|e| (e.g, e.span_id)).collect();
            plans.push(Tier2IntervalPlan {
                k,
                left_steps,
                right_steps,
                spans: span_refs,
            });
        }

        let bound_groups = emit_tier2_bounds(&cli.out_dir, &plans)
            .map_err(|e| format!("emit_tier2_bounds: {e}"))?;
        emit_tier2_intervals(&cli.out_dir, &plans, &bound_groups)
            .map_err(|e| format!("emit_tier2_intervals: {e}"))?;
        emit_master_cert(&cli.out_dir).map_err(|e| format!("emit_master_cert: {e}"))?;

        eprintln!(
            "[emit] wrote 81 work shards ({total_spans} exported spans), 8 bound shards, 8 int shards and SevenFullHaltCert, {:.2}s",
            t_emit.elapsed().as_secs_f64()
        );
    }

    if let Some(json_path) = &cli.summary_json {
        let jobs_per_g: Vec<usize> = jobs_by_g.iter().map(|v| v.len()).collect();
        let min_jobs = *jobs_per_g.iter().min().unwrap_or(&0);
        let max_jobs = *jobs_per_g.iter().max().unwrap_or(&0);
        let summary = format!(
            "{{\n  \"total_regular_cuts\": {EXPECTED_REGULAR_CUTS},\n  \"tier0_cuts\": {tier0_cuts},\n  \"tier1_cuts\": {tier1_cuts},\n  \"tier2_cuts\": {tier2_cuts},\n  \"max_regular_depth\": {global_max_depth},\n  \"k_active\": {K_ACTIVE},\n  \"tier1_h12_hits\": {},\n  \"tier2_level_hits\": {:?},\n  \"tier2_num_blocks\": {num_blocks},\n  \"tier2_total_p12_jobs\": {total_p12_jobs},\n  \"tier2_total_scan_hits\": {total_scan_hits},\n  \"tier2_total_boundary_steps\": {total_boundary_steps},\n  \"tier2_work_shards_emitted\": {work_shards_emitted},\n  \"tier2_total_spans\": {total_spans},\n  \"tier2_min_jobs_per_shard\": {min_jobs},\n  \"tier2_max_jobs_per_shard\": {max_jobs},\n  \"elapsed_sec\": {:.3}\n}}\n",
            t1_levels.hits[12].len(),
            level_hit_counts,
            t0.elapsed().as_secs_f64()
        );
        fs::write(json_path, summary).map_err(|e| format!("write summary_json: {e}"))?;
    }

    eprintln!("[done] total wall time: {:.2}s", t0.elapsed().as_secs_f64());
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("ERROR: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXCEPTIONS: &str = include_str!("../../data/exceptions.txt");

    #[test]
    fn events_parse_and_cuts_add_up() {
        let events = parse_events(EXCEPTIONS).unwrap();
        assert_eq!(events.len(), 96);
        assert_eq!(events[0].cut, 401);
        assert_eq!(events[95].cut, 162_377_096_645);
        let total: u64 = (0..95).map(|k| events[k + 1].cut - (events[k].cut + 1)).sum();
        assert_eq!(total, EXPECTED_REGULAR_CUTS);
    }

    #[test]
    fn tier0_intervals_replay_to_the_next_event() {
        let events = parse_events(EXCEPTIONS).unwrap();
        for k in 0..29usize {
            let full_start = Bank::from_rows(&events[k].post);
            let full_target = Bank::from_rows(&events[k + 1].pre);
            let mut cur = full_start.active_prefix(K_ACTIVE);
            for _ in 0..(events[k + 1].cut - (events[k].cut + 1)) {
                cur.scalar_step().unwrap();
            }
            check_reattached_match(&full_start, &cur, &full_target, k).unwrap();
        }
    }

    #[test]
    fn a_wrong_target_is_rejected() {
        let events = parse_events(EXCEPTIONS).unwrap();
        let full_start = Bank::from_rows(&events[0].post);
        let wrong_target = Bank::from_rows(&events[2].pre);
        let mut cur = full_start.active_prefix(K_ACTIVE);
        for _ in 0..(events[1].cut - (events[0].cut + 1)) {
            cur.scalar_step().unwrap();
        }
        assert!(check_reattached_match(&full_start, &cur, &wrong_target, 0).is_err());
    }

    #[test]
    fn module_prefix_option_is_validated() {
        assert!(module::valid_prefix(module::DEFAULT_PREFIX));
        assert!(!module::valid_prefix("not a name"));
    }
}
