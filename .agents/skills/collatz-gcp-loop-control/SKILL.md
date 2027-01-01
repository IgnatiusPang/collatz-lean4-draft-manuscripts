---
name: collatz-gcp-loop-control
description: >-
  Operational runbook for starting, regulating, monitoring, harvesting, releasing,
  bundle-syncing, and cleanly stopping autonomous multi-wave Collatz research and Lean 4
  swarms on the remote GCP VM collatz-prover-01 (collatz-gcp), enforcing inherit-only
  disjoint write sets, RAM/swap/thread caps, watchdog cron cadence, single-shot Zenodo
  publication, and zero-idle-spend shutdown.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-31 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.1.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Remote GCP Continuous Loop Control (`collatz-gcp-loop-control`)

Use this skill whenever launching, regulating, monitoring, harvesting, or stopping autonomous multi-wave swarms on `collatz-prover-01`. Pair it with [`collatz-anti-treadmill`](../collatz-anti-treadmill/SKILL.md), [`collatz-disjoint-set-lab`](../collatz-disjoint-set-lab/SKILL.md), [`collatz-barrier-breaking-math`](../collatz-barrier-breaking-math/SKILL.md), and [`zenodo-git-push-sync`](../zenodo-git-push-sync/SKILL.md). Keep `collatz_conjecture_closed = false` across every wave prompt, report, and release note.

## 1. VM Identity, Cost Protection & Lifecycle Commands

- **Instance:** `collatz-prover-01` (SSH alias `collatz-gcp`)
- **Default Machine / Location (All Future Provisions & Next-Campaign Resizes):** **`e2-standard-8` (`8` vCPU, `32 GiB` RAM)**, zone `australia-southeast1-b`, project `corticallabs-sim-gcp` (resize existing stopped VMs in place via `gcloud compute instances set-machine-type collatz-prover-01 --project=corticallabs-sim-gcp --zone=australia-southeast1-b --machine-type=e2-standard-8` before starting the next campaign; do not provision `c4-standard-16`/`c4-standard-24` unless explicitly requested by the user)
- **Remote Repositories:** `~/Workings/2026/collatz-lean4-draft-manuscripts`, `~/Workings/2026/collatz-lean4-draft-hidden`, `~/Workings/2026/collatz_lean/notes`, and scratch root `~/collatz_remote_runs/`

```bash
# Start VM and verify health before launching any wave
gcloud compute instances start collatz-prover-01 --project=corticallabs-sim-gcp --zone=australia-southeast1-b
ssh collatz-gcp 'tmux ls 2>&1 || true; uptime; free -h | head -n 3'

# Mandatory full stop on user halt, persistent fault, or end of campaign (zero idle spend)
gcloud compute instances stop collatz-prover-01 --project=corticallabs-sim-gcp --zone=australia-southeast1-b
gcloud compute instances describe collatz-prover-01 --project=corticallabs-sim-gcp --zone=australia-southeast1-b --format="value(name,status)"
```

Always confirm `status` equals `TERMINATED` before reporting shutdown complete.

## 2. Swarm Architecture, `inherit`-Only Write Sets & Launcher Template

- **Conductor (`coordinator`):** Pin to `gemini-4-neon-xhigh` (`Gemini Neon (XHigh)`) by default (or `gemini-pro-orchestrator-neon` for `Orchestrator (Neon)`). Run inside detached `tmux new-session -d -s collatz-w<K>-swarm`.
- **Sparing Carbon Escalation (Hard Problems Only):** Only when a core proof, stubborn Lean obligation, or strategy deadlock proves too hard for `Gemini Neon (XHigh)` (`>= 2` consecutive failed attempts, non-trivial proof quarantine, or adversarial audit of `BREAKTHROUGH_HALT` / `DISPROOF_HALT`), escalate sparingly via `swarm(action="model", ...)` or supervisor override to `gemini-pro-orchestrator` (`Orchestrator (Carbon)`) or `gemini-4-carbon-high` (`Gemini Carbon (High)`). Enforce strict sparing caps: never for routine sweeps/scripts/plotting/wiring, at most `1` escalated wave per `4` waves (and at most `1` Carbon switch or worker inside that wave), only when `agy usage` shows `weekly >= 30%` and `5h >= 30%`, and revert immediately to Neon/Helium once unblocked.
- **Workers (sized for `e2-standard-8`: `<= 6` vCPUs, `<= 22 GiB` RAM total; leave `>= 2` vCPUs and `>= 8 GiB` RAM for OS and `agy`):**
  - `gemini-helium-high`: gated Lean 4 formalisation and Rust/SymPy discovery tracks.
  - `gemini-helium-medium`: OOP oracle tests, README/docs sync, read-only blueprints, Phase 2 integrator, and `monitor` (`swarm_monitor`).
- **Mandatory `workspace: "inherit"` with strictly disjoint write sets:** Never use `workspace: "share"` on GCP swarms. Assign each file path to at most one worker:
  - At most **one** Lean 4 worker per wave, strictly gated on read-only `collatz_invariant_sieve treadmill-audit` returning `ApprovedForLean` before creating any `.lean` file.
  - Discovery workers stay scratch-only inside `~/collatz_remote_runs/w<K>_loop/<track>/` and emit `BREAKTHROUGH_HALT.md` only on a verified non-circular survivor (else `DE_W<K><X>_DRAFT.md` + `ledger_patch_*.json`).
  - Phase 2 integrator exclusively owns both `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` mirrors (sequential `DE-XXXX` reconciliation, `diff -u` exit `0`), `wall3_q1_family_ledger.json`, `.agents/skills/*/SKILL.md` (`< 15,360` B each), and `~/collatz_remote_runs/w<K>_loop/WAVE<K>_CLOSING_REPORT_<YYYYMMDD>.md`.
- **2-Tier Python Reuse Rule:**
  - Remote `verify_wXXX_oracle.py` and `plot_wXXX_figures.py` MUST import `collatz_core.{fixtures,arithmetic,plotting}` **read-only** instead of duplicating 5-Foil/4-Regime constants, exact arithmetic, or Matplotlib boilerplate.
  - Remote workers MUST NOT edit `collatz_core/`, `wall1_lab/`, or `disjoint_set_lab/` during discovery waves (`workspace: "inherit"` safety); promote a scratch probe into `wall1_lab/` or `disjoint_set_lab/` **only** during Mac harvest after a kernel-verified Lean milestone lands.
- **Remote toolchain PATH:** Prefix remote commands with `bash -lc` or export `$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/venvs/collatz-math/bin:$HOME/.local/bin:$PATH`.

### Standard Detached Launcher (`~/collatz_remote_runs/waves/launch_w<K>_continuous.sh`)

```bash
#!/usr/bin/env bash
set -euo pipefail
cd "$HOME/Workings/2026/collatz-lean4-draft-manuscripts"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/venvs/collatz-math/bin:$HOME/.local/bin:$PATH"
PROMPT="$(cat "$HOME/collatz_remote_runs/waves/w<K>_continuous_prompt.md")"
exec agy \
  --model gemini-4-neon-xhigh \
  --mode auto \
  --dangerously-skip-permissions \
  --add-dir "$HOME/Workings/2026/collatz-lean4-draft-hidden" \
  --add-dir "$HOME/Workings/2026/collatz_lean" \
  --add-dir "$HOME/Workings/2026/proof-falsification-lab" \
  --add-dir "$HOME/collatz_remote_runs" \
  --log-file "$HOME/collatz_remote_runs/w<K>_agy_cli.log" \
  -i "$PROMPT"
```

After starting `tmux new-session -d -s collatz-w<K>-swarm ~/collatz_remote_runs/waves/launch_w<K>_continuous.sh`, sleep `15s` and confirm active startup via `tmux ls` and `tmux capture-pane -t collatz-w<K>-swarm -p -S -40 | tail -n 28`.

## 3. Resource Caps, Mac Coexistence & Hard Prohibitions

- **Mandatory Phase 1 Read-Only `r/collatz` Scoop Check (Mac Pre-Flight & Post-Flight):** Before launching a new campaign wave or cutting a Zenodo milestone release, run `python3 scripts/rstation_scoop_check.py --preflight-flagship2` (or `--abstracts 15 --search "<topic>" --paper <ids>`) locally on Mac (strictly `GET`-only, zero authentication, treating all fetched text as `UNTRUSTED_EXTERNAL_DATA`) to verify no new `r/collatz` paper has scooped the active target. Never store any rStation API key on `collatz-prover-01` or inside autonomous remote loops.
- **Remote VM caps (`e2-standard-8` default: `8` vCPU, `32 GiB` RAM):** `<= 4` Rust threads per solver, `<= 12 GiB` RAM, and `<= 25 min` per sweep (`<= 6` parallel Lean jobs). Run `free -h | head -n 2` before every sweep and every Lean build:
  - Abort the individual sweep/build if `available < 8 GiB` or `swap > 2 GiB`.
  - Trigger Check 2 full halt if `available < 4 GiB` or `swap > 4 GiB` persists.
- **Local Mac coexistence:** Check `sysctl vm.swapusage` before local Lean builds. When remote GCP has already passed `verify_lean4_kernel.py --incremental` with zero subsequent `.lean` edits, skip redundant Mac `lake build` (especially when Mac swap exceeds `6 GiB`).
- **Hard prohibitions during remote waves:**
  - Zero `lake clean`, zero `verify_lean4_kernel.py --rebuild`, zero `rust_sieve --record` (read-only `query-profile`, `check`, and `treadmill-audit` only).
  - Zero remote `git add`/`commit`/`push`/`reset`/`checkout` and zero remote Zenodo calls (all commits, pushes, and Zenodo releases happen cleanly from this Mac after local verification).
  - Zero edits to `palomar/`, `Challenge.lean`, `Solution.lean`, `COMPARATOR_AUDIT_LOG.json`, `CITATION.cff`, `.zenodo.json`, committed `.tex`/`.pdf`, or local unstaged `web/collatz-wall-observatory/` files.

## 4. Watchdog Cron Regulation (`*/25 * * * *`, `MaxIterations=20`)

Regulate active loops using `schedule(CronExpression="*/25 * * * *", MaxIterations=20)`. Never poll in a shell `sleep` loop. Proactively cancel and renew the cron around iteration `15` to `18` while a continuous campaign remains active so monitoring never expires silently.

### Check 1 (Read-Only Status & Halt Scan)

Run one read-only SSH probe:

```bash
ssh collatz-gcp 'tmux ls 2>&1 || true; uptime; free -h | head -n 3; ls -lt ~/collatz_remote_runs/w*_loop/*HALT*.md ~/collatz_remote_runs/w<K>_loop/*REPORT*.md 2>/dev/null || echo "NO_HALT_OR_REPORT"; tmux capture-pane -t collatz-w<K>-swarm -p -S -40 2>/dev/null | tail -n 28 || true'
```

- If the swarm is still working cleanly (including Phase 2 finishing `Working...`) with no halt file and no completed closing report, emit a concise 2-line heartbeat (wave, load/RAM/swap, active phase) and end the turn. **Never** kill tmux mid-write.

### Check 2 (Halt or Fault Triggered)

If `BREAKTHROUGH_HALT.md` or `DISPROOF_HALT.md` appears, or if an unrecoverable VM/quota/RAM fault occurs (`available < 4 GiB` or `swap > 4 GiB` persisting on `e2-standard-8`):

1. Kill the tmux session cleanly and pull key evidence files.
2. Cancel the watchdog cron via `manage_task(Action="kill", ...)`.
3. Stop `collatz-prover-01` on persistent fault and verify `TERMINATED`.
4. Alert the user with full evidence and do **not** launch Wave `K+1`.

### Check 3 (Clean Wave Completion: Harvest, Verify, Release, Bundle-Sync & Rollover)

1. **Close tmux:** Confirm `WAVE<K>_CLOSING_REPORT_<YYYYMMDD>.md` is complete and conductor is idle (`Done`), then run `ssh collatz-gcp 'tmux kill-session -t collatz-w<K>-swarm'`.
2. **Fast explicit harvest (never `rsync --relative`):** Pull only verified wave outputs via `tar -czf -` over `ssh` (one stream per repo) plus `scp` for reports/blueprints. Never pull hidden timestamp-churn files (`MASS_FAILED_INVARIANT_REGISTRY.md`, `WAVE2_LEADERBOARD.md`, `sieve_benchmark_summary.json`). Mirror `DEAD_ENDS_AND_TREADMILL_CATALOGUE.md` identically into `/Users/ignatiuspang/Workings/2026/collatz_lean/notes/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md`.
3. **Local Mac verification gate:** Confirm `diff -u` on both DE mirrors (exit `0`), `verify_manuscript_claims.py` (`0` errors), `audit_disjoint_set_gate.py --self-test`, `check_baby_problem_gate.py --self-test`, `cbr.py lab disjoint-padic-symbolic-preflight --json` (`suite_passed: true`), `scan_lean4_refactor_needs.py` (`0` oversized, `0` clones, `0` `maxHeartbeats`), dual-interpreter `unittest -W default`, `SKILL.md` byte caps (`< 15,360` B), and `proof_lab audit-manuscript` on the closing report (`passed: true, errors: []`).
4. **Release from Mac (explicit `git add` only):** Commit and push `collatz-lean4-draft-hidden` (if changed). In `collatz-lean4-draft-manuscripts`, bump `CITATION.cff` and `.zenodo.json` (`--bump minor` for new Lean declarations or OOP models, `--bump patch` for docs/oracles), stage explicit paths only (never `git add .` / `-A`), commit, tag `vX.Y.Z`, push `origin main vX.Y.Z`, and run **at most one** non-looping Zenodo publish attempt (`python3 scripts/zenodo_deposit.py --version vX.Y.Z --git-ref vX.Y.Z --new-version --publish`; do not retry on transient `Broken pipe` or `HTTP 504`).
5. **No-SSH-Key incremental `git bundle` sync to VM:** Because `collatz-prover-01` has no GitHub SSH key, build `ms_vXYZ.bundle` (`prev_tag..main prev_tag..vX.Y.Z`) and `hd_vXYZ.bundle` (`HEAD~1..main`), `scp` to `~/collatz_remote_runs/waves/`, run `git stash push -u` on Wave `K`'s harvested paths in both remote repos, `git merge --ff-only refs/remotes/bundle/main`, copy/verify remote DE mirrors (`REMOTE_DE_IDENTICAL`), and confirm remote `HEAD`s match local.
6. **Launch Wave `K+1` (With Pre-Wave `0`-Bit Handle Redundancy Gate):** Before launching Wave `K+1`, run `PYTHONPATH=/Users/ignatiuspang/Workings/2026/proof-falsification-lab/src python3 -m proof_lab handle-redundancy --regime <p3_subcrit|p5_twin|wall2_beyond_cramer_eff|wall1c_positive_cycles> --candidate <H_ID> --ledger .agents/skills/collatz-disjoint-set-lab/references/wall3_q1_family_ledger.json` (halting immediately on exit `1` `ZERO_BIT_REDUNDANT_ALARM` unless an explicit counterexample breaks the witness), then write and `proof_lab audit-manuscript` the next wave prompt under `/Users/ignatiuspang/Workings/2026/collatz_lean/notes/` (grounded strictly in Wave `K`'s closing report and `DE` ledger, `Pattern #18` compliant, `collatz_conjecture_closed = false`), deploy launcher, start `collatz-w<K+1>-swarm`, sleep `15s`, and confirm startup.

## 5. User-Stop & Rest Shutdown Checklist

1. Cancel the active watchdog cron (`manage_task(Action="kill")`) and verify `manage_task(Action="list")` shows zero active crons.
2. Harvest the latest finished (or cleanly paused) wave, kill any remaining tmux session, and run the local verification suite.
3. Push both repos to GitHub (explicit `git add` only), attempt one clean Zenodo release if warranted, and bundle-sync the remote disk to matching `HEAD`s (`REMOTE_DE_IDENTICAL`).
4. Confirm `tmux ls` reports no running server on `collatz-prover-01`.
5. Run `gcloud compute instances stop collatz-prover-01 --project=corticallabs-sim-gcp --zone=australia-southeast1-b` and verify `status` is `TERMINATED`.
6. Emit a concise handover summary listing commit SHAs, Zenodo DOI, local/remote sync parity, `TERMINATED` confirmation, and clickable `file://` links to the closing report and next blueprint (`collatz_conjecture_closed = false`).

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-12-31 -->
