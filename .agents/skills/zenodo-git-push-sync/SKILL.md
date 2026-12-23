---
name: zenodo-git-push-sync
description: Mandatory git-push to Zenodo automatic version-bump, committed-tree packaging via git archive, and Concept-DOI new-version publication workflow for collatz-lean4-draft-manuscripts (Concept RecID 24750297, Concept DOI 10.5281/zenodo.24750297).
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-12-23 -->
<!-- apaf_approved: true -->
<!-- apaf_version: 1.2.0 -->
<!-- apaf_org: APAF Bioinformatics -->

# Mandatory Git-Push to Zenodo Sync (`collatz-lean4-draft-manuscripts`)

Whenever changes are pushed to GitHub (`git push`) in `collatz-lean4-draft-manuscripts`, Zenodo must be synchronised automatically under the existing permanent Concept DOI so every pushed release has a permanent DataCite Version DOI archived from clean committed Git history.

## 1. Repository Identity & Invariants

- **Repository Slug:** `collatz-lean4-draft-manuscripts`
- **Permanent Concept RecID:** `24750297`
- **Permanent Concept DOI:** `10.5281/zenodo.24750297`
- **Automation Tool:** `scripts/zenodo_deposit.py` (strictly loop-free, packages via `git archive` from committed refs only)
- **Authentication:** Requires `ZENODO_TOKEN` in the shell environment (with `deposit:write` and `deposit:actions` scopes). Never print or commit tokens.
- **Uncommitted Worktree Guard:** Never use `git add .`, `git add -A`, or `git commit -a` if unrelated uncommitted edits exist. Never call `POST /api/deposit/depositions` with `{}` (which would mint a stray Concept DOI).

## 2. Release Cadence & Scientific Title Standards

1. **Cut Zenodo versions at meaningful campaign milestones rather than tiny tweaks:**
   - Every Zenodo Version DOI is permanent. Do not run `git push` + `--sync-push` for minor formatting tweaks, typo fixes, or intermediate work-in-progress steps; batch small edits locally and release only at completed, fully kernel-audited campaign milestones (including `python3 stern-brocot-delta2-cycles/simulations/verify_lean4_comparator.py --tier fast` for six-kernel `Challenge`/`Solution` confirmation) so the permanent DOI version history stays clean and easy to follow.
2. **Lead with exact, sober theorem titles:**
   - Frame `.zenodo.json` titles/descriptions, `CITATION.cff` summaries, and GitHub/Zenodo release notes around the concrete unconditional results proved (for example, *closed-form Christoffel congruences and perturbed Sturmian `{2, 3}`-unit reductions*, `$p$-adic` two-logarithm prime growth, or *linear-stopping-time quasi-polylogarithmic natural density `1`*), never overclaiming toward unproved global conjectures. Leading with exact, sober theorem titles signals rigour immediately to both number theorists and the Lean Zulip community.

## 3. Standard Git-Push + Zenodo Sync Protocol

Execute these steps whenever pushing new repository commits:

1. **Bump semantic version and update metadata (pre-commit):**
   ```bash
   python3 scripts/zenodo_deposit.py --bump patch
   ```
   (Use `--bump minor` for major new theorem/module additions; verify `.zenodo.json` description reflects the current suites and `CITATION.cff` `doi:` remains `10.5281/zenodo.24750297`.)
2. **Stage explicitly by file path and commit cleanly:**
   ```bash
   git add CITATION.cff .zenodo.json <explicit-changed-files...>
   git commit -m "Feat/Chore: <summary>"
   ```
3. **Tag, push branch + tag, and publish new Zenodo Version DOI:**
   ```bash
   python3 scripts/zenodo_deposit.py --sync-push
   ```
   What `--sync-push` does automatically:
   - Reads `vX.Y.Z` from `CITATION.cff` and creates annotated tag `vX.Y.Z` on `HEAD` (or verifies an existing `vX.Y.Z` tag points to `HEAD`).
   - Runs `git push origin main vX.Y.Z`.
   - Checks Zenodo `GET /api/deposit/depositions?size=100` for Concept RecID `24750297`. If `vX.Y.Z` is already published, exits cleanly (`ZENODO_ALREADY_AT_VERSION`).
   - Calls `POST /api/deposit/depositions/<latest_id>/actions/newversion`, deletes inherited draft files, packages `git archive` cleanly from tag `vX.Y.Z`, uploads `dist/collatz-lean4-draft-manuscripts-vX.Y.Z.zip`, updates metadata (`publication_date` + `.zenodo.json`), and calls `actions/publish`.

## 4. Manual / Idempotent Recovery

If a commit and tag were already pushed without running `--sync-push`:

```bash
python3 scripts/zenodo_deposit.py --version vX.Y.Z --git-ref vX.Y.Z --new-version --publish
```

If Zenodo rejects REST `actions/newversion` because a specific version is GitHub-release managed, create a GitHub Release on the already-pushed tag (`gh release create vX.Y.Z --generate-notes`) without creating a separate Concept DOI.

<!-- APAF Bioinformatics | .agents/skills/zenodo-git-push-sync/SKILL.md | Approved | 2026-12-23 -->
