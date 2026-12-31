#!/usr/bin/env python3
"""Comprehensive Playwright automated debugger for Collatz Wall Observatory.

Strictly loop-free (zero imperative for/while loops) and zero em dashes.
Tests both http://127.0.0.1:<port>/ and direct file:// loading, validates all
mathematical invariants, exercises every tab/control, checks responsive layout
and Light Mode, and saves full-page screenshots to `screenshots/` in the workspace root.
"""

from __future__ import annotations

from functools import partial, reduce
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import sys
import threading
from typing import Any, Callable, Dict, List, Tuple

from playwright.sync_api import Page, sync_playwright

APP_DIR = Path(__file__).resolve().parents[1]
INDEX_HTML = APP_DIR / "index.html"
PLAN_NOTE = Path(
    "/Users/ignatiuspang/Workings/2026/collatz_lean/notes/"
    "COLLATZ_WALL_OBSERVATORY_WEB_PLAN_20261224.md"
)
SCREENSHOT_DIR = APP_DIR.parents[1] / "screenshots"
EM_DASH = "\u2014"


class _QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return


def _start_ephemeral_server() -> Tuple[ThreadingHTTPServer, str, threading.Thread]:
    handler = partial(_QuietHandler, directory=str(APP_DIR))
    server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
    port = int(server.server_address[1])
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    return server, f"http://127.0.0.1:{port}/", thread


def _check_source_no_em_dash() -> None:
    files = list(
        filter(
            lambda p: p.is_file() and p.suffix in {".html", ".css", ".js", ".py", ".md"},
            sorted(APP_DIR.rglob("*")),
        )
    )
    hits = list(filter(lambda p: EM_DASH in p.read_text(encoding="utf-8"), files))
    assert not hits, f"Em dash U+2014 found in source files: {hits}"
    assert PLAN_NOTE.is_file(), f"Missing plan note: {PLAN_NOTE}"
    assert EM_DASH not in PLAN_NOTE.read_text(encoding="utf-8"), (
        f"Em dash U+2014 found in plan note: {PLAN_NOTE}"
    )


def _assert_no_overflow_and_no_em_dash(page: Page, label: str) -> None:
    stats = page.evaluate(
        """() => ({
            scrollW: document.documentElement.scrollWidth,
            innerW: window.innerWidth,
            hasEmDash: document.body.innerText.includes('\\u2014')
        })"""
    )
    assert not stats["hasEmDash"], f"Em dash rendered in DOM on {label}"
    assert stats["scrollW"] <= stats["innerW"] + 2, (
        f"Horizontal overflow on {label}: scrollWidth={stats['scrollW']} > innerWidth={stats['innerW']}"
    )


def _assert_canvas_sizes(page: Page, canvas_ids: Tuple[str, ...], label: str) -> None:
    def _chk(cid: str) -> None:
        box = page.locator(f"#{cid}").bounding_box()
        assert box is not None, f"Missing canvas #{cid} on {label}"
        assert box["width"] >= 240 and box["height"] >= 160, (
            f"Undersized canvas #{cid} on {label}: {box}"
        )

    _ = tuple(map(_chk, canvas_ids))


def _set_range(page: Page, selector: str, value: str) -> None:
    page.evaluate(
        """([sel, val]) => {
            const el = document.querySelector(sel);
            el.value = val;
            el.dispatchEvent(new Event('input', { bubbles: true }));
        }""",
        [selector, value],
    )


def _verify_tab1_map(page: Page) -> Dict[str, Any]:
    wall_ids = ("wall-1a", "wall-1b", "wall-1c", "wall-2", "wall-3")

    def _click_wall(wid: str) -> str:
        page.locator(f"g[data-node-id='{wid}']").click()
        return page.locator("#insp-title").inner_text()

    titles = list(map(_click_wall, wall_ids))
    assert len(set(titles)) == 5, f"Expected 5 distinct wall titles, got {titles}"
    page.locator("g[data-node-id='wall-1b']").click()
    page.wait_for_timeout(120)
    guide_len = len(page.locator("#tab-map .guide-card").inner_text())
    assert guide_len >= 120, f"Tab 1 guide text too short: {guide_len}"
    assert page.locator("#tab-map .glossary-item").count() == 6
    _assert_canvas_sizes(page, ("canvas-landscape-quadrant",), "tab1-landscape-quadrant")
    page.select_option("#quadrant-filter", "lean_ext")
    page.wait_for_timeout(100)
    q_lean = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().landscape2026")
    assert q_lean["quadrantFilter"] == "lean_ext" and q_lean["quadrantCount"] == 6, f"Bad quadrant filter: {q_lean}"
    page.select_option("#quadrant-filter", "all")
    page.wait_for_timeout(120)
    q_all = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().landscape2026")
    assert q_all["quadrantCount"] == 13, f"Expected 13 quadrant nodes, got {q_all}"
    page.locator("#canvas-landscape-quadrant").screenshot(path=str(SCREENSHOT_DIR / "tab1_landscape_quadrant_dark.png"))

    # Phase 18: Flagship Showcase & 32 Challenge.lean / AtlasChallenge.lean Contracts
    _assert_canvas_sizes(page, ("canvas-flagship-triptych",), "tab1-flagship-triptych")
    fs_snap = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().flagshipShowcase")
    assert fs_snap["totalContracts"] == 32 and fs_snap["sbContracts"] == 20 and fs_snap["atlasContracts"] == 6 and fs_snap["ptContracts"] == 6, (
        f"Bad contract counts: {fs_snap}"
    )
    assert fs_snap["phase4PrimesCount"] == 7 and fs_snap["p5TwinTopM"] == 13 and abs(fs_snap["p5TwinMinH13"] - 0.0022049) < 1e-6

    def _chk_cc_group(pair: tuple) -> int:
        grp, expected = pair
        page.locator(f"#challenge-filter-bar .cluster-btn[data-group='{grp}']").click()
        page.wait_for_timeout(50)
        cnt = page.locator("#challenge-contracts-list .contract-row").count()
        assert cnt == expected, f"Challenge group {grp}: expected {expected}, got {cnt}"
        return cnt

    _ = tuple(map(_chk_cc_group, (("ALL", 32), ("posttao", 6), ("sb_atlas", 6), ("sb_kirch", 10), ("sb_wall1", 6), ("sb_fast", 4), ("ALL", 32))))
    page.locator("#challenge-contracts-list .contract-row[data-cid='at-1']").click()
    page.wait_for_timeout(60)
    atlas_txt = page.locator("#challenge-contract-detail").inner_text()
    assert "AtlasChallenge.odd_prime_l2_supercritical_iff_eq_five" in atlas_txt
    assert "stern-brocot-delta2-cycles/lean4/AtlasChallenge.lean" in atlas_txt
    page.locator("#challenge-contracts-list .contract-row[data-cid='pt-2']").click()
    page.wait_for_timeout(60)
    detail_txt = page.locator("#challenge-contract-detail").inner_text()
    assert "PostTaoChallenge.collatz_fixed_barrier_sharp_cramer_ceiling" in detail_txt
    assert "post-tao-density-bridge/lean4/Challenge.lean" in detail_txt

    page.locator("#flagship-showcase-card").screenshot(path=str(SCREENSHOT_DIR / "flagship_showcase_dark.png"))
    page.select_option("#flagship-view-mode", "ladder")
    page.select_option("#flagship-ladder-scale", "linear")
    page.wait_for_timeout(120)
    page.locator("#canvas-flagship-triptych").screenshot(path=str(SCREENSHOT_DIR / "flagship_ladder_linear_dark.png"))
    page.select_option("#flagship-view-mode", "phase4")
    page.wait_for_timeout(100)
    page.locator("#canvas-flagship-triptych").screenshot(path=str(SCREENSHOT_DIR / "flagship_phase4_dark.png"))
    page.select_option("#flagship-view-mode", "p5twin")
    page.wait_for_timeout(100)
    page.locator("#canvas-flagship-triptych").screenshot(path=str(SCREENSHOT_DIR / "flagship_p5twin_dark.png"))
    page.select_option("#flagship-view-mode", "triptych")
    page.select_option("#flagship-ladder-scale", "log")
    page.wait_for_timeout(100)

    _assert_no_overflow_and_no_em_dash(page, "tab1-map")
    page.screenshot(path=str(SCREENSHOT_DIR / "tab1_map_dark.png"), full_page=True)
    return {"tab1_wall_titles": titles, "guide_len": guide_len, "quadrant_count": q_all["quadrantCount"], "challenge_contracts": 32}


def _verify_tab2_wall1(page: Page) -> Dict[str, Any]:
    page.locator("#tab-btn-wall1").click()
    page.wait_for_timeout(180)
    _assert_canvas_sizes(
        page,
        ("canvas-ballot-cone", "canvas-residue-circle", "canvas-fourier-mellin", "canvas-ray-phasor"),
        "tab2-wall1",
    )

    # Unrestricted L = 10
    snap_all = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().w1")
    snap_ray1 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().ray")
    assert abs(snap_all["reOddFrac"] - 0.5) < 1e-6 and abs(snap_all["imOddFrac"] - 0.5) < 1e-6, (
        f"#615 50/50 odd-frequency Parseval failed: {snap_all}"
    )
    assert snap_all["imIdentityErr"] < 1e-9, f"#614 Im pairing failed: {snap_all}"
    assert snap_all["windowReconErr"] < 1e-9, f"Window recon failed: {snap_all}"
    assert snap_all["sVar"] + 1e-9 >= snap_all["slidePoissonFloor"], (
        f"#612 Poisson variance floor violated: {snap_all}"
    )
    assert snap_ray1["adamsErr"] < 1e-11 and snap_ray1["reciprocityErr"] < 1e-11, (
        f"MO-Q1 ray a=1 failed: {snap_ray1}"
    )

    # Test composite rays a = 5 and a = 7
    page.select_option("#w1-ray-a", "5")
    page.wait_for_timeout(80)
    snap_ray5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().ray")
    assert snap_ray5["oddA"] == 5 and snap_ray5["adamsErr"] < 1e-11 and snap_ray5["reciprocityErr"] < 1e-11

    page.select_option("#w1-ray-a", "7")
    page.wait_for_timeout(80)
    snap_ray7 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().ray")
    assert snap_ray7["oddA"] == 7 and snap_ray7["adamsErr"] < 1e-11 and snap_ray7["reciprocityErr"] < 1e-11

    page.locator("#exp-w1-ray5").click()
    page.wait_for_timeout(120)
    snap_ray5_exp = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().ray")
    assert snap_ray5_exp["oddA"] == 5 and "composite ray 5" in page.locator("#exp-w1-feedback").inner_text()
    assert page.locator("#tab-wall1 .chart-caption").count() >= 4
    page.screenshot(path=str(SCREENSHOT_DIR / "tab2_wall1_dark.png"), full_page=True)
    page.select_option("#w1-ray-a", "1")

    # Test L = 11 and 00-free vs 000-free spike behaviour
    _set_range(page, "#w1-L", "11")
    page.wait_for_timeout(180)
    snap_l11 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().w1")
    assert snap_l11["L"] == 11 and snap_l11["count"] > snap_all["count"]

    page.select_option("#w1-filter", "no00")
    page.wait_for_timeout(120)
    snap_00 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().w1")

    page.select_option("#w1-filter", "no000")
    page.wait_for_timeout(120)
    snap_000 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().w1")

    assert snap_00["boundarySpikeMag"] < snap_l11["boundarySpikeMag"], (
        f"Expected 00-free spike < unrestricted: {snap_00} vs {snap_l11}"
    )

    # Test 1^L excision toggle
    page.locator("#w1-excise").check()
    page.wait_for_timeout(100)
    snap_exc = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().w1")
    assert snap_exc["count"] == snap_000["count"] - 1
    page.locator("#w1-excise").uncheck()
    page.select_option("#w1-filter", "all")
    _set_range(page, "#w1-L", "10")
    page.wait_for_timeout(100)

    _assert_no_overflow_and_no_em_dash(page, "tab2-wall1")
    return {
        "l10_odd_re_im": [round(snap_all["reOddFrac"], 6), round(snap_all["imOddFrac"], 6)],
        "im_identity_err": snap_all["imIdentityErr"],
        "mo_q1_adams_err": snap_ray5["adamsErr"],
        "mo_q1_recip_err": snap_ray5["reciprocityErr"],
        "spike_l11_all": round(snap_l11["boundarySpikeMag"], 6),
        "spike_l11_00free": round(snap_00["boundarySpikeMag"], 6),
        "spike_l11_000free": round(snap_000["boundarySpikeMag"], 6),
    }


def _verify_tab3_phase(page: Page) -> Dict[str, Any]:
    page.locator("#tab-btn-phase").click()
    page.wait_for_timeout(180)
    _assert_canvas_sizes(page, ("canvas-phase-2d", "canvas-carry-matrix", "canvas-mitm-lock"), "tab3-phase")

    # Click #621 clumped wedge (Gamma* < 0)
    page.locator("button.lm-btn[data-lm='wedge']").click()
    page.wait_for_timeout(100)
    txt_wedge = page.locator("#phase-status-badge").inner_text()
    assert "Subcritical" in txt_wedge, f"Expected wedge Subcritical, got {txt_wedge}"

    # Click Collatz Bulk (Gamma* > 0)
    page.locator("button.lm-btn[data-lm='collatz-bulk']").click()
    page.wait_for_timeout(100)
    txt_bulk = page.locator("#phase-status-badge").inner_text()
    assert "Supercritical" in txt_bulk, f"Expected bulk Supercritical, got {txt_bulk}"

    # Exercise orbit presets and custom seed
    page.select_option("#orbit-preset", "3x-1@5")
    page.wait_for_timeout(80)
    page.select_option("#orbit-preset", "3x+1@703")
    page.wait_for_timeout(80)
    page.fill("#orbit-custom-seed", "97")
    page.locator("#orbit-run-btn").click()
    page.wait_for_timeout(100)
    snap_orb = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().orbit")
    assert snap_orb["seed"] == "97" and snap_orb["steps"] > 20

    page.locator("#exp-p-foil5").click()
    page.wait_for_timeout(80)
    snap_foil5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().orbit")
    assert snap_foil5["seed"] == "5", f"Expected foil5 seed '5', got {snap_foil5}"
    assert page.locator("#tab-phase .chart-caption").count() >= 3

    # Restore showcase preset and verify MITM / MO-Q2 invariants
    page.select_option("#orbit-preset", "3x+1@703")
    page.locator("button.lm-btn[data-lm='wedge']").click()
    page.wait_for_timeout(140)
    snap_mitm = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().mitm")
    assert snap_mitm["pastViolations"] == 0 and snap_mitm["futureViolations"] == 0, (
        f"#597 MITM lock violations on 3x+1@703: {snap_mitm}"
    )
    assert snap_mitm["chainViolations"] == 0 and snap_mitm["chainCount"] >= 3, (
        f"MO-Q2 chain check failed on 3x+1@703: {snap_mitm}"
    )
    _assert_canvas_sizes(page, ("canvas-ab-grid-748",), "tab3-ab748")
    page.locator("#foil-prop-gowers").check()
    page.wait_for_timeout(100)
    snap_l26_p3 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().landscape2026")
    assert snap_l26_p3["ab748SubHalfCount"] == 12
    assert "post235" in snap_l26_p3["foilHitIds"], f"Expected post235 foil hit: {snap_l26_p3}"
    page.locator("#wall1c-748-foil-card").screenshot(path=str(SCREENSHOT_DIR / "tab3_ab748_foil_dark.png"))
    page.locator("#foil-prop-gowers").uncheck()

    # Phase 16: Wall 1C Deep Figures Explorer (4 interactive views)
    _assert_canvas_sizes(page, ("canvas-w1c-deep-figures",), "tab3-w1c-deep-figures")

    def _cap_w1c(vk: str) -> str:
        page.select_option("#w1c-fig-view", vk)
        page.wait_for_timeout(120)
        page.locator("#canvas-w1c-deep-figures").screenshot(path=str(SCREENSHOT_DIR / f"w1c_web_{vk}_dark.png"))
        return page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall1cDeepFigures.view")

    w1c_views = list(map(_cap_w1c, ("fig1", "fig2", "fig3", "fig4")))
    assert w1c_views == ["fig1", "fig2", "fig3", "fig4"], f"Bad w1c views: {w1c_views}"
    snap_w1c = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall1cDeepFigures")
    assert snap_w1c["christoffel74"] == "303" and snap_w1c["floorAlpha74"] == "357"
    assert snap_w1c["christoffel85"] == "957" and snap_w1c["post235Err"] == 0
    assert snap_w1c["h2M1Count"] == 1 and snap_w1c["necklace3x1IntHits"] == 0 and snap_w1c["necklaceFoilIntHits"] == 4
    page.select_option("#w1c-fig-view", "fig1")
    page.wait_for_timeout(100)

    _assert_no_overflow_and_no_em_dash(page, "tab3-phase")
    page.screenshot(path=str(SCREENSHOT_DIR / "tab3_phase_dark.png"), full_page=True)
    return {
        "wedge_badge": txt_wedge,
        "bulk_badge": txt_bulk,
        "custom_seed_steps": snap_orb["steps"],
        "mitm_703": snap_mitm,
        "ab748_sub_half": snap_l26_p3["ab748SubHalfCount"],
        "foil_hits_with_gowers": snap_l26_p3["foilHitIds"],
        "w1c_deep_figures": snap_w1c,
    }


def _verify_tab4_wall3(page: Page) -> Dict[str, Any]:
    page.locator("#tab-btn-wall3").click()
    page.wait_for_timeout(180)
    _assert_canvas_sizes(
        page,
        (
            "canvas-kirch-vec",
            "canvas-kirch-phase",
            "canvas-kirch-nilp",
            "canvas-w3-singularity",
            "canvas-w3-conductor",
            "canvas-w3-ladder",
            "canvas-w3-power653",
            "canvas-w3-doob664",
            "canvas-w3-dv666",
            "canvas-w3-q1tower",
            "canvas-w3-sawtooth",
            "canvas-w3-binding",
            "canvas-w3-doob-phase",
            "canvas-w3-dual-nu",
            "canvas-w3-additive-fft",
            "canvas-wall2-race",
            "canvas-wall3-closure",
            "canvas-w3-v173-frontier",
        ),
        "tab4-wall3",
    )

    # 1. p = 3, r = 3, s = 1, A = inf (#623 / #628) + #649-#651 live frontier checks
    snap_p3 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().kirchhoff")
    snap_w3f = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Frontier")
    assert snap_p3["yStar"] == 26, f"Expected Kakutani y_* = 26, got {snap_p3}"
    assert snap_p3["rank1ResAtR"] < 1e-11, f"Expected rank-1 collapse < 1e-11, got {snap_p3}"
    assert snap_w3f["kp"]["alphaKP"] > 1.0 and not snap_w3f["kp"]["lt3940"], f"Expected p=3 unfrozen, got {snap_w3f}"
    assert snap_w3f["conductor"]["p"] == 3 and snap_w3f["conductor"]["k"] == 3
    assert snap_w3f["conductor"]["orthErr"] < 1e-12 and snap_w3f["conductor"]["c0Err"] < 1e-12, f"Bad #651 orth/c0: {snap_w3f}"
    assert snap_w3f["conductor"]["maxShiftErr"] < 1e-12 and snap_w3f["conductor"]["nilpErr"] < 1e-12, f"Bad #651 shift/nilp: {snap_w3f}"
    assert snap_w3f["bellman"]["eqErr"] < 1e-9, f"Bad live Bellman eqErr: {snap_w3f}"

    # Guided experiments 4 & 5 (#649/#650 freezing toggle, #651 p=3,k=3 & p=5,k=2)
    page.locator("#exp-w3-kp").click()
    page.wait_for_timeout(120)
    snap_w3f_p5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Frontier")
    assert snap_w3f_p5["kp"]["p"] == 5 and snap_w3f_p5["kp"]["alphaKP"] < 1.0 and snap_w3f_p5["kp"]["lt3940"], (
        f"Expected p=5 frozen, got {snap_w3f_p5}"
    )
    page.select_option("#w3-cond-select", "5:2")
    page.wait_for_timeout(120)
    snap_cond_52 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Frontier.conductor")
    assert snap_cond_52["p"] == 5 and snap_cond_52["k"] == 2
    assert snap_cond_52["orthErr"] < 1e-12 and snap_cond_52["c0Err"] < 1e-12
    assert snap_cond_52["maxShiftErr"] < 1e-12 and snap_cond_52["nilpErr"] < 1e-12
    page.locator("#exp-w3-cond").click()
    page.wait_for_timeout(100)
    page.locator("#exp-w3-kp").click()
    page.wait_for_timeout(100)

    # 2. p = 3, A = 3 vs A = 4 (#626 dichotomy)
    page.select_option("#k-A", "3")
    page.wait_for_timeout(100)
    snap_a3 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().kirchhoff")
    assert snap_a3["sStar"] is None, f"Expected A=3 subcritical (sStar=None), got {snap_a3}"

    page.select_option("#k-A", "4")
    page.wait_for_timeout(100)
    snap_a4 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().kirchhoff")
    assert snap_a4["sStar"] is not None and 0.60 < snap_a4["sStar"] < 0.6667, (
        f"Expected A=4 root in (3/5, 2/3), got {snap_a4}"
    )

    # 3. p = 7, r = 1, A = inf (#625 dead cosets {3, 5, 6})
    page.select_option("#k-p", "7")
    page.select_option("#k-A", "inf")
    _set_range(page, "#k-r", "1")
    page.wait_for_timeout(120)
    snap_p7 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().kirchhoff")
    assert snap_p7["deadCosets"] == [3, 5, 6], f"Expected dead cosets [3,5,6], got {snap_p7}"
    assert snap_p7["rank1ResAtR"] < 1e-11

    page.locator("#exp-w3-dead7").click()
    page.wait_for_timeout(100)
    snap_d7_exp = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().kirchhoff")
    assert snap_d7_exp["deadCosets"] == [3, 5, 6]
    assert page.locator("#tab-wall3 .chart-caption").count() >= 5

    # Guided experiment 6 (#653 power scaling & B=10 ladder) + barrier families sum check
    page.locator("#exp-w3-653").click()
    page.wait_for_timeout(120)
    snap_653 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Power653")
    fam_sum = page.evaluate(
        "() => window.CollatzObservatory.DATA.BARRIER_FAMILIES.reduce((a, f) => a + f.count, 0)"
    )
    assert snap_653["powerScalingOk"] is True and snap_653["margin"] >= -1e-11, (
        f"#653 power scaling failed: {snap_653}"
    )
    assert snap_653["p"] == 3 and abs(snap_653["alpha"] - 0.8) < 1e-6, (
        f"Unexpected #653 experiment state: {snap_653}"
    )
    assert "0.917079" in page.locator("#m-w3-b10").inner_text() or "0.917079" in page.locator("#t4-653-live").inner_text()
    assert fam_sum == 681, f"Expected BARRIER_FAMILIES sum 681, got {fam_sum}"

    # Guided experiment 7 (#664-#667 Doob, DV & free energy) toggles p=3 -> p=5 -> p=3
    page.locator("#exp-w3-666").click()
    page.wait_for_timeout(120)
    snap_666_p5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Dv666")
    assert snap_666_p5["p"] == 5 and snap_666_p5["allOk"] is True, f"Bad #666/#667 p=5: {snap_666_p5}"
    assert snap_666_p5["dvErr"] < 1e-10 and snap_666_p5["mrevErr"] < 1e-10 and snap_666_p5["revNilpErr"] < 1e-11
    assert snap_666_p5["qMax"] > 2.5 and snap_666_p5["foil2Ok"] is True and snap_666_p5["dpOk"] is True
    assert snap_666_p5["fe667Ok"] is True and snap_666_p5["feResidual"] < 1e-11
    assert abs(snap_666_p5["vBar"] - 5.2066) < 0.005, f"Unexpected p=5 vBar: {snap_666_p5}"

    page.locator("#exp-w3-666").click()
    page.wait_for_timeout(120)
    snap_666_p3 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Dv666")
    assert snap_666_p3["p"] == 3 and snap_666_p3["allOk"] is True, f"Bad #666/#667 p=3: {snap_666_p3}"
    assert snap_666_p3["dvErr"] < 1e-10 and snap_666_p3["mrevErr"] < 1e-10 and snap_666_p3["revNilpErr"] < 1e-11
    assert snap_666_p3["qMax"] < 1.5 and snap_666_p3["pinsker664Ok"] is True and snap_666_p3["dpOk"] is True
    assert snap_666_p3["fe667Ok"] is True and snap_666_p3["feResidual"] < 1e-11
    assert abs(snap_666_p3["vBar"] - 2.9818) < 0.005 and abs(snap_666_p3["phi1"] - 0.1647) < 0.002, (
        f"Unexpected p=3 #667 values: {snap_666_p3}"
    )

    # Guided experiment 8 (#668-#677 Q1 tower & 4-regime gate) toggles p=3 -> p=5 -> p=3
    page.locator("#exp-w3-677").click()
    page.wait_for_timeout(120)
    snap_677_p5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Q1Tower")
    assert snap_677_p5["p"] == 5 and abs(snap_677_p5["alpha"] - 0.65) < 1e-6, f"Bad #677 p5 state: {snap_677_p5}"
    assert snap_677_p5["allOk"] is True and snap_677_p5["cF2Err"] < 1e-12 and snap_677_p5["kpDerivErr"] < 1e-7
    assert snap_677_p5["fourRegimeKpSeparates"] is True and snap_677_p5["p5TwinL2Diverges"] is True
    assert snap_677_p5["l2Diverges"] is True and snap_677_p5["kpEntropy"] < 0

    page.locator("#exp-w3-677").click()
    page.wait_for_timeout(120)
    snap_677_p3 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Q1Tower")
    assert snap_677_p3["p"] == 3 and abs(snap_677_p3["alpha"] - 1.0) < 1e-6, f"Bad #677 p3 state: {snap_677_p3}"
    assert snap_677_p3["allOk"] is True and snap_677_p3["cF2Err"] < 1e-12 and snap_677_p3["kpDerivErr"] < 1e-7
    assert snap_677_p3["factorErr"] < 1e-11 and abs(snap_677_p3["cMinTwoBranch"] - (3.0 / 64.0)) < 1e-12
    assert snap_677_p3["inUniformUnitBand"] is True and snap_677_p3["kpEntropy"] < 0
    assert page.locator("#t4-677-tbody tr").count() == 10, "Expected 10 rows in #668-#677 milestone table"

    # Phase 9: Sawtooth & Binding-Policy Microscope checks (default p3_a1 + B=5, then toggle B=6 / p5_twin B=4)
    snap_saw_def = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Sawtooth")
    snap_bind_def = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Binding")
    assert snap_saw_def["regimeId"] == "p3_a1" and snap_saw_def["allOk"] is True, f"Bad sawtooth default: {snap_saw_def}"
    assert snap_saw_def["maxM"] == 8 and abs(snap_saw_def["topArgmaxTheta"] - 0.5) < 1e-9
    assert snap_saw_def["maxMeanErr"] < 1e-10 and snap_saw_def["maxRecErr"] < 1e-10
    assert snap_bind_def["p"] == 3 and snap_bind_def["B"] == 5 and snap_bind_def["allOk"] is True, (
        f"Bad binding default: {snap_bind_def}"
    )
    assert abs(snap_bind_def["rhoB"] - 0.807270) < 1e-4 and snap_bind_def["bellmanGap"] < 1e-6

    # Guided experiment 9 -> first click loads p3_a1 + B=6 (N=486)
    page.locator("#exp-w3-micro").click()
    page.wait_for_timeout(180)
    snap_bind_b6 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Binding")
    assert snap_bind_b6["p"] == 3 and snap_bind_b6["B"] == 6 and snap_bind_b6["nStates"] == 486
    assert snap_bind_b6["allOk"] is True and abs(snap_bind_b6["rhoB"] - 0.830458) < 1e-4, (
        f"Bad B=6 binding: {snap_bind_b6}"
    )
    saw_png = page.evaluate("() => document.getElementById('canvas-w3-sawtooth').toDataURL('image/png').slice(0, 22)")
    bind_png = page.evaluate("() => document.getElementById('canvas-w3-binding').toDataURL('image/png').slice(0, 22)")
    assert saw_png == "data:image/png;base64," and bind_png == "data:image/png;base64,"
    page.locator("#canvas-w3-sawtooth").screenshot(path=str(SCREENSHOT_DIR / "w3_sawtooth_dark.png"))
    page.locator("#canvas-w3-binding").screenshot(path=str(SCREENSHOT_DIR / "w3_binding_dark.png"))

    # Second click loads #650-subcritical p3_a150 (alpha=1.50 > alpha_KP=1.355) + p=3, B=6 (N=486)
    page.locator("#exp-w3-micro").click()
    page.wait_for_timeout(200)
    snap_saw_a150 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Sawtooth")
    snap_bind_a150 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Binding")
    assert snap_saw_a150["regimeId"] == "p3_a150" and snap_saw_a150["allOk"] is True, (
        f"Bad p3_a150 sawtooth: {snap_saw_a150}"
    )
    assert (
        snap_bind_a150["p"] == 3
        and snap_bind_a150["B"] == 6
        and abs(snap_bind_a150["alpha"] - 1.5) < 1e-6
        and snap_bind_a150["nStates"] == 486
    ), f"Bad p3_a150 B=6 state: {snap_bind_a150}"
    assert snap_bind_a150["allOk"] is True, f"Bad p3_a150 B=6 binding: {snap_bind_a150}"
    page.locator("#canvas-w3-sawtooth").screenshot(path=str(SCREENSHOT_DIR / "w3_sawtooth_p3_a150_dark.png"))
    page.locator("#canvas-w3-binding").screenshot(path=str(SCREENSHOT_DIR / "w3_binding_p3_a150_dark.png"))

    # Third click loads p5_twin (M=2..5) + p=5, B=4 (N=500)
    page.locator("#exp-w3-micro").click()
    page.wait_for_timeout(200)
    snap_saw_p5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Sawtooth")
    snap_bind_p5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3Binding")
    assert snap_saw_p5["regimeId"] == "p5_twin" and snap_saw_p5["allOk"] is True, f"Bad p5 sawtooth: {snap_saw_p5}"
    assert abs(snap_saw_p5["topArgmaxTheta"] - 0.2572) < 1e-4, f"Expected p5 M=5 pole at 0.2572, got {snap_saw_p5}"
    assert snap_bind_p5["p"] == 5 and snap_bind_p5["B"] == 4 and snap_bind_p5["nStates"] == 500
    assert snap_bind_p5["allOk"] is True, f"Bad p5 B=4 binding: {snap_bind_p5}"
    page.locator("#canvas-w3-sawtooth").screenshot(path=str(SCREENSHOT_DIR / "w3_sawtooth_p5_dark.png"))
    page.locator("#canvas-w3-binding").screenshot(path=str(SCREENSHOT_DIR / "w3_binding_p5_dark.png"))

    # Fourth click restores p3_a1 + B=6 showcase state for full-page Tab 4 screenshot
    page.locator("#exp-w3-micro").click()
    page.wait_for_timeout(160)

    # Phase 10: Deep Q1 Diagnostic Portraits (Plots 3, 2, 1)
    # Default state: p3 B=8 (N=4,374) Doob Cloud & Dual nu_B + Additive FFT L=5, r=2 (M=10)
    snap_dp3 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3DoobPhase")
    snap_nu3 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3DualNu")
    snap_fft52 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3AdditiveFft")
    assert snap_dp3["pairId"] == "p3" and snap_dp3["B"] == 8 and snap_dp3["nStates"] == 4374 and snap_dp3["allOk"] is True
    assert snap_dp3["left"]["qMax"] < 1.55 and snap_dp3["right"]["qMax"] > 2.0
    assert snap_dp3["left"]["bellmanGap"] < 1e-6 and snap_dp3["right"]["bellmanGap"] < 1e-6
    assert snap_nu3["pairId"] == "p3" and snap_nu3["B"] == 8 and snap_nu3["allOk"] is True
    assert snap_nu3["top"]["eqErr"] < 1e-8 and snap_nu3["bottom"]["eqErr"] < 1e-8
    assert snap_nu3["top"]["hDim"] > snap_nu3["bottom"]["hDim"]
    assert snap_fft52["L"] == 5 and snap_fft52["r"] == 2 and snap_fft52["allOk"] is True
    assert snap_fft52["maxParsevalErr"] < 1e-10
    assert abs(snap_fft52["p3_a1"]["maxHi"] - 0.214674) < 1e-4
    assert abs(snap_fft52["p3_a1"]["l1Hi"] - 217.2982) < 0.05
    assert page.evaluate("() => document.getElementById('canvas-w3-doob-phase').toDataURL('image/png').slice(0, 22)") == "data:image/png;base64,"
    assert page.evaluate("() => document.getElementById('canvas-w3-dual-nu').toDataURL('image/png').slice(0, 22)") == "data:image/png;base64,"
    assert page.evaluate("() => document.getElementById('canvas-w3-additive-fft').toDataURL('image/png').slice(0, 22)") == "data:image/png;base64,"
    page.locator("#canvas-w3-doob-phase").screenshot(path=str(SCREENSHOT_DIR / "w3_plot3_doob_phase_p3_dark.png"))
    page.locator("#canvas-w3-dual-nu").screenshot(path=str(SCREENSHOT_DIR / "w3_plot2_dual_nu_p3_dark.png"))
    page.locator("#canvas-w3-additive-fft").screenshot(path=str(SCREENSHOT_DIR / "w3_plot1_additive_fft_L5r2_dark.png"))

    # Guided experiment 10 toggles to p5 B=5 (N=2,500) + Additive FFT L=6, r=2 (M=12)
    page.locator("#exp-w3-deep").click()
    page.wait_for_timeout(300)
    snap_dp5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3DoobPhase")
    snap_nu5 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3DualNu")
    snap_fft62 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3AdditiveFft")
    assert snap_dp5["pairId"] == "p5" and snap_dp5["B"] == 5 and snap_dp5["nStates"] == 2500 and snap_dp5["allOk"] is True
    assert snap_nu5["pairId"] == "p5" and snap_nu5["B"] == 5 and snap_nu5["allOk"] is True
    assert snap_nu5["top"]["eqErr"] < 1e-8 and snap_nu5["bottom"]["eqErr"] < 1e-8
    assert snap_nu5["top"]["hDim"] > snap_nu5["bottom"]["hDim"]
    assert snap_fft62["L"] == 6 and snap_fft62["r"] == 2 and snap_fft62["allOk"] is True
    assert abs(snap_fft62["p3_a1"]["maxHi"] - 0.152564) < 1e-4
    assert abs(snap_fft62["p3_a150"]["maxHi"] - 0.503421) < 1e-4
    assert abs(snap_fft62["sb677_zc"]["maxHi"] - 0.459397) < 1e-4
    page.locator("#canvas-w3-doob-phase").screenshot(path=str(SCREENSHOT_DIR / "w3_plot3_doob_phase_p5_dark.png"))
    page.locator("#canvas-w3-dual-nu").screenshot(path=str(SCREENSHOT_DIR / "w3_plot2_dual_nu_p5_dark.png"))
    page.locator("#canvas-w3-additive-fft").screenshot(path=str(SCREENSHOT_DIR / "w3_plot1_additive_fft_L6r2_dark.png"))

    # Also test Plot 1 L=4, r=3 (M=12)
    page.select_option("#w3-addfft-config", "4:3")
    page.wait_for_timeout(300)
    snap_fft43 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().wall3AdditiveFft")
    assert snap_fft43["L"] == 4 and snap_fft43["r"] == 3 and snap_fft43["allOk"] is True
    assert abs(snap_fft43["p3_a1"]["maxHi"] - 0.262118) < 1e-4
    assert abs(snap_fft43["p3_a1"]["l1Hi"] - 1171.1779) < 0.1
    page.locator("#canvas-w3-additive-fft").screenshot(path=str(SCREENSHOT_DIR / "w3_plot1_additive_fft_L4r3_dark.png"))

    # Restore p=3 showcase state for full-page screenshot
    page.locator("#exp-w3-deep").click()
    page.wait_for_timeout(200)

    # Phase 15: Wall 2 Fixed-Barrier Race (Log vs Linear) & Wall 3 Closure Story / Trichotomy
    page.select_option("#w2-race-scale", "log")
    page.wait_for_timeout(120)
    snap_l26_log = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().landscape2026")
    assert snap_l26_log["w2RaceScale"] == "log"
    assert abs(snap_l26_log["pt337SupremumC"] - 0.05004447) < 1e-6
    assert abs(snap_l26_log["rstation498C"] - 0.07014) < 1e-5
    assert abs(snap_l26_log["qStarP5"] - 1.53629) < 1e-4
    assert abs(snap_l26_log["de0664BlowupP5"] - 1.110172) < 1e-4
    assert abs(snap_l26_log["de0664DipA1"] - 1.0) < 1e-6
    page.locator("#canvas-wall2-race").screenshot(path=str(SCREENSHOT_DIR / "w2_fixed_barrier_race_log_dark.png"))
    page.locator("#exp-w2-race").click()
    page.wait_for_timeout(140)
    snap_l26_lin = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().landscape2026")
    assert snap_l26_lin["w2RaceScale"] == "linear"
    page.locator("#canvas-wall2-race").screenshot(path=str(SCREENSHOT_DIR / "w2_fixed_barrier_race_linear_dark.png"))
    page.select_option("#w2-race-scale", "log")
    page.wait_for_timeout(120)
    page.locator("#canvas-wall3-closure").screenshot(path=str(SCREENSHOT_DIR / "w3_closure_and_trichotomy_dark.png"))

    # Phase 12/13/14/15: v1.86.0 (SB #761 + PT #337) Frontier Explorer (9 views)
    def _chk_v173(vk: str) -> str:
        page.select_option("#w3-v173-view", vk)
        page.wait_for_timeout(120)
        return page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().v173Frontier.view")

    expected_views = ["req06", "req13", "req16", "req17", "req18", "req19", "req20", "sb707", "v182"]
    v173_views = list(map(_chk_v173, expected_views))
    assert v173_views == expected_views, f"Bad v173 views: {v173_views}"
    snap_v173 = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().v173Frontier")
    assert snap_v173["releaseTag"] == "v1.87.0" and snap_v173["leanDeclTotal"] == 1101
    assert snap_v173["deTotal"] == 681 and snap_v173["w3FamiliesRetired"] == 79 and snap_v173["w3FamiliesTotal"] == 168
    assert abs(snap_v173["p3_a1_beta13"] - 1.8562) < 1e-4
    assert abs(snap_v173["p3_a1_elogs13"] - 0.0396) < 1e-4
    assert snap_v173["req06_h3_m19"] == 430
    assert abs(snap_v173["p3_a1_bcond115_m16"] - 0.9845) < 1e-4
    assert abs(snap_v173["p3_a1_logkap32_m16"] - (-19.687)) < 1e-3
    assert abs(snap_v173["p3_a1_doeblin15"] - 0.149965) < 1e-5
    assert abs(snap_v173["p3_a1_sigma2_15"] - 0.258126) < 1e-5
    assert abs(snap_v173["sb707_p3a1_capD11"] - 1.3) < 1e-2
    assert abs(snap_v173["pt332_supremum_c"] - 0.01668149) < 1e-6
    assert abs(snap_v173["sb748_h3inf"] - 0.359194) < 1e-5
    page.select_option("#w3-v173-view", "req20")
    page.wait_for_timeout(120)
    page.locator("#canvas-w3-v173-frontier").screenshot(path=str(SCREENSHOT_DIR / "w3_req20_frontier_dark.png"))
    page.select_option("#w3-v173-view", "sb707")
    page.wait_for_timeout(120)
    page.locator("#canvas-w3-v173-frontier").screenshot(path=str(SCREENSHOT_DIR / "w3_sb707_frontier_dark.png"))
    page.select_option("#w3-v173-view", "v182")
    page.wait_for_timeout(120)
    page.locator("#canvas-w3-v173-frontier").screenshot(path=str(SCREENSHOT_DIR / "w3_v182_frontier_dark.png"))

    # Restore p=3, r=3, s=1 for screenshot
    page.select_option("#k-p", "3")
    _set_range(page, "#k-r", "3")
    _set_range(page, "#k-s", "1.00")
    page.wait_for_timeout(140)

    # 4. Seam2B exact BigInt cycle checks
    page.locator("button[data-seam='10']").click()
    page.wait_for_timeout(60)
    assert "Trivial Integer Cycle" in page.locator("#seam-badge").inner_text()
    page.locator("button[data-seam='11010']").click()
    page.wait_for_timeout(60)
    assert "Rational Pseudo-Cycle" in page.locator("#seam-badge").inner_text()
    assert "x_0 = 19 / 5" in page.locator("#seam-output").inner_text() or " / " in page.locator("#seam-output").inner_text()

    assert "1101 Lean 4 Decls" in page.locator("#kpi-lean-decls").inner_text(), "Missing 1101 KPI pill"
    assert "681 DE Barriers + 7 AF" in page.locator("#kpi-de-af").inner_text(), "Missing 681 DE pill"
    assert "12 Irreducible Walls" in page.locator("#kpi-12-walls").inner_text(), "Missing 12 Irreducible Walls button"
    assert "32 Challenge.lean Contracts" in page.locator("#kpi-challenge-contracts").inner_text(), "Missing 32 Challenge.lean Contracts button"
    assert "0.803196" in page.locator("#tmin-tbody").inner_text(), "Missing DE-0344 alpha_KL(8)=0.803196"
    assert "0.650919" in page.locator("#t4-tm-tbody").inner_text(), "Missing #625/#648 s_*(5)=0.650919"
    _assert_no_overflow_and_no_em_dash(page, "tab4-wall3")
    page.screenshot(path=str(SCREENSHOT_DIR / "tab4_wall3_dark.png"), full_page=True)
    return {
        "p3_r3_ystar": snap_p3["yStar"],
        "p3_r3_rank1_res": snap_p3["rank1ResAtR"],
        "p3_a4_s_star": round(snap_a4["sStar"], 6),
        "p7_dead_cosets": snap_p7["deadCosets"],
        "kp_p3_alpha": round(snap_w3f["kp"]["alphaKP"], 6),
        "kp_p5_alpha": round(snap_w3f_p5["kp"]["alphaKP"], 6),
        "bellman_p3_b3_rho": round(snap_w3f["bellman"]["rhoNL"], 6),
        "bellman_p3_b3_eq_err": snap_w3f["bellman"]["eqErr"],
        "cond_33_nilp_err": snap_w3f["conductor"]["nilpErr"],
        "cond_52_nilp_err": snap_cond_52["nilpErr"],
        "pow653_p3_a08_margin": round(snap_653["margin"], 6),
        "pow653_p3_a08_ok": snap_653["powerScalingOk"],
        "barrier_families_sum": fam_sum,
        "dv666_p3_ok": snap_666_p3["allOk"],
        "dv666_p3_qmax": round(snap_666_p3["qMax"], 4),
        "dv666_p3_dv_err": snap_666_p3["dvErr"],
        "dv666_p3_nilp_err": snap_666_p3["revNilpErr"],
        "dv666_p5_ok": snap_666_p5["allOk"],
        "dv666_p5_qmax": round(snap_666_p5["qMax"], 4),
        "dv666_p5_dv_err": snap_666_p5["dvErr"],
        "fe667_p3_vbar": round(snap_666_p3["vBar"], 4),
        "fe667_p3_phi1": round(snap_666_p3["phi1"], 4),
        "fe667_p3_err": snap_666_p3["feResidual"],
        "fe667_p5_err": snap_666_p5["feResidual"],
        "q1_tower_all_ok": snap_677_p3["allOk"] and snap_677_p5["allOk"],
        "q1_tower_p5_cf2": round(snap_677_p5["cF2"], 6),
        "q1_tower_p3_cmin": round(snap_677_p3["cMinTwoBranch"], 6),
        "q1_tower_kp_err": max(snap_677_p3["kpDerivErr"], snap_677_p5["kpDerivErr"]),
        "sawtooth_p3_ok": snap_saw_def["allOk"],
        "sawtooth_p3_max_mean_err": snap_saw_def["maxMeanErr"],
        "sawtooth_p3_top_min": round(snap_saw_def["topMinVal"], 6),
        "sawtooth_p3_top_max": round(snap_saw_def["topMaxVal"], 3),
        "sawtooth_p5_ok": snap_saw_p5["allOk"],
        "binding_p3_b5_rho": round(snap_bind_def["rhoB"], 6),
        "binding_p3_b6_rho": round(snap_bind_b6["rhoB"], 6),
        "binding_p3_b6_gap": snap_bind_b6["bellmanGap"],
        "binding_p3_b6_tight_frac": round(snap_bind_b6["tightFrac"], 4),
        "binding_p3_b6_q_spread": round(snap_bind_b6["qSpread"], 4),
        "binding_p3_b6_q_min": round(snap_bind_b6["qMin"], 4),
        "binding_p3_b6_q_max": round(snap_bind_b6["qMax"], 4),
        "binding_p3_b6_branches": snap_bind_b6["branchCounts"],
        "binding_p3_b6_a150_rho": round(snap_bind_a150["rhoB"], 6),
        "binding_p3_b6_a150_gap": snap_bind_a150["bellmanGap"],
        "binding_p3_b6_a150_q_spread": round(snap_bind_a150["qSpread"], 4),
        "binding_p3_b6_a150_q_min": round(snap_bind_a150["qMin"], 4),
        "binding_p3_b6_a150_q_max": round(snap_bind_a150["qMax"], 4),
        "binding_p3_b6_a150_tight_frac": round(snap_bind_a150["tightFrac"], 4),
        "binding_p3_b6_a150_branches": snap_bind_a150["branchCounts"],
        "binding_p5_b4_rho": round(snap_bind_p5["rhoB"], 6),
        "binding_p5_b4_ok": snap_bind_p5["allOk"],
        "plot3_p3_b8_ok": snap_dp3["allOk"],
        "plot3_p3_b8_left": snap_dp3["left"],
        "plot3_p3_b8_right": snap_dp3["right"],
        "plot3_p5_b5_ok": snap_dp5["allOk"],
        "plot3_p5_b5_left": snap_dp5["left"],
        "plot3_p5_b5_right": snap_dp5["right"],
        "plot2_p3_b8_ok": snap_nu3["allOk"],
        "plot2_p3_b8_top_hdim": round(snap_nu3["top"]["hDim"], 6),
        "plot2_p3_b8_bot_hdim": round(snap_nu3["bottom"]["hDim"], 6),
        "plot2_p5_b5_ok": snap_nu5["allOk"],
        "plot2_p5_b5_top_hdim": round(snap_nu5["top"]["hDim"], 6),
        "plot2_p5_b5_bot_hdim": round(snap_nu5["bottom"]["hDim"], 6),
        "plot1_L5r2_ok": snap_fft52["allOk"],
        "plot1_L5r2_p3a1_maxhi": round(snap_fft52["p3_a1"]["maxHi"], 6),
        "plot1_L6r2_ok": snap_fft62["allOk"],
        "plot1_L6r2_p3a1_maxhi": round(snap_fft62["p3_a1"]["maxHi"], 6),
        "plot1_L6r2_p3a150_maxhi": round(snap_fft62["p3_a150"]["maxHi"], 6),
        "plot1_L6r2_sb677_maxhi": round(snap_fft62["sb677_zc"]["maxHi"], 6),
        "plot1_L4r3_ok": snap_fft43["allOk"],
        "plot1_L4r3_p3a1_l1hi": round(snap_fft43["p3_a1"]["l1Hi"], 4),
        "v173_frontier": snap_v173,
    }


def _verify_tab5_atlas(page: Page) -> Dict[str, Any]:
    page.locator("#tab-btn-atlas").click()
    page.wait_for_timeout(180)
    _assert_canvas_sizes(page, ("canvas-atlas-tax", "canvas-atlas-epochs"), "tab5-atlas")
    total_rows = page.locator("#atlas-tbody tr").count()
    assert total_rows >= 199, f"Expected >= 199 landmark entries, got {total_rows}"

    tax_snap = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().irreducibleTaxonomy")
    assert tax_snap["wallsCount"] == 12 and tax_snap["epochsCount"] == 7 and tax_snap["epochsLoggedTotal"] == 672 and tax_snap["breakthroughCount"] == 3, (
        f"Unexpected irreducibleTaxonomy snapshot: {tax_snap}"
    )
    assert page.locator("#twelve-walls-grid .wall-tax-card").count() == 12
    grid_txt = page.locator("#twelve-walls-grid").inner_text()
    assert "Wall I" in grid_txt and "Wall XII" in grid_txt
    page.locator("#twelve-walls-card").screenshot(path=str(SCREENSHOT_DIR / "tab5_twelve_walls_dark.png"))

    def _chk_cluster(pair: tuple) -> int:
        cluster, expected = pair
        page.locator(f"#twelve-wall-filter .cluster-btn[data-cluster='{cluster}']").click()
        page.wait_for_timeout(50)
        cnt = page.locator("#twelve-walls-grid .wall-tax-card").count()
        assert cnt == expected, f"Cluster {cluster}: expected {expected}, got {cnt}"
        return cnt

    _ = tuple(map(_chk_cluster, (("Wall 1", 7), ("Wall 2", 1), ("Wall 3", 3), ("External", 1), ("ALL", 12))))

    def _search_count(term: str) -> int:
        page.fill("#atlas-search", term)
        page.wait_for_timeout(60)
        return page.locator("#atlas-tbody tr").count()

    hits_kak = _search_count("Kakutani")
    hits_sol = _search_count("Soliton")
    hits_par = _search_count("Parseval")
    hits_344 = _search_count("DE-0344")
    hits_362 = _search_count("DE-0362")
    hits_364 = _search_count("DE-0364")
    hits_367 = _search_count("DE-0367")
    hits_370 = _search_count("DE-0370")
    hits_371 = _search_count("DE-0371")
    hits_374 = _search_count("DE-0374")
    hits_375 = _search_count("DE-0375")
    hits_379 = _search_count("DE-0379")
    hits_380 = _search_count("DE-0380")
    hits_385 = _search_count("DE-0385")
    hits_386 = _search_count("DE-0386")
    hits_418 = _search_count("DE-0418")
    hits_422 = _search_count("DE-0422")
    hits_447 = _search_count("DE-0447")
    hits_465 = _search_count("DE-0465")
    hits_466 = _search_count("DE-0466")
    hits_473 = _search_count("DE-0473")
    hits_524 = _search_count("DE-0524")
    hits_530 = _search_count("DE-0530")
    hits_532 = _search_count("DE-0532")
    hits_533 = _search_count("DE-0533")
    hits_536 = _search_count("DE-0536")
    hits_538 = _search_count("DE-0538")
    hits_541 = _search_count("DE-0541")
    hits_543 = _search_count("DE-0543")
    hits_552 = _search_count("DE-0552")
    hits_647 = _search_count("DE-0647")
    hits_652 = _search_count("DE-0652")
    hits_663 = _search_count("DE-0663")
    hits_664 = _search_count("DE-0664")
    hits_670 = _search_count("DE-0670")
    hits_676 = _search_count("DE-0676")
    hits_677 = _search_count("DE-0677")
    hits_678 = _search_count("DE-0678")
    hits_679 = _search_count("DE-0679")
    hits_680 = _search_count("DE-0680")
    hits_681 = _search_count("DE-0681")
    hits_p235 = _search_count("EXT-POST235")
    hits_c445 = _search_count("EXT-COLLATZ445")
    hits_lai = _search_count("EXT-LAI-ERR")
    hits_kl = _search_count("Krasikov")
    exact_ones = (
        hits_344, hits_362, hits_364, hits_367, hits_370, hits_371, hits_374,
        hits_375, hits_379, hits_380, hits_386, hits_418, hits_422,
        hits_447, hits_465, hits_466, hits_473,
        hits_524, hits_530, hits_532, hits_533, hits_536, hits_538, hits_541,
        hits_543, hits_552, hits_647, hits_652, hits_663,
        hits_664, hits_670, hits_676, hits_677, hits_678, hits_679, hits_680, hits_681, hits_p235, hits_c445, hits_lai,
    )
    assert hits_kak >= 2 and hits_sol >= 2 and hits_par >= 3 and hits_kl >= 1 and hits_385 >= 1 and all(map(lambda c: c == 1, exact_ones)), (
        f"Unexpected search counts: kak={hits_kak}, sol={hits_sol}, par={hits_par}, kl={hits_kl}, d385={hits_385}, exact={exact_ones}"
    )

    page.locator("#twelve-walls-grid .wall-tax-card").first.locator(".btn-wall-filter-atlas").click()
    page.wait_for_timeout(80)
    assert page.locator("#atlas-search").input_value() == "3x-1"
    assert page.locator("#atlas-tbody tr").count() >= 1

    page.fill("#atlas-search", "")
    page.select_option("#atlas-wall-filter", "ALL")
    page.wait_for_timeout(100)
    assert page.locator("#tab-atlas .anti-item").count() == 6
    assert page.locator("#tab-atlas .chart-caption").count() >= 1
    _assert_no_overflow_and_no_em_dash(page, "tab5-atlas")
    page.screenshot(path=str(SCREENSHOT_DIR / "tab5_atlas_dark.png"), full_page=True)
    return {"total_rows": total_rows, "twelve_walls": 12, "epochs_logged_total": 672, "hits": {"Kakutani": hits_kak, "Soliton": hits_sol, "Parseval": hits_par}}


def _verify_tab6_clues(page: Page) -> Dict[str, Any]:
    page.locator("#tab-btn-clues").click()
    page.wait_for_timeout(140)
    assert "BLOCKED (0/7" in page.locator("#paper-gate-verdict").inner_text()
    assert page.locator("#breakthrough-spec-grid .bt-card").count() == 3

    checkbox_ids = (
        "pg-foil1a",
        "pg-phase",
        "pg-exactzero",
        "pg-horizon",
        "pg-oddc",
        "pg-soliton",
        "pg-arity",
    )
    _ = tuple(map(lambda cid: page.locator(f"#{cid}").check(), checkbox_ids))
    page.wait_for_timeout(80)
    open_txt = page.locator("#paper-gate-verdict").inner_text()
    assert "GENUINELY OPEN FRONTIER CANDIDATE" in open_txt, f"Expected 7/7 verdict, got {open_txt}"
    page.screenshot(path=str(SCREENSHOT_DIR / "tab6_clues_dark.png"), full_page=True)

    # Reset and capture partial blocked state + test deep-link navigation
    page.locator("#pg-reset").click()
    page.wait_for_timeout(60)
    page.locator("#pg-foil1a").check()
    assert "BLOCKED (1/7" in page.locator("#paper-gate-verdict").inner_text()
    _assert_no_overflow_and_no_em_dash(page, "tab6-clues")

    # Test scenario preset buttons
    page.locator("#pg-preset-fourier").click()
    page.wait_for_timeout(60)
    assert "BLOCKED (2/7" in page.locator("#paper-gate-verdict").inner_text()
    page.locator("#pg-preset-ideal").click()
    page.wait_for_timeout(60)
    assert "GENUINELY OPEN FRONTIER CANDIDATE" in page.locator("#paper-gate-verdict").inner_text()

    # Test Hide Guides / Show Guides toggle
    page.locator("#guides-toggle").click()
    page.wait_for_timeout(80)
    assert page.locator("#tab-clues .guide-card").is_hidden()
    page.locator("#guides-toggle").click()
    page.wait_for_timeout(80)
    assert page.locator("#tab-clues .guide-card").is_visible()

    # Test deep-link button from Clue 1 -> Tab 2
    page.locator(".clue-card button").first.click()
    page.wait_for_timeout(140)
    assert page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().activeTab") == "wall1"
    return {"paper_gate_7_of_7": "PASS", "deep_link": "PASS"}


def _verify_light_and_responsive(page: Page) -> Dict[str, Any]:
    page.locator("#tab-btn-map").click()
    page.locator("#theme-toggle").click()
    page.wait_for_timeout(180)
    assert page.evaluate("() => document.documentElement.getAttribute('data-theme')") == "light"
    page.screenshot(path=str(SCREENSHOT_DIR / "tab1_map_light.png"), full_page=True)
    page.locator("#flagship-showcase-card").screenshot(path=str(SCREENSHOT_DIR / "flagship_showcase_light.png"))
    page.locator("#tab-btn-wall3").click()
    page.wait_for_timeout(180)
    page.screenshot(path=str(SCREENSHOT_DIR / "tab4_wall3_light.png"), full_page=True)
    page.locator("#tab-btn-map").click()
    page.wait_for_timeout(100)

    # Responsive 900x800 sweep across all 6 tabs
    page.set_viewport_size({"width": 900, "height": 800})
    tabs = ("map", "wall1", "phase", "wall3", "atlas", "clues")

    def _chk_tab(t: str) -> None:
        page.locator(f"#tab-btn-{t}").click()
        page.wait_for_timeout(160)
        _assert_no_overflow_and_no_em_dash(page, f"light-900x800-{t}")

    _ = tuple(map(_chk_tab, tabs))
    return {"light_mode": "PASS", "responsive_900x800": "PASS"}


def _run_file_url_smoke(browser: Any) -> str:
    ctx = browser.new_context(viewport={"width": 1280, "height": 800})
    page = ctx.new_page()
    errs: List[str] = []
    page.on("pageerror", lambda e: errs.append(str(e)))
    page.on("console", lambda m: errs.append(m.text) if m.type == "error" else None)
    page.goto(f"file://{INDEX_HTML.resolve()}", wait_until="domcontentloaded")
    page.wait_for_timeout(200)
    page.locator("#tab-btn-wall3").click()
    page.wait_for_timeout(200)
    assert not errs, f"file:// smoke errors: {errs}"
    res = page.evaluate("() => window.CollatzObservatory.getDebugSnapshot().kirchhoff.rank1ResAtR")
    assert res < 1e-11
    ctx.close()
    return "PASS"


def main() -> None:
    _check_source_no_em_dash()
    SCREENSHOT_DIR.mkdir(parents=True, exist_ok=True)
    server, url, _thread = _start_ephemeral_server()
    console_errors: List[str] = []
    page_errors: List[str] = []
    failed_requests: List[str] = []

    try:
        with sync_playwright() as p:
            browser = p.chromium.launch(headless=True, channel="chrome")
            ctx = browser.new_context(viewport={"width": 1440, "height": 900}, device_scale_factor=2)
            page = ctx.new_page()
            page.on("console", lambda m: console_errors.append(m.text) if m.type == "error" else None)
            page.on("pageerror", lambda e: page_errors.append(str(e)))
            page.on("requestfailed", lambda r: failed_requests.append(f"{r.url}: {r.failure}"))

            page.goto(url, wait_until="domcontentloaded")
            page.wait_for_timeout(250)

            report: Dict[str, Any] = {
                "url": url,
                "tab1": _verify_tab1_map(page),
                "tab2": _verify_tab2_wall1(page),
                "tab3": _verify_tab3_phase(page),
                "tab4": _verify_tab4_wall3(page),
                "tab5": _verify_tab5_atlas(page),
                "tab6": _verify_tab6_clues(page),
                "theme_responsive": _verify_light_and_responsive(page),
                "file_url_smoke": _run_file_url_smoke(browser),
            }
            ctx.close()
            browser.close()
    finally:
        server.shutdown()
        server.server_close()

    assert not console_errors, f"Console errors detected: {console_errors}"
    assert not page_errors, f"Page errors detected: {page_errors}"
    assert not failed_requests, f"Failed network requests detected: {failed_requests}"

    report["console_errors"] = 0
    report["page_errors"] = 0
    report["failed_requests"] = 0
    report["screenshots_dir"] = str(SCREENSHOT_DIR)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
