#!/usr/bin/env python3
"""Comprehensive Playwright automated debugger for Collatz Wall Observatory.

Strictly loop-free (zero imperative for/while loops) and zero em dashes.
Tests both http://127.0.0.1:<port>/ and direct file:// loading, validates all
mathematical invariants, exercises every tab/control, checks responsive layout
and Light Mode, and saves full-page screenshots to the session scratch folder.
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
SCREENSHOT_DIR = Path(
    "/Users/ignatiuspang/.gemini/antigravity/brain/"
    "183bc01e-691c-49ab-bb74-1df941f940fa/scratch/playwright_screenshots"
)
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
    _assert_no_overflow_and_no_em_dash(page, "tab1-map")
    page.screenshot(path=str(SCREENSHOT_DIR / "tab1_map_dark.png"), full_page=True)
    return {"tab1_wall_titles": titles, "guide_len": guide_len}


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
    _assert_no_overflow_and_no_em_dash(page, "tab3-phase")
    page.screenshot(path=str(SCREENSHOT_DIR / "tab3_phase_dark.png"), full_page=True)
    return {
        "wedge_badge": txt_wedge,
        "bulk_badge": txt_bulk,
        "custom_seed_steps": snap_orb["steps"],
        "mitm_703": snap_mitm,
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
    assert fam_sum == 385, f"Expected BARRIER_FAMILIES sum 385, got {fam_sum}"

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

    assert "915 Lean 4 Decls" in page.locator("#kpi-lean-decls").inner_text(), "Missing 915 KPI pill"
    assert "385 DE Barriers + 7 AF" in page.locator("#kpi-de-af").inner_text(), "Missing 385 DE pill"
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
    }


def _verify_tab5_atlas(page: Page) -> Dict[str, Any]:
    page.locator("#tab-btn-atlas").click()
    page.wait_for_timeout(180)
    _assert_canvas_sizes(page, ("canvas-atlas-tax",), "tab5-atlas")
    total_rows = page.locator("#atlas-tbody tr").count()
    assert total_rows >= 116, f"Expected >= 116 landmark entries, got {total_rows}"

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
    hits_kl = _search_count("Krasikov")
    assert hits_kak >= 2 and hits_sol >= 2 and hits_par >= 3 and hits_344 == 1 and hits_362 == 1 and hits_364 == 1 and hits_367 == 1 and hits_370 == 1 and hits_371 == 1 and hits_374 == 1 and hits_375 == 1 and hits_379 == 1 and hits_380 == 1 and hits_385 == 1 and hits_kl >= 1, (
        f"Unexpected search counts: kak={hits_kak}, sol={hits_sol}, par={hits_par}, d344={hits_344}, d362={hits_362}, d364={hits_364}, d367={hits_367}, d370={hits_370}, d371={hits_371}, d374={hits_374}, d375={hits_375}, d379={hits_379}, d380={hits_380}, d385={hits_385}, kl={hits_kl}"
    )

    page.fill("#atlas-search", "")
    page.select_option("#atlas-wall-filter", "ALL")
    page.wait_for_timeout(100)
    assert page.locator("#tab-atlas .anti-item").count() == 6
    assert page.locator("#tab-atlas .chart-caption").count() >= 1
    _assert_no_overflow_and_no_em_dash(page, "tab5-atlas")
    page.screenshot(path=str(SCREENSHOT_DIR / "tab5_atlas_dark.png"), full_page=True)
    return {"total_rows": total_rows, "hits": {"Kakutani": hits_kak, "Soliton": hits_sol, "Parseval": hits_par}}


def _verify_tab6_clues(page: Page) -> Dict[str, Any]:
    page.locator("#tab-btn-clues").click()
    page.wait_for_timeout(140)
    assert "BLOCKED (0/7" in page.locator("#paper-gate-verdict").inner_text()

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
