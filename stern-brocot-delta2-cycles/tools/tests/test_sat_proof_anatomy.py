"""Dual-interpreter pure-stdlib zero-loop unit tests for SAT proof anatomy, treewidth, and MUS."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.proof_complexity_cuts_ops import (
    build_collatz_tseitin_cnf,
    verify_orbit_satisfies_cnf,
)
from collatz_cbr.wall1_lab.sat_proof_anatomy_ops import (
    run_bounded_width_resolution,
    run_proof_logging_cdcl,
    tag_tseitin_cnf_clauses,
    verify_resolution_proof_dag,
)
from collatz_cbr.wall1_lab.sat_treewidth_mus_ops import (
    compute_primal_treewidth_bounds,
    dissect_mus_anatomy,
    extract_exact_clause_mus,
    extract_semantic_group_mus,
    measure_expanded_strong_backdoors,
)


class TestSatProofAnatomy(unittest.TestCase):
    """Verify resolution DAG verification, canonical treewidth, MUS criticality, and CLI."""

    def test_5map_cnf_tagging_cdcl_proof_and_res3_soundness(self) -> None:
        # 5-map genuine survivor orbit soundness (including new 3x+17 foil).
        seeds = (
            (3, 1, 3, 6, 7),
            (3, -1, 5, 10, 17),
            (3, 5, 5, 8, 27),
            (3, 17, 5, 10, 11),
            (5, 1, 4, 7, 9),
        )

        def _chk_seed(sp: tuple) -> int:
            av, cv, bb, hl, x0 = sp
            cnf = build_collatz_tseitin_cnf(av, cv, bb, hl, add_v2_runs=(av == 3 and cv == 1))
            tags = tag_tseitin_cnf_clauses(cnf)
            self.assertEqual(len(tags), cnf["n_clauses"])
            return verify_orbit_satisfies_cnf(cnf, av, cv, x0)

        self.assertEqual(sum(map(_chk_seed, seeds)), 0)

        # Proof-logging CDCL + exact DAG verifier on 3x+1, 3x-1_exc, and 3x+17 UNSAT shells.
        unsat_specs = (
            (3, 1, 3, 7, ()),
            (3, -1, 4, 5, (1, 5, 17)),
            (3, 17, 3, 5, ()),
        )

        def _chk_unsat(sp: tuple) -> None:
            av, cv, bb, hl, exc = sp
            cnf = build_collatz_tseitin_cnf(av, cv, bb, hl, add_v2_runs=(av == 3 and cv == 1), excise_x0=exc)
            w_vars = tuple(map(lambda i: i + 1, cnf["w_indices"]))  # type: ignore[arg-type]
            res = run_proof_logging_cdcl(cnf["clauses"], int(cnf["n_vars"]), cnf["input_vars"], w_vars, "lsb", 256)  # type: ignore[arg-type]
            self.assertEqual(res["status"], "UNSAT")
            chk = verify_resolution_proof_dag(cnf["clauses"], res["proof_nodes"], res["empty_id"])  # type: ignore[arg-type]
            self.assertTrue(chk["proof_valid"])
            self.assertEqual(chk["n_verify_errors"], 0)
            self.assertGreater(int(chk["active_leaves"]), 0)  # type: ignore[arg-type]
            self.assertGreaterEqual(int(chk["proof_width"]), 1)  # type: ignore[arg-type]

        tuple(map(_chk_unsat, unsat_specs))

        # SAT control: `3x+1, B=3, L=6` has witness `x0 = 7` -> must NEVER be refuted by CDCL or Res_3.
        c_sat = build_collatz_tseitin_cnf(3, 1, 3, 6, add_v2_runs=True)
        w_sat = tuple(map(lambda i: i + 1, c_sat["w_indices"]))  # type: ignore[arg-type]
        r_sat = run_proof_logging_cdcl(c_sat["clauses"], int(c_sat["n_vars"]), c_sat["input_vars"], w_sat, "vsids", 256)  # type: ignore[arg-type]
        self.assertEqual(r_sat["status"], "SAT")
        self.assertEqual(r_sat["model_viols"], 0)
        res3_sat = run_bounded_width_resolution(c_sat["clauses"], int(c_sat["n_vars"]), max_width=3, max_clauses=500, max_rounds=4)  # type: ignore[arg-type]
        self.assertNotEqual(res3_sat["status"], "UNSAT")

    def test_canonical_treewidth_backdoors_and_exact_mus(self) -> None:
        # K_5 cliques: tw = 4 exactly.
        k5 = ((1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5))
        tw_k5 = compute_primal_treewidth_bounds(k5)
        self.assertEqual(tw_k5["tw_lb"], 4)
        self.assertEqual(tw_k5["tw_ub"], 4)

        # C_6 cycle: tw = 2 exactly.
        c6 = ((1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1))
        tw_c6 = compute_primal_treewidth_bounds(c6)
        self.assertEqual(tw_c6["tw_lb"], 2)
        self.assertEqual(tw_c6["tw_ub"], 2)

        # 3x3 grid: tw = 3 exactly.
        grid3 = ((1, 2), (2, 3), (4, 5), (5, 6), (7, 8), (8, 9), (1, 4), (4, 7), (2, 5), (5, 8), (3, 6), (6, 9))
        tw_g3 = compute_primal_treewidth_bounds(grid3)
        self.assertLessEqual(int(tw_g3["tw_lb"]), 3)  # type: ignore[arg-type]
        self.assertEqual(tw_g3["tw_ub"], 3)

        # Exact clause MUS + semantic Group-MUS + 4-pool backdoors on 3x+1_B3_L7 and 3x+17_B3_L5.
        def _chk_mus(sp: tuple) -> None:
            av, cv, bb, hl = sp
            cnf = build_collatz_tseitin_cnf(av, cv, bb, hl, add_v2_runs=(av == 3 and cv == 1))
            w_vars = tuple(map(lambda i: i + 1, cnf["w_indices"]))  # type: ignore[arg-type]
            res = run_proof_logging_cdcl(cnf["clauses"], int(cnf["n_vars"]), cnf["input_vars"], w_vars, "lsb", 256)  # type: ignore[arg-type]
            chk = verify_resolution_proof_dag(cnf["clauses"], res["proof_nodes"], res["empty_id"])  # type: ignore[arg-type]
            core_ids = chk["proof_core_indices"]
            core_cls = tuple(map(lambda i: cnf["clauses"][i], core_ids))  # type: ignore[index,arg-type]
            bd = measure_expanded_strong_backdoors(cnf, core_cls, max_k=4, max_probes=256)
            self.assertIn("input_vars", bd["pools"])  # type: ignore[operator]
            self.assertIn("mus_hub", bd["pools"])  # type: ignore[operator]

            cl_mus = extract_exact_clause_mus(cnf["clauses"], core_ids, int(cnf["n_vars"]), cnf["input_vars"], w_vars, max_core_size=400, max_conflicts=256)  # type: ignore[arg-type]
            self.assertEqual(cl_mus["status"], "EXACT_MUS")
            self.assertEqual(cl_mus["crit_verify_errors"], 0)
            self.assertTrue(cl_mus["mus_proof_valid"])
            self.assertEqual(cl_mus["n_critical_verified"], cl_mus["n_mus_clauses"])

            tags = tag_tseitin_cnf_clauses(cnf)
            g_mus = extract_semantic_group_mus(cnf, tags, core_ids, max_conflicts=256)  # type: ignore[arg-type]
            self.assertEqual(g_mus["status"], "EXACT_GROUP_MUS")
            self.assertEqual(g_mus["group_crit_verify_errors"], 0)
            self.assertTrue(g_mus["group_proof_valid"])
            self.assertEqual(g_mus["n_critical_verified"], g_mus["group_mus_size"])

            anat = dissect_mus_anatomy(cnf, tags, cl_mus["mus_indices"], g_mus["group_mus_keys"])  # type: ignore[arg-type]
            self.assertGreater(int(anat["n_mus_clauses"]), 0)  # type: ignore[arg-type]
            self.assertGreaterEqual(int(anat["mus_tw_ub"]), int(anat["mus_tw_lb"]))  # type: ignore[arg-type]

        tuple(map(_chk_mus, ((3, 1, 3, 7), (3, 17, 3, 5))))

    def test_sat_proof_anatomy_cli_json_roundtrip(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "sat-proof-anatomy", "--mode", "all",
                "--max-b", "4", "--max-conflicts", "256", "--max-mus-core", "300", "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["probe"], "sat-proof-anatomy")
        m = payload["metrics"]
        self.assertEqual(m["exact_viols"], 0)
        self.assertEqual(m["proof_verify_errors"], 0)
        self.assertEqual(m["mus_crit_verify_errors"], 0)
        self.assertEqual(m["sound_viols"], 0)
        self.assertEqual(m["false_refutes"], 0)
        self.assertFalse(m["collatz_conjecture_closed"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_sat_proof_anatomy.py | Approved | 2026-12-22
