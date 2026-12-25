"""Pure-stdlib exact oracle test for `#635` (`AscRunAllGlideWuFloorAndWall2Core`)."""

from __future__ import annotations

from functools import reduce
import unittest


def _shortcut_word(x0: int, length: int) -> tuple[int, ...]:
    def _step(acc: tuple[int, tuple[int, ...]], _i: int) -> tuple[int, tuple[int, ...]]:
        x, bits = acc
        b = x & 1
        nx = (x >> 1) if b == 0 else ((3 * x + 1) >> 1)
        return (nx, bits + (b,))

    _, w = reduce(_step, range(length), (x0, ()))
    return w


def _build_family_seed(m_val: int) -> int:
    mod_32m = 32 ** m_val
    r_m = (7 * pow(23, -1, mod_32m)) % mod_32m
    assert r_m % 32 == 17
    rhs = (r_m + 1) // 2
    q0 = (rhs * pow(3 ** (4 * m_val), -1, mod_32m)) % mod_32m
    q = mod_32m if q0 == 0 else q0
    return (2 ** (4 * m_val + 1)) * q - 1


def _alt_run_count(w: tuple[int, ...]) -> int:
    if not w:
        return 0
    return 1 + sum(map(lambda i: 1 if w[i + 1] != w[i] else 0, range(len(w) - 1)))


def _super_block_count(w: tuple[int, ...]) -> int:
    if not w:
        return 0
    return 1 + sum(map(lambda i: 1 if w[i + 2] != w[i] else 0, range(len(w) - 2)))


def _asc_run_count(w: tuple[int, ...]) -> int:
    return sum(
        map(
            lambda t: 1 if (w[t] == 1 and w[t + 1] == 1 and (t == 0 or w[t - 1] == 0)) else 0,
            range(max(0, len(w) - 1)),
        )
    )


def _is_strict_ballot(w: tuple[int, ...]) -> bool:
    ones_prefix = reduce(lambda acc, b: acc + (acc[-1] + b,), w, (0,))
    return all(map(lambda t: (2 ** t) < (3 ** ones_prefix[t]), range(1, len(w) + 1)))


class TestLean635AscRunSuperblockOracle(unittest.TestCase):
    def test_infinite_family_separation_m1_to_m8(self) -> None:
        def _check_one(m_val: int) -> None:
            x0 = _build_family_seed(m_val)
            self.assertEqual(x0 % 2, 1)
            length = 9 * m_val
            w = _shortcut_word(x0, length)
            expected = (1,) * (4 * m_val) + (1, 0, 1, 0, 0) * m_val
            self.assertEqual(w, expected)
            self.assertTrue(_is_strict_ballot(w))
            self.assertEqual(_alt_run_count(w), 4 * m_val)
            self.assertEqual(_super_block_count(w), 2 * m_val + 1)
            self.assertEqual(_asc_run_count(w), 1)

        tuple(map(_check_one, range(1, 9)))

    def test_domination_inequalities(self) -> None:
        def _check_seed(x0: int) -> None:
            w = _shortcut_word(x0, 40)
            self.assertLessEqual(_asc_run_count(w), _super_block_count(w))
            self.assertLessEqual(_super_block_count(w), 2 * _alt_run_count(w))

        tuple(map(_check_seed, (3, 7, 15, 27, 31, 63, 127, 255)))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean635_asc_run_superblock_oracle.py | Approved | 2026-12-24
