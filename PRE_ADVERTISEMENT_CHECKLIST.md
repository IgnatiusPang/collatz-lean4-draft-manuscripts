# Pre-Advertisement Checklist

Every draft manuscript in this repository must pass all four verification gates below before public release, preprinting, or announcement.

- [ ] **Verify zero cheats**: Confirm no `sorry`, `admit`, or custom axioms exist, and run `#print axioms <main_theorem>` (only standard Lean axioms like `propext`, `Classical.choice`, and `Quot.sound` should appear).
- [ ] **Audit the definitions, not just the proof**: AI provers frequently prove a subtly different, vacuous, or weakened statement (e.g., unintended `Nat` truncated subtraction, swapped quantifiers, or contradictory hypotheses). Have someone check that the statement faithfully captures the intended problem.
- [ ] **Verify the paper against the code**: AI-generated papers often hallucinate citations or overstate what the formalized theorem actually proves. Every theorem in the PDF should map 1-to-1 to a verified declaration in the repo.
- [ ] **Ensure clean reproducibility**: Pin the toolchain/dependencies and confirm a clean build from scratch (`lake build`).

<!-- APAF Bioinformatics | PRE_ADVERTISEMENT_CHECKLIST.md | Approved | 2026-12-01 -->
