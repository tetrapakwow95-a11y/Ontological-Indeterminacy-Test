# Cycle VI-5 — axiom dependency audit

Date: 2026-12-14. Scope: 59 TSA and integration theorems plus 13 new Anselm weaker-target theorems. Successful CI #84 validates compilation of the complete branch at commit eb25511bd9283fbb115d9dd4accf7b4ce26f30ca. Earlier successful logs #79 and #81 supply individual lines omitted by the CI tail in #84. Repeated snapshot declarations are not counted twice.

| Group | No reported axioms | propext | propext + Quot.sound | propext + Classical.choice + Quot.sound | Total | Evidence |
|---|---:|---:|---:|---:|---:|---|
| VI-1 | 5 | 0 | 0 | 9 | 14 | [CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49302224746) |
| VI-2 | 8 | 0 | 1 | 8 | 17 | [CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49304591850) |
| VI-3 | 2 | 0 | 0 | 12 | 14 | [CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49308844266) |
| VI-4 | 8 | 1 | 0 | 5 | 14 | [CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49308844266) |
| Anselm weaker-target extension | 3 | 1 | 1 | 8 | 13 | [CI](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49308844266) |
| TSA subtotal | 23 | 1 | 1 | 34 | 59 | |
| Combined | 26 | 2 | 2 | 42 | 72 | |

## Dependency-free declarations

Names relative to OIT.TargetSensitivity (VI-1–3), OIT.TargetSensitivityIntegration (VI-4), and OIT.AnselmPublishedInputs (Anselm).

- VI-1: `positive_transfer`, `negative_transfer`, `positive_negative_exclusive`, `open_exclusive`, `weakening_preserves_separation_exact`
- VI-2: `weaker_refl`, `weaker_trans`, `equivalent_pointwise`, `class_le_exact`, `equivalent_verdicts`, `refinement_profile_exact`, `weaker_restrict`, `incomparable_same_open_example`
- VI-3: `bridge_weakest_exact`, `bridge_live_exists`
- VI-4: `local_positive_exact`, `local_open_exact`, `envelope_order_exact`, `envelope_equivalence_exact`, `envelope_gap_exact`, `robust_target_transfer`, `possible_target_transfer`, `local_verdicts_invariant`
- Anselm: `weak_model_max`, `weak_model_p1`, `weak_model_no_denotation`

## Other dependency classes

- propext only: `split_cell_exact`, `weak_model_goal_exact`.
- propext + Quot.sound: `class_surjective`, `weak_model_background`.
- All other audited declarations report the three standard Lean axioms.
- No audited declaration reports sorryAx or a nonstandard axiom.

## Interpretation and limitations

These are transitive kernel-reported dependencies of the compiled proof terms, not a minimal axiom-independence classification of the statements. The theorem counts exclude definitions, original declarations, and repeated standalone snapshots. They do not establish philosophical warrant for premises, a decision procedure for FOL, or mathematical novelty of standard semantic laws. Predicate-level metatheorems operate over a chosen type of interpretations; FOL applications require an appropriate satisfaction interpretation.

Integration uses frozen source snapshots for standalone verification; future changes require synchronization or a modular import arrangement. No main-branch modification.
