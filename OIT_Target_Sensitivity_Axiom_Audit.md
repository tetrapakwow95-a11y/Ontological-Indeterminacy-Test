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


# VI-7 — complete cycle compilation and dependency reconciliation (2026-12-14)

Successful CI #91 covers all 155 new declarations. The individual dependency records for the last seven missing lines must still be retrieved: the existing CI console shows only the last 25 lines per file. Counts below distinguish directly observed dependency lines from unclassified ones. No missing proof: #91 compiled the entire branch and rejected sorryAx diagnostics. Earlier groups are carried forward from the VI-5 audit above.

| Group | None | propext | propext + Quot.sound | All three | Not yet individually observed | Total |
|---|---:|---:|---:|---:|---:|---:|
| Previous VI-5 scope | 26 | 2 | 2 | 42 | 0 | 72 |
| VI-6A Anselm | 3 | 0 | 0 | 8 | 0 | 11 |
| VI-6B First source | 11 | 7 | 0 | 0 | 0 | 18 |
| VI-6C Contingency | 17 | 3 | 0 | 2 | 0 | 22 |
| VI-6D Filioque | 6 | 7 | 8 | 4 | 7 | 32 |
| Total | 63 | 19 | 10 | 56 | 7 | 155 |

Evidence: [#85](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49310505473), [#87](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49312927095), [#89](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49315486267), [#91](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/49318104404).

### VI-6A
No reported axioms: common_denotes_weak_exact, common_weak_equiv_exact, lemma2_denotation_on_base. Other eight: all three.

### VI-6B (OIT.FirstSourceTargetAudit)
propext only: fork_basis, fork_root_exact, fork_coverage, fork_not_unique, unique_coverage_incomparable, coverage_does_not_entail_global, uniqueness_does_not_entail_global. Other eleven: no reported axioms.

### VI-6C (OIT.ContingencyTargetAudit)
propext only: grid_base, shared_common, common_without_uniqueness.
All three: independence_root_exact, strict_chain_witnesses.
Other seventeen: no reported axioms.

### VI-6D (OIT.FilioqueTargetAudit)
No reported axioms (visible): single_all_joint, all_joint_on_both, uniqueness_local, joint_coverage_local_exact, single_exact_local, all_joint_functional.
propext only: mk_distinct, mk_role_separated, split_covered, orphan_not_covered, twice_all_joint, twice_not_unique, father_extra_covered.
propext + Quot.sound: split_both, split_not_joint, single_witness, orphan_joint, twice_joint, father_extra_joint, strict_hierarchy, all_joint_not_enough.
All three: split_local_functional, orphan_local_functional, father_extra_asym, local_not_enough.
Pending individual output: joint_both, single_joint, single_at_most_one, both_unique_joint, single_exact_joint, single_exact_both, single_on_base. These compiled successfully; their source proofs appear constructive, but the final axiom counts require kernel output.

The above counts refer only to new cycle theorems, not the repository-wide count. No theorem novelty or philosophical soundness follows from these dependency classifications. The Filioque signature reifies principle tokens for a relational reconstruction, and the contingency signature treats necessity as a unary predicate, not modal necessity. The first-source analysis is an abstraction, not a literal reconstruction of every premise of Aquinas.
