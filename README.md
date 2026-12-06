# Ontological Indeterminacy Test (OIT)

A Lean 4 formalization of relative ontological indeterminacy, semantic consequence, and metaphysical bridge principles.

**Research snapshot: 6 December 2026.** Prepared with AI assistance; not peer reviewed.

## Overview

For a consistent background theory Γ and a closed target sentence φ, OIT distinguishes:

- Confirmation: Γ ⊨ φ.
- Refutation: Γ ⊨ ¬φ.
- Relative indeterminacy: both Γ ∪ {φ} and Γ ∪ {¬φ} are satisfiable.

The method is symmetric: neither a claim nor its negation is privileged. It identifies the additional commitments required to exclude countermodels. The warrant for the premises and the adequacy of the philosophical translation must be assessed separately.

## Contents and scope

- `OIT_Final_Cohoe_Companion_Candidate.lean`: cumulative, unchanged Lean source (19,205 lines; 1,544 `#print axioms` directives). Includes the V14 core, 18 individual metaphysical audits, 29 unified phases and six companions: Kakol, ThirdWay, VerticalThirdWay, NecessityCause, EssenceParticipation and Cohoe.
- `OIT_Consolidated_Research_Manuscript.pdf`: consolidated research manuscript covering Phase XXIX, before the six later companions.
- `OIT_Final_Research_Dossier_for_Claude.pdf`: supplementary Phase XXIX technical dossier for independent review, also predating the six companions.
- `lean-toolchain`: reported Lean version.
- `VERIFICATION.md`: evidence status and reproduction instructions.
- `SHA256SUMS`: checksums for the source and the two PDFs.

The research covers first-order relational dependence with identity, countermodels, infinite regress, grounding and materialism, selected Thomistic arguments, sufficient reason, individuation, and computational limits. The broader semantic audits use Lean's metatheory; they should not all be described as object-language first-order proofs. Undecidability results concern the specified encoded problems, while a separate restricted flat theory admits a verified decision procedure.

## Reported verification

The cumulative user-supplied Lean transcript reports Lean 4.37.0-rc2, no compilation errors or `sorryAx` dependencies, and linter/deprecation warnings. Reported axiom dependencies are restricted to `propext`, `Classical.choice`, `Quot.sound`, or none. The 1,544 count is a count of axiom-check directives, not a claim of 1,544 novel theorems. The raw transcript is not bundled, the exact Mathlib commit is not known, and the build has not been independently reproduced for this package.

## Update: General individuation audit (6 December 2026)

- [Revised Thomistic uniqueness research note](OIT_Thomistic_Uniqueness_Revision_2.md) — supersedes the restricted-bridge analysis for current discussion.
- [Standalone GeneralIndividuationAudit Lean module](OIT_General_Individuation_Separation_Audit.lean) — 47 axiom checks.
- [Cumulative integration fragment](OIT_General_Individuation_Integration.md) — three additional checks.

The supplied cumulative Lean 4.37.0-rc2 output reports all 50 new checks without errors or `sorryAx` dependencies; the reported cumulative count is now 1,594 check directives across the earlier run and new audit. Independent rebuild and exact Mathlib revision remain unverified. The earlier cumulative source and archival PDFs are unchanged.

## Limitations and review

A countermodel establishes non-entailment relative to the chosen formal premises; it does not establish that the target is false in reality. Formal verification does not establish the truth of the premises, philosophical fidelity, or scholarly novelty. Independent verification, counterexamples, and criticism are welcome.

## Reproduction

See [VERIFICATION.md](VERIFICATION.md) for the required environment and instructions.

## Licensing

No explicit reuse license has been selected for this snapshot. Author attribution and licensing should be supplied by the repository owner before publication or reuse.
