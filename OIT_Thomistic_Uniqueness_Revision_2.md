# Divine Uniqueness and the General Individuation Principle

**Ontological Indeterminacy Test (OIT) | Revised research note | 6 December 2026**

## Abstract and scope

This revision supersedes the narrower uniqueness analysis in [the earlier note](OIT_Thomistic_Uniqueness_Petitio_Audit.md). Aquinas, in *De ente et essentia*, chapter IV, invokes a general account of multiplication, not merely its restriction to pure subsistent esse. We therefore test two explicit general reconstructions. Each is equivalent to its nonpure-act restriction together with at-most-one pure act. Countermodels show that the restriction does not entail uniqueness, even with existence; separate models establish compatibility of plurality with well-founded causal dependence. This is a relative logical result, not a proof of historical circularity or of the metaphysical possibility of multiple gods.

## 1. Language and definitions

Let Ac(x) mean that x is an act, D(d,x) that d is a difference in x, and Rcv(x,r) that x is received in r. Write A(x) := ∃d D(d,x), T(x) := ∃r Rcv(x,r), and PE(x) := Ac(x) ∧ ¬A(x) ∧ ¬T(x). These are first-order proxies; PE does not define the full Thomistic doctrine.

Let U := ∀x∀y((PE(x) ∧ PE(y)) → x = y). U means at most one; existence is a separate premise.

Define the weak modes relation M(x,y) by the disjunction:

- A(x) ∨ A(y);
- ∃r∃s(Rcv(x,r) ∧ Rcv(y,s) ∧ r ≠ s);
- (¬T(x) ∧ T(y)) ∨ (¬T(y) ∧ T(x)).

Define S(x,y) as the existence of a difference or receiver belonging to exactly one of x and y (the symmetric difference of their D and Rcv profiles). Unlike M, S requires genuine profile separation. Neither is asserted to be an exact translation of Aquinas's general principle about a common nature.

For Q equal to M or S, let G(Q) require Q(x,y) for all distinct acts; let C(Q) require Q(x,y) only for distinct acts neither of which satisfies PE. Write P = G(M), P* = G(S), Pc = C(M), and P*c = C(S).

## 2. Separation theorem

**P ↔ (Pc ∧ U); P* ↔ (P*c ∧ U).**

Proof. Both pure acts have empty profiles, so neither M nor S holds between them. A pure and a nonpure act differ in at least one profile entry; S holds, and S implies M. Two nonpure acts are covered by the restriction C(Q). In the forward direction G(Q) entails the restriction and excludes distinct pure acts. In the reverse direction the three cases exhaust distinct act pairs. The pure/pure case is excluded by U. This proves both equivalences.

Lean: `split_general`, `modes_split`, `pstar_split`, `pstar_implies_p`. The model `shared` (one pure act and two nonpure acts with identical nonempty difference profiles) satisfies P but not P*, showing strict strength.

## 3. Countermodels and independence

In `four`, the domain is {0,1,2,3}, all are acts, reception is empty, and D(d,x) holds exactly when d=x and x is 2 or 3. Thus 0 and 1 are pure and distinct, while the two nonpure acts have distinct profiles. Pc and P*c hold nonvacuously, but U, P and P* fail. In `positive`, the domain is {0,1,2}, all are acts, D(d,x) iff d=x and x≠0, and reception is empty. P* and existence and U hold. Consequently the base P*c plus existence decides neither U nor its negation.

Lean: `four_nonvacuous`, `comp_not_unique`, `strict_strength`, `relative_independence`.

## 4. Explanatory and causal bridges

A restricted PSR proxy has three conditions: S0 requires a fact code for each ordered pair of distinct acts; S1 requires a ground for every such fact; S2 requires every such ground to separate the act profiles. S0 + S1 + S2 entails P*. But the six-element model `psrModel` has acts 0,1 with empty profiles, fact codes 2,3 for both ordered pairs, and grounds 4,5 respectively. S0 and S1 hold, S2 and U fail. This refutes sufficiency of these two formalized explanatory premises, not every PSR theory.

Separately, the three-element dependence graph has edges 0→2 and 1→2. It is irreflexive, transitive and well-founded; every object is a root or depends on a root. In the aligned profile model only act 2 has differences, so the two roots are pure. P*c holds here vacuously (only one nonpure act); the nonvacuous result was proved in the four-element model above. The cumulative integration also verifies compatibility with the earlier OIT EsseBase. WellFounded is a Lean metatheoretic condition, not claimed to be a single first-order sentence.

A separate two-sort example maps two distinct supposita to one act. Identity of acts alone does not entail identity of supposita without an injectivity bridge. This is not a model of the Trinity or a claim about the whole Thomistic doctrine.

Lean: `psr_with_bridge`, `psr_countermodel`, `wellfounded_plurality`, `existing_twin_augmented`, `shared_act_distinct_supposita`.

## 5. Philosophical significance and limitations

The earlier equivalence N ⊢ B ↔ U concerned the restricted bridge B, not the full general principle. The new decomposition does not make a stronger premise question-begging merely because it entails U. An independent metaphysical argument for the general principle may exist. The results identify the precise burden: justify application to pure acts, or supply an independently warranted premise excluding the countermodels. Neither logical validity nor a finite-model search can settle historical fidelity or the epistemic independence of that justification. No unconditional accusation of petitio principii, disproof of God, or priority claim is made.

## 6. Reproduction and status

[Standalone Lean module](OIT_General_Individuation_Separation_Audit.lean), namespace OIT.GeneralIndividuationAudit, contains 47 axiom-check directives. Three additional integration checks were executed in the cumulative quiet-check file (OIT_General_Individuation_Quiet_Check.lean). The author-supplied output dated 6 December 2026 reports all 50 new checks, no errors or sorryAx dependencies in that output, and Lean 4.37.0-rc2. Dependencies are subsets of propext, Classical.choice and Quot.sound, or none. This brings the reported cumulative count to 1,594 check directives, not necessarily distinct or novel theorems. The exact Mathlib revision and an independent rebuild remain unverified. The source's original candidate header is preserved; this status note records the subsequent run. Prepared with AI assistance, including adversarial feedback from Claude; not peer reviewed.

## References

1. Thomas Aquinas, *De ente et essentia*, ch. IV, Leonine critical text, Opera omnia, t. XLIII (1976); [online aligned English translation](https://veteranovis.org/works/de-ente-et-essentia?lang=en&sec=9984).
2. [OIT repository](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test), earlier uniqueness audit and new GeneralIndividuationAudit.
