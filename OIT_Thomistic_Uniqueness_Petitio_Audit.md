# A Formal Analysis of Potential Petitio Principii in Thomistic Arguments for Divine Uniqueness
Ontological Indeterminacy Test (OIT) | Research note | 6 December 2026

## Abstract

This note examines the uniqueness argument in Thomas Aquinas’s De ente et essentia, chapter IV. In classical first-order logic with identity, a restricted exhaustiveness principle for three modes of differentiation is equivalent to at-most-one pure subsistent esse, given their exclusion. The OIT repository also contains explicit models with one and two candidates satisfying a shared formal background. The argument is deductively valid once the exhaustiveness premise is granted; its independent justification is the philosophical issue. The result diagnoses a risk of petitio principii, not an unconditional historical verdict or a disproof of divine uniqueness.

## 1. Textual basis and scope

Aquinas distinguishes three ways in which a nature or actuality may be multiplied: addition of a differentiating form, reception of a form in distinct matters, and a distinction between subsistent and received actuality. He argues that pure subsistent esse admits neither an added difference nor matter; the third mode cannot distinguish two candidates that are both subsistent rather than received. He concludes that there can be at most one such being [1]. The later causal argument for existence is distinct and is not audited here.

The analysis grants the exclusion of these modes for pairs of pure esse candidates and asks whether the list is exhaustive. The predicates below are primitive proxies for metaphysical notions, not definitions of the full Thomistic doctrine.

## 2. Formal language and propositions

Let E(x) mean that x is a candidate for pure subsistent esse; D(x,y), M(x,y) and L(x,y) represent the three modes above. Identity is ordinary first-order equality. Define:

`N := ∀x∀y ((E(x) ∧ E(y)) → (¬D(x,y) ∧ ¬M(x,y) ∧ ¬L(x,y)))`

`B := ∀x∀y ((E(x) ∧ E(y) ∧ x ≠ y) → (D(x,y) ∨ M(x,y) ∨ L(x,y)))`

`U := ∀x∀y ((E(x) ∧ E(y)) → x = y)`

`A := ∃x E(x)`

N excludes the proposed modes; B is the restricted exhaustiveness bridge; U asserts at most one candidate. A ∧ U asserts exactly one. A is not entailed by U.

## 3. Theorem: relative equivalence

`N ⊢ B ↔ U`

Forward direction (B → U), with N fixed. Let a and b be arbitrary and suppose E(a) and E(b). If a ≠ b, universal elimination and modus ponens on B yield D(a,b) ∨ M(a,b) ∨ L(a,b). From N we obtain the negation of each disjunct. Disjunction elimination yields a contradiction in every case. By classical reductio, a = b. Discharge the assumptions and universally generalize to obtain U.

Reverse direction (U → B). Let a and b be arbitrary and suppose E(a), E(b), and a ≠ b. U gives a = b, contradicting a ≠ b. By contradiction elimination, infer D(a,b) ∨ M(a,b) ∨ L(a,b). Discharge and universally generalize to obtain B. This direction does not require N. Biconditional introduction establishes the theorem.

In the public Lean source [2], this is OIT.ThomisticAudit.exhaustiveness_iff. The forward implication is separately formalized as exhaustiveness_suffices. Both statements quantify over the model and the interpretations of the predicates in Lean’s metatheory; the displayed object-language formulas are first-order.

## 4. Countermodels and relative indeterminacy

The published audit uses a stronger shared basis, EsseBase, including an irreflexive transitive dependence relation R, a nonempty marked derived class, coverage by roots, strict parthood, existence of E, identification of E with roots, absence of proper parts and passive potency for E, and N. In both models below the domain is {0,1,2}, the sphere is the whole domain, and the parthood, passive-potency and three differentiation predicates are empty.

| Model | R | E | Exactly one E | B |
|---|---|---|---|---|
| star | {(0,1),(0,2)} | {0} | Yes | True |
| twin | {(0,2),(1,2)} | {0,1} | No | False |

In the star model the sole root is 0 and both other elements depend on it. In the twin model roots 0 and 1 both ground element 2. Each non-root is marked. Both models are acyclic and each element is a root or depends on a root; empty parthood and potency make every root simple and without passive potency in this reconstruction.

The existing Lean results twin_esse_base, star_esse_base, twin_not_unique, star_unique and esse_uniqueness_independent establish the model-theoretic contrast. With Γ denoting EsseBase, Γ does not entail exactly one E, and Γ does not entail its negation. Because Γ includes A and N, U and B are equivalent relative to Γ, and each is independent of Γ in the same two-model sense.

## 5. Is this petitio principii?

Logical equivalence alone does not establish question-begging. A premise equivalent to a conclusion relative to background assumptions can have independent evidential or metaphysical support. Aquinas states a more general principle of multiplication, of which B is only a restricted consequence. A defender may attempt to justify that general principle by a theory of individuation, participation, act and potency, or the metaphysics of esse. If that justification does not presuppose the target, the argument need not be circular.

The precise challenge is therefore this: supply an independently warranted principle that rules out the twin model for a reason other than already assuming U or an equivalent claim without independent support. Merely appealing again to the restricted B under N restates the conclusion at the level of logical content. The present result identifies the burden of justification; it does not establish that every possible Thomistic response fails.

The OIT verdict is relative indeterminacy under Γ and conditional sufficiency under Γ plus B. Neither the truth of plurality nor the falsity of divine uniqueness follows. The countermodels are models of the specified formal vocabulary; whether they faithfully represent metaphysical possibilities remains a substantive philosophical question.

## 6. Reproduction and status

Source: OIT_Final_Cohoe_Companion_Candidate.lean, namespace OIT.ThomisticAudit. See the declarations named above and the #print axioms directives in the public repository. The repository reports a user-supplied Lean 4.37.0-rc2 verification transcript without errors or sorryAx dependencies, but the build has not been independently reproduced and the exact Mathlib revision is not recorded. This note adds no new machine-checked declarations. Prepared with AI assistance; not peer reviewed. No claim of scholarly priority is made.

## References

[1] Thomas Aquinas, De ente et essentia, ch. IV, Leonine critical text, Opera omnia, vol. XLIII (1976). Online English translation: https://veteranovis.org/works/de-ente-et-essentia?lang=en&sec=9984 . See also the Goodwin translation excerpt: https://aquinasonline.com/on-being-and-essence-ch-4/ .

[2] Ontological Indeterminacy Test, public research snapshot, 6 December 2026. https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test . See also VERIFICATION.md in the repository.
