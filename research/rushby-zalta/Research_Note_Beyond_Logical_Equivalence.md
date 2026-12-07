# Beyond Logical Equivalence
## An existence-variation test for Oppenheimer and Zalta’s revised Anselm argument

**OIT research note — 7 December 2026 — draft for critical feedback**

This note was developed with substantial AI assistance in formalization, proof development, literature search and writing. It is not a peer-reviewed publication.

### Abstract

Oppenheimer and Zalta’s 2022 revision of Anselm’s argument restores the role of the denotation premises. We confirm this in a relational reconstruction and show that the revised premise nevertheless satisfies Rushby’s strict relative-equivalence test for the intermediate conclusion. This does not establish question-begging. Our proposed supplement is an explicit model-variation test: even fixing the domain, conceivability, greatness, the description’s unique denotatum and actual existence of all other objects, the revised premise remains undetermined whenever the additional evidence is invariant under changing actual existence at that denotatum. This locates a semantic burden on a deductive defense, not an epistemic verdict. We give a two-object witness and a general theorem checked in Lean.

### 1. What the revision accomplishes

In §4 of their 2022 paper (preprint pp. 13–16), Oppenheimer and Zalta replace the original particular conditional with a restricted universal conditional. Let C(x) mean that x is conceivable, G(y,x) mean that y is greater than x, and E(x) mean that x actually exists. Quantification ranges over objects, not just actual existents. Write

$$H(x):=\exists y(G(y,x)\land C(y)),\quad M(x):=C(x)\land\neg H(x).$$

The structural premises are

$$P_1:=\exists x M(x),\qquad K:=\forall x\forall y(G(x,y)\lor G(y,x)\lor x=y).$$

The revised Premise 2″ is

$$R:=\forall x((M(x)\land\neg E(x))\to H(x)).$$

Let d abbreviate the definite description of the unique M-object when it denotes. The intermediate conclusion is E(d), represented relationally by

$$T:=\exists x(M(x)\land E(x)\land\forall y(M(y)\to y=x)).$$

This is not simply E(g) for an arbitrarily interpreted name g. The authors’ introduction of g as the description requires a justification of denotation; our reconstruction preserves that distinction. Nor is T merely the weaker apparent existential conclusion without uniqueness.

### 2. Nonredundancy and relative equivalence

**Proposition 1.** In classical logic,

$$R\leftrightarrow \forall x(M(x)\to E(x)).$$

Proof: if M(x) holds, H(x) is false by definition. If also E(x) were false, R would imply H(x), a contradiction. Conversely, if every M-object is actual, the antecedent of R cannot hold.

**Proposition 2.** Relative to P₁ and K, R and T are equivalent.

Proof: connectedness prevents two distinct M-objects: either would be a conceivable greater object than the other. P₁ supplies one, and R gives its actuality by Proposition 1. Conversely, T supplies a unique actual M-object, so every M-object is actual.

The following countermodels show that all three premises are individually necessary for T in this reconstruction. D is the indicated nonempty domain; all omitted tuples are false.

| Omitted premise | D | C | G | E | Why T fails |
|---|---|---|---|---|---|
| P₁ | {a} | ∅ | ∅ | ∅ | No M-object |
| K | {a,b} | {a,b} | ∅ | {a,b} | Two M-objects |
| R | {a} | {a} | ∅ | ∅ | Unique M-object not actual |

The other two premises hold in each row. Thus the 2022 revision restores nonredundancy, yet still meets the strict test for the intermediate conclusion:

$$(P_1\land K)\models(R\leftrightarrow T).$$

This result illustrates the authors’ objection to using relative equivalence alone to diagnose a fallacy. It does not refute Rushby’s more qualified use of the criterion as a diagnostic, and it does not contradict Oppenheimer and Zalta’s defense of the argument.

### 3. The existence-variation theorem

The preceding observation is elementary and related to the analysis already present in the literature. The proposed supplement is a general restriction on what further deductive evidence can establish.

Fix a nonempty domain D. A model is a triple (C,G,E) on D. For a given model A, let S be its set of M-objects. Define two variations:

$$A^+=(C,G,E\cup S),\qquad A^-=(C,G,E\setminus S).$$

They preserve the entire conceivability and greatness structure, and preserve actual existence outside S. In particular they preserve P₁, K, and the unique denotatum when P₁ and K hold.

Let F be a further evidential condition on models, potentially including restrictions on E. Call F *maximal-existence invariant* if its truth is unchanged between any two models with the same C and G and the same E-membership outside S. This is a semantic definition, not a definition of epistemic independence.

**Theorem.** If P₁ ∧ K ∧ F has a model and F is maximal-existence invariant, then

$$P_1,K,F\not\models T,\qquad P_1,K,F\not\models\neg T.$$

The same result holds with R in place of T.

Proof: take a model A satisfying P₁, K and F. Both A⁺ and A⁻ satisfy the same three conditions. By P₁ and K there is a unique M-object. It belongs to E in A⁺ and not in A⁻. Hence T and R hold in A⁺ and fail in A⁻. ∎

A consequence is that any jointly satisfiable additional condition F sufficient for T must fail maximal-existence invariance. In particular, an additional theory expressed solely using C, G and identity cannot supply the missing deductive support, provided its structural basis is satisfiable. The stronger result also covers evidence about actuality of other objects that does not discriminate actuality at the maximum. The theorem is about entailment, not probabilistic or defeasible warrant.

An explicit witness with actual objects in both models is:

| | Domain | C | G | E | Denotatum of d |
|---|---|---|---|---|---|
| A⁻ | {a,b} | {a,b} | {(b,a)} | {a} | b |
| A⁺ | {a,b} | {a,b} | {(b,a)} | {a,b} | b |

Both satisfy P₁ and K. The greater-than relation is even a strict total order. The actuality of a and all relevant description-denotation facts are fixed. Only E(b) changes. If g is identified with d in both interpretations, E(g) changes accordingly.

### 4. What this says about independent justification

The existence-variation theorem does not exclude a genuinely independently motivated principle linking greatness or conceivability to actuality. For example, consider the candidate principle

$$U:=\forall x(C(x)\to\exists y(C(y)\land E(y)\land(y=x\lor G(y,x)))).$$

It states that every conceivable object has a conceivable, actual weak upper bound. U implies R: for an M-object the upper bound cannot be greater and must be that object itself. Conversely, under P₁ and K, the unique maximal object is a weak upper bound of every conceivable object, and R ensures its actuality. Thus U and R are equivalent under P₁ and K. This is a diagnostic illustration, not a proposed independently justified principle of Anselm or of Oppenheimer and Zalta.

The point is not to demand a reason for R that fails to entail T; deductive support for R under the structural basis necessarily entails T. The relevant further question is whether the reason is available without presupposing the conclusion as an epistemic or dialectical commitment. Relative equivalence cannot decide this. The earlier OIT phases formalize a conservative source-eligibility and goal-avoiding derivation policy, but the policy’s philosophical inputs are not supplied by logic itself.

The specific question for defenders of the revision is therefore: **What independently defensible reason for R discriminates A⁺ from A⁻, beyond the facts of conceivability, greatness and denotation already agreed upon?** The theorem makes this requirement precise without asserting that no such reason exists.

### 5. Scope, prior work and verification

The 2011 paper already separates denotation from actual existence, questions the justification of the original Premise 2, and uses countermodels as a philosophical tool. Garbacz’s 2012 criticism and Oppenheimer and Zalta’s 2022 reply explicitly discuss the original equivalence and distinguish the description conclusion from E(g). The 2022 revision and its nonredundancy are not our discoveries. Rushby’s updated discussion also recognizes that his formal criteria cannot decisively establish actual question-begging (2022 addendum, p. 24). Epistemic and dialectical treatments, such as Sgaravatti (2013) and Walton (2006), precede this work; Vestrucci (2022) discusses the diagonal reasoning and the revised premise.

The proposed contribution is narrower: an explicit paired-variation theorem for arbitrary invariant evidence in this particular reconstruction, together with reproducible Lean certificates. Its general model-theoretic mechanism is elementary. The literature search was selective, and priority or substantive novelty has not been established.

The reconstruction models the relevant atomic description instances by the Russellian condition: an atomic attribution to a description is true iff the uniquely satisfying object has the attributed property. It does not establish a full translation or completeness theorem for the original free logic or arbitrary nested descriptions. The theorem allows E to vary freely subject to the specified evidence; further independently justified axioms restricting E can change the result. It is not a refutation of God’s existence, a proof of question-begging, or a historical judgment about Anselm’s actual grounds.

The seven standalone modules were checked by GitHub Actions with Lean 4.37.0-rc2. The run passed 150 printed axiom-dependency checks (not 150 claims of originality); the workflow rejects compilation errors, sorryAx and dependencies outside propext, Classical.choice and Quot.sound.

- Phase V: revised_exact, revised_strict_relative, omit_p1, omit_p2, omit_conn.
- Phase VI: evidence_split, nonvacuous_support_not_invariant, upper_bridge_exact.
- Phase VII: desc_bridge, revised_relative_desc, robust_split, robust_same_structure.
- [Verified source snapshot](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/fff8ffae23ec3a3e9104447d1cf1eac18bf317a9/research/rushby-zalta)
- [Successful verification run](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47921169235)

### References

- Oppenheimer, P. E., and Zalta, E. N. (2011). A Computationally-Discovered Simplification of the Ontological Argument. Australasian Journal of Philosophy 89(2). https://doi.org/10.1080/00048401003674482
- Garbacz, P. (2012). Prover9’s Simplification Explained Away. Australasian Journal of Philosophy. https://doi.org/10.1080/00048402.2011.636177
- Oppenheimer, P. E., and Zalta, E. N. (2022). On Anselm’s Ontological Argument in Proslogion II. History of Philosophy and Logical Analysis 25, 327–351. https://doi.org/10.30965/26664275-bja10054 ([preprint](https://peoppenheimer.org/papers/ontological-2020.pdf); page references above follow preprint pagination).
- Rushby, J. (2020; updated 2022). A Mechanically Assisted Examination of Vacuity and Question Begging in Anselm’s Ontological Argument. https://arxiv.org/abs/2205.14071 ([updated text](https://www.csl.sri.com/~rushby/papers/ontargbegsvac22.pdf)).
- Sgaravatti, D. (2013). Petitio Principii: A Bad Form of Reasoning. Mind 122(487). https://doi.org/10.1093/mind/fzt086
- Walton, D. (2006). Epistemic and Dialectical Models of Begging the Question. Synthese 152, 237–284.
- Vestrucci, A. (2022). Artificial Intelligence and in God’s Existence: Connecting Philosophy of Religion and Computation. Zygon 57(4), 1000–1018. https://doi.org/10.1111/zygo.12829
