# OIT — critical originality audit
**Date:** 7 December 2026. **Status:** preliminary literature-based internal audit, not an independent peer review.
**Technical snapshot:** [f714a2d](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/f714a2d25ef6121058e0ae05f969f4e7f468348c), [successful CI run 46](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47750933671). CI establishes checked encodings, not novelty or historical fidelity.

## 1. Verdict

Do not claim a new logic, a new semantic independence criterion, a new general optimization algorithm, or priority for machine-verified metaphysics. The defensible provisional contribution is a documented integration of existing techniques into a reproducible comparative audit protocol for metaphysical reconstructions. Whether the integration is distinctive enough for publication remains open.

## 2. Prior art and overlap

| OIT mechanism | Prior art | Assessment |
|---|---|---|
| Entailment and opposing satisfiability witnesses | Classical model theory | Standard |
| Minimal live bridge support and subset countermodels | Axiom pinpointing and minimal justifications | Adapted; consistency guard and declared baseline are explicit |
| Possible versus robust consequence | Rescher–Manor weak versus inevitable consequence | Closely related existential/universal aggregation; OIT criteria need not be maximal consistent subsets |
| Evidence equivalence, positive/negative/open classifications | Pawlak rough sets, three-way decisions, epistemic information partitions | Standard approximation structure, exact reduction below |
| Observation selection, private witnesses, minimum cardinality | Discernibility functions, local attribute reduction and hitting sets | Standard combinatorial structure |
| Baseline families | Comparative formalization and sensitivity analysis | Systematized; not established as novel |
| Warrant classifier constant on description fibers | Elementary factorization | Standard, applied reflexively |
| Machine-checked metaphysical examples | Computational metaphysics and computational hermeneutics | Established practice; application-specific artifacts |
| Finite optimizer | Exhaustive subset search | Verified implementation, not a new algorithm |

## 3. Exact rough-set representation (mathematical derivation, not yet a separately checked Lean module)

For a live OIT baseline b with admitted criteria a(c), evidence equivalence ~, and model-class assignment g(c,w), form
U = {(c,w) | a(c) and g(c,w)}.
Define (c,w) E (d,v) iff c ~ d. E is an equivalence relation on U. For target q, set X = {(c,w) in U | q(w)}.

For admitted c choose any w with g(c,w), using liveness. The E-class of (c,w) consists precisely of pairs (d,v) for admitted evidence-compatible d and their models v. The projection of this class onto W is the OIT cell of c. Consequently:

* Positive(b,c,q) iff (c,w) belongs to the Pawlak lower approximation of X.
* Positive(b,c,not q) iff (c,w) belongs to the lower approximation of U minus X.
* Open(b,c,q) iff (c,w) belongs to the boundary region (upper approximation minus lower approximation).
* Possible(b,q) iff the lower approximation of X is nonempty.
* Robust(b,q) iff U is nonempty and the lower approximation of X is U.

Proof: class inclusion in X is precisely universal satisfaction in the OIT cell; class intersection with both X and its complement is precisely the pair of opposing witnesses. Liveness permits choosing a pair for each admitted center, and prevents vacuous positive classification. No assumptions on finiteness are needed for these elementary set equivalences. This does not purport to reduce the entire workflow to a particular finite rough-set algorithm.

The converse representation is also immediate at the abstract semantic level: for any equivalence space (U,E), set C=W=U, admit all, g(c,w) iff w=c, observations indexed by U with e(i,c) iff E(i,c), all active. Then Agree(c,d) iff E(c,d) by equivalence and reflexivity, and the OIT cell is the E-class. Thus the cell classification structure cannot be marketed as a new general formalism.

For a finite pool of observations, write D(c,d)={i | e(i,c) differs from e(i,d)}. A selected set s licenses a retained admitted c exactly when s intersects D(c,d) for each admitted d with a q-countermodel. This is the established discernibility/hitting-set form, specialized to a one-center target class with semantic obstruction data. Minimal private witnesses and cardinal-optimal extraction are properties of this combinatorial reduction, not independent priority claims.

## 4. What remains worth evaluating

The methodological integration separates two distinct operations: refining evidence partitions over criteria, and adding substantive bridge principles that restrict model classes. It reports nonvacuous local, possible and robust licensing, comparative baseline sensitivity, bridge countermodels, observation obstructions, and a separate epistemic-warrant boundary. This may be useful as a unified reporting protocol, particularly for rival historical reconstructions. Utility and novelty of the integration are hypotheses, not theorems of the Lean development.

The existing controlled comparison with a fixed-reconstruction report demonstrates loss of partition information under that restricted input, not an impossibility for computational hermeneutics. An enriched report can reproduce the OIT result. There is no demonstrated performance advantage.

## 5. Outstanding issues before submission

1. Expand the related-work section to include rough sets, three-way decisions, local reducts, and the exact representation above. Do not infer priority from a limited search.
2. Provide an independent side-by-side benchmark against actual existing workflows; distinguish toy examples from historical cases.
3. The explicit relational FOL semantics of phase VII has nonempty domains within a declared ambient type, no function symbols, and consequence relative to that class. It is not a proof of unrestricted first-order completeness.
4. The finite optimizer needs exact decidable obstruction data; deriving such data from arbitrary first-order theories is not solved. The uniform-family predicate in phase VI is vacuous for an empty index type; distinguish it from nonempty global Robust and demand nonempty families in meaningful comparative reports.
5. The Aquinas perfection case removes an explicitly reconstructed separation premise; it does not show the full historical argument invalid. Hegel's §156 already treats reciprocity as incomplete; the common-concept node is an interpretive proxy, not an asserted third entity in Hegel. Historical experts must validate both readings.
6. Report CI on a pinned source snapshot, avoid counting repeated print-axiom directives as distinct discoveries, document substantial AI assistance, and obtain independent reproduction and human review.
7. No claim of universal skepticism, superiority over existing approaches, or established publication-level novelty.

## 6. References examined or identified

- Pawlak, Z. (1982). Rough sets. International Journal of Computer & Information Sciences 11, 341–356. https://doi.org/10.1007/BF01001956
- Skowron, A. & Rauszer, C. (1992). The Discernibility Matrices and Functions in Information Systems. In Intelligent Decision Support, 331–362. https://doi.org/10.1007/978-94-015-7975-9_21
- Local attribute reductions for decision tables. https://www.sciencedirect.com/science/article/abs/pii/S0020025516311203
- Yao, Y. (2010). Three-way decisions with probabilistic rough sets. https://www.sciencedirect.com/science/article/pii/S0020025509004253
- Rescher, N. & Manor, R. (1970). On Inferences From Inconsistent Premises. Theory and Decision 1, 179–217. https://doi.org/10.1007/BF00154005
- Baader, F. & Peñaloza, R. (2010). Axiom Pinpointing in General Tableaux. Journal of Logic and Computation 20, 5–34. https://doi.org/10.1093/logcom/exn058
- Peñaloza, R. & Sertkaya, B. Understanding the complexity of axiom pinpointing in lightweight description logics. https://www.sciencedirect.com/science/article/pii/S0004370217300711
- Fuenmayor, D. & Benzmüller, C. (2019). A Computational-Hermeneutic Approach for Conceptual Explicitation. https://arxiv.org/abs/1906.06582
- Fuenmayor, D. & Benzmüller, C. A Case Study On Computational Hermeneutics: E. J. Lowe's Modal Ontological Argument. https://orbilu.uni.lu/handle/10993/37444
- Benzmüller, C. & Woltzenlogel Paleo, B. (2016). The Inconsistency in Gödel's Ontological Argument: A Success Story for AI in Metaphysics. https://ijcai.org/proceedings/2016/137
- Gödel's and Scott's Variants of the Ontological Argument in Lean 4 (2026 preprint). https://arxiv.org/abs/2609.26806
- Stanford Encyclopedia of Philosophy, Epistemic Logic. https://plato.stanford.edu/entries/logic-epistemic/
- Aquinas, Summa Theologiae I, q. 11, a. 3. https://www.newadvent.org/summa/1011.htm
- Hegel, Encyclopedia Logic §156 and Addition. https://www.hegel.net/en/enz1.htm

This is a targeted initial comparison based on available abstracts, bibliographic records and selected text, not an exhaustive review of the literature.
