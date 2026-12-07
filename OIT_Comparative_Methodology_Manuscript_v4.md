# The Ontological Indeterminacy Test (OIT)
## A Machine-Verified Framework for Comparative Metaphysical Argument Analysis

**Research manuscript — version 4.0 — integrated review candidate, 7 December 2026**

**Status:** Working paper; not peer reviewed. Prepared with substantial AI assistance. The project owner should confirm authorship, disclosures and the historical interpretations before external submission.

**Formal artifacts:** [repository](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test), [verified Lean snapshot](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/ee040b90b64ec1819735bc764b6a9b480b220c19), [external comparator snapshot](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/5aef0b4dc621c2e1eecf8b16898b72704c3e3c13), [external report](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/f814ec82fb982c76a6c6cceacd43b06c3c1101a3/OIT_External_RoughSets_Report_2026-12-07.json), [comparative analysis](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/d7a6ac29923b9ff3f908fd22eb9ce627ee592a8b/OIT_Third_Cycle_V_Comparative_Analysis.md), [bibliographic audit](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/fec86f3a5343bba3fda9490709c40ddfa2e17563/OIT_Third_Cycle_VI_Bibliographic_Audit.md). Earlier manuscripts remain available for provenance.

### Abstract

The Ontological Indeterminacy Test (OIT) is a conditional semantic audit protocol for comparative metaphysical argument analysis. It separates admitted model classes from evidence-equivalence partitions and distinguishes local, possible and robust licensing, guarded by liveness and nonempty admission. Lean proofs establish exact rough-set representation and its converse, minimal bridge and observation certificates, and target-relative polarity coverage under model restriction and reconstruction. A relational first-order reconstruction of Aquinas's perfection argument distinguishes the full package from the reduced basis, supplies finite and infinite opposing models, and checks symmetric positive and negative licensing under alternative criteria. A selective Hegel reconstruction illustrates the difference between reciprocal causation and conceptual mediation. An executed comparison with the published CRAN RoughSets package 1.3-8 agrees with OIT on all ten finite configurations, 32 local criterion classifications and 62 row classifications, including positive and negative controls. This deterministic regression corroborates the expected representation, not statistical generalizability or practical superiority. The proposed contribution is the organization of established methods into a reproducible conditional audit protocol, not a new mathematical logic. Historical adequacy, independent epistemic warrant, broader common-task comparisons and scholarly originality remain open.

**Keywords:** formal philosophy; comparative metaphysics; rough sets; semantic independence; axiom pinpointing; observation selection; computational hermeneutics; Lean.

## 1. Motivation and claim boundaries

A valid argument can depend on a substantive premise that is not independently motivated. Conversely, a countermodel of a weakened reconstruction need not invalidate the author's full argument. An audit must therefore preserve the distinction between the original reconstruction and a selected evidential basis.

For a classical first-order theory Gamma and target sentence phi, the elementary semantic test is:

- positive consequence: Gamma entails phi;
- negative consequence: Gamma entails not phi;
- bilateral openness: Gamma together with phi and Gamma together with not phi both have models;
- inconsistent input: Gamma has no model.

The first two are treated as informative licenses only for satisfiable inputs. This convention prevents vacuous entailment from being reported as support. The test is not a truth predicate for metaphysical reality, a decision algorithm for arbitrary first-order logic, or an account of rational non-deductive belief.

The goal is not to rediscover classical semantic independence. It is to expose the dependencies and choices that enter a comparative audit, with machine-checkable certificates and explicitly conditional claims.

## 2. Semantic architecture

Let C be a type of criteria, W a common type of interpretations, I a type of evidence observations, and q : W → Prop a target satisfaction predicate. A baseline consists of:

- a declared admission predicate a : C → Prop;
- an evidence predicate e : I → C → Prop;
- an active-observation predicate v : I → Prop;
- a model-class assignment g : C → W → Prop;
- the liveness condition: every admitted criterion has at least one model.

The Lean structure is OIT.UnifiedFramework.Baseline. In applications W may contain first-order structures for a fixed language and target translation. The general semantic statements quantify over predicates in the Lean metatheory; this is not an assertion that such quantification is expressible in the first-order object language. Different historical reconstructions require a common semantic setting or an explicitly justified translation before this comparison is appropriate.

Define c ~ d when every active observation i satisfies e(i,c) iff e(i,d). This is an equivalence relation on criteria. A criterion cell is represented by its union of admitted model classes:

    Cell_b(c) = {w | exists d, a(d) and c ~ d and g(d,w)}.

For an admitted c, this set is nonempty and contains every model of c. Equivalent criteria have identical cells.

Define positive local licensing Pos_b(c,q) as admission of c and truth of q throughout Cell_b(c). Define Open_b(c,q) as admission of c together with a q-witness and a not-q-witness in its cell.

**Proposition 1 (local specification).** For an admitted criterion, exactly one of positive licensing, negative licensing, or bilateral openness holds.

The proof is classical case analysis over universal satisfaction. Liveness excludes simultaneous opposite licenses, and explicit opposing witnesses exclude both licenses. An unadmitted criterion is outside this local trichotomy. See local_trichotomy, local_exclusive, open_blocks_positive and open_blocks_negative.

### 2.1. Possible and robust licensing

A selection of criteria is nonempty on admitted criteria and saturated under their evidence equivalence. An acceptance policy is deductively sound on every selected criterion. In the central module, Licensed(q) is existential over such a selection and policy.

**Proposition 2 (selection characterization).** Licensed(q) holds exactly when there is an admitted criterion c whose entire evidence cell satisfies q.

Forward: pick an admitted selected criterion; saturation puts all its admitted equivalent criteria in the selection, and soundness gives q in their models. Reverse: select that cell of criteria and use the policy of accepting exactly its semantic consequences.

Thus bilateral failure of possible licensing is equivalent to every admitted cell being open. A nonempty admission condition is required when interpreting this as nonvacuous indeterminacy. The existing central_oit theorem includes this condition for a particular finite-anchor admission scheme. The unified baseline structure does not require foundationalism: finite anchoring is one optional admission instance, not a universal epistemological axiom.

Existential licensing is weaker than robust licensing. Define:

    Possible_b(q) := exists admitted c, Pos_b(c,q).
    Robust_b(q) := admission is nonempty
                   and every admitted c satisfies Pos_b(c,q).

Different cells may license opposing conclusions. This is not inconsistency within a single live cell.

**Proposition 3 (envelope characterization).** Robust licensing is equivalent to nonempty admission and truth of q on the union of all admitted model classes. Consequently, changing only the evidence partition cannot alter global robust consequence when admission and model classes are fixed. Possible and local licensing may change.

This result is important for interpreting baseline sensitivity: making an evidence partition finer is not the same operation as eliminating countermodels from a criterion. In particular the coarsest partition does not generally reduce consequence to logical validity; the union of admitted classes can retain substantive background constraints.

### 2.2. Intra-criterion versus inter-criterion openness

Define an intra-criterion gap when a single criterion admits both q and not-q models. Define an inter-criterion witness when two admitted criteria in the same cell entail opposing conclusions.

**Proposition 4 (decomposition).** An admitted cell is open iff either some admitted criterion in that cell is itself open, or there are two admitted criteria in that cell with opposing entailments.

Proof: take a positive and a negative witness in the cell. If any constituent criterion is open, the first alternative holds. Otherwise the criterion supplying the positive witness entails q, and the criterion supplying the negative witness entails not q. Conversely either alternative gives opposing witnesses, using liveness in the second case. The alternatives need not be mutually exclusive.

This distinguishes a defect within a reconstruction from disagreement between reconstructions. The terms describe deductive dependencies, not epistemic or metaphysical defects by themselves.

### 2.3. Admission and global profiles (revision I)

Admission must distinguish an empty admitted class from a declared class containing a criterion with no models. OIT.NonVacuityAudit provides a partition into empty admission, dead criterion and ready cases, with mutual exclusion and guarded licensing. A live baseline is classified by the two Boolean possibilities of positive and negative licensing: positive only, negative only, bilateral licensing, or neither (indeterminate). The last requires nonempty admission and openness at every admitted cell. Bilateral licensing requires distinct evidence cells; it is not a contradiction inside one live cell. Empty admission or dead criteria do not license a substantive verdict. Nonempty uniform families are separately guarded, including the warrant-family regression in the UnfoundedSupport companion. The unguarded underlying predicates remain useful mathematical definitions; their empty-input truth is not evidence.

## 3. Sensitivity to baselines and bridge principles

The indexed baseline family f : J → Baseline is declared together with an admissible-index predicate. The framework reports local verdicts per baseline and can additionally form a nonempty robust aggregate. An empty family is not evidence for any conclusion. Family robustness is antitone under restriction to a nonempty subfamily, so the justification for admission of baselines must remain visible. Neither the family nor its restriction acquires epistemic authority by definition.

There are three distinct operations: refinement of evidence equivalence, restriction of admitted criteria, and restriction of model classes. Each can induce inclusion of cells, but their interpretation differs. For an admitted center retained under a change, inclusion of the new cell in the old preserves a positive verdict (and, by taking the negated target, a negative one). It can resolve openness. Pure partition refinement, however, leaves the global envelope unchanged.

Let A index a finite declared library of candidate bridge principles B_a(w). For a finite subset S of A define:

    Restricted_b,c(S) = {w in Cell_b(c) | every a in S satisfies B_a(w)}.

A support package is an admitted center, a nonempty restricted class and entailment of q on that class. A package is inclusion-minimal if no proper subset is a support package. This is not necessarily minimum cardinality and is not a measure of explanatory merit.

**Proposition 5 (finite minimization).** Every finite supporting package has an inclusion-minimal supporting subset. This uses a least-cardinality witness and does not require decidability of the semantic support predicate.

**Proposition 6 (minimality certificate).** A supporting S is minimal iff for every proper subset T there is a model in Restricted(T) falsifying q.

Indeed every model satisfying S satisfies each subset, so a proper subset cannot fail by inconsistency. Its failure of support therefore yields a negative witness, classically. Conversely such a witness rules out support. The analogous family theorem requires a countermodel in at least one active baseline for every proper subset, provided S supports q in every active baseline.

These are specification theorems, not a general automated search for all minimal bridge subsets. The separate finite observation optimizer in Section 3.3 requires decidable inputs or independently supplied certificates; it does not decide arbitrary entailment or satisfiability. A finite bridge library is not a completeness claim about the philosophical alternatives.

A simple checked example has two Boolean features P and Q, target P and Q, and bridges P and Q separately. On an unrestricted cell both bridges together suffice and neither alone does. On a stronger baseline already enforcing P, Q alone suffices. The change is a dependency change, not discovery of an independently justified premise.

### 3.1. Observation selection

For a fixed baseline b, let s be a finite subset of a declared observation library. The operation withObs(b,s) activates exactly s; it does not change the admitted criteria or their models. Fix a center c and target q. A bad criterion d is admitted and has a model falsifying q. Observation i distinguishes c and d iff their evidence values for i differ.

**Proposition 6a (hitting-set characterization).** Positive(withObs(b,s),c,q) holds iff c is admitted and for every bad d some i in s distinguishes c from d.

Indeed, a bad d survives in the center's cell exactly when it is indistinguishable on every selected observation. Positive licensing excludes precisely those surviving bad criteria. A bad center cannot be licensed by any observation set because it is indistinguishable from itself.

Let D(c,d) be the set of observations distinguishing c from d. For an admitted center, the selection problem is to hit every D(c,d) for bad d. A finite pool permits a successful selection iff the whole pool succeeds. A bad criterion indistinguishable throughout the pool obstructs every subpackage. An empty package works iff the center is admitted and there are no bad criteria.

**Proposition 6b (private witnesses).** A positive package is inclusion-minimal iff each selected observation has a private bad criterion: that observation distinguishes the criterion, but every other selected observation agrees with it. Removing that observation leaves the bad criterion in the cell. Conversely a private witness blocks every proper subset that omits its observation.

These results refine the diagnosis of evidential insufficiency but are instances of established discernibility and hitting-set mathematics [13–15]. They do not independently justify an observation as evidence or the bad-criterion classification.

### 3.2. Cardinality and baseline families

For any predicate P on finite observation subsets and finite pool L, define Optimal(P,L,s) by s subset L, P(s), and |s| <= |t| for every feasible t subset L. If any feasible package exists, there is a cardinal-optimal one. Every such package is inclusion-minimal; the converse fails.

In the checked three-criterion example, the center is 0, the bad criteria are 1 and 2, and observation i tests whether a criterion equals i. Observation 0 distinguishes both bad criteria, whereas observations 1 and 2 together do so separately. Both {0} and {1,2} are inclusion-minimal; only {0} has minimum cardinality. This is stipulated evidence, not evidence about the historical Aquinas.

For a baseline family f indexed by K, UniformPositive(f,c,q,s) means Positive(withObs(f(k),s),c,q) for every k. It refers to one fixed center and one shared observation set, not global Robust. The underlying universal predicate is vacuously true if K is empty. Revision I introduces LiveUniform, the conjunction of Nonempty K and UniformPositive; this guarded predicate must be used for substantive reporting. Its exact hitting and feasibility conditions and an empty-family regression are checked. A shared finite-pool solution exists iff every baseline individually has a solution inside that same pool. The reverse direction uses monotonicity and takes the whole pool. Each observation in a uniform cardinal-optimal package has a private bad-criterion witness in at least one baseline. An obstruction in a single baseline defeats uniform licensing. In the checked counterexample, a locally optimal package is not uniform because the second baseline's evidence is uninformative.

### 3.3. Executable finite optimizer

Given a finite pool L and a decidable predicate P, enumerate the powerset of L, filter by P, then keep precisely the feasible sets whose cardinality is no greater than every feasible set's cardinality. Lean checks membership iff Optimal(P,L,s), and nonemptiness iff feasibility. The implemented Boolean incidence specialization uses a finite set of rows and a Boolean hit table; a package covers each row when at least one of its observations hits it. The example with two rows returns the unique optimum {0}.

The certified_transfer theorem connects algorithmic output with positive semantic licensing under the explicit hypothesis that row coverage is equivalent to that licensing on all subsets of the pool. Generating complete and correct rows from arbitrary first-order theories is not solved. No classical decision oracle is installed in the executable definition. The search enumerates exponentially many subsets and compares feasible candidates pairwise. It is a correctness result for an elementary exhaustive algorithm, not an efficiency or novelty claim.

### 3.4. Explicit relational first-order bridge

Phase VII defines indexed formulas with equality, relations of specified finite arity, falsity, negation, conjunction and universal quantification. Existential quantification and other Boolean connectives can be defined classically; there are no function symbols or constants as primitive terms. A model has a nonempty domain represented as a subtype of an ambient type D, with a relation interpretation for every symbol. Sentence satisfaction is defined by recursive evaluation, using variable assignments and quantifier extension.

For each criterion c supply a theory T(c) (a predicate on sentences) and prove satisfiability in the declared model class for every admitted c. With q(M) = Sat(M,phi), the checked bridge gives:

* Positive(b,c,q) iff c is admitted and each admitted evidence-equivalent d has T(d) entailing phi.
* Robust(b,q) iff admission is nonempty and every admitted T(d) entails phi.
* Bad(b,q,d) iff d is admitted and T(d) union {not phi} is satisfiable.
* Open(b,c,q) iff c is admitted and compatible theories supply both a model of phi and a model of not phi, possibly from different criteria.

The checked observation_exact theorem expresses observation selection directly using satisfiability of T(d) union {not phi}. The singleton and doubleton models on the Boolean ambient type give opposite witnesses for the sentence forall x forall y (x=y) over the empty theory.

These are semantic results relative to the declared ambient type and relational language. They do not establish unrestricted first-order completeness, nor identify a restricted-class entailment with unrestricted Tarskian consequence without a further adequacy argument. The Lean metatheory quantifies over predicates and model types, not as an extension of the first-order object language.

### 3.5. Model-class restriction and exact polarity coverage (revision III)

Fix admission and the evidence partition. Let s restrict the models of b while retaining at least one model per admitted criterion. For each center c, Cell_s(c) is included in Cell_b(c). Positive licensing transfers from b to s; a witness (positive or negative) transfers from s to b. Consequently local openness transfers upward, and possible and robust affirmative licensing transfer downward, but the opposite directions require additional conditions.

For an admitted center and target q, upward transfer of positive licensing holds exactly when existence of a not-q witness in the full cell implies existence of a not-q witness in the restricted cell. Exact preservation of both positive and negative licenses holds iff both existential witness polarities are preserved from full to restricted. This coverage also preserves openness. See ModelClassRestriction.positive_transfer_iff, coverage_exact and coverage_open_exact.

For each n, the bounded example takes worlds to be natural numbers, retains w ≤ n, and uses target w ≤ n. The retained class is positive, but the full class has positive witness 0 and negative witness n+1. The target varies with n: this is a quantified counterexample to unrestricted transfer from bounded sampling, not a claim that a single first-order sentence defeats every finite-domain search, or a theorem about first-order finite model property. Finite proxies in Sections 5–6 must therefore not be read as exhaustive historical model classes.

## 4. Reconstruction fidelity and self-application

An audit record should identify the original passage, asserted premise inventory, target translation, admitted subset and omitted premises. It should distinguish conservative definitions from substantive additions, report a live joint premise package where possible, and state any disagreement about translation.

The existing ReconstructionFidelity module checks record coverage and absence of invented entries relative to a supplied reference, and establishes that if the full reconstruction entails a target while an accepted subset has a countermodel, some omitted premise must fail in that countermodel. This does not establish that the reference is historically correct. Relative equivalence of a bridge to a target is not sufficient to establish petitio principii; even an ordinary modus ponens bridge can be equivalent to its consequent relative to the antecedent. A charge of circularity needs a further claim about justification or basing.

Semantic invariance is likewise conditional: if reconstructed model classes and target satisfaction agree under the stipulated correspondence, consequence is preserved. It does not follow that all reasonable interpretations of an author are semantically equivalent.

### 4.1. The epistemic boundary

Let H denote histories of justification, D : H → Desc a description map, and I : H → Prop genuine independent warrant (an input, not defined by the audit). A perfect classifier R satisfying R(D(h)) iff I(h) exists exactly when I is constant on every D-fiber. Necessity follows by comparing two equal descriptions; sufficiency follows by defining R via a warranted history in the fiber. This is a standard factorization principle.

On a realized fiber, the maximal sound partial assessment is:

- warranted throughout the fiber;
- unwarranted throughout the fiber;
- both statuses occur, so neither categorical verdict is licensed.

An unrealized description is a separate case. The predicates are semantic specifications, not executable tests for actual human warrant.

A public-record impossibility result requires an additional premise: that some genuinely different warrant histories share a public description. That premise is not a theorem of logic. The identity description is trivially adequate. A failure to establish the adequacy of one description does not establish universal skepticism.

The same discipline applies to OIT's own admission rule. Finite directed anchoring excludes unsupported cycles and unanchored infinite chains, but the equivalence between anchoring and absence of an unfounded subset does not independently justify foundationalism. A family of warrant criteria can report differing verdicts; its selection remains an external input. The framework must abstain from claims of universal neutral admissibility.

### 4.2. Cross-space reconstruction fidelity (revision IV)

Let A and B be different reference and candidate model spaces, g and h their admissibility predicates, p and q their targets, and R a proposed correspondence. Forward coverage requires every g-model to have a related h-model; backward coverage requires the reverse. Target agreement requires p(a) iff q(b) on related admitted pairs.

Forward coverage and target agreement transfer candidate entailment to reference entailment and reference witnesses to candidate witnesses. Backward coverage and agreement transfer the opposite way. Joint coverage preserves satisfiability, both polarities, consequence and openness. The existence of some such relation for the fixed target is equivalent to equality of its two existential witness polarities. Indeed the relation p(a) iff q(b) suffices given matching polarities. This last result exposes the weakness of single-target correspondence: it is not a structural translation or a certificate of preservation of arbitrary formulas.

A checked example with two reference Boolean worlds and a single candidate world keeps only the positive reference world. Backward coverage and target agreement hold, candidate entailment holds, but reference entailment and forward coverage fail. These are semantic conditions relative to externally supplied interpretations, not a procedure for validating the meaning of a historical text. See OIT.CrossSpaceFidelity.

## 5. Case study A: a Thomistic individuation reconstruction

Aquinas, De ente et essentia, ch. IV, argues against multiplication of subsistent being by invoking a general account of multiplication through added difference, reception, or the distinction between an absolute and a received instance [1]. We analyze two explicit first-order proxies rather than claim a complete translation of the Thomistic doctrine.

Let Ac(x) denote an act, D(d,x) an added difference and R(x,r) reception. Let A(x) mean exists d D(d,x), T(x) mean exists r R(x,r), and PE(x) abbreviate Ac(x) and not A(x) and not T(x). Define U as at most one PE; existence is separately required.

The weak modes condition M(x,y) is the disjunction of added difference in either act, reception in distinct receivers, or reception in exactly one act. The stronger separation condition S(x,y) requires that the acts differ in their D or R profiles. Let G(S) be the condition that distinct acts satisfy S, and C(S) its restriction to pairs of nonpure acts. Analogous definitions apply to M.

**Proposition 7 (separation).**

    G(S) iff C(S) and U.
    G(M) iff C(M) and U.

The proof separates pure/pure, pure/nonpure, and nonpure/nonpure pairs. Pure acts cannot differ by the indicated profiles, mixed pairs automatically have a separating feature, and nonpure pairs are covered by C. Therefore on the restricted basis the extension of the general principle to pure acts is equivalent to uniqueness. This is a logical decomposition of the proposed principle, not an accusation of circular warrant.

For the unified sensitivity example take all Profile structures on a fixed four-element domain. The base is C(S) and existence of a pure act. Reception is empty in both concrete witnesses:

| Model | Added-difference profile | Pure acts | U |
|---|---|---|---|
| positiveFour | D(d,x) iff d=x and x is not 0 | 0 | true |
| four | D(d,x) iff d=x and x is neither 0 nor 1 | 0, 1 | false |

All four objects are acts. In both structures the nonpure restriction holds, nonvacuously, and a pure act exists. The two witnesses establish bilateral openness of the base. The general S principle yields U, and its singleton bridge package is live and inclusion-minimal relative to the one-element library. The polymorphic separation theorem is not restricted to the four-element domain.

The earlier GeneralIndividuation and JointSatisfiability audits also analyze explanatory bridges and a strong PSR proxy. For example, existence of difference facts and of their grounds does not by itself ensure profile separation. These results motivate a future larger bridge-library comparison, not an exhaustive account of Thomistic individuation.

**Interpretive limitation:** PE is a deliberately limited proxy. Aquinas's common-nature and participation commitments might support a stronger principle independently. The restricted base is not the full historical argument. A specialist must assess the reconstruction and any alleged explanatory gap; the Lean proof establishes only the stated relative consequence.

## 6. Case study B: a Hegel-inspired grounding stress test

Hegel's Doctrine of Essence treats ground and the grounded within a dialectical account [2]. A relational first-order encoding of this discourse is not automatically faithful. The present example is therefore a controlled interpretive stress test, not a historical reconstruction on the same footing as Section 5.

Let S(x,y) represent a proposed developmental step and G(x,y) a separate grounding relation. Assume a distinct pair connected by S. Consider two candidate translations linking these relations:

    F: for all x,y, S(x,y) implies G(x,y).
    B: for all x,y, S(x,y) implies G(y,x).
    R: exists distinct x,y with G(x,y) and G(y,x).

Both F and B together entail R. Neither alone entails R on the unrestricted ground-relation baseline. This is witnessed on a two-element domain with S containing the single edge 0→1, using G=S and G=S reversed. With G the two-edge cycle both bridges hold, so their joint support is satisfiable.

On a second baseline require G to be asymmetric. Then not R is entailed even before either bridge is added, and the joint package F and B is inconsistent. Under OIT's live-support rule, this package is not reported as a successful derivation of R.

| Grounding baseline | No bridge | F only | B only | F and B |
|---|---|---|---|---|
| Unrestricted G | open | open* | open* | positive, live |
| Asymmetric G | negative | negative* | negative* | inconsistent |

*For the unrestricted singleton packages, the checked code explicitly supplies negative witnesses; the cycle is also a positive witness by restriction. For the asymmetric singleton packages, the corresponding one-edge model satisfies each package, and asymmetry excludes R. The table's singleton classifications are direct corollaries of the checked constructions, not separately named Lean declarations.

The contrast with Section 5 is methodological: one library contains a sufficient individuation principle whose application supplies uniqueness; the other contains jointly sufficient but individually insufficient relational commitments whose joint addition can become inconsistent when the baseline changes.

The example does not identify Hegelian dialectical opposition with ordinary predicate negation, does not assert that Hegel endorses F, B or asymmetric G, and does not show that Hegel's philosophy is contradictory. The separate text-anchored §156 reconstruction in Section 6.2 addresses a specific historical passage, but expert validation remains necessary.

### 6.1. A second Thomistic passage: perfection and uniqueness

Source: Summa theologiae I, q. 11, a. 3, respondeo, second argument [16]. Aquinas argues from the unrestricted perfection of God and considers a difference between purported gods as either a perfection or a privation. We isolate this argument, not the independent arguments from simplicity or world order.

Use a two-element world with G(x) marking divine candidates and P(p,x) recording possession of a declared perfection token p. The reduced base Full requires at least one candidate and possession of every token by every candidate. The target Unique is at most one candidate. The separation premise requires any two distinct candidates to differ in possession of some token.

**Proposition 8.** Under Full, Separation iff Unique. If two distinct candidates existed, separation would produce a token on which they differ, contradicting universal possession. Conversely uniqueness entails the separation conditional vacuously.

The verified models one and two have, respectively, one and two candidates and universal possession. They satisfy Full and disagree on Unique. The separation singleton is live and sufficient, whereas the empty bridge package is not. The finite token domain is a deliberately limited proxy, not an exhaustive account of divine perfection. Separation reconstructs part of the argument actually expressed in the source; its equivalence to the target on the reduced base is not a proof of epistemic circularity. The countermodel does not satisfy the full separation premise and therefore does not refute the full historical argument.

### 6.1.1. Relational first-order reconstruction and infinite-domain witnesses (third cycle I–III)

Use unary predicates G(x) (divine candidate) and K(p) (perfection token), and a binary relation H(p,x) (possession). All quantifiers range over the object domain. The following formulas are expressed in the checked relational FOL syntax, with equality and classical connectives:

    E := exists x G(x)
    K+ := exists p K(p)
    F := forall x,p ((G(x) and K(p)) implies H(p,x))
    S := forall x,y ((G(x) and G(y) and x != y) implies
           exists p (K(p) and not (H(p,x) iff H(p,y))))
    U := forall x,y ((G(x) and G(y)) implies x=y)
    P := exists x,y (G(x) and G(y) and x != y)

The weak theory contains E, F and K+. The full reconstructed theory adds S, and the alternative theory adds P to the weak theory. In every model of F, S is equivalent to U; P is equivalent to not U without F. The full theory entails U on every declared ambient type, not just the finite witness domain. The alternative theory entails not U by the explicit plural commitment P; this is a control for symmetry, not an independent derivation from the weak theory. Existence of at least one candidate is stipulated; thus U together with E gives exactly one candidate. These statements do not independently warrant S or P.

Both the finite four-element carrier and the natural-number carrier admit explicit models of the weak theory with one or two candidates, nonempty perfection tokens and universal possession. For the natural-number models the subtype domain contains an injective copy of Nat (indeed every natural number). Therefore openness of the weak theory is not an artifact of a particular four-element bound. The finite and infinite models differ in cardinality but do not represent every possible theological interpretation. The model roles are stipulated, and perfection-token reification remains an interpretive choice.

The OIT application uses three admissible criteria: weak, full and alternative. With observations inactive, every cell is open. With identifying observations active, the full cell licenses U, the alternative cell licenses not U, and the weak cell remains open; neither polarity is robust. The observations record criterion identity, not independent evidence for the criterion. The rival premise P is deliberately equivalent to the negated target and is a symmetry control rather than a substantive defense of polytheism. The earlier two-element proxy remains a distinct finite regression case.

Checked declarations include AquinasPerfectionFOL.relative_equivalence, complete_entails_unique; AquinasFOLAudit.reduced_both_polarities, fine_positive, never_robust; and AquinasFOLExpanded.plural_exact_negation, nat_both_polarities, natOne_domain_infinite_witness, natTwo_domain_infinite_witness, fine_both_possible, coarse_neither_possible, neither_robust. See [Lean CI #59](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47827523877). Semantic equivalence under background premises does not establish petitio principii without a separate account of justification. No countermodel to the full reconstructed theory has been claimed.

### 6.2. Hegel: reciprocity and conceptual mediation

Source: Encyclopedia Logic §156, especially the Addition, in Wallace's translation [17]. Hegel contrasts one-directional causation with reciprocal causation between a people's character and customs and its constitution and laws, then regards reciprocity as insufficient for comprehensive explanation. The proposed conceptual mediation must not be confused with a further causal edge.

The formal proxy designates aspects 0 and 1 and a candidate conceptual ground 2 in a three-element domain. It uses distinct cause and ground relations and a concept predicate. The base stipulates both causal directions between the aspects and marks 2 as a concept. The target Mediated requires a concept distinct from both aspects grounding each of them. On this fixed domain it is equivalent to the two grounding links from 2.

| Ground links from 2 | Base | Mediated |
|---|---|---|
| Both | satisfied | true |
| To 0 only | satisfied | false |
| To 1 only | satisfied | false |

The checked reciprocal_open theorem supplies opposing witnesses. Joint support of both links is live; either singleton fails by a concrete countermodel. The model holding both links also witnesses feasibility of each singleton. These are explicit diagnostic reconstructions of the difference between reciprocity and mediation, not a claim that Hegel identifies his concept with a literal third object or that his account is invalid. Indeed the source already distinguishes reciprocity from fuller comprehension. The two-link condition is a stipulated formal explicitation of the target. The baseline-to-target implication is not asserted by Hegel in the form of the chosen first-order signature; a stronger reconstruction of his notion of the concept may require a different language and different models.

For independent philosophical evaluation the reviewer should assess the translation from concept to a grounding relation, the appropriateness of the finite proxy, and whether alternatives that avoid reifying the concept better respect the text. The case is a sourced illustration, not a complete historical interpretation.

### 6.3. Controlled comparison with a consequence-only report

The checked ComputationalHermeneuticsComparison module compares two baselines with the same admitted reconstructions and individual model classes, but distinct evidence partitions. Direct consequence for every criterion and global robust consequence are identical. The coarse partition has bilateral failure of possible licensing, while the refined partition admits a positive license for the target. Any report factoring solely through those unchanged inputs cannot distinguish this change. A report enriched with the evidence equivalence can reproduce OIT possible licensing exactly (enriched_report_exact).

This is an information-loss result for a restricted report, not an impossibility theorem for computational hermeneutics. Existing computational hermeneutics [11–12,18] already uses iterative interpretation and comparative automated reasoning. The external rough-set comparison below tests a published implementation on identical finite inputs, but a common historical task comparison with a computational-hermeneutics implementation remains absent.

### 6.4. Executable bounded reference comparison (revisions V–VI)

The dependency-free JavaScript benchmark OIT_Reference_Benchmark.js enumerates all states in two specified small proxies, not all historical interpretations. In the Aquinas case the nonempty candidate masks 1, 2, 3 represent candidate subsets of a two-element domain; universal possession is fixed and uniqueness fails at mask 3. In the Hegel case masks 0–3 encode two optional grounding links; mediation holds at mask 3. The underlying criteria are fixed; active observations distinguish membership of proposed bridge commitments.

Three evaluators are compared: direct consequence within each criterion; OIT union-of-models cell evaluation; and a separately written reference evaluator explicitly partitioning admitted criterion/model pairs and computing lower/upper approximations. The latter is not a third-party package. The direct evaluator and the OIT evaluator share the same target and criterion inputs; the reference evaluator does not call either evaluator.

| Proxy | Active observations | Direct possible positive | OIT possible positive | Rough-set possible positive |
|---|---|---|---|---|
| Aquinas | none | yes | no | no |
| Aquinas | separation | yes | yes | yes |
| Hegel | none | yes | no | no |
| Hegel | left only | yes | no | no |
| Hegel | right only | yes | no | no |
| Hegel | both | yes | yes | yes |

Across six configurations and twenty local comparisons OIT and the rough-set reference classifications match. Robust positive and negative results are invariant in these examples (both false); the fully distinguished partition matches the direct criterion-local report. The empty-admission regression rejects both robust and possible licenses. These original six configurations do not cover all verdict profiles and contain no negative-licensing control; the expanded external benchmark in Section 6.5 remedies this specific limitation with a synthetic control. The benchmark is regression evidence, not a statistical test, efficiency comparison, proof of originality or evidence of epistemic warrant. Observation masks encode bridge membership, not independently justified observations.

Reproduce from the benchmark snapshot with Node.js 22:

    node OIT_Reference_Benchmark.js

The separate GitHub Actions workflow archives the JSON report and checks the expected configuration and verdict counts. [Benchmark CI #1](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47821053041) succeeded. Independent human reproduction remains outstanding. The original six-configuration comparison was subsequently extended to a published external implementation, as described below.

### 6.5. Executed external comparator (third cycle IV–V)

The extended benchmark exports admitted criterion/model pairs as rows, active observation values as condition attributes, and target truth as the decision attribute. Criterion and world identifiers are excluded from the condition attributes. With no active observations a constant condition column implements the universal block. A separate R adapter uses the published RoughSets 1.3-8 package [21–22], calling its indiscernibility relation and lower/upper approximation functions, and compares both target polarities with the OIT row classifications. The empty-admission guard is tested by the JavaScript evaluator rather than an empty RoughSets table.

| Input | Active observation mask | Ordered local verdicts (OIT and RoughSets) | Rows |
|---|---:|---|---:|
| Aquinas (base, separation) | 0 | O O | 5 |
| Aquinas | 1 | O P | 5 |
| Hegel (base, left, right, both) | 0 | O O O O | 9 |
| Hegel | 1 | O O O O | 9 |
| Hegel | 2 | O O O O | 9 |
| Hegel | 3 | O O O P | 9 |
| Synthetic control (weak, positive, negative) | 0 | O O O | 4 |
| Synthetic control | 1 | O P O | 4 |
| Synthetic control | 2 | O O N | 4 |
| Synthetic control | 3 | O P N | 4 |

P = positive, N = negative, O = open. All 10 configurations, 32 criterion verdicts and 62 row comparisons matched (4 positive, 2 negative, 26 open criterion verdicts). The successful [external workflow](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47829186531) reports R 4.4.3, RoughSets 1.3-8 and jsonlite 2.0.0. The workflow archived inputs and outputs; the parsed JSON result and detailed comparative analysis are linked at the beginning of this manuscript.

Reproduction at the pinned comparator snapshot, with Node and the indicated R packages installed:

    node OIT_Reference_Benchmark.js --external > oit-external-input.json
    Rscript OIT_External_RoughSets.R oit-external-input.json oit-external-report.json

The earlier internal benchmark and the external benchmark differ in scope; the latter adds a synthetic negative and bilateral licensing control. These are repeated deterministic comparisons, not independent statistical samples. Identical classifications are expected from the proven representation. The experiment tests implementation agreement, not novelty, speed, accuracy on real metaphysics, independent warrant, exhaustive FOL models or historical fidelity. It does not enumerate the infinite models of Section 6.1.1. RoughSets can express the same cell-level classifications; ordinary consequence can also reproduce them by querying the union of compatible model classes. OIT's proposed distinctive value is its explicit audit record, not exclusive expressiveness. See the comparative analysis for the task/output comparison and remaining limitations.

## 7. Related work and proposed contribution

The following comparison is selective. The listed sources are relevant precedents, not a completed systematic review.

| Tradition | Established mechanism | Proposed OIT emphasis |
|---|---|---|
| Rough sets and three-way decisions [13,15] | Lower/upper approximations and boundary regions | Exact representation of local cell judgments |
| Discernibility matrices [14] | Attribute reduction by discernibility functions | Semantic bad-criterion rows and local observation packages |
| Reverse mathematics [3] | Dependence of mathematical theorems on axioms | Comparative, explicitly variable baselines |
| Axiom pinpointing [4] | Inclusion-minimal justifications | Live support and baseline-indexed countermodel certificates |
| Rescher–Manor [5] | Consequence across consistent alternatives | Semantic criteria and evidence cells, not necessarily subsets of one inconsistent theory |
| Padoa–Beth [6] | Implicit definability and reduct-preserving variation | Arbitrary target satisfaction relative to criterion cells |
| Ramsey/structuralism debates [7] | Theoretical content and structural underdetermination | Declared evidential observations and bridge dependencies |
| Computational metaphysics [8–10] | Automated reconstruction, premise reduction and proof/model search | A uniform two-tier audit specification and explicit comparison of verdict types |
| Computational hermeneutics [11–12] | Iterative formal interpretation and conceptual explication | A conditional record/model audit and formalized abstention boundary |

In particular computational metaphysics and computational hermeneutics already combine many of the relevant practices. Axiom pinpointing already studies minimal support. OIT does not claim those techniques as inventions. Nor does the use of Lean rather than another prover establish novelty.

The proposed integrative contribution is a single protocol separating criteria from their models, distinguishing cell-local from possible and global consequence, reporting baseline sensitivity with nonvacuous minimal support certificates, and applying the same limits of identification to the methodology's own warrant judgments. Whether this integration is novel or preferable to prior systems needs a deeper literature review and comparative evaluation. No priority claim follows from the absence of an identified identical predecessor.

### 7.1. Exact rough-set representation (Lean-verified in revision II)

For a baseline b, let U = {(c,w) | a(c) and g(c,w)}. On U define E((c,w),(d,v)) iff c ~ d, and X = {(c,w) in U | q(w)}. Evidence agreement is an equivalence relation, so E is one as well. For an admitted center c select any w with g(c,w) by liveness. The projection to W of the E-class of (c,w) is exactly Cell_b(c).

For an equivalence class [u], the lower approximation of X consists of u for which [u] is contained in X; the upper approximation consists of u whose class intersects X. The projection equality yields:

* Positive_b(c,q) iff (c,w) lies in the lower approximation of X.
* Positive_b(c,not q) iff (c,w) lies in the lower approximation of the complement of X.
* Open_b(c,q) iff (c,w) lies in the upper approximation minus the lower approximation of X.
* Possible_b(q) iff the lower approximation is nonempty.
* Robust_b(q) iff U is nonempty and the lower approximation equals U.

For the boundary claim, classical failure of class inclusion supplies a negative witness and upper membership supplies a positive witness. For the global claims, liveness gives a pair for each admitted criterion. The converse representation at the abstract level follows for any equivalence space (U,E): take C=W=U, admit all, let g(c,w) mean c=w, and index observations by U with e(i,c) iff E(i,c), all active. Equivalence and reflexivity give Agree(c,d) iff E(c,d). Thus the cell classification is expressively a rough-set structure, not a new general semantics of indiscernibility. Revision II verifies the forward projection and lower/upper approximation identities, the nonempty/full global characterizations and the converse encoding in OIT.RoughSetRepresentation. These results confirm the relationship to established mathematics rather than confer priority.

Likewise the bad-criterion discernibility sets D(c,d) from Section 3 recover the established hitting-set form of local attribute reduction [14]. Finite optimizer correctness and private witnesses are not new combinatorial discoveries. The intended methodological distinction is the construction and provenance of the model classes, and the separate role of observation refinement versus substantive premise restriction. Whether the integrated report delivers practical benefits over existing methods remains a testable research question.

### 7.2. Targeted prior-art update (revision VII)

The accompanying [prior-art audit](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/blob/7cb0b65dec928ad1aa80f1e58e16dd3328d15a68/OIT_Revision_VII_Prior_Art_Audit.md) distinguishes established mathematical mechanisms from candidate methodological integration. In addition to the precedents above, Georg Brun's work [19,20,23] on adequate formalization and reflective equilibrium is directly relevant to the plurality of philosophical reconstructions. OIT's target-relative semantic coverage must not be presented as a replacement for such broader adequacy criteria. Computational hermeneutics is a direct methodological precedent, not merely a consequence-only evaluator.

The audit identifies the external R package RoughSets and the Isabelle AFP Lowe argument development as candidate comparators. RoughSets was subsequently executed in the third review cycle (Section 6.5); the Isabelle AFP comparator has not been executed. A comparison with the modal Lowe development requires an explicit common task or an account of noncomparability with OIT's first-order scope. The audit is targeted, not an exhaustive or systematic literature review; not all bibliographic records have been independently rechecked. No claim of priority follows from it.

## 8. Audit protocol and reporting standard

For each application, publish the following together:

1. Source passage and target, with explicit translation choices and alternative interpretations.
2. Full asserted reconstruction, accepted subset and omitted premises; satisfiability of the full package.
3. Criteria, their model classes, evidence relation and active observations.
4. Baseline family and admission conditions, with justification or explicit declaration of their disputed status.
5. Local, possible and robust verdicts for q and its negation; distinguish inadmissible or inconsistent cases.
6. Bridge library, live sufficiency certificates and countermodels for minimality; observation library, bad-criterion witnesses, private witnesses and exactness conditions for any finite incidence data.
7. Reconstruction-invariance conditions, remaining interpretive disagreements, and limits on epistemological claims.

A claim of historical invalidity requires a faithful full reconstruction and a countermodel to that reconstruction. A countermodel of a selected basis only demonstrates non-entailment from the selected basis. A claim of epistemic circularity requires justification-sensitive evidence beyond semantic equivalence.

## 9. Verification and reproduction

Earlier checked Lean snapshot: [commit 25d3d0e](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/25d3d0e73568049e20363e3cfed4925d66ba8c43), [CI run #53](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47819598336), successful on 7 December 2026. Its retrieved job output records 34 successful standalone compilations with no sorryAx reported and no compilation error markers. The workflow prints only the tail of each file's log; this is not a manual exhaustive inspection of every declaration. The preceding guarded, rough-set and model restriction revisions passed [#49](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47816105470), [#51](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47817788770) and [#52](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47818717975). Failed intermediate attempts #48 and #50 were repaired; they are not evidence of successful verification. Separate [benchmark snapshot](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/7108729a3408962288dbf71abe75df3c10fda8ce) passed [benchmark CI #1](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47821053041). No independent rebuild was performed.

The eight-phase development and final supplement consolidate earlier standalone snapshots; repeated names, proof checks, and copied modules are not counts of distinct discoveries. The reported Lean version is 4.37.0-rc2. Reproduction requires the actual workflow and Mathlib settings at the pinned revision; a separately verified dependency pin is not certified here.

The following map identifies selected checked declarations. Later entries are in OIT_Observation_Selection_Candidate.lean at the pinned commit (a cumulative snapshot); prefix namespaces are OIT unless otherwise indicated.

| Claim | Namespace / declaration |
|---|---|
| Selection characterization | CentralMetaTheorem.licensed_exact |
| Nonvacuous central theorem | CentralMetaTheorem.central_oit |
| Local trichotomy | UnifiedFramework.local_trichotomy |
| Envelope and partition invariance | UnifiedFramework.robust_envelope_exact, robust_partition_invariant |
| Intra/inter decomposition | UnifiedFramework.open_decomposition |
| Minimal bridge support | BaselineSensitivity.minimal_exists, family_minimal_countermodels |
| Individuation and relational stress test | ComparativeMetaphysics.thomas_open, thomas_bridge_exact, hegel_joint_support, hegel_strict_joint_inconsistent |
| Restricted report comparison | ComputationalHermeneuticsComparison.comparative_result, enriched_report_exact |
| Observation hitting sets | ObservationSelection.positive_iff_hits, minimal_private_exact |
| Minimum cardinality | ObservationOptimization.optimal_exists, optimal_obs_minimal, Example.minimal_not_optimal |
| Uniform selection | ObservationOptimization.uniform_feasibility, uniform_private, Example.local_optimum_not_uniform |
| Relational FOL bridge | RelationalFOLBridge.positive_exact, robust_exact, open_exact, observation_exact |
| Aquinas perfection | TextAnchoredCases.Perfection.separation_exact, reduced_open, separation_support |
| Hegel mediation | TextAnchoredCases.Reciprocity.reciprocal_open, joint_support, left_not_support, right_not_support |
| Executable finite optimizer | FiniteObservationAlgorithm.extract_exact, extract_nonempty_exact, certified_transfer, Example.unique_optimum |

Separate standalone audits of reconstruction fidelity and warrant classification are OIT_Reconstruction_Fidelity_Audit_Candidate.lean, OIT_Unfounded_Support_and_Warrant_Families_Candidate.lean and OIT_Partial_Warrant_Identification_Candidate.lean. Their relevant declarations include valid_full_countermodel_locates_gap, classifier_fiber_exact, and live_trichotomy.

The revised code adds the following checked declaration groups:

| Revision | Namespace | Selected declarations |
|---|---|---|
| I | NonVacuityAudit | admission_partition, guarded_license_exact, live_profile_unique, live_uniform_feasibility, empty_uniform_regression |
| II | RoughSetRepresentation | projection_exact, positive_lower_exact, open_boundary_exact, robust_lower_full, converse_cell_exact |
| III | ModelClassRestriction | positive_transfer_iff, coverage_exact, coverage_open_exact, BoundedExample.every_bound_can_miss |
| IV | CrossSpaceFidelity | faithful_validity, faithful_polarities, faithful_open, polarity_relation_exact, Example.one_way_not_faithful |

The first three groups are in OIT_Observation_Selection_Candidate.lean; the fourth is in OIT_Reconstruction_Fidelity_Audit_Candidate.lean. The rough-set identities now have a checked Lean representation. The JavaScript comparison is executable testing, not Lean verification. Machine checking establishes the stated formal results, not historical adequacy, epistemic warrant or scholarly novelty.

### 9.1. Third review cycle verification

The subsequent [Lean snapshot](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/tree/ee040b90b64ec1819735bc764b6a9b480b220c19) passed [CI #59](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/actions/runs/47827523877). This adds the relational FOL Aquinas reconstruction, finite opposing models, infinite opposing models and symmetric licensing results in OIT_Observation_Selection_Candidate.lean. The retrieved CI job output records 34 successful standalone compilations and 25 axiom checks for the final AquinasFOLExpanded module; the latter dependencies are subsets of propext, Classical.choice and Quot.sound, or none. The workflow verifies compilation and rejects reported sorryAx. This manuscript does not assert an independently reproduced build or a new count of distinct theorems. The separately executed external R workflow passed on [commit 5aef0b4](https://github.com/tetrapakwow95-a11y/Ontological-Indeterminacy-Test/commit/5aef0b4dc621c2e1eecf8b16898b72704c3e3c13). The benchmark and Lean verification are distinct kinds of evidence.

## 10. Conclusion and open work

OIT is a conditional comparative audit protocol. Its local semantic structure is representable using established rough-set mathematics. Its observation optimization is a discernibility/hitting-set instance, and its minimal bridge certificates are closely related to axiom pinpointing. Its proposed contribution is the integrated organization of these mechanisms with reconstruction provenance, nonvacuity, baseline sensitivity, countermodels and a separate epistemic-warrant boundary.

Version 4.0 retains the guarded semantic architecture and representation results of v3 and adds an explicit relational FOL reconstruction of one Aquinas argument, finite and infinite witnesses of both target polarities, a symmetry control, an executed published software comparator and a targeted bibliographic audit. The optimizer still needs exact decidable data; the first-order bridge is model-class-relative; the external comparison uses finite proxies; and historical interpretations require independent assessment.

Before journal submission, the project still needs independent human reproduction and evaluation, verification of inherited bibliography, a more systematic related-work and priority review, a substantive common-task comparison with another argument-analysis workflow (not just a rough-set implementation), and historical expertise. No empirical superiority, universal metaphysical indeterminacy, impossibility of independent warrant or refutation of a historical system has been established. This manuscript is a review candidate, not a publication-ready article.


### References

1. Aquinas, Thomas. De ente et essentia, ch. IV. Leonine critical text, Opera omnia, vol. XLIII (1976). [Aligned text and translation](https://veteranovis.org/works/de-ente-et-essentia?lang=en&sec=9984). See also [English translation](https://laydominicans.ca/aquinas/DeEnte%26Essentia.htm).
2. Hegel, G. W. F. Wissenschaft der Logik, Doctrine of Essence (1813), section on Ground. For historical orientation see [Stanford Encyclopedia of Philosophy: Georg Wilhelm Friedrich Hegel](https://plato.stanford.edu/entries/hegel/). The specific relational example in Section 6 is not a claimed textual derivation from this source.
3. Simpson, S. G. (2009). Subsystems of Second Order Arithmetic, 2nd ed. Cambridge University Press. https://doi.org/10.1017/CBO9780511581007
4. Peñaloza, R. (2020). Axiom Pinpointing. arXiv:2003.08298. https://arxiv.org/abs/2003.08298
5. Rescher, N., and Manor, R. (1970). On Inferences from Inconsistent Premises. Theory and Decision 1, 179–217. https://doi.org/10.1007/BF00154005
6. Beth, E. W. (1953). On Padoa's Method in the Theory of Definition. Indagationes Mathematicae 15, 330–339.
7. Demopoulos, W., and Friedman, M. (1985). Critical Notice: Bertrand Russell's The Analysis of Matter: Its Historical Context and Contemporary Interest. Philosophy of Science 52, 621–639. https://doi.org/10.1086/289281
8. Fitelson, B., and Zalta, E. N. (2007). Steps Toward a Computational Metaphysics. Journal of Philosophical Logic 36, 227–247. https://doi.org/10.1007/s10992-006-9038-7
9. Oppenheimer, P. E., and Zalta, E. N. (2011). A Computationally-Discovered Simplification of the Ontological Argument. Australasian Journal of Philosophy 89(2), 333–349. https://doi.org/10.1080/00048401003674482
10. Benzmüller, C., and Woltzenlogel Paleo, B. (2014). Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers. ECAI 2014. [Publication record](https://www.mi.fu-berlin.de/inf/groups/ag-ki/publications/Automating-Goedel/index.html).
11. Fuenmayor, D., and Benzmüller, C. (2019). Computational Hermeneutics: An Integrated Approach for the Logical Analysis of Natural-Language Arguments. In Dynamics, Uncertainty and Reasoning, 187–207. https://doi.org/10.1007/978-981-13-7791-4_9
12. Fuenmayor, D., and Benzmüller, C. (2019). A Computational-Hermeneutic Approach for Conceptual Explicitation. In Model-Based Reasoning in Science and Technology, 441–469. https://doi.org/10.1007/978-3-030-32722-4_25

13. Pawlak, Z. (1982). Rough sets. International Journal of Computer & Information Sciences 11, 341–356. https://doi.org/10.1007/BF01001956
14. Skowron, A., and Rauszer, C. (1992). The Discernibility Matrices and Functions in Information Systems. In Intelligent Decision Support, 331–362. https://doi.org/10.1007/978-94-015-7975-9_21
15. Yao, Y. (2010). Three-way decisions with probabilistic rough sets. Information Sciences 180(3), 341–353. https://www.sciencedirect.com/science/article/abs/pii/S0020025509004253
16. Aquinas, Thomas. Summa theologiae I, q. 11, a. 3, respondeo, second argument. English Dominican translation. https://www.newadvent.org/summa/1011.htm
17. Hegel, G. W. F. The Logic of Hegel, §156 and Addition. Trans. William Wallace. https://www.gutenberg.org/files/55108/55108-h/55108-h.htm
18. Fuenmayor, D., and Benzmüller, C. (2017). Computer-assisted Reconstruction and Assessment of E. J. Lowe's Modal Ontological Argument. Archive of Formal Proofs. https://isa-afp.org/entries/Lowe_Ontological_Argument.html ; see also the authors' computational-hermeneutics case study at https://orbilu.uni.lu/handle/10993/37444

Bibliographic records for the new rough-set references and the two added primary passages were checked; older references are inherited from v1.0 and have not all been revalidated in this revision.

19. Brun, G. (2014). Reconstructing Arguments: Formalization and Reflective Equilibrium. History of Philosophy & Logical Analysis 17(1), 94–129. https://doi.org/10.30965/26664275-01701006
20. Brun, G. (2023). Logical Forms: Validity and Variety of Formalizations. Logic and Logical Philosophy 32(3), 341–361. https://doi.org/10.12775/LLP.2023.016
21. Riza, L. S., Janusz, A., Bergmeir, C., Cornelis, C., Herrera, F., Ślęzak, D., and Benítez, J. M. (2014). Implementing algorithms of rough set theory and fuzzy rough set theory in the R package “RoughSets”. Information Sciences 287, 68–89. https://doi.org/10.1016/j.ins.2014.07.029
22. Janusz, A., and Riza, L. S. (2024). RoughSets: Data Analysis Using Rough Set and Fuzzy Rough Set Theories. R package version 1.3-8. CRAN. https://doi.org/10.32614/CRAN.package.RoughSets ; https://cran.r-project.org/web/packages/RoughSets/ ; manual https://cran.r-project.org/web/packages/RoughSets/refman/RoughSets.html
23. Brun, G. (2012). Adequate Formalization and De Morgan’s Argument. Grazer Philosophische Studien 85, 325–335. https://doi.org/10.1163/9789401208338_017

The targeted bibliographic audit linked above records checked metadata and interpretive limitations; inherited references have not been comprehensively revalidated.

### Disclosure

The project was developed with substantial generative AI assistance, including code generation, manuscript drafting, and adversarial exchanges with Claude and Gemini. Those exchanges were not independent human peer review; both external AI systems reported limitations accessing core source files. The project owner must verify the final claims, citations, and authorship information and take responsibility for any submitted version.
