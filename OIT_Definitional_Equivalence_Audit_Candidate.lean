import Mathlib

/-!
OIT — Definitional Equivalence Audit (candidate).

This is a semantic transport audit in Lean's metatheory, not a syntactic
formalization of all first-order definitional equivalence or Morita
equivalence. A reduct maps expanded interpretations to old ones.
Exact model image is required for both theory and designated evidence.
An explicit definitional expansion has a unique expansion per old
interpretation in the concrete graph construction.

Burden means a consequence not entailed by the designated evidence.
A restricted catalogue of questions must also be transported; changing
that catalogue independently may change the measured burden.
-/
namespace OIT.DefinitionalEquivalenceAudit

abbrev Claim (W : Type) := W → Prop

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Pull {W V : Type} (r : V → W) (q : Claim W) : Claim V :=
  fun v => q (r v)

def ExactImage {W V : Type} (r : V → W) (g : Claim W) (h : Claim V) : Prop :=
  (∀ v, h v → g (r v)) ∧
  (∀ w, g w → ∃ v, h v ∧ r v = w)

def Burden {W : Type} (g e : Claim W) : Set (Claim W) :=
  {q | Entails g q ∧ ¬ Entails e q}

def InBurden {W : Type} (g e q : Claim W) : Prop :=
  q ∈ Burden g e

theorem pull_entailment {W V : Type} (r : V → W) (g : Claim W)
    (h : Claim V) (q : Claim W) (hi : ExactImage r g h) :
    Entails g q ↔ Entails h (Pull r q) := by
  constructor
  · intro hg v hv
    exact hg (r v) (hi.1 v hv)
  · intro hh w hw
    obtain ⟨v, hv, he⟩ := hi.2 w hw
    exact he ▸ hh v hv

theorem exact_image_satisfiability {W V : Type} (r : V → W)
    (g : Claim W) (h : Claim V) (hi : ExactImage r g h) :
    (∃ w, g w) ↔ ∃ v, h v := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, _⟩ := hi.2 w hw
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨r v, hi.1 v hv⟩

theorem pull_burden {W V : Type} (r : V → W)
    (g e : Claim W) (h f : Claim V)
    (hg : ExactImage r g h) (he : ExactImage r e f) (q : Claim W) :
    InBurden g e q ↔ InBurden h f (Pull r q) := by
  change (Entails g q ∧ ¬ Entails e q) ↔
    (Entails h (Pull r q) ∧ ¬ Entails f (Pull r q))
  constructor
  · intro hb
    exact ⟨(pull_entailment r g h q hg).mp hb.1,
      fun hf => hb.2 ((pull_entailment r e f q he).mpr hf)⟩
  · intro hb
    exact ⟨(pull_entailment r g h q hg).mpr hb.1,
      fun hf => hb.2 ((pull_entailment r e f q he).mp hf)⟩

theorem pull_burden_set {W V : Type} (r : V → W)
    (g e : Claim W) (h f : Claim V)
    (hg : ExactImage r g h) (he : ExactImage r e f) :
    Burden g e = Pull r ⁻¹' Burden h f := by
  ext q
  exact pull_burden r g e h f hg he q

-- Converse: preservation of ALL semantic consequences characterizes
-- the exact image. This uses arbitrary semantic claims, not only
-- sentences of a fixed first-order language.
theorem exact_image_iff_all_consequences {W V : Type}
    (r : V → W) (g : Claim W) (h : Claim V) :
    ExactImage r g h ↔ ∀ q : Claim W, Entails g q ↔ Entails h (Pull r q) := by
  constructor
  · intro hi q
    exact pull_entailment r g h q hi
  · intro hc
    constructor
    · exact (hc g).mp (fun _ hw => hw)
    · intro w hw
      let q : Claim W := fun x => ∃ v, h v ∧ r v = x
      have hh : Entails h (Pull r q) := fun v hv => ⟨v, hv, rfl⟩
      exact (hc q).mpr hh w hw

theorem pull_injective_of_surjective {W V : Type} (r : V → W)
    (hr : Function.Surjective r) : Function.Injective (Pull r) := by
  intro p q he
  funext w
  obtain ⟨v, hv⟩ := hr w
  subst w
  exact congrFun he v

def FiberInvariant {W V : Type} (r : V → W) (q : Claim V) : Prop :=
  ∀ v u, r v = r u → (q v ↔ q u)

theorem pulled_fiber_invariant {W V : Type} (r : V → W) (p : Claim W) :
    FiberInvariant r (Pull r p) := by
  intro v u he
  change p (r v) ↔ p (r u)
  rw [he]

theorem fiber_invariant_descends {W V : Type} (r : V → W) (q : Claim V)
    (hq : FiberInvariant r q) : ∃ p : Claim W, Pull r p = q := by
  refine ⟨fun w => ∃ v, r v = w ∧ q v, ?_⟩
  funext v
  apply propext
  constructor
  · rintro ⟨u, hu, hqu⟩
    exact (hq u v hu).mp hqu
  · intro hv
    exact ⟨v, rfl, hv⟩

theorem exact_descent {W V : Type} (r : V → W) (q : Claim V) :
    (∃ p : Claim W, Pull r p = q) ↔ FiberInvariant r q := by
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact pulled_fiber_invariant r p
  · exact fiber_invariant_descends r q

theorem injective_all_descend {W V : Type} (r : V → W)
    (hr : Function.Injective r) (q : Claim V) :
    ∃ p : Claim W, Pull r p = q := by
  apply fiber_invariant_descends
  intro v u he
  have hv := hr he
  subst u
  exact Iff.rfl

theorem exact_full_burden_transport {W V : Type} (r : V → W)
    (hr : Function.Injective r)
    (g e : Claim W) (h f : Claim V)
    (hg : ExactImage r g h) (he : ExactImage r e f) (q : Claim V) :
    InBurden h f q ↔ ∃ p : Claim W, InBurden g e p ∧ Pull r p = q := by
  constructor
  · intro hb
    obtain ⟨p, hp⟩ := injective_all_descend r hr q
    refine ⟨p, (pull_burden r g e h f hg he p).mpr ?_, hp⟩
    rw [hp]
    exact hb
  · rintro ⟨p, hp, hq⟩
    rw [← hq]
    exact (pull_burden r g e h f hg he p).mp hp

theorem exact_burden_inclusion_transport {W V : Type} (r : V → W)
    (hr : Function.Injective r)
    (g₁ g₂ e : Claim W) (h₁ h₂ f : Claim V)
    (h1 : ExactImage r g₁ h₁) (h2 : ExactImage r g₂ h₂)
    (he : ExactImage r e f) :
    Burden g₁ e ⊆ Burden g₂ e ↔ Burden h₁ f ⊆ Burden h₂ f := by
  constructor
  · intro hs q hq
    obtain ⟨p, hp, hqp⟩ :=
      (exact_full_burden_transport r hr g₁ e h₁ f h1 he q).mp hq
    exact (exact_full_burden_transport r hr g₂ e h₂ f h2 he q).mpr
      ⟨p, hs hp, hqp⟩
  · intro hs p hp
    exact (pull_burden r g₂ e h₂ f h2 he p).mpr
      (hs ((pull_burden r g₁ e h₁ f h1 he p).mp hp))

-- Unique expansion of an interpretation by a defined Boolean symbol.
def Expansion (W : Type) (d : W → Bool) :=
  {p : W × Bool // p.2 = d p.1}

def Reduct {W : Type} {d : W → Bool} (v : Expansion W d) : W :=
  v.val.1

def Expand {W : Type} (d : W → Bool) (w : W) : Expansion W d :=
  ⟨(w, d w), rfl⟩

theorem reduct_expand {W : Type} (d : W → Bool) (w : W) :
    Reduct (Expand d w) = w := rfl

theorem expand_reduct {W : Type} (d : W → Bool) (v : Expansion W d) :
    Expand d (Reduct v) = v := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact v.property.symm

theorem reduct_bijective {W : Type} (d : W → Bool) :
    Function.Bijective (@Reduct W d) := by
  constructor
  · intro v u h
    exact (expand_reduct d v).symm.trans
      ((congrArg (Expand d) h).trans (expand_reduct d u))
  · intro w
    exact ⟨Expand d w, reduct_expand d w⟩

theorem defined_expansion_exact {W : Type} (d : W → Bool) (g : Claim W) :
    ExactImage (@Reduct W d) g (Pull (@Reduct W d) g) := by
  constructor
  · exact fun _ h => h
  · intro w hw
    exact ⟨Expand d w, hw, rfl⟩

theorem defined_expansion_no_new_burden {W : Type}
    (d : W → Bool) (g e : Claim W) (q : Claim (Expansion W d)) :
    InBurden (Pull (@Reduct W d) g) (Pull (@Reduct W d) e) q ↔
      ∃ p : Claim W, InBurden g e p ∧ Pull (@Reduct W d) p = q :=
  exact_full_burden_transport _ (reduct_bijective d).1 g e _ _
    (defined_expansion_exact d g) (defined_expansion_exact d e) q

-- Countermodel: a new, unconstrained marker is not a definition.
-- The old theory and evidence have identical reducts, but the expanded
-- theory fixes the marker while expanded evidence does not.
def Forget (_ : Bool) : Unit := ()
def Old (_ : Unit) : Prop := True
def NewTheory (v : Bool) : Prop := v = true
def NewEvidence (_ : Bool) : Prop := True

theorem new_theory_exact : ExactImage Forget Old NewTheory :=
  ⟨fun _ _ => True.intro, fun w _ => ⟨true, rfl, by cases w; rfl⟩⟩

theorem new_evidence_exact : ExactImage Forget Old NewEvidence :=
  ⟨fun _ _ => True.intro, fun w _ => ⟨true, True.intro, by cases w; rfl⟩⟩

theorem old_burden_empty (q : Claim Unit) : ¬ InBurden Old Old q :=
  fun h => h.2 h.1

theorem marker_new_burden : InBurden NewTheory NewEvidence NewTheory := by
  change Entails NewTheory NewTheory ∧ ¬ Entails NewEvidence NewTheory
  refine ⟨fun _ h => h, ?_⟩
  intro h
  have he := h false True.intro
  change false = true at he
  cases he

theorem marker_not_fiber_invariant : ¬ FiberInvariant Forget NewTheory := by
  intro h
  have he := (h true false rfl).mp rfl
  change false = true at he
  cases he

theorem marker_not_translatable : ¬ ∃ p : Claim Unit, Pull Forget p = NewTheory :=
  fun h => marker_not_fiber_invariant ((exact_descent Forget NewTheory).mp h)

theorem conservative_not_full_burden :
    ExactImage Forget Old NewTheory ∧ ExactImage Forget Old NewEvidence ∧
    (∀ p : Claim Unit, ¬ InBurden Old Old p) ∧
    InBurden NewTheory NewEvidence NewTheory ∧
    ¬ (∃ p : Claim Unit, Pull Forget p = NewTheory) :=
  ⟨new_theory_exact, new_evidence_exact, old_burden_empty,
    marker_new_burden, marker_not_translatable⟩

-- A catalogue may be changed independently of the theory and evidence.
def RestrictedBurden {W : Type} (g e : Claim W) (Q : Set (Claim W)) :
    Set (Claim W) := Burden g e ∩ Q

theorem restricted_pull {W V : Type} (r : V → W)
    (g e : Claim W) (h f : Claim V)
    (hg : ExactImage r g h) (he : ExactImage r e f)
    (Q : Set (Claim W)) (R : Set (Claim V))
    (hq : ∀ p, p ∈ Q ↔ Pull r p ∈ R) (p : Claim W) :
    p ∈ RestrictedBurden g e Q ↔ Pull r p ∈ RestrictedBurden h f R := by
  change (InBurden g e p ∧ p ∈ Q) ↔ (InBurden h f (Pull r p) ∧ Pull r p ∈ R)
  exact ⟨fun hp => ⟨(pull_burden r g e h f hg he p).mp hp.1, (hq p).mp hp.2⟩,
    fun hp => ⟨(pull_burden r g e h f hg he p).mpr hp.1, (hq p).mpr hp.2⟩⟩

theorem catalogue_change_changes_burden :
    RestrictedBurden NewTheory NewEvidence (∅ : Set (Claim Bool)) ≠
    RestrictedBurden NewTheory NewEvidence Set.univ := by
  intro he
  have hm : NewTheory ∈ RestrictedBurden NewTheory NewEvidence Set.univ :=
    ⟨marker_new_burden, Set.mem_univ _⟩
  rw [← he] at hm
  exact hm.2

end OIT.DefinitionalEquivalenceAudit

#print axioms OIT.DefinitionalEquivalenceAudit.pull_entailment
#print axioms OIT.DefinitionalEquivalenceAudit.exact_image_satisfiability
#print axioms OIT.DefinitionalEquivalenceAudit.pull_burden
#print axioms OIT.DefinitionalEquivalenceAudit.pull_burden_set
#print axioms OIT.DefinitionalEquivalenceAudit.exact_image_iff_all_consequences
#print axioms OIT.DefinitionalEquivalenceAudit.pull_injective_of_surjective
#print axioms OIT.DefinitionalEquivalenceAudit.pulled_fiber_invariant
#print axioms OIT.DefinitionalEquivalenceAudit.fiber_invariant_descends
#print axioms OIT.DefinitionalEquivalenceAudit.exact_descent
#print axioms OIT.DefinitionalEquivalenceAudit.injective_all_descend
#print axioms OIT.DefinitionalEquivalenceAudit.exact_full_burden_transport
#print axioms OIT.DefinitionalEquivalenceAudit.exact_burden_inclusion_transport
#print axioms OIT.DefinitionalEquivalenceAudit.reduct_expand
#print axioms OIT.DefinitionalEquivalenceAudit.expand_reduct
#print axioms OIT.DefinitionalEquivalenceAudit.reduct_bijective
#print axioms OIT.DefinitionalEquivalenceAudit.defined_expansion_exact
#print axioms OIT.DefinitionalEquivalenceAudit.defined_expansion_no_new_burden
#print axioms OIT.DefinitionalEquivalenceAudit.new_theory_exact
#print axioms OIT.DefinitionalEquivalenceAudit.new_evidence_exact
#print axioms OIT.DefinitionalEquivalenceAudit.old_burden_empty
#print axioms OIT.DefinitionalEquivalenceAudit.marker_new_burden
#print axioms OIT.DefinitionalEquivalenceAudit.marker_not_fiber_invariant
#print axioms OIT.DefinitionalEquivalenceAudit.marker_not_translatable
#print axioms OIT.DefinitionalEquivalenceAudit.conservative_not_full_burden
#print axioms OIT.DefinitionalEquivalenceAudit.restricted_pull
#print axioms OIT.DefinitionalEquivalenceAudit.catalogue_change_changes_burden
#eval Lean.versionString
