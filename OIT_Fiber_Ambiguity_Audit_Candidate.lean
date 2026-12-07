import Mathlib

/-!
OIT — Fiber Ambiguity and Metatheoretic Escape Audit.
The semantics use predicates on interpretation types, not an object
language with second-order quantification. Exact reduct coverage alone
does not identify arbitrary new targets with old ones. The lower and
upper envelopes expose the universal/existential ambiguity over
admitted expansions. These are semantic envelopes, not claims of
first-order definability.
-/
namespace OIT.FiberAmbiguityAudit

abbrev Claim (W : Type) := W → Prop

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Live {W : Type} (g q : Claim W) : Prop :=
  ∃ w, g w ∧ q w

def Open {W : Type} (g q : Claim W) : Prop :=
  Live g q ∧ Live g (fun w => ¬ q w)

def ExactImage {W V : Type} (r : V → W) (g : Claim W)
    (h : Claim V) : Prop :=
  (∀ v, h v → g (r v)) ∧
  (∀ w, g w → ∃ v, h v ∧ r v = w)

def Lower {W V : Type} (r : V → W) (h p : Claim V) : Claim W :=
  fun w => ∀ v, h v → r v = w → p v

def Upper {W V : Type} (r : V → W) (h p : Claim V) : Claim W :=
  fun w => ∃ v, h v ∧ r v = w ∧ p v

def Agrees {W V : Type} (r : V → W) (h p : Claim V)
    (q : Claim W) : Prop :=
  ∀ v, h v → (p v ↔ q (r v))

def FiberStable {W V : Type} (r : V → W) (h p : Claim V) : Prop :=
  ∀ v u, h v → h u → r v = r u → (p v ↔ p u)

theorem universal_envelope {W V : Type} (r : V → W)
    (g : Claim W) (h p : Claim V) (hi : ExactImage r g h) :
    Entails h p ↔ Entails g (Lower r h p) := by
  constructor
  · intro hp w _ v hv _
    exact hp v hv
  · intro hp v hv
    exact hp (r v) (hi.1 v hv) v hv rfl

theorem existential_envelope {W V : Type} (r : V → W)
    (g : Claim W) (h p : Claim V) (hi : ExactImage r g h) :
    Live h p ↔ Live g (Upper r h p) := by
  constructor
  · rintro ⟨v,hv,hp⟩
    exact ⟨r v,hi.1 v hv,v,hv,rfl,hp⟩
  · rintro ⟨w,_,v,hv,_,hp⟩
    exact ⟨v,hv,hp⟩

theorem lower_implies_upper_on_base {W V : Type} (r : V → W)
    (g : Claim W) (h p : Claim V) (hi : ExactImage r g h) :
    ∀ w, g w → Lower r h p w → Upper r h p w := by
  intro w hw hl
  obtain ⟨v,hv,he⟩ := hi.2 w hw
  exact ⟨v,hv,he,hl v hv he⟩

theorem not_lower_iff_negative_upper {W V : Type} (r : V → W)
    (h p : Claim V) (w : W) :
    (¬ Lower r h p w) ↔ Upper r h (fun v => ¬ p v) w := by
  classical
  constructor
  · intro hn
    by_contra hu
    apply hn
    intro v hv he
    by_contra hp
    exact hu ⟨v,hv,he,hp⟩
  · rintro ⟨v,hv,he,hp⟩ hl
    exact hp (hl v hv he)

theorem not_upper_iff_negative_lower {W V : Type} (r : V → W)
    (h p : Claim V) (w : W) :
    (¬ Upper r h p w) ↔ Lower r h (fun v => ¬ p v) w := by
  constructor
  · intro hn v hv he hp
    exact hn ⟨v,hv,he,hp⟩
  · rintro hl ⟨v,hv,he,hp⟩
    exact hl v hv he hp

theorem exact_fiber_stability {W V : Type} (r : V → W)
    (g : Claim W) (h p : Claim V) (hi : ExactImage r g h) :
    FiberStable r h p ↔
      ∀ w, g w → (Lower r h p w ↔ Upper r h p w) := by
  constructor
  · intro hs w hw
    refine ⟨lower_implies_upper_on_base r g h p hi w hw, ?_⟩
    rintro ⟨v,hv,he,hp⟩ u hu heu
    exact (hs v u hv hu (he.trans heu.symm)).mp hp
  · intro hs v u hv hu he
    constructor
    · intro hp
      have hl := (hs (r v) (hi.1 v hv)).mpr ⟨v,hv,rfl,hp⟩
      exact hl u hu he.symm
    · intro hp
      have hl := (hs (r u) (hi.1 u hu)).mpr ⟨u,hu,rfl,hp⟩
      exact hl v hv he

theorem agreement_stable {W V : Type} (r : V → W)
    (h p : Claim V) (q : Claim W) (ha : Agrees r h p q) :
    FiberStable r h p := by
  intro v u hv hu he
  exact (ha v hv).trans ((by rw [he] : q (r v) ↔ q (r u)).trans (ha u hu).symm)

theorem stable_has_translation {W V : Type} (r : V → W)
    (h p : Claim V) (hs : FiberStable r h p) :
    Agrees r h p (Upper r h p) := by
  intro v hv
  constructor
  · intro hp
    exact ⟨v,hv,rfl,hp⟩
  · rintro ⟨u,hu,he,hp⟩
    exact (hs u v hu hv he).mp hp

theorem exact_translation_exists {W V : Type} (r : V → W)
    (h p : Claim V) :
    (∃ q : Claim W, Agrees r h p q) ↔ FiberStable r h p := by
  constructor
  · rintro ⟨q,ha⟩
    exact agreement_stable r h p q ha
  · intro hs
    exact ⟨Upper r h p, stable_has_translation r h p hs⟩

theorem agreement_entailment {W V : Type} (r : V → W)
    (g q : Claim W) (h p : Claim V) (hi : ExactImage r g h)
    (ha : Agrees r h p q) : Entails h p ↔ Entails g q := by
  constructor
  · intro hp w hw
    obtain ⟨v,hv,he⟩ := hi.2 w hw
    have hq := (ha v hv).mp (hp v hv)
    rw [he] at hq
    exact hq
  · intro hq v hv
    exact (ha v hv).mpr (hq (r v) (hi.1 v hv))

theorem agreement_live {W V : Type} (r : V → W)
    (g q : Claim W) (h p : Claim V) (hi : ExactImage r g h)
    (ha : Agrees r h p q) : Live h p ↔ Live g q := by
  constructor
  · rintro ⟨v,hv,hp⟩
    exact ⟨r v,hi.1 v hv,(ha v hv).mp hp⟩
  · rintro ⟨w,hw,hq⟩
    obtain ⟨v,hv,he⟩ := hi.2 w hw
    exact ⟨v,hv,(ha v hv).mpr (he.symm ▸ hq)⟩

theorem negative_agreement {W V : Type} (r : V → W)
    (h p : Claim V) (q : Claim W) (ha : Agrees r h p q) :
    Agrees r h (fun v => ¬ p v) (fun w => ¬ q w) :=
  fun v hv => not_congr (ha v hv)

theorem agreement_preserves_open {W V : Type} (r : V → W)
    (g q : Claim W) (h p : Claim V) (hi : ExactImage r g h)
    (ha : Agrees r h p q) : Open h p ↔ Open g q :=
  and_congr (agreement_live r g q h p hi ha)
    (agreement_live r g _ h _ hi (negative_agreement r h p q ha))

theorem old_counter_survives {W V : Type} (r : V → W)
    (g q : Claim W) (h p : Claim V) (hi : ExactImage r g h)
    (ha : Agrees r h p q) (hc : Live g (fun w => ¬ q w)) :
    Live h (fun v => ¬ p v) :=
  (agreement_live r g _ h _ hi (negative_agreement r h p q ha)).mpr hc

-- A metatheoretic existential is weaker than universal entailment.
theorem universal_implies_existential {W : Type} (g q : Claim W)
    (hg : ∃ w, g w) (he : Entails g q) : Live g q := by
  obtain ⟨w,hw⟩ := hg
  exact ⟨w,hw,he w hw⟩

theorem open_refutes_universal {W : Type} (g q : Claim W)
    (ho : Open g q) : ¬ Entails g q := by
  intro he
  obtain ⟨w,hw,hn⟩ := ho.2
  exact hn (he w hw)

theorem existential_does_not_resolve_open {W : Type} (g q : Claim W)
    (ho : Open g q) : Live g q ∧ ¬ Entails g q :=
  ⟨ho.1,open_refutes_universal g q ho⟩

-- One old interpretation has two expansions with opposing target values.
def Forget (_ : Bool) : Unit := ()
def G (_ : Unit) : Prop := True
def H (_ : Bool) : Prop := True
def P (v : Bool) : Prop := v = true

theorem exact_forget : ExactImage Forget G H := by
  constructor
  · exact fun _ _ => True.intro
  · intro w _
    exact ⟨true,True.intro,by cases w; rfl⟩

theorem upper_true : Upper Forget H P () :=
  ⟨true,True.intro,rfl,rfl⟩

theorem lower_false : ¬ Lower Forget H P () := by
  intro h
  have hf := h false True.intro rfl
  change false = true at hf
  cases hf

theorem split_fiber_not_stable : ¬ FiberStable Forget H P := by
  intro hs
  have hf := (hs true false True.intro True.intro rfl).mp rfl
  change false = true at hf
  cases hf

theorem split_fiber_no_translation :
    ¬ (∃ q : Claim Unit, Agrees Forget H P q) :=
  fun h => split_fiber_not_stable ((exact_translation_exists Forget H P).mp h)

theorem every_old_world_has_positive_expansion :
    Entails G (Upper Forget H P) := by
  intro w _
  cases w
  exact upper_true

theorem not_every_expansion_positive : ¬ Entails H P := by
  intro h
  have hf := h false True.intro
  change false = true at hf
  cases hf

theorem existential_selection_gap :
    ExactImage Forget G H ∧ Entails G (Upper Forget H P) ∧
      ¬ Entails H P ∧ ¬ (∃ q : Claim Unit, Agrees Forget H P q) :=
  ⟨exact_forget,every_old_world_has_positive_expansion,
    not_every_expansion_positive,split_fiber_no_translation⟩

end OIT.FiberAmbiguityAudit

#print axioms OIT.FiberAmbiguityAudit.universal_envelope
#print axioms OIT.FiberAmbiguityAudit.existential_envelope
#print axioms OIT.FiberAmbiguityAudit.lower_implies_upper_on_base
#print axioms OIT.FiberAmbiguityAudit.not_lower_iff_negative_upper
#print axioms OIT.FiberAmbiguityAudit.not_upper_iff_negative_lower
#print axioms OIT.FiberAmbiguityAudit.exact_fiber_stability
#print axioms OIT.FiberAmbiguityAudit.agreement_stable
#print axioms OIT.FiberAmbiguityAudit.stable_has_translation
#print axioms OIT.FiberAmbiguityAudit.exact_translation_exists
#print axioms OIT.FiberAmbiguityAudit.agreement_entailment
#print axioms OIT.FiberAmbiguityAudit.agreement_live
#print axioms OIT.FiberAmbiguityAudit.negative_agreement
#print axioms OIT.FiberAmbiguityAudit.agreement_preserves_open
#print axioms OIT.FiberAmbiguityAudit.old_counter_survives
#print axioms OIT.FiberAmbiguityAudit.universal_implies_existential
#print axioms OIT.FiberAmbiguityAudit.open_refutes_universal
#print axioms OIT.FiberAmbiguityAudit.existential_does_not_resolve_open
#print axioms OIT.FiberAmbiguityAudit.exact_forget
#print axioms OIT.FiberAmbiguityAudit.upper_true
#print axioms OIT.FiberAmbiguityAudit.lower_false
#print axioms OIT.FiberAmbiguityAudit.split_fiber_not_stable
#print axioms OIT.FiberAmbiguityAudit.split_fiber_no_translation
#print axioms OIT.FiberAmbiguityAudit.every_old_world_has_positive_expansion
#print axioms OIT.FiberAmbiguityAudit.not_every_expansion_positive
#print axioms OIT.FiberAmbiguityAudit.existential_selection_gap
#eval Lean.versionString
