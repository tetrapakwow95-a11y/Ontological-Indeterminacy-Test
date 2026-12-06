import Mathlib

/-!
OIT — General Individuation and Separation Audit (candidate, 2026-12-06).
Standalone semantic audit of two proposed reconstructions, not a claim that
Aquinas asserted either formula exactly. The object-language conditions use
only first-order quantifiers, relations and identity. Quantification over
interpretations and WellFounded below are metatheoretic Lean statements.
PE means an act with empty difference and reception profiles; it is a proxy,
not a definition of the full Thomistic doctrine. Unique means at most one.
The code has not yet been compiled in Lean.
-/
namespace OIT.GeneralIndividuationAudit

structure Profile (A : Type) where
  act : A → Prop
  diff : A → A → Prop -- diff d x: d is a difference in x
  recv : A → A → Prop -- recv x r: x is received in r

def Added {A : Type} (m : Profile A) (x : A) : Prop := ∃ d, m.diff d x
def Received {A : Type} (m : Profile A) (x : A) : Prop := ∃ r, m.recv x r
def PE {A : Type} (m : Profile A) (x : A) : Prop :=
  m.act x ∧ ¬ Added m x ∧ ¬ Received m x

def Modes {A : Type} (m : Profile A) (x y : A) : Prop :=
  (Added m x ∨ Added m y) ∨
  (∃ r s, m.recv x r ∧ m.recv y s ∧ r ≠ s) ∨
  ((¬ Received m x ∧ Received m y) ∨ (¬ Received m y ∧ Received m x))

def Separates {A : Type} (m : Profile A) (g x y : A) : Prop :=
  ((m.diff g x ∧ ¬ m.diff g y) ∨ (m.diff g y ∧ ¬ m.diff g x)) ∨
  ((m.recv x g ∧ ¬ m.recv y g) ∨ (m.recv y g ∧ ¬ m.recv x g))

def DistinctProfiles {A : Type} (m : Profile A) (x y : A) : Prop :=
  ∃ g, Separates m g x y

def General {A : Type} (m : Profile A) (Q : A → A → Prop) : Prop :=
  ∀ x y, m.act x → m.act y → x ≠ y → Q x y

def Comp {A : Type} (m : Profile A) (Q : A → A → Prop) : Prop :=
  ∀ x y, m.act x → m.act y → ¬ PE m x → ¬ PE m y → x ≠ y → Q x y

def Unique {A : Type} (m : Profile A) : Prop :=
  ∀ x y, PE m x → PE m y → x = y

def P {A : Type} (m : Profile A) : Prop := General m (Modes m)
def Pstar {A : Type} (m : Profile A) : Prop := General m (DistinctProfiles m)
def Pcomp {A : Type} (m : Profile A) : Prop := Comp m (Modes m)
def PstarComp {A : Type} (m : Profile A) : Prop := Comp m (DistinctProfiles m)

theorem pure_no_modes {A : Type} (m : Profile A) (x y : A)
    (hx : PE m x) (hy : PE m y) : ¬ Modes m x y := by
  rintro (h | h | h)
  · exact h.elim hx.2.1 hy.2.1
  · obtain ⟨r, s, hr, _, _⟩ := h
    exact hx.2.2 ⟨r, hr⟩
  · rcases h with h | h
    · exact hy.2.2 h.2
    · exact hx.2.2 h.2

theorem pure_no_separation {A : Type} (m : Profile A) (x y : A)
    (hx : PE m x) (hy : PE m y) : ¬ DistinctProfiles m x y := by
  rintro ⟨g, h⟩
  rcases h with (h | h) | (h | h)
  · exact hx.2.1 ⟨g, h.1⟩
  · exact hy.2.1 ⟨g, h.1⟩
  · exact hx.2.2 ⟨g, h.1⟩
  · exact hy.2.2 ⟨g, h.1⟩

theorem nonpure_has_feature {A : Type} (m : Profile A) (x : A)
    (ha : m.act x) (hn : ¬ PE m x) : Added m x ∨ Received m x := by
  classical
  by_cases hd : Added m x
  · exact Or.inl hd
  by_cases hr : Received m x
  · exact Or.inr hr
  exact (hn ⟨ha, hd, hr⟩).elim

theorem separates_symm {A : Type} (m : Profile A) (g x y : A) :
    Separates m g x y → Separates m g y x := by
  intro h
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem profile_symm {A : Type} (m : Profile A) (x y : A) :
    DistinctProfiles m x y → DistinctProfiles m y x := by
  rintro ⟨g, hg⟩
  exact ⟨g, separates_symm m g x y hg⟩

theorem mixed_profiles {A : Type} (m : Profile A) (x y : A)
    (hx : PE m x) (hy : m.act y) (hn : ¬ PE m y) : DistinctProfiles m x y := by
  rcases nonpure_has_feature m y hy hn with ⟨d, hd⟩ | ⟨r, hr⟩
  · exact ⟨d, Or.inl (Or.inr ⟨hd, fun h => hx.2.1 ⟨d, h⟩⟩)⟩
  · exact ⟨r, Or.inr (Or.inr ⟨hr, fun h => hx.2.2 ⟨r, h⟩⟩)⟩

theorem profiles_imply_modes {A : Type} (m : Profile A) (x y : A) :
    DistinctProfiles m x y → Modes m x y := by
  classical
  rintro ⟨g, h⟩
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inl ⟨g, h.1⟩)
  · exact Or.inl (Or.inr ⟨g, h.1⟩)
  · by_cases hy : Received m y
    · obtain ⟨s, hs⟩ := hy
      exact Or.inr (Or.inl ⟨g, s, h.1, hs, fun e => h.2 (e.symm ▸ hs)⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hy, ⟨g, h.1⟩⟩))
  · by_cases hx : Received m x
    · obtain ⟨r, hr⟩ := hx
      exact Or.inr (Or.inl ⟨r, g, hr, h.1, fun e => h.2 (e ▸ hr)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, ⟨g, h.1⟩⟩))

theorem split_general {A : Type} (m : Profile A) (Q : A → A → Prop)
    (block : ∀ x y, PE m x → PE m y → ¬ Q x y)
    (mixedL : ∀ x y, PE m x → m.act y → ¬ PE m y → Q x y)
    (mixedR : ∀ x y, m.act x → ¬ PE m x → PE m y → Q x y) :
    General m Q ↔ Comp m Q ∧ Unique m := by
  classical
  constructor
  · intro h
    refine ⟨fun x y hx hy _ _ hn => h x y hx hy hn, ?_⟩
    intro x y hx hy
    by_contra hn
    exact block x y hx hy (h x y hx.1 hy.1 hn)
  · rintro ⟨hc, hu⟩ x y hx hy hn
    by_cases px : PE m x
    · by_cases py : PE m y
      · exact (hn (hu x y px py)).elim
      · exact mixedL x y px hy py
    · by_cases py : PE m y
      · exact mixedR x y hx px py
      · exact hc x y hx hy px py hn

theorem modes_split {A : Type} (m : Profile A) : P m ↔ Pcomp m ∧ Unique m := by
  exact split_general m (Modes m) (pure_no_modes m)
    (fun x y hx hy hn => profiles_imply_modes m x y (mixed_profiles m x y hx hy hn))
    (fun x y hx hn hy => profiles_imply_modes m x y
      (profile_symm m y x (mixed_profiles m y x hy hx hn)))

theorem pstar_split {A : Type} (m : Profile A) : Pstar m ↔ PstarComp m ∧ Unique m := by
  exact split_general m (DistinctProfiles m) (pure_no_separation m) (mixed_profiles m)
    (fun x y hx hn hy => profile_symm m y x (mixed_profiles m y x hy hx hn))

theorem pstar_implies_p {A : Type} (m : Profile A) (h : Pstar m) : P m := by
  intro x y hx hy hn
  exact profiles_imply_modes m x y (h x y hx hy hn)

theorem bridge_equivalence_relative {A : Type} (m : Profile A) (hc : PstarComp m) :
    (PstarComp m → Unique m) ↔ Unique m :=
  ⟨fun h => h hc, fun h _ => h⟩

-- Nonvacuous mixed model: two pure acts, two nonpure acts with distinct profiles.
def four : Profile (Fin 4) where
  act := fun _ => True
  diff := fun d x => d = x ∧ x ≠ 0 ∧ x ≠ 1
  recv := fun _ _ => False

theorem four_pure (x : Fin 4) : PE four x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    classical
    by_cases h0 : x = 0
    · exact Or.inl h0
    by_cases h1 : x = 1
    · exact Or.inr h1
    exact (h.2.1 ⟨x, rfl, h0, h1⟩).elim
  · intro h
    refine ⟨True.intro, ?_, ?_⟩
    · rintro ⟨d, hd⟩
      exact h.elim hd.2.1 hd.2.2
    · rintro ⟨r, hr⟩
      exact hr

theorem four_comp : PstarComp four := by
  intro x y _ _ hx _ hn
  have h0 : x ≠ 0 := fun e => hx ((four_pure x).2 (Or.inl e))
  have h1 : x ≠ 1 := fun e => hx ((four_pure x).2 (Or.inr e))
  refine ⟨x, Or.inl (Or.inl ⟨⟨rfl, h0, h1⟩, ?_⟩)⟩
  intro h
  exact hn h.1

theorem four_not_unique : ¬ Unique four := by
  intro h
  exact (by decide : (0 : Fin 4) ≠ 1)
    (h 0 1 ((four_pure 0).2 (Or.inl rfl)) ((four_pure 1).2 (Or.inr rfl)))

theorem four_nonvacuous : ∃ x y, four.act x ∧ four.act y ∧
    ¬ PE four x ∧ ¬ PE four y ∧ x ≠ y := by
  refine ⟨2, 3, True.intro, True.intro, ?_, ?_, by decide⟩
  · intro h
    rcases (four_pure 2).1 h with h | h
    · exact (by decide : (2 : Fin 4) ≠ 0) h
    · exact (by decide : (2 : Fin 4) ≠ 1) h
  · intro h
    rcases (four_pure 3).1 h with h | h
    · exact (by decide : (3 : Fin 4) ≠ 0) h
    · exact (by decide : (3 : Fin 4) ≠ 1) h

theorem four_modes_comp : Pcomp four := by
  intro x y hx hy nx ny hn
  exact profiles_imply_modes four x y (four_comp x y hx hy nx ny hn)

theorem comp_not_unique : PstarComp four ∧ Pcomp four ∧ ¬ Unique four ∧
    ¬ Pstar four ∧ ¬ P four :=
  ⟨four_comp, four_modes_comp, four_not_unique,
   fun h => four_not_unique ((pstar_split four).1 h).2,
   fun h => four_not_unique ((modes_split four).1 h).2⟩

-- One pure act and two nonpure acts sharing a profile: P holds but Pstar fails.
def shared : Profile (Fin 3) where
  act := fun _ => True
  diff := fun _ x => x ≠ 0
  recv := fun _ _ => False

theorem shared_pure (x : Fin 3) : PE shared x ↔ x = 0 := by
  constructor
  · intro h
    classical
    by_contra hn
    exact h.2.1 ⟨0, hn⟩
  · intro h
    exact ⟨True.intro, fun ⟨_, hd⟩ => hd h, fun ⟨_, hr⟩ => hr⟩

theorem shared_unique : Unique shared := by
  intro x y hx hy
  exact ((shared_pure x).1 hx).trans ((shared_pure y).1 hy).symm

theorem shared_p : P shared := by
  intro x y _ _ hn
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun e => hn (hx.trans e.symm)
    exact Or.inl (Or.inr ⟨0, hy⟩)
  · exact Or.inl (Or.inl ⟨0, hx⟩)

theorem shared_not_pstar : ¬ Pstar shared := by
  intro h
  obtain ⟨g, hg⟩ := h 1 2 True.intro True.intro (by decide)
  rcases hg with (hg | hg) | (hg | hg)
  · exact hg.2 (by decide : (2 : Fin 3) ≠ 0)
  · exact hg.2 (by decide : (1 : Fin 3) ≠ 0)
  · exact hg.1
  · exact hg.1

theorem strict_strength : P shared ∧ Unique shared ∧ ¬ Pstar shared :=
  ⟨shared_p, shared_unique, shared_not_pstar⟩

-- PSR audit. Facts and grounds are first-order object codes in this proxy.
def S0 {A : Type} (m : Profile A) (Dn : A → A → A → Prop) : Prop :=
  ∀ x y, m.act x → m.act y → x ≠ y → ∃ f, Dn f x y

def S1 {A : Type} (Dn : A → A → A → Prop) (Gd : A → A → Prop) : Prop :=
  ∀ f x y, Dn f x y → ∃ g, Gd g f

def S2 {A : Type} (m : Profile A) (Dn : A → A → A → Prop) (Gd : A → A → Prop) : Prop :=
  ∀ x y f g, m.act x → m.act y → Dn f x y → Gd g f → Separates m g x y

theorem psr_with_bridge {A : Type} (m : Profile A) (Dn : A → A → A → Prop)
    (Gd : A → A → Prop) (h0 : S0 m Dn) (h1 : S1 Dn Gd) (h2 : S2 m Dn Gd) : Pstar m := by
  intro x y hx hy hn
  obtain ⟨f, hf⟩ := h0 x y hx hy hn
  obtain ⟨g, hg⟩ := h1 f x y hf
  exact ⟨g, h2 x y f g hx hy hf hg⟩

-- Dedicated fact/ground codes, disjoint from the two act codes.
-- Both ordered pairs of distinct acts receive facts and grounds.
def psrModel : Profile (Fin 6) where
  act := fun x => x = 0 ∨ x = 1
  diff := fun _ _ => False
  recv := fun _ _ => False

def dn (f x y : Fin 6) : Prop :=
  (f = 2 ∧ x = 0 ∧ y = 1) ∨ (f = 3 ∧ x = 1 ∧ y = 0)

def gd (g f : Fin 6) : Prop := (g = 4 ∧ f = 2) ∨ (g = 5 ∧ f = 3)

theorem psr_s0 : S0 psrModel dn := by
  intro x y hx hy hn
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hn (hx.trans hy.symm)).elim
  · exact ⟨2, Or.inl ⟨rfl, hx, hy⟩⟩
  · exact ⟨3, Or.inr ⟨rfl, hx, hy⟩⟩
  · exact (hn (hx.trans hy.symm)).elim

theorem psr_s1 : S1 dn gd := by
  intro f x y hf
  rcases hf with hf | hf
  · exact ⟨4, Or.inl ⟨rfl, hf.1⟩⟩
  · exact ⟨5, Or.inr ⟨rfl, hf.1⟩⟩

theorem psr_pure_zero : PE psrModel 0 :=
  ⟨Or.inl rfl, fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h⟩

theorem psr_pure_one : PE psrModel 1 :=
  ⟨Or.inr rfl, fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h⟩

theorem psr_not_unique : ¬ Unique psrModel := by
  intro h
  exact (by decide : (0 : Fin 6) ≠ 1) (h 0 1 psr_pure_zero psr_pure_one)

theorem psr_not_pstar : ¬ Pstar psrModel :=
  fun h => psr_not_unique ((pstar_split psrModel).1 h).2

theorem psr_not_s2 : ¬ S2 psrModel dn gd :=
  fun h => psr_not_pstar (psr_with_bridge psrModel dn gd psr_s0 psr_s1 h)

theorem psr_countermodel : S0 psrModel dn ∧ S1 dn gd ∧ ¬ S2 psrModel dn gd ∧
    ¬ Pstar psrModel ∧ ¬ Unique psrModel :=
  ⟨psr_s0, psr_s1, psr_not_s2, psr_not_pstar, psr_not_unique⟩

-- A positive model: one pure act, the other two genuinely separated.
def positive : Profile (Fin 3) where
  act := fun _ => True
  diff := fun d x => d = x ∧ x ≠ 0
  recv := fun _ _ => False

theorem positive_pstar : Pstar positive := by
  intro x y _ _ hn
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun e => hn (hx.trans e.symm)
    exact ⟨y, Or.inl (Or.inr ⟨⟨rfl, hy⟩, fun h => hn h.1.symm⟩)⟩
  · exact ⟨x, Or.inl (Or.inl ⟨⟨rfl, hx⟩, fun h => hn h.1⟩)⟩

theorem positive_pure : PE positive 0 :=
  ⟨True.intro, fun ⟨_, h⟩ => h.2 rfl, fun ⟨_, h⟩ => h⟩

theorem positive_unique : Unique positive := ((pstar_split positive).1 positive_pstar).2

theorem relative_independence :
    (∃ (A : Type) (m : Profile A), PstarComp m ∧ (∃ x, PE m x) ∧ Unique m) ∧
    (∃ (A : Type) (m : Profile A), PstarComp m ∧ (∃ x, PE m x) ∧ ¬ Unique m) := by
  exact ⟨⟨Fin 3, positive, ((pstar_split positive).1 positive_pstar).1,
      ⟨0, positive_pure⟩, positive_unique⟩,
    ⟨Fin 4, four, four_comp, ⟨0, (four_pure 0).2 (Or.inl rfl)⟩, four_not_unique⟩⟩

-- Supposita and acts are separate sorts. A common act does not entail
-- identity of supposita without injectivity of the act assignment.
def actOf : Bool → Unit := fun _ => ()

theorem shared_act_distinct_supposita :
    (∀ s t : Bool, actOf s = actOf t) ∧ (∃ s t : Bool, s ≠ t ∧ actOf s = actOf t) :=
  ⟨fun _ _ => rfl, ⟨false, true, by decide, rfl⟩⟩

theorem act_identity_with_injectivity {S A : Type} (f : S → A)
    (h : Function.Injective f) : ∀ s t, f s = f t → s = t :=
  fun _ _ he => h he

-- Standalone finite, well-founded dependence graph with two roots.
def R (x y : Fin 3) : Prop := x ≠ 2 ∧ y = 2

def Root (x : Fin 3) : Prop := ¬ ∃ y, R y x

theorem finite_wf : WellFounded R := by
  constructor
  intro x
  apply Acc.intro
  intro y hy
  apply Acc.intro
  intro z hz
  exact (hy.1 hz.2).elim

theorem finite_irrefl : ∀ x, ¬ R x x := fun _ h => h.1 h.2

theorem finite_trans : ∀ x y z, R x y → R y z → R x z :=
  fun _ _ _ hxy hyz => (hyz.1 hxy.2).elim

theorem finite_root (x : Fin 3) : Root x ↔ x ≠ 2 := by
  constructor
  · intro h he
    exact h ⟨0, by decide, he⟩
  · intro h he
    obtain ⟨y, hy⟩ := he
    exact h hy.2

theorem finite_coverage : ∀ x, ∃ y, Root y ∧ (y = x ∨ R y x) := by
  intro x
  by_cases h : x = 2
  · exact ⟨0, (finite_root 0).2 (by decide), Or.inr ⟨by decide, h⟩⟩
  · exact ⟨x, (finite_root x).2 h, Or.inl rfl⟩

def rooted : Profile (Fin 3) where
  act := fun _ => True
  diff := fun _ x => x = 2
  recv := fun _ _ => False

theorem rooted_pe (x : Fin 3) : PE rooted x ↔ x ≠ 2 := by
  constructor
  · intro h he
    exact h.2.1 ⟨0, he⟩
  · intro h
    exact ⟨True.intro, fun ⟨_, hd⟩ => h hd, fun ⟨_, hr⟩ => hr⟩

theorem rooted_comp : PstarComp rooted := by
  classical
  intro x y _ _ hx hy hn
  have ex : x = 2 := by
    by_contra h
    exact hx ((rooted_pe x).2 h)
  have ey : y = 2 := by
    by_contra h
    exact hy ((rooted_pe y).2 h)
  exact (hn (ex.trans ey.symm)).elim

theorem rooted_not_unique : ¬ Unique rooted := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1)
    (h 0 1 ((rooted_pe 0).2 (by decide)) ((rooted_pe 1).2 (by decide)))

theorem wellfounded_plurality : WellFounded R ∧ (∀ x, ¬ R x x) ∧
    (∀ x y z, R x y → R y z → R x z) ∧
    (∀ x, ∃ y, Root y ∧ (y = x ∨ R y x)) ∧
    (∀ x, PE rooted x ↔ Root x) ∧ (∃ x, PE rooted x) ∧
    PstarComp rooted ∧ ¬ Unique rooted :=
  ⟨finite_wf, finite_irrefl, finite_trans, finite_coverage,
    fun x => (rooted_pe x).trans (finite_root x).symm,
    ⟨0, (rooted_pe 0).2 (by decide)⟩, rooted_comp, rooted_not_unique⟩

end OIT.GeneralIndividuationAudit

#print axioms OIT.GeneralIndividuationAudit.pure_no_modes
#print axioms OIT.GeneralIndividuationAudit.pure_no_separation
#print axioms OIT.GeneralIndividuationAudit.nonpure_has_feature
#print axioms OIT.GeneralIndividuationAudit.separates_symm
#print axioms OIT.GeneralIndividuationAudit.profile_symm
#print axioms OIT.GeneralIndividuationAudit.mixed_profiles
#print axioms OIT.GeneralIndividuationAudit.profiles_imply_modes
#print axioms OIT.GeneralIndividuationAudit.split_general
#print axioms OIT.GeneralIndividuationAudit.modes_split
#print axioms OIT.GeneralIndividuationAudit.pstar_split
#print axioms OIT.GeneralIndividuationAudit.pstar_implies_p
#print axioms OIT.GeneralIndividuationAudit.bridge_equivalence_relative
#print axioms OIT.GeneralIndividuationAudit.four_pure
#print axioms OIT.GeneralIndividuationAudit.four_comp
#print axioms OIT.GeneralIndividuationAudit.four_not_unique
#print axioms OIT.GeneralIndividuationAudit.four_nonvacuous
#print axioms OIT.GeneralIndividuationAudit.four_modes_comp
#print axioms OIT.GeneralIndividuationAudit.comp_not_unique
#print axioms OIT.GeneralIndividuationAudit.shared_pure
#print axioms OIT.GeneralIndividuationAudit.shared_unique
#print axioms OIT.GeneralIndividuationAudit.shared_p
#print axioms OIT.GeneralIndividuationAudit.shared_not_pstar
#print axioms OIT.GeneralIndividuationAudit.strict_strength
#print axioms OIT.GeneralIndividuationAudit.psr_with_bridge
#print axioms OIT.GeneralIndividuationAudit.psr_s0
#print axioms OIT.GeneralIndividuationAudit.psr_s1
#print axioms OIT.GeneralIndividuationAudit.psr_pure_zero
#print axioms OIT.GeneralIndividuationAudit.psr_pure_one
#print axioms OIT.GeneralIndividuationAudit.psr_not_unique
#print axioms OIT.GeneralIndividuationAudit.psr_not_pstar
#print axioms OIT.GeneralIndividuationAudit.psr_not_s2
#print axioms OIT.GeneralIndividuationAudit.psr_countermodel
#print axioms OIT.GeneralIndividuationAudit.positive_pstar
#print axioms OIT.GeneralIndividuationAudit.positive_pure
#print axioms OIT.GeneralIndividuationAudit.positive_unique
#print axioms OIT.GeneralIndividuationAudit.relative_independence
#print axioms OIT.GeneralIndividuationAudit.shared_act_distinct_supposita
#print axioms OIT.GeneralIndividuationAudit.act_identity_with_injectivity
#print axioms OIT.GeneralIndividuationAudit.finite_wf
#print axioms OIT.GeneralIndividuationAudit.finite_irrefl
#print axioms OIT.GeneralIndividuationAudit.finite_trans
#print axioms OIT.GeneralIndividuationAudit.finite_root
#print axioms OIT.GeneralIndividuationAudit.finite_coverage
#print axioms OIT.GeneralIndividuationAudit.rooted_pe
#print axioms OIT.GeneralIndividuationAudit.rooted_comp
#print axioms OIT.GeneralIndividuationAudit.rooted_not_unique
#print axioms OIT.GeneralIndividuationAudit.wellfounded_plurality
#eval Lean.versionString
