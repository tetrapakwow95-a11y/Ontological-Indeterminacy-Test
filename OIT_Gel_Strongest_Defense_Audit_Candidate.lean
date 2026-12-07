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


/-! Closure and independent-warrant audit. All entailments below are semantic
    metatheoretic statements. No epistemic notion of independent warrant is
    assumed reducible to semantic consequence. -/
namespace OIT.BridgeClosureAudit

universe u v

def Entails {W : Type u} (G T : W → Prop) : Prop :=
  ∀ w, G w → T w

def Extend {W : Type u} (G D : W → Prop) : W → Prop :=
  fun w => G w ∧ D w

theorem bridge_cut {W : Type u} (G D T : W → Prop)
    (hi : Entails G D) (hs : Entails (Extend G D) T) : Entails G T :=
  fun w hg => hs w ⟨hg, hi w hg⟩

theorem no_internal_bridge {W : Type u} (G T : W → Prop)
    (hn : ¬ Entails G T) :
    ¬ ∃ D : W → Prop, Entails G D ∧ Entails (Extend G D) T := by
  rintro ⟨D, hi, hs⟩
  exact hn (bridge_cut G D T hi hs)

theorem no_internal_family {W : Type u} {I : Type v} (G T : W → Prop)
    (D : I → W → Prop) (hn : ¬ Entails G T)
    (hi : ∀ i, Entails G (D i)) :
    ¬ Entails (Extend G (fun w => ∀ i, D i w)) T := by
  intro hs
  exact hn (bridge_cut G (fun w => ∀ i, D i w) T (fun w hg i => hi i w hg) hs)

theorem sufficient_iff_exclusion {W : Type u} (G D T : W → Prop) :
    Entails (Extend G D) T ↔ ∀ w, G w → ¬ T w → ¬ D w := by
  classical
  constructor
  · intro h w hg ht hd
    exact ht (h w ⟨hg, hd⟩)
  · intro h w hw
    by_contra ht
    exact h w hw.1 ht hw.2

theorem target_is_weakest {W : Type u} (G D T : W → Prop)
    (hs : Entails (Extend G D) T) : Entails G (fun w => D w → T w) :=
  fun w hg hd => hs w ⟨hg, hd⟩

theorem observation_barrier {W : Type u} {O : Type v} (G T : W → Prop)
    (obs : W → O) (p n : W) (hp : G p) (hn : G n) (ht : T p)
    (hf : ¬ T n) (he : obs p = obs n) (E : O → Prop) (hE : E (obs p)) :
    (∃ w, G w ∧ E (obs w) ∧ T w) ∧
    (∃ w, G w ∧ E (obs w) ∧ ¬ T w) :=
  ⟨⟨p, hp, hE, ht⟩, ⟨n, hn, he ▸ hE, hf⟩⟩

open OIT.GeneralIndividuationAudit

structure World where
  carrier : Type
  profile : Profile carrier

def Base (w : World) : Prop :=
  PstarComp w.profile ∧ ∃ x, PE w.profile x

def Target (w : World) : Prop := Unique w.profile

def negativeWorld : World := ⟨Fin 4, four⟩
def positiveWorld : World := ⟨Fin 3, positive⟩

theorem negative_witness : Base negativeWorld ∧ ¬ Target negativeWorld := by
  change (PstarComp four ∧ (∃ x : Fin 4, PE four x)) ∧ ¬ Unique four
  exact ⟨⟨four_comp, ⟨(0 : Fin 4), (four_pure 0).2 (Or.inl rfl)⟩⟩, four_not_unique⟩

theorem positive_witness : Base positiveWorld ∧ Target positiveWorld := by
  change (PstarComp positive ∧ (∃ x : Fin 3, PE positive x)) ∧ Unique positive
  exact ⟨⟨((pstar_split positive).1 positive_pstar).1, ⟨(0 : Fin 3), positive_pure⟩⟩, positive_unique⟩

theorem concrete_indeterminacy : ¬ Entails Base Target ∧
    ¬ Entails Base (fun w => ¬ Target w) :=
  ⟨fun h => negative_witness.2 (h negativeWorld negative_witness.1),
    fun h => h positiveWorld positive_witness.1 positive_witness.2⟩

theorem concrete_no_internal_bridge :
    ¬ ∃ D : World → Prop, Entails Base D ∧ Entails (Extend Base D) Target :=
  no_internal_bridge Base Target concrete_indeterminacy.1

-- A stronger external premise can be sufficient without being equivalent to U.
-- This does not assert an independent metaphysical warrant for that premise.
def OneAct (w : World) : Prop :=
  ∀ x y, w.profile.act x → w.profile.act y → x = y

def singleProfile : Profile Unit := ⟨fun _ => True, fun _ _ => False, fun _ _ => False⟩
def singleWorld : World := ⟨Unit, singleProfile⟩

theorem external_suffices : Entails (Extend Base OneAct) Target := by
  intro w hw x y hx hy
  exact hw.2 x y hx.1 hy.1

theorem external_consistent : ∃ w, Base w ∧ OneAct w := by
  refine ⟨singleWorld, ⟨?_, ?_⟩, ?_⟩
  · intro x y _ _ _ _ hn
    cases x
    cases y
    exact (hn rfl).elim
  · exact ⟨(), True.intro, fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h⟩
  · intro x y _ _
    cases x
    cases y
    rfl

theorem external_not_equivalent : ¬ Entails (Extend Base Target) OneAct := by
  intro h
  have hh : ∀ x y : Fin 3, positive.act x → positive.act y → x = y :=
    h positiveWorld positive_witness
  have he : (0 : Fin 3) = 1 := hh 0 1 True.intro True.intro
  exact (by decide : (0 : Fin 3) ≠ 1) he

end OIT.BridgeClosureAudit


/-! Evidence-language audit. This is a semantic theorem about a restricted
first-order vocabulary, not a universal theorem about epistemic justification.
The language includes act, difference, reception, and guarded equality of
nonpure acts. Unrestricted object identity is NOT an atom of this fragment.
The ambient logic and target still use ordinary first-order identity. -/
namespace OIT.EvidenceLanguageAudit
open OIT.GeneralIndividuationAudit

-- Equality is observable on acts with a nonempty constitutive profile.
def VisibleEq {A : Type} (m : Profile A) (x y : A) : Prop :=
  x = y ∧ m.act x ∧ (Added m x ∨ Received m x)

inductive Formula where
  | bot : Formula
  | actAtom : Nat → Formula
  | diffAtom : Nat → Nat → Formula
  | recvAtom : Nat → Nat → Formula
  | visibleEqAtom : Nat → Nat → Formula
  | imp : Formula → Formula → Formula
  | all : Formula → Formula

def push {A : Type} (a : A) (rho : Nat → A) : Nat → A
  | 0 => a
  | n + 1 => rho n

def Eval {A : Type} (m : Profile A) (rho : Nat → A) : Formula → Prop
  | .bot => False
  | .actAtom i => m.act (rho i)
  | .diffAtom i j => m.diff (rho i) (rho j)
  | .recvAtom i j => m.recv (rho i) (rho j)
  | .visibleEqAtom i j => VisibleEq m (rho i) (rho j)
  | .imp p q => Eval m rho p → Eval m rho q
  | .all p => ∀ a : A, Eval m (push a rho) p

structure Cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B) : Prop where
  onto : Function.Surjective f
  act_iff : ∀ x, m.act x ↔ n.act (f x)
  diff_iff : ∀ x y, m.diff x y ↔ n.diff (f x) (f y)
  recv_iff : ∀ x y, m.recv x y ↔ n.recv (f x) (f y)
  visible_eq_iff : ∀ x y, VisibleEq m x y ↔ VisibleEq n (f x) (f y)

theorem push_map {A B : Type} (f : A → B) (x : A) (rho : Nat → A) :
    (fun k => f (push x rho k)) = push (f x) (fun k => f (rho k)) := by
  funext k
  cases k <;> rfl

-- The proof is by structural induction, not by bounded formula enumeration.
theorem eval_cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) (phi : Formula) (rho : Nat → A) :
    Eval m rho phi ↔ Eval n (fun i => f (rho i)) phi := by
  induction phi generalizing rho with
  | bot => exact Iff.rfl
  | actAtom i => exact h.act_iff (rho i)
  | diffAtom i j => exact h.diff_iff (rho i) (rho j)
  | recvAtom i j => exact h.recv_iff (rho i) (rho j)
  | visibleEqAtom i j => exact h.visible_eq_iff (rho i) (rho j)
  | imp p q ihp ihq =>
      change (Eval m rho p → Eval m rho q) ↔
        (Eval n (fun i => f (rho i)) p → Eval n (fun i => f (rho i)) q)
      exact ⟨fun hp hp' => (ihq rho).mp (hp ((ihp rho).mpr hp')),
        fun hp hp' => (ihq rho).mpr (hp ((ihp rho).mp hp'))⟩
  | all p ih =>
      change (∀ a : A, Eval m (push a rho) p) ↔
        (∀ b : B, Eval n (push b (fun i => f (rho i))) p)
      constructor
      · intro ha b
        obtain ⟨a, rfl⟩ := h.onto b
        have hh := (ih (push a rho)).mp (ha a)
        rw [push_map] at hh
        exact hh
      · intro hb a
        apply (ih (push a rho)).mpr
        rw [push_map]
        exact hb (f a)

-- Reuse the two previously checked nonvacuous profile models.
def collapse (x : Fin 4) : Fin 3 :=
  if x = 2 then 1 else if x = 3 then 2 else 0

theorem collapse_onto : Function.Surjective collapse := by
  intro y
  fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem collapse_diff (x y : Fin 4) :
    four.diff x y ↔ positive.diff (collapse x) (collapse y) := by
  change (x = y ∧ y ≠ 0 ∧ y ≠ 1) ↔
    (collapse x = collapse y ∧ collapse y ≠ 0)
  fin_cases x <;> fin_cases y <;> decide

theorem four_added (x : Fin 4) : Added four x ↔ x ≠ 0 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨d, hd⟩
    exact hd.2
  · intro h
    exact ⟨x, rfl, h⟩

theorem positive_added (x : Fin 3) : Added positive x ↔ x ≠ 0 := by
  constructor
  · rintro ⟨d, hd⟩
    exact hd.2
  · intro h
    exact ⟨x, rfl, h⟩

theorem four_visible (x y : Fin 4) : VisibleEq four x y ↔
    x = y ∧ x ≠ 0 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨he, _, hd | hr⟩
    · exact ⟨he, (four_added x).mp hd⟩
    · obtain ⟨r, h⟩ := hr
      exact False.elim h
  · rintro ⟨he, hd⟩
    exact ⟨he, True.intro, Or.inl ((four_added x).mpr hd)⟩

theorem positive_visible (x y : Fin 3) : VisibleEq positive x y ↔
    x = y ∧ x ≠ 0 := by
  constructor
  · rintro ⟨he, _, hd | hr⟩
    · exact ⟨he, (positive_added x).mp hd⟩
    · obtain ⟨r, h⟩ := hr
      exact False.elim h
  · rintro ⟨he, hd⟩
    exact ⟨he, True.intro, Or.inl ((positive_added x).mpr hd)⟩

theorem collapse_visible (x y : Fin 4) :
    VisibleEq four x y ↔ VisibleEq positive (collapse x) (collapse y) := by
  rw [four_visible, positive_visible]
  fin_cases x <;> fin_cases y <;> decide

theorem collapse_cover : Cover four positive collapse := by
  exact ⟨collapse_onto, fun _ => Iff.rfl, collapse_diff,
    fun _ _ => Iff.rfl, collapse_visible⟩

-- All formulas, with free variables assigned through the covering map.
theorem same_fragment (phi : Formula) (rho : Nat → Fin 4) :
    Eval four rho phi ↔ Eval positive (fun i => collapse (rho i)) phi :=
  eval_cover four positive collapse collapse_cover phi rho

-- Truth of a sentence is represented by truth under every assignment;
-- this also provides a useful universal closure convention for open formulas.
def Valid {A : Type} (m : Profile A) (phi : Formula) : Prop :=
  ∀ rho : Nat → A, Eval m rho phi

theorem same_sentence (phi : Formula) : Valid four phi ↔ Valid positive phi := by
  classical
  constructor
  · intro h rho
    let sigma : Nat → Fin 4 := fun i => Classical.choose (collapse_onto (rho i))
    have hs : (fun i => collapse (sigma i)) = rho := by
      funext i
      exact Classical.choose_spec (collapse_onto (rho i))
    have hp := (same_fragment phi sigma).mp (h sigma)
    rw [hs] at hp
    exact hp
  · intro h rho
    exact (same_fragment phi rho).mpr (h (fun i => collapse (rho i)))

-- Any family of fragment sentences true in the unique witness is true in
-- the plural witness too. No restriction on the number of sentences.
theorem evidence_family {I : Type} (F : I → Formula)
    (h : ∀ i, Valid positive (F i)) : ∀ i, Valid four (F i) :=
  fun i => (same_sentence (F i)).mpr (h i)

-- A witness-preserving extension in this language cannot entail uniqueness.
theorem no_fragment_bridge {I : Type} (F : I → Formula)
    (h : ∀ i, Valid positive (F i)) :
    ¬ (∀ (A : Type) (m : Profile A),
      PstarComp m → (∃ x, PE m x) → (∀ i, Valid m (F i)) → Unique m) := by
  intro hall
  exact four_not_unique (hall (Fin 4) four four_comp
    ⟨0, (four_pure 0).mpr (Or.inl rfl)⟩ (evidence_family F h))

-- The matching witnesses share the whole evidence theory, while disagreeing
-- on U. The full language with unguarded equality can distinguish them.
theorem matched_indeterminacy :
    PstarComp four ∧ (∃ x, PE four x) ∧ ¬ Unique four ∧
    PstarComp positive ∧ (∃ x, PE positive x) ∧ Unique positive ∧
    (∀ phi, Valid four phi ↔ Valid positive phi) :=
  ⟨four_comp, ⟨0, (four_pure 0).mpr (Or.inl rfl)⟩, four_not_unique,
    ((pstar_split positive).mp positive_pstar).1, ⟨0, positive_pure⟩,
    positive_unique, same_sentence⟩

end OIT.EvidenceLanguageAudit


/-! General duplication: every satisfiable evidence extension of the chosen
base admits a model with multiple pure acts. The new element is a duplicate
of one pure act, not a duplicate of every object. -/
namespace OIT.EvidenceLanguageAudit
open OIT.GeneralIndividuationAudit

def cloneMap {A : Type} (a : A) : A ⊕ Unit → A
  | .inl x => x
  | .inr _ => a

def cloneProfile {A : Type} (m : Profile A) (a : A) : Profile (A ⊕ Unit) where
  act := fun x => m.act (cloneMap a x)
  diff := fun d x => m.diff (cloneMap a d) (cloneMap a x)
  recv := fun x r => m.recv (cloneMap a x) (cloneMap a r)

theorem clone_onto {A : Type} (a : A) : Function.Surjective (cloneMap a) :=
  fun x => ⟨Sum.inl x, rfl⟩

theorem clone_added {A : Type} (m : Profile A) (a : A) (x : A ⊕ Unit) :
    Added (cloneProfile m a) x ↔ Added m (cloneMap a x) := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨cloneMap a d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨Sum.inl d, hd⟩

theorem clone_received {A : Type} (m : Profile A) (a : A) (x : A ⊕ Unit) :
    Received (cloneProfile m a) x ↔ Received m (cloneMap a x) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨cloneMap a r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨Sum.inl r, hr⟩

theorem clone_pure {A : Type} (m : Profile A) (a : A) (x : A ⊕ Unit) :
    PE (cloneProfile m a) x ↔ PE m (cloneMap a x) := by
  constructor
  · rintro ⟨hx, hd, hr⟩
    exact ⟨hx, fun h => hd ((clone_added m a x).mpr h),
      fun h => hr ((clone_received m a x).mpr h)⟩
  · rintro ⟨hx, hd, hr⟩
    exact ⟨hx, fun h => hd ((clone_added m a x).mp h),
      fun h => hr ((clone_received m a x).mp h)⟩

-- The map is injective on nonpure objects, although not globally injective.
theorem clone_nonpure_injective {A : Type} (m : Profile A) (a : A)
    (ha : PE m a) (x y : A ⊕ Unit)
    (hx : ¬ PE m (cloneMap a x)) (hy : ¬ PE m (cloneMap a y))
    (he : cloneMap a x = cloneMap a y) : x = y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg (Sum.inl : A → A ⊕ Unit) he
    | inr y => exact (hy ha).elim
  | inr x => exact (hx ha).elim

theorem clone_visible {A : Type} (m : Profile A) (a : A) (ha : PE m a)
    (x y : A ⊕ Unit) :
    VisibleEq (cloneProfile m a) x y ↔ VisibleEq m (cloneMap a x) (cloneMap a y) := by
  unfold VisibleEq
  rw [clone_added, clone_received]
  change (x = y ∧ m.act (cloneMap a x) ∧
    (Added m (cloneMap a x) ∨ Received m (cloneMap a x))) ↔
    (cloneMap a x = cloneMap a y ∧ m.act (cloneMap a x) ∧
    (Added m (cloneMap a x) ∨ Received m (cloneMap a x)))
  constructor
  · rintro ⟨he, hx, hf⟩
    exact ⟨congrArg (cloneMap a) he, hx, hf⟩
  · rintro ⟨he, hx, hf⟩
    have hn : ¬ PE m (cloneMap a x) := fun hp => hf.elim hp.2.1 hp.2.2
    have hn' : ¬ PE m (cloneMap a y) := by
      intro hp
      exact hn (he.symm ▸ hp)
    exact ⟨clone_nonpure_injective m a ha x y hn hn' he, hx, hf⟩

theorem clone_cover {A : Type} (m : Profile A) (a : A) (ha : PE m a) :
    Cover (cloneProfile m a) m (cloneMap a) :=
  ⟨clone_onto a, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, clone_visible m a ha⟩

theorem clone_comp {A : Type} (m : Profile A) (a : A) (ha : PE m a)
    (hc : PstarComp m) : PstarComp (cloneProfile m a) := by
  intro x y hx hy hnx hny hne
  have nx : ¬ PE m (cloneMap a x) := fun h => hnx ((clone_pure m a x).mpr h)
  have ny : ¬ PE m (cloneMap a y) := fun h => hny ((clone_pure m a y).mpr h)
  have ne : cloneMap a x ≠ cloneMap a y :=
    fun h => hne (clone_nonpure_injective m a ha x y nx ny h)
  obtain ⟨g, hg⟩ := hc (cloneMap a x) (cloneMap a y) hx hy nx ny ne
  exact ⟨Sum.inl g, hg⟩

theorem clone_plural {A : Type} (m : Profile A) (a : A) (ha : PE m a) :
    (∃ x, PE (cloneProfile m a) x) ∧ ¬ Unique (cloneProfile m a) := by
  have hp : PE (cloneProfile m a) (Sum.inl a) := (clone_pure m a (Sum.inl a)).mpr ha
  have hq : PE (cloneProfile m a) (Sum.inr ()) := (clone_pure m a (Sum.inr ())).mpr ha
  refine ⟨⟨Sum.inl a, hp⟩, ?_⟩
  intro hu
  have he : (Sum.inl a : A ⊕ Unit) = Sum.inr () := hu _ _ hp hq
  cases he

theorem clone_valid {A : Type} (m : Profile A) (a : A) (ha : PE m a)
    (phi : Formula) : Valid (cloneProfile m a) phi ↔ Valid m phi := by
  constructor
  · intro h rho
    exact (eval_cover (cloneProfile m a) m (cloneMap a) (clone_cover m a ha)
      phi (fun i => Sum.inl (rho i))).mp (h (fun i => Sum.inl (rho i)))
  · intro h rho
    exact (eval_cover (cloneProfile m a) m (cloneMap a) (clone_cover m a ha)
      phi rho).mpr (h (fun i => cloneMap a (rho i)))

-- Stronger than the particular witness result: every model of the base
-- with any true family of evidence sentences has a plural counterpart.
theorem universal_clone_barrier {I : Type} (F : I → Formula)
    (hsat : ∃ (A : Type) (m : Profile A), PstarComp m ∧
      (∃ x, PE m x) ∧ (∀ i, Valid m (F i))) :
    ∃ (A : Type) (m : Profile A), PstarComp m ∧
      (∃ x, PE m x) ∧ (∀ i, Valid m (F i)) ∧ ¬ Unique m := by
  obtain ⟨A, m, hc, ⟨a, ha⟩, hF⟩ := hsat
  have hp := clone_plural m a ha
  exact ⟨A ⊕ Unit, cloneProfile m a, clone_comp m a ha hc, hp.1,
    fun i => (clone_valid m a ha (F i)).mpr (hF i), hp.2⟩

theorem no_consistent_evidence_bridge {I : Type} (F : I → Formula)
    (hsat : ∃ (A : Type) (m : Profile A), PstarComp m ∧
      (∃ x, PE m x) ∧ (∀ i, Valid m (F i))) :
    ¬ (∀ (A : Type) (m : Profile A), PstarComp m →
      (∃ x, PE m x) → (∀ i, Valid m (F i)) → Unique m) := by
  intro h
  obtain ⟨A, m, hc, hp, hF, hn⟩ := universal_clone_barrier F hsat
  exact hn (h A m hc hp hF)

end OIT.EvidenceLanguageAudit

/-! Extended evidence: equality on every non-PE object, and any family of
finitary relation symbols. Extra relations are interpreted by pullback along
the cloning map. The claims concern this class of expansions, not arbitrary
identity-sensitive semantic constraints or epistemic warrants. -/
namespace OIT.ExtendedEvidenceAudit
open OIT.GeneralIndividuationAudit
open OIT.EvidenceLanguageAudit (cloneMap cloneProfile clone_onto clone_pure
  clone_nonpure_injective clone_comp clone_plural push push_map)

def GuardEq {A : Type} (m : Profile A) (x y : A) : Prop :=
  x = y ∧ ¬ PE m x

theorem clone_guard {A : Type} (m : Profile A) (a : A) (ha : PE m a)
    (x y : A ⊕ Unit) :
    GuardEq (cloneProfile m a) x y ↔ GuardEq m (cloneMap a x) (cloneMap a y) := by
  constructor
  · rintro ⟨he, hn⟩
    exact ⟨congrArg (cloneMap a) he, fun hp => hn ((clone_pure m a x).mpr hp)⟩
  · rintro ⟨he, hn⟩
    have hny : ¬ PE m (cloneMap a y) := fun hp => hn (he.symm ▸ hp)
    exact ⟨clone_nonpure_injective m a ha x y hn hny he,
      fun hp => hn ((clone_pure m a x).mp hp)⟩

-- This also allows comparison with pure objects via a separate purity atom.
-- Each occurrence of an extra atom has a finite list of arguments.
-- J indexes relation symbols; fixed arity signatures are special cases.
inductive Form (J : Type) where
  | bot : Form J
  | actAtom : Nat → Form J
  | pureAtom : Nat → Form J
  | diffAtom : Nat → Nat → Form J
  | recvAtom : Nat → Nat → Form J
  | guardEqAtom : Nat → Nat → Form J
  | extraAtom : J → List Nat → Form J
  | imp : Form J → Form J → Form J
  | all : Form J → Form J

def Eval {A J : Type} (m : Profile A) (H : J → List A → Prop)
    (rho : Nat → A) : Form J → Prop
  | .bot => False
  | .actAtom i => m.act (rho i)
  | .pureAtom i => PE m (rho i)
  | .diffAtom i j => m.diff (rho i) (rho j)
  | .recvAtom i j => m.recv (rho i) (rho j)
  | .guardEqAtom i j => GuardEq m (rho i) (rho j)
  | .extraAtom j is => H j (is.map rho)
  | .imp p q => Eval m H rho p → Eval m H rho q
  | .all p => ∀ x : A, Eval m H (push x rho) p

def Pull {A B J : Type} (f : A → B) (H : J → List B → Prop) : J → List A → Prop :=
  fun j xs => H j (xs.map f)

def Valid {A J : Type} (m : Profile A) (H : J → List A → Prop) (p : Form J) : Prop :=
  ∀ rho : Nat → A, Eval m H rho p

theorem map_arguments {A B : Type} (f : A → B) (rho : Nat → A) (is : List Nat) :
    (is.map rho).map f = is.map (fun i => f (rho i)) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons, ih]

theorem eval_clone {A J : Type} (m : Profile A) (H : J → List A → Prop)
    (a : A) (ha : PE m a) (p : Form J) (rho : Nat → A ⊕ Unit) :
    Eval (cloneProfile m a) (Pull (cloneMap a) H) rho p ↔
    Eval m H (fun i => cloneMap a (rho i)) p := by
  induction p generalizing rho with
  | bot => exact Iff.rfl
  | actAtom i => exact Iff.rfl
  | pureAtom i => exact clone_pure m a (rho i)
  | diffAtom i j => exact Iff.rfl
  | recvAtom i j => exact Iff.rfl
  | guardEqAtom i j => exact clone_guard m a ha (rho i) (rho j)
  | extraAtom j is =>
      change H j ((is.map rho).map (cloneMap a)) ↔ H j (is.map (fun i => cloneMap a (rho i)))
      rw [map_arguments]
  | imp p q ihp ihq =>
      change (Eval (cloneProfile m a) (Pull (cloneMap a) H) rho p →
        Eval (cloneProfile m a) (Pull (cloneMap a) H) rho q) ↔
        (Eval m H (fun i => cloneMap a (rho i)) p → Eval m H (fun i => cloneMap a (rho i)) q)
      exact ⟨fun hp hq => (ihq rho).mp (hp ((ihp rho).mpr hq)),
        fun hp hq => (ihq rho).mpr (hp ((ihp rho).mp hq))⟩
  | all p ih =>
      change (∀ x : A ⊕ Unit, Eval (cloneProfile m a) (Pull (cloneMap a) H) (push x rho) p) ↔
        (∀ y : A, Eval m H (push y (fun i => cloneMap a (rho i))) p)
      constructor
      · intro h y
        obtain ⟨x, rfl⟩ := clone_onto a y
        have hh := (ih (push x rho)).mp (h x)
        rw [push_map] at hh
        exact hh
      · intro h x
        apply (ih (push x rho)).mpr
        rw [push_map]
        exact h (cloneMap a x)

theorem valid_clone {A J : Type} (m : Profile A) (H : J → List A → Prop)
    (a : A) (ha : PE m a) (p : Form J) :
    Valid (cloneProfile m a) (Pull (cloneMap a) H) p ↔ Valid m H p := by
  constructor
  · intro h rho
    exact (eval_clone m H a ha p (fun i => Sum.inl (rho i))).mp (h (fun i => Sum.inl (rho i)))
  · intro h rho
    exact (eval_clone m H a ha p rho).mpr (h (fun i => cloneMap a (rho i)))

theorem extended_barrier {I J : Type} (F : I → Form J)
    (hsat : ∃ (A : Type) (m : Profile A) (H : J → List A → Prop),
      PstarComp m ∧ (∃ x, PE m x) ∧ (∀ i, Valid m H (F i))) :
    ∃ (A : Type) (m : Profile A) (H : J → List A → Prop),
      PstarComp m ∧ (∃ x, PE m x) ∧ (∀ i, Valid m H (F i)) ∧ ¬ Unique m := by
  obtain ⟨A, m, H, hc, ⟨a, ha⟩, hF⟩ := hsat
  have hp := clone_plural m a ha
  exact ⟨A ⊕ Unit, cloneProfile m a, Pull (cloneMap a) H, clone_comp m a ha hc,
    hp.1, fun i => (valid_clone m H a ha (F i)).mpr (hF i), hp.2⟩

theorem no_extended_bridge {I J : Type} (F : I → Form J)
    (hsat : ∃ (A : Type) (m : Profile A) (H : J → List A → Prop),
      PstarComp m ∧ (∃ x, PE m x) ∧ (∀ i, Valid m H (F i))) :
    ¬ (∀ (A : Type) (m : Profile A) (H : J → List A → Prop),
      PstarComp m → (∃ x, PE m x) → (∀ i, Valid m H (F i)) → Unique m) := by
  intro h
  obtain ⟨A, m, H, hc, hp, hF, hn⟩ := extended_barrier F hsat
  exact hn (h A m H hc hp hF)

-- Sharp bound among equality subrelations admitting a pullback clone.
-- The atom must be false on the diagonal of the cloned object.
theorem diagonal_obstruction {A : Type} (a : A)
    (Q : A → A → Prop) (Qc : A ⊕ Unit → A ⊕ Unit → Prop)
    (sound : ∀ x y, Qc x y → x = y)
    (preserved : ∀ x y, Qc x y ↔ Q (cloneMap a x) (cloneMap a y)) :
    ¬ Q a a := by
  intro h
  have hh : Qc (Sum.inl a) (Sum.inr ()) := (preserved (Sum.inl a) (Sum.inr ())).mpr h
  have he := sound (Sum.inl a) (Sum.inr ()) hh
  cases he

-- Any equality subrelation preserved for cloning each pure act is
-- pointwise contained in GuardEq. GuardEq itself is preserved (clone_guard).
theorem maximal_equality_subrelation {A : Type} (m : Profile A)
    (Q : A → A → Prop) (sound : ∀ x y, Q x y → x = y)
    (lift : ∀ a, PE m a → ∃ Qc : A ⊕ Unit → A ⊕ Unit → Prop,
      (∀ x y, Qc x y → x = y) ∧
      (∀ x y, Qc x y ↔ Q (cloneMap a x) (cloneMap a y))) :
    ∀ x y, Q x y → GuardEq m x y := by
  intro x y h
  have he := sound x y h
  refine ⟨he, ?_⟩
  intro hp
  obtain ⟨Qc, hs, hpres⟩ := lift x hp
  have hd : Q x x := by
    rw [← he] at h
    exact h
  exact diagonal_obstruction x Q Qc hs hpres hd

-- Conversely any subrelation of GuardEq has a sound pullback for each
-- pure clone, without requiring definability of that relation.
theorem subrelation_lifts {A : Type} (m : Profile A) (Q : A → A → Prop)
    (hQ : ∀ x y, Q x y → GuardEq m x y) (a : A) (ha : PE m a) :
    ∃ Qc : A ⊕ Unit → A ⊕ Unit → Prop,
      (∀ x y, Qc x y → x = y) ∧
      (∀ x y, Qc x y ↔ Q (cloneMap a x) (cloneMap a y)) := by
  refine ⟨fun x y => Q (cloneMap a x) (cloneMap a y), ?_, fun _ _ => Iff.rfl⟩
  intro x y h
  exact ((clone_guard m a ha x y).mpr (hQ _ _ h)).1

theorem exact_equality_boundary {A : Type} (m : Profile A) (Q : A → A → Prop)
    (sound : ∀ x y, Q x y → x = y) :
    (∀ a, PE m a → ∃ Qc : A ⊕ Unit → A ⊕ Unit → Prop,
      (∀ x y, Qc x y → x = y) ∧
      (∀ x y, Qc x y ↔ Q (cloneMap a x) (cloneMap a y))) ↔
    (∀ x y, Q x y → GuardEq m x y) := by
  exact ⟨maximal_equality_subrelation m Q sound, fun h a ha => subrelation_lifts m Q h a ha⟩

-- Ordinary equality is not preserved, even for a single pure clone.
theorem full_equality_fails {A : Type} (a : A) :
    ¬ (∀ x y : A ⊕ Unit, x = y ↔ cloneMap a x = cloneMap a y) := by
  intro h
  have he : (Sum.inl a : A ⊕ Unit) = Sum.inr () := (h (Sum.inl a) (Sum.inr ())).mpr rfl
  cases he

-- The old guard implies the new guard, but not conversely on non-acts.
theorem old_guard_implies_new {A : Type} (m : Profile A) (x y : A)
    (h : OIT.EvidenceLanguageAudit.VisibleEq m x y) : GuardEq m x y := by
  exact ⟨h.1, fun hp => h.2.2.elim hp.2.1 hp.2.2⟩

def inert : Profile Unit := ⟨fun _ => False, fun _ _ => False, fun _ _ => False⟩

theorem new_guard_strict : GuardEq inert () () ∧
    ¬ OIT.EvidenceLanguageAudit.VisibleEq inert () () := by
  exact ⟨⟨rfl, fun h => h.1⟩, fun h => h.2.1⟩

end OIT.ExtendedEvidenceAudit


/-! Formula boundary for the finite core relational signature.
   Covers are surjections preserving the core atoms and guarded equality.
   Invariance is under ALL such covers, not just one finite clone step.
   The translation uses a definable equivalence on pure relational twins.
   Metatheoretic quantification over interpretations is not object-language
   second-order quantification. -/
namespace OIT.FormulaBoundaryAudit
open OIT.GeneralIndividuationAudit
open OIT.EvidenceLanguageAudit (push push_map)
open OIT.ExtendedEvidenceAudit (GuardEq)

def Twin {A : Type} (m : Profile A) (x y : A) : Prop :=
  ∀ z, (m.diff x z ↔ m.diff y z) ∧ (m.diff z x ↔ m.diff z y) ∧
    (m.recv x z ↔ m.recv y z) ∧ (m.recv z x ↔ m.recv z y)

def Kernel {A : Type} (m : Profile A) (x y : A) : Prop :=
  x = y ∨ (PE m x ∧ PE m y ∧ Twin m x y)

theorem kernel_refl {A : Type} (m : Profile A) (x : A) : Kernel m x x := Or.inl rfl

theorem kernel_symm {A : Type} (m : Profile A) {x y : A} (h : Kernel m x y) : Kernel m y x := by
  rcases h with he | ⟨hx, hy, ht⟩
  · exact Or.inl he.symm
  · exact Or.inr ⟨hy, hx, fun z => ⟨(ht z).1.symm, (ht z).2.1.symm,
      (ht z).2.2.1.symm, (ht z).2.2.2.symm⟩⟩

theorem kernel_trans {A : Type} (m : Profile A) {x y z : A}
    (h : Kernel m x y) (k : Kernel m y z) : Kernel m x z := by
  rcases h with rfl | ⟨hx, hy, ht⟩
  · exact k
  rcases k with rfl | ⟨_, hz, kt⟩
  · exact Or.inr ⟨hx, hy, ht⟩
  exact Or.inr ⟨hx, hz, fun w => ⟨(ht w).1.trans (kt w).1,
    (ht w).2.1.trans (kt w).2.1, (ht w).2.2.1.trans (kt w).2.2.1,
    (ht w).2.2.2.trans (kt w).2.2.2⟩⟩

theorem kernel_pure {A : Type} (m : Profile A) {x y : A} (h : Kernel m x y) : PE m x ↔ PE m y := by
  rcases h with rfl | ⟨hx, hy, _⟩
  · exact Iff.rfl
  · exact ⟨fun _ => hy, fun _ => hx⟩

theorem kernel_act {A : Type} (m : Profile A) {x y : A} (h : Kernel m x y) : m.act x ↔ m.act y := by
  rcases h with rfl | ⟨hx, hy, _⟩
  · exact Iff.rfl
  · exact ⟨fun _ => hy.1, fun _ => hx.1⟩

theorem kernel_twin {A : Type} (m : Profile A) {x y : A} (h : Kernel m x y) : Twin m x y := by
  rcases h with rfl | ⟨_, _, ht⟩
  · exact fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  · exact ht

theorem kernel_diff {A : Type} (m : Profile A) {x x' y y' : A}
    (hx : Kernel m x x') (hy : Kernel m y y') : m.diff x y ↔ m.diff x' y' :=
  ((kernel_twin m hx) y).1.trans ((kernel_twin m hy) x').2.1

theorem kernel_recv {A : Type} (m : Profile A) {x x' y y' : A}
    (hx : Kernel m x x') (hy : Kernel m y y') : m.recv x y ↔ m.recv x' y' :=
  ((kernel_twin m hx) y).2.2.1.trans ((kernel_twin m hy) x').2.2.2

theorem kernel_guard_def {A : Type} (m : Profile A) (x y : A) :
    Kernel m x y ↔ GuardEq m x y ∨ (PE m x ∧ PE m y ∧ Twin m x y) := by
  classical
  constructor
  · intro h
    rcases h with he | h
    · subst y
      by_cases hp : PE m x
      · exact Or.inr ⟨hp, hp, kernel_twin m (kernel_refl m x)⟩
      · exact Or.inl ⟨rfl, hp⟩
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h

-- A concrete quotient representation by equivalence classes, avoiding
-- any assumptions about the existence of a distinguished pure object.
def Reduced {A : Type} (m : Profile A) := {s : A → Prop // ∃ x, (fun y => Kernel m x y) = s}

def key {A : Type} (m : Profile A) (x : A) : Reduced m := ⟨fun y => Kernel m x y, ⟨x, rfl⟩⟩

theorem key_eq {A : Type} (m : Profile A) (x y : A) : key m x = key m y ↔ Kernel m x y := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    have hh : Kernel m x y = Kernel m y y := congrFun hv y
    exact Eq.mp hh.symm (kernel_refl m y)
  · intro h
    apply Subtype.ext
    funext z
    exact propext ⟨fun hx => kernel_trans m (kernel_symm m h) hx,
      fun hy => kernel_trans m h hy⟩

noncomputable def repr {A : Type} (m : Profile A) (q : Reduced m) : A := Classical.choose q.property

theorem key_repr {A : Type} (m : Profile A) (q : Reduced m) : key m (repr m q) = q := by
  apply Subtype.ext
  exact Classical.choose_spec q.property

theorem key_onto {A : Type} (m : Profile A) : Function.Surjective (key m) :=
  fun q => ⟨repr m q, key_repr m q⟩

theorem repr_key {A : Type} (m : Profile A) (x : A) : Kernel m x (repr m (key m x)) :=
  (key_eq m x _).mp (key_repr m (key m x)).symm

noncomputable def reduceProfile {A : Type} (m : Profile A) : Profile (Reduced m) where
  act q := m.act (repr m q)
  diff q r := m.diff (repr m q) (repr m r)
  recv q r := m.recv (repr m q) (repr m r)

structure Cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B) : Prop where
  onto : Function.Surjective f
  act_iff : ∀ x, m.act x ↔ n.act (f x)
  diff_iff : ∀ x y, m.diff x y ↔ n.diff (f x) (f y)
  recv_iff : ∀ x y, m.recv x y ↔ n.recv (f x) (f y)
  guard_iff : ∀ x y, GuardEq m x y ↔ GuardEq n (f x) (f y)

theorem cover_pure {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (ho : Function.Surjective f) (ha : ∀ x, m.act x ↔ n.act (f x))
    (hd : ∀ x y, m.diff x y ↔ n.diff (f x) (f y))
    (hr : ∀ x y, m.recv x y ↔ n.recv (f x) (f y)) (x : A) : PE m x ↔ PE n (f x) := by
  constructor
  · rintro ⟨hx, hdx, hrx⟩
    refine ⟨(ha x).mp hx, ?_, ?_⟩
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := ho z
      exact hdx ⟨w, (hd w x).mpr hz⟩
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := ho z
      exact hrx ⟨w, (hr x w).mpr hz⟩
  · rintro ⟨hx, hdx, hrx⟩
    exact ⟨(ha x).mpr hx, fun ⟨z, hz⟩ => hdx ⟨f z, (hd z x).mp hz⟩,
      fun ⟨z, hz⟩ => hrx ⟨f z, (hr x z).mp hz⟩⟩

theorem quotient_cover {A : Type} (m : Profile A) : Cover m (reduceProfile m) (key m) := by
  have ha : ∀ x, m.act x ↔ (reduceProfile m).act (key m x) := fun x => kernel_act m (repr_key m x)
  have hd : ∀ x y, m.diff x y ↔ (reduceProfile m).diff (key m x) (key m y) :=
    fun x y => kernel_diff m (repr_key m x) (repr_key m y)
  have hr : ∀ x y, m.recv x y ↔ (reduceProfile m).recv (key m x) (key m y) :=
    fun x y => kernel_recv m (repr_key m x) (repr_key m y)
  have hp := cover_pure m (reduceProfile m) (key m) (key_onto m) ha hd hr
  refine ⟨key_onto m, ha, hd, hr, ?_⟩
  intro x y
  constructor
  · rintro ⟨he, hn⟩
    exact ⟨congrArg (key m) he, fun h => hn ((hp x).mpr h)⟩
  · rintro ⟨he, hn⟩
    have hnp : ¬ PE m x := fun h => hn ((hp x).mp h)
    rcases (key_eq m x y).mp he with h | h
    · exact ⟨h, hnp⟩
    · exact (hnp h.1).elim

theorem twin_cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) (x y : A) : Twin m x y ↔ Twin n (f x) (f y) := by
  constructor
  · intro ht z
    obtain ⟨w, rfl⟩ := h.onto z
    exact ⟨(h.diff_iff x w).symm.trans ((ht w).1.trans (h.diff_iff y w)),
      (h.diff_iff w x).symm.trans ((ht w).2.1.trans (h.diff_iff w y)),
      (h.recv_iff x w).symm.trans ((ht w).2.2.1.trans (h.recv_iff y w)),
      (h.recv_iff w x).symm.trans ((ht w).2.2.2.trans (h.recv_iff w y))⟩
  · intro ht w
    exact ⟨(h.diff_iff x w).trans ((ht (f w)).1.trans (h.diff_iff y w).symm),
      (h.diff_iff w x).trans ((ht (f w)).2.1.trans (h.diff_iff w y).symm),
      (h.recv_iff x w).trans ((ht (f w)).2.2.1.trans (h.recv_iff y w).symm),
      (h.recv_iff w x).trans ((ht (f w)).2.2.2.trans (h.recv_iff w y).symm)⟩

theorem kernel_cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) (x y : A) : Kernel m x y ↔ Kernel n (f x) (f y) := by
  have hp := cover_pure m n f h.onto h.act_iff h.diff_iff h.recv_iff
  exact (kernel_guard_def m x y).trans ((or_congr (h.guard_iff x y)
    (and_congr (hp x) (and_congr (hp y) (twin_cover m n f h x y)))).trans
      (kernel_guard_def n (f x) (f y)).symm)

-- Full syntax for the core relational language, with genuine equality.
inductive Full where
  | bot : Full
  | act : Nat → Full
  | diff : Nat → Nat → Full
  | recv : Nat → Nat → Full
  | eq : Nat → Nat → Full
  | imp : Full → Full → Full
  | all : Full → Full

def Eval {A : Type} (m : Profile A) (e : A → A → Prop) (rho : Nat → A) : Full → Prop
  | .bot => False
  | .act i => m.act (rho i)
  | .diff i j => m.diff (rho i) (rho j)
  | .recv i j => m.recv (rho i) (rho j)
  | .eq i j => e (rho i) (rho j)
  | .imp p q => Eval m e rho p → Eval m e rho q
  | .all p => ∀ a, Eval m e (push a rho) p

theorem eval_transport {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) (e : A → A → Prop) (e' : B → B → Prop)
    (he : ∀ x y, e x y ↔ e' (f x) (f y)) (p : Full) (rho : Nat → A) :
    Eval m e rho p ↔ Eval n e' (fun i => f (rho i)) p := by
  induction p generalizing rho with
  | bot => exact Iff.rfl
  | act i => exact h.act_iff (rho i)
  | diff i j => exact h.diff_iff (rho i) (rho j)
  | recv i j => exact h.recv_iff (rho i) (rho j)
  | eq i j => exact he (rho i) (rho j)
  | imp p q ihp ihq =>
    exact ⟨fun hp hq => (ihq rho).mp (hp ((ihp rho).mpr hq)),
      fun hp hq => (ihq rho).mpr (hp ((ihp rho).mp hq))⟩
  | all p ih =>
    change (∀ a, Eval m e (push a rho) p) ↔ (∀ b, Eval n e' (push b (fun i => f (rho i))) p)
    constructor
    · intro ha b
      obtain ⟨a, rfl⟩ := h.onto b
      have hh := (ih (push a rho)).mp (ha a)
      rw [push_map] at hh
      exact hh
    · intro hb a
      apply (ih (push a rho)).mpr
      rw [push_map]
      exact hb (f a)

theorem quotient_eval {A : Type} (m : Profile A) (p : Full) (rho : Nat → A) :
    Eval m (Kernel m) rho p ↔ Eval (reduceProfile m) Eq (fun i => key m (rho i)) p :=
  eval_transport m (reduceProfile m) (key m) (quotient_cover m) (Kernel m) Eq
    (fun x y => (key_eq m x y).symm) p rho

-- Formula-level (all valuations) characterization. The right side replaces
-- every equality atom by the first-order-definable Kernel relation.
def Invariant (p : Full) : Prop :=
  ∀ (A B : Type) (m : Profile A) (n : Profile B) (f : A → B),
    Cover m n f → ∀ rho : Nat → A, Eval m Eq rho p ↔ Eval n Eq (fun i => f (rho i)) p

def Normalized (p : Full) : Prop :=
  ∀ (A : Type) (m : Profile A) (rho : Nat → A), Eval m Eq rho p ↔ Eval m (Kernel m) rho p

theorem normalized_invariant (p : Full) (hn : Normalized p) : Invariant p := by
  intro A B m n f h rho
  exact (hn A m rho).trans ((eval_transport m n f h (Kernel m) (Kernel n)
    (kernel_cover m n f h) p rho).trans (hn B n (fun i => f (rho i))).symm)

theorem invariant_normalized (p : Full) (hi : Invariant p) : Normalized p := by
  intro A m rho
  exact (hi A (Reduced m) m (reduceProfile m) (key m) (quotient_cover m) rho).trans
    (quotient_eval m p rho).symm

theorem exact_formula_boundary (p : Full) : Invariant p ↔ Normalized p :=
  ⟨invariant_normalized p, normalized_invariant p⟩

-- Covers also preserve the exact base used in the earlier barrier.
theorem separates_cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) (g x y : A) : Separates m g x y ↔ Separates n (f g) (f x) (f y) := by
  unfold Separates
  simp only [h.diff_iff, h.recv_iff]

theorem comp_cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) : PstarComp m ↔ PstarComp n := by
  have hp := cover_pure m n f h.onto h.act_iff h.diff_iff h.recv_iff
  constructor
  · intro hc x y hx hy hnx hny hne
    obtain ⟨u, rfl⟩ := h.onto x
    obtain ⟨v, rfl⟩ := h.onto y
    obtain ⟨g, hg⟩ := hc u v ((h.act_iff u).mpr hx) ((h.act_iff v).mpr hy)
      (fun p => hnx ((hp u).mp p)) (fun p => hny ((hp v).mp p))
      (fun e => hne (congrArg f e))
    exact ⟨f g, (separates_cover m n f h g u v).mp hg⟩
  · intro hc x y hx hy hnx hny hne
    have nx : ¬ PE n (f x) := fun p => hnx ((hp x).mpr p)
    have ny : ¬ PE n (f y) := fun p => hny ((hp y).mpr p)
    have ne : f x ≠ f y := fun e => hne ((h.guard_iff x y).mpr ⟨e, nx⟩).1
    obtain ⟨g, hg⟩ := hc (f x) (f y) ((h.act_iff x).mp hx) ((h.act_iff y).mp hy) nx ny ne
    obtain ⟨w, rfl⟩ := h.onto g
    exact ⟨w, (separates_cover m n f h w x y).mpr hg⟩

def Base {A : Type} (m : Profile A) : Prop := PstarComp m ∧ ∃ x, PE m x

theorem base_cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) : Base m ↔ Base n := by
  have hp := cover_pure m n f h.onto h.act_iff h.diff_iff h.recv_iff
  constructor
  · rintro ⟨hc, x, hx⟩
    exact ⟨(comp_cover m n f h).mp hc, f x, (hp x).mp hx⟩
  · rintro ⟨hc, y, hy⟩
    obtain ⟨x, rfl⟩ := h.onto y
    exact ⟨(comp_cover m n f h).mpr hc, x, (hp x).mpr hy⟩

def InvariantOnBase (p : Full) : Prop :=
  ∀ (A B : Type) (m : Profile A) (n : Profile B) (f : A → B),
    Base m → Cover m n f → ∀ rho : Nat → A,
      Eval m Eq rho p ↔ Eval n Eq (fun i => f (rho i)) p

def NormalizedOnBase (p : Full) : Prop :=
  ∀ (A : Type) (m : Profile A), Base m → ∀ rho : Nat → A,
    Eval m Eq rho p ↔ Eval m (Kernel m) rho p

theorem exact_formula_boundary_on_base (p : Full) : InvariantOnBase p ↔ NormalizedOnBase p := by
  constructor
  · intro hi A m hb rho
    exact (hi A (Reduced m) m (reduceProfile m) (key m) hb (quotient_cover m) rho).trans
      (quotient_eval m p rho).symm
  · intro hn A B m n f hb h rho
    exact (hn A m hb rho).trans ((eval_transport m n f h (Kernel m) (Kernel n)
      (kernel_cover m n f h) p rho).trans
      (hn B n ((base_cover m n f h).mp hb) (fun i => f (rho i))).symm)

-- A single-clone map is one of the covers in the characterization.
theorem single_clone_cover {A : Type} (m : Profile A) (a : A) (ha : PE m a) :
    Cover (OIT.EvidenceLanguageAudit.cloneProfile m a) m (OIT.EvidenceLanguageAudit.cloneMap a) :=
  ⟨OIT.EvidenceLanguageAudit.clone_onto a, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, OIT.ExtendedEvidenceAudit.clone_guard m a ha⟩

-- All-valuation truth; the result includes every closed sentence.
def Valid {A : Type} (m : Profile A) (e : A → A → Prop) (p : Full) : Prop :=
  ∀ rho : Nat → A, Eval m e rho p

theorem invariant_valid_clone {A : Type} (m : Profile A) (a : A) (ha : PE m a)
    (p : Full) (hi : InvariantOnBase p) (hb : Base m) :
    Valid (OIT.EvidenceLanguageAudit.cloneProfile m a) Eq p ↔ Valid m Eq p := by
  let mc := OIT.EvidenceLanguageAudit.cloneProfile m a
  let f := OIT.EvidenceLanguageAudit.cloneMap a
  have h := single_clone_cover m a ha
  have hbc : Base mc := (base_cover mc m f h).mpr hb
  constructor
  · intro hv rho
    exact (hi (A ⊕ Unit) A mc m f hbc h (fun i => Sum.inl (rho i))).mp (hv (fun i => Sum.inl (rho i)))
  · intro hv rho
    exact (hi (A ⊕ Unit) A mc m f hbc h rho).mpr (hv (fun i => f (rho i)))

-- General evidence barrier for full-language formulas satisfying the exact
-- semantic invariance condition, even if they contain ordinary equality.
theorem full_invariant_barrier {I : Type} (F : I → Full)
    (hi : ∀ i, InvariantOnBase (F i))
    (hsat : ∃ (A : Type) (m : Profile A), Base m ∧ (∀ i, Valid m Eq (F i))) :
    ∃ (A : Type) (m : Profile A), Base m ∧ (∀ i, Valid m Eq (F i)) ∧ ¬ Unique m := by
  obtain ⟨A, m, hb, hF⟩ := hsat
  obtain ⟨a, ha⟩ := hb.2
  let mc := OIT.EvidenceLanguageAudit.cloneProfile m a
  have h := single_clone_cover m a ha
  have hbc : Base mc := (base_cover mc m (OIT.EvidenceLanguageAudit.cloneMap a) h).mpr hb
  exact ⟨A ⊕ Unit, mc, hbc, fun i => (invariant_valid_clone m a ha (F i) (hi i) hb).mpr (hF i),
    (OIT.EvidenceLanguageAudit.clone_plural m a ha).2⟩

end OIT.FormulaBoundaryAudit


/-! Residual uniqueness audit. Structural agreement and the prohibition of
pure relational duplicates are separate conditions. The exact criterion
below concerns arbitrary premise families in the existing core language;
it makes no claim that a sufficient premise is epistemically circular. -/
namespace OIT.ResidualUniquenessAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Twin Kernel Reduced key key_eq reduceProfile Cover
  cover_pure twin_cover quotient_cover quotient_eval base_cover Base Full Valid
  InvariantOnBase single_clone_cover kernel_refl)
open OIT.EvidenceLanguageAudit (cloneMap cloneProfile clone_pure clone_plural)

-- All pure acts have identical relational roles in the core signature.
def Structural {A : Type} (m : Profile A) : Prop :=
  ∀ x y, PE m x → PE m y → Twin m x y

-- Distinct pure acts cannot occupy identical relational roles.
def NoDuplicates {A : Type} (m : Profile A) : Prop :=
  ∀ x y, PE m x → PE m y → Twin m x y → x = y

theorem unique_structural {A : Type} (m : Profile A) (h : Unique m) : Structural m := by
  intro x y hx hy
  have he := h x y hx hy
  subst y
  exact fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem unique_no_duplicates {A : Type} (m : Profile A) (h : Unique m) : NoDuplicates m :=
  fun x y hx hy _ => h x y hx hy

theorem uniqueness_split {A : Type} (m : Profile A) :
    Unique m ↔ Structural m ∧ NoDuplicates m := by
  exact ⟨fun h => ⟨unique_structural m h, unique_no_duplicates m h⟩,
    fun h x y hx hy => h.2 x y hx hy (h.1 x y hx hy)⟩

theorem no_duplicates_kernel {A : Type} (m : Profile A) :
    NoDuplicates m ↔ ∀ x y, Kernel m x y ↔ x = y := by
  constructor
  · intro h x y
    exact ⟨fun hk => hk.elim id (fun ht => h x y ht.1 ht.2.1 ht.2.2), Or.inl⟩
  · intro h x y hx hy ht
    exact (h x y).mp (Or.inr ⟨hx, hy, ht⟩)

theorem structural_cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) : Structural m ↔ Structural n := by
  have hp := cover_pure m n f h.onto h.act_iff h.diff_iff h.recv_iff
  constructor
  · intro hs x y hx hy
    obtain ⟨u, rfl⟩ := h.onto x
    obtain ⟨v, rfl⟩ := h.onto y
    exact (twin_cover m n f h u v).mp (hs u v ((hp u).mpr hx) ((hp v).mpr hy))
  · intro hs x y hx hy
    exact (twin_cover m n f h x y).mpr (hs (f x) (f y) ((hp x).mp hx) ((hp y).mp hy))

theorem reduced_no_duplicates {A : Type} (m : Profile A) : NoDuplicates (reduceProfile m) := by
  intro x y hx hy ht
  have h := quotient_cover m
  obtain ⟨u, rfl⟩ := h.onto x
  obtain ⟨v, rfl⟩ := h.onto y
  have hp := cover_pure m (reduceProfile m) (key m) h.onto h.act_iff h.diff_iff h.recv_iff
  exact (key_eq m u v).mpr (Or.inr ⟨(hp u).mpr hx, (hp v).mpr hy,
    (twin_cover m (reduceProfile m) (key m) h u v).mpr ht⟩)

theorem reduced_unique_iff {A : Type} (m : Profile A) :
    Unique (reduceProfile m) ↔ Structural m := by
  constructor
  · intro h
    exact (structural_cover m (reduceProfile m) (key m) (quotient_cover m)).mpr
      (unique_structural (reduceProfile m) h)
  · intro h
    exact (uniqueness_split (reduceProfile m)).mpr
      ⟨(structural_cover m (reduceProfile m) (key m) (quotient_cover m)).mp h,
        reduced_no_duplicates m⟩

theorem clone_has_duplicate {A : Type} (m : Profile A) (a : A) (ha : PE m a) :
    ¬ NoDuplicates (cloneProfile m a) := by
  intro h
  have hp : PE (cloneProfile m a) (Sum.inl a) := (clone_pure m a (Sum.inl a)).mpr ha
  have hq : PE (cloneProfile m a) (Sum.inr ()) := (clone_pure m a (Sum.inr ())).mpr ha
  have ht : Twin (cloneProfile m a) (Sum.inl a) (Sum.inr ()) :=
    fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  have he := h (Sum.inl a) (Sum.inr ()) hp hq ht
  cases he

theorem clone_preserves_structural {A : Type} (m : Profile A) (a : A) (ha : PE m a) :
    Structural (cloneProfile m a) ↔ Structural m :=
  structural_cover (cloneProfile m a) m (cloneMap a) (single_clone_cover m a ha)

-- Truth of a full premise family, and truth after replacing equality by K.
def Evidence {A I : Type} (m : Profile A) (F : I → Full) : Prop :=
  ∀ i, Valid m Eq (F i)

def Shadow {A I : Type} (m : Profile A) (F : I → Full) : Prop :=
  ∀ i, Valid m (Kernel m) (F i)

theorem shadow_cover {A B I : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) (F : I → Full) : Shadow m F ↔ Shadow n F := by
  constructor
  · intro hs i rho
    classical
    let sigma : Nat → A := fun j => Classical.choose (h.onto (rho j))
    have he : (fun j => f (sigma j)) = rho := by
      funext j
      exact Classical.choose_spec (h.onto (rho j))
    have hh := (OIT.FormulaBoundaryAudit.eval_transport m n f h (Kernel m) (Kernel n)
      (OIT.FormulaBoundaryAudit.kernel_cover m n f h) (F i) sigma).mp (hs i sigma)
    rw [he] at hh
    exact hh
  · intro hs i rho
    exact (OIT.FormulaBoundaryAudit.eval_transport m n f h (Kernel m) (Kernel n)
      (OIT.FormulaBoundaryAudit.kernel_cover m n f h) (F i) rho).mpr (hs i (fun j => f (rho j)))

theorem evidence_eq_shadow {A I : Type} (m : Profile A) (F : I → Full)
    (h : NoDuplicates m) : Evidence m F ↔ Shadow m F := by
  have he : Kernel m = (Eq : A → A → Prop) := by
    funext x y
    exact propext ((no_duplicates_kernel m).mp h x y)
  unfold Shadow Evidence
  rw [he]

theorem shadow_iff_reduced_evidence {A I : Type} (m : Profile A) (F : I → Full) :
    Shadow m F ↔ Evidence (reduceProfile m) F := by
  constructor
  · intro hs i rho
    classical
    let sigma : Nat → A := fun j => Classical.choose ((quotient_cover m).onto (rho j))
    have he : (fun j => key m (sigma j)) = rho := by
      funext j
      exact Classical.choose_spec ((quotient_cover m).onto (rho j))
    have hh := (quotient_eval m (F i) sigma).mp (hs i sigma)
    rw [he] at hh
    exact hh
  · intro hs i rho
    exact (quotient_eval m (F i) rho).mpr (hs i (fun j => key m (rho j)))

def Sufficient {I : Type} (F : I → Full) : Prop :=
  ∀ (A : Type) (m : Profile A), Base m → Evidence m F → Unique m

def ForcesNoDuplicates {I : Type} (F : I → Full) : Prop :=
  ∀ (A : Type) (m : Profile A), Base m → Evidence m F → NoDuplicates m

def ShadowForcesStructural {I : Type} (F : I → Full) : Prop :=
  ∀ (A : Type) (m : Profile A), Base m → Shadow m F → Structural m

theorem sufficient_forces_no_duplicates {I : Type} (F : I → Full)
    (h : Sufficient F) : ForcesNoDuplicates F :=
  fun A m hb he => unique_no_duplicates m (h A m hb he)

theorem sufficient_shadow_structural {I : Type} (F : I → Full)
    (h : Sufficient F) : ShadowForcesStructural F := by
  intro A m hb hs
  have hr := (base_cover m (reduceProfile m) (key m) (quotient_cover m)).mp hb
  exact (reduced_unique_iff m).mp (h (Reduced m) (reduceProfile m) hr
    ((shadow_iff_reduced_evidence m F).mp hs))

-- Exact criterion for arbitrary full-language premise families, including
-- non-invariant ones. Both conditions are necessary and jointly sufficient.
theorem exact_sufficiency_split {I : Type} (F : I → Full) :
    Sufficient F ↔ ForcesNoDuplicates F ∧ ShadowForcesStructural F := by
  constructor
  · intro h
    exact ⟨sufficient_forces_no_duplicates F h, sufficient_shadow_structural F h⟩
  · rintro ⟨hd, hs⟩ A m hb he
    have hn := hd A m hb he
    exact (uniqueness_split m).mpr ⟨hs A m hb ((evidence_eq_shadow m F hn).mp he), hn⟩

theorem sufficient_implies_shadow {A I : Type} (m : Profile A) (F : I → Full)
    (h : Sufficient F) (hb : Base m) (he : Evidence m F) : Shadow m F :=
  (evidence_eq_shadow m F (sufficient_forces_no_duplicates F h A m hb he)).mp he

theorem sufficient_shadow_residual {A I : Type} (m : Profile A) (F : I → Full)
    (h : Sufficient F) (hb : Base m) (hs : Shadow m F) :
    Unique m ↔ NoDuplicates m := by
  exact ⟨unique_no_duplicates m, fun hd => (uniqueness_split m).mpr
    ⟨sufficient_shadow_structural F h A m hb hs, hd⟩⟩

-- Every satisfiable sufficient theory has a plural model of its invariant
-- shadow that necessarily falsifies the original theory.
theorem shadow_countermodel {I : Type} (F : I → Full) (h : Sufficient F)
    (hsat : ∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F) :
    ∃ (A : Type) (m : Profile A), Base m ∧ Shadow m F ∧ Structural m ∧
      ¬ NoDuplicates m ∧ ¬ Evidence m F ∧ ¬ Unique m := by
  obtain ⟨A, m, hb, he⟩ := hsat
  obtain ⟨a, ha⟩ := hb.2
  let mc := cloneProfile m a
  have hc := single_clone_cover m a ha
  have hbc : Base mc := (base_cover mc m (cloneMap a) hc).mpr hb
  have hs : Shadow mc F := (shadow_cover mc m (cloneMap a) hc F).mpr
    (sufficient_implies_shadow m F h hb he)
  have hn : ¬ NoDuplicates mc := clone_has_duplicate m a ha
  exact ⟨A ⊕ Unit, mc, hbc, hs, sufficient_shadow_structural F h (A ⊕ Unit) mc hbc hs,
    hn, fun hec => hn (sufficient_forces_no_duplicates F h (A ⊕ Unit) mc hbc hec),
    (clone_plural m a ha).2⟩

-- The non-invariant burden cannot be avoided by a family of premises.
-- In fact every model of a sufficient family loses at least one premise
-- after cloning any pure act (classical extraction of an index).
theorem some_premise_fails {A I : Type} (m : Profile A) (F : I → Full)
    (h : Sufficient F) (hb : Base m) (he : Evidence m F) (a : A) (ha : PE m a) :
    ∃ i, Valid m Eq (F i) ∧ ¬ Valid (cloneProfile m a) Eq (F i) := by
  classical
  have hc := single_clone_cover m a ha
  have hbc := (base_cover (cloneProfile m a) m (cloneMap a) hc).mpr hb
  have hn : ¬ Evidence (cloneProfile m a) F := fun hv =>
    (clone_plural m a ha).2 (h (A ⊕ Unit) (cloneProfile m a) hbc hv)
  unfold Evidence at hn
  obtain ⟨i, hi⟩ := not_forall.mp hn
  exact ⟨i, he i, hi⟩

end OIT.ResidualUniquenessAudit


/-! Identity of indiscernibles audit. All indiscernibility here is relative
 to the finite core signature, not quantification over all properties.
 The stronger all-object principle uses act as an additional unary test.
 No claim about epistemic circularity or all possible justifications. -/
namespace OIT.IndiscerniblesAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Twin Kernel Base Full Valid InvariantOnBase
  NormalizedOnBase exact_formula_boundary_on_base reduceProfile Reduced key
  quotient_cover base_cover)
open OIT.ResidualUniquenessAudit (Structural NoDuplicates Evidence Shadow
  unique_no_duplicates reduced_no_duplicates shadow_iff_reduced_evidence
  clone_has_duplicate)
open OIT.EvidenceLanguageAudit (cloneProfile cloneMap)

-- Identity of relationally indiscernible acts (not all objects).
def ActPII {A : Type} (m : Profile A) : Prop :=
  ∀ x y, m.act x → m.act y → Twin m x y → x = y

def GlobalPII {A : Type} (m : Profile A) : Prop :=
  ∀ x y, (m.act x ↔ m.act y) → Twin m x y → x = y

theorem twins_preserve_pure {A : Type} (m : Profile A) (x y : A)
    (ha : m.act x ↔ m.act y) (ht : Twin m x y) : PE m x ↔ PE m y := by
  constructor
  · rintro ⟨hx, hd, hr⟩
    exact ⟨ha.mp hx, fun ⟨z, hz⟩ => hd ⟨z, (ht z).2.1.mpr hz⟩,
      fun ⟨z, hz⟩ => hr ⟨z, (ht z).2.2.1.mpr hz⟩⟩
  · rintro ⟨hy, hd, hr⟩
    exact ⟨ha.mpr hy, fun ⟨z, hz⟩ => hd ⟨z, (ht z).2.1.mp hz⟩,
      fun ⟨z, hz⟩ => hr ⟨z, (ht z).2.2.1.mp hz⟩⟩

theorem twins_no_separation {A : Type} (m : Profile A) (x y : A)
    (ht : Twin m x y) : ¬ DistinctProfiles m x y := by
  rintro ⟨g, h⟩
  rcases h with (h | h) | (h | h)
  · exact h.2 ((ht g).2.1.mp h.1)
  · exact h.2 ((ht g).2.1.mpr h.1)
  · exact h.2 ((ht g).2.2.1.mp h.1)
  · exact h.2 ((ht g).2.2.1.mpr h.1)

theorem actPII_implies_D {A : Type} (m : Profile A) (h : ActPII m) : NoDuplicates m :=
  fun x y hx hy ht => h x y hx.1 hy.1 ht

theorem global_implies_actPII {A : Type} (m : Profile A) (h : GlobalPII m) : ActPII m :=
  fun x y hx hy ht => h x y ⟨fun _ => hy, fun _ => hx⟩ ht

theorem actPII_iff_D {A : Type} (m : Profile A) (hc : PstarComp m) :
    ActPII m ↔ NoDuplicates m := by
  classical
  refine ⟨actPII_implies_D m, ?_⟩
  intro hd x y hx hy ht
  have hp := twins_preserve_pure m x y ⟨fun _ => hy, fun _ => hx⟩ ht
  by_cases px : PE m x
  · exact hd x y px (hp.mp px) ht
  · by_contra hne
    exact twins_no_separation m x y ht (hc x y hx hy px (fun py => px (hp.mpr py)) hne)

theorem actPII_structural_iff_U {A : Type} (m : Profile A) (hc : PstarComp m) :
    (ActPII m ∧ Structural m) ↔ Unique m := by
  constructor
  · rintro ⟨hi, hs⟩ x y hx hy
    exact hi x y hx.1 hy.1 (hs x y hx hy)
  · intro hu
    exact ⟨(actPII_iff_D m hc).mpr (unique_no_duplicates m hu),
      OIT.ResidualUniquenessAudit.unique_structural m hu⟩

-- Every satisfiable invariant evidence family has a reduced witness and
-- a cloned witness. Thus it cannot decide D OR ActPII in either direction.
theorem invariant_evidence_reduces {A I : Type} (m : Profile A) (F : I → Full)
    (hi : ∀ i, InvariantOnBase (F i)) (hb : Base m) (he : Evidence m F) :
    Evidence (reduceProfile m) F := by
  apply (shadow_iff_reduced_evidence m F).mp
  intro i rho
  exact ((exact_formula_boundary_on_base (F i)).mp (hi i) A m hb rho).mp (he i rho)

theorem invariant_evidence_clones {A I : Type} (m : Profile A) (F : I → Full)
    (hi : ∀ i, InvariantOnBase (F i)) (hb : Base m) (he : Evidence m F)
    (a : A) (ha : PE m a) : Evidence (cloneProfile m a) F := by
  intro i
  exact (OIT.FormulaBoundaryAudit.invariant_valid_clone m a ha (F i) (hi i) hb).mpr (he i)

theorem invariant_D_independent {I : Type} (F : I → Full)
    (hi : ∀ i, InvariantOnBase (F i))
    (hsat : ∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F) :
    (∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F ∧ NoDuplicates m) ∧
    (∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F ∧ ¬ NoDuplicates m) := by
  obtain ⟨A, m, hb, he⟩ := hsat
  obtain ⟨a, ha⟩ := hb.2
  exact ⟨⟨Reduced m, reduceProfile m,
      (base_cover m (reduceProfile m) (key m) (quotient_cover m)).mp hb,
      invariant_evidence_reduces m F hi hb he, reduced_no_duplicates m⟩,
    ⟨A ⊕ Unit, cloneProfile m a,
      (base_cover (cloneProfile m a) m (cloneMap a)
        (OIT.FormulaBoundaryAudit.single_clone_cover m a ha)).mpr hb,
      invariant_evidence_clones m F hi hb he a ha, clone_has_duplicate m a ha⟩⟩

theorem invariant_actPII_independent {I : Type} (F : I → Full)
    (hi : ∀ i, InvariantOnBase (F i))
    (hsat : ∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F) :
    (∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F ∧ ActPII m) ∧
    (∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F ∧ ¬ ActPII m) := by
  obtain ⟨⟨A, m, hb, he, hd⟩, ⟨B, n, hc, hf, hn⟩⟩ := invariant_D_independent F hi hsat
  exact ⟨⟨A, m, hb, he, (actPII_iff_D m hb.1).mpr hd⟩,
    ⟨B, n, hc, hf, fun h => hn (actPII_implies_D n h)⟩⟩

-- D does not by itself entail U. Pure acts may have distinct external roles.
def roles : Profile (Fin 3) := ⟨fun _ => True,
  fun d x => d = 0 ∧ x = 2, fun _ _ => False⟩

theorem roles_pure (x : Fin 3) : PE roles x ↔ x ≠ 2 := by
  constructor
  · intro h he
    exact h.2.1 ⟨0, rfl, he⟩
  · intro h
    exact ⟨True.intro, fun ⟨_, hd⟩ => h hd.2, fun ⟨_, hr⟩ => hr⟩

theorem roles_base : Base roles := by
  constructor
  · intro x y _ _ hx hy hne
    classical
    have ex : x = 2 := by
      by_contra h
      exact hx ((roles_pure x).mpr h)
    have ey : y = 2 := by
      by_contra h
      exact hy ((roles_pure y).mpr h)
    exact (hne (ex.trans ey.symm)).elim
  · exact ⟨0, (roles_pure 0).mpr (by decide)⟩

theorem roles_D : NoDuplicates roles := by
  intro x y hx hy ht
  have hx' := (roles_pure x).mp hx
  have hy' := (roles_pure y).mp hy
  have h : x = 0 ↔ y = 0 := by
    constructor
    · intro e
      exact ((ht 2).1.mp ⟨e, rfl⟩).1
    · intro e
      exact ((ht 2).1.mpr ⟨e, rfl⟩).1
  fin_cases x <;> fin_cases y <;> first
    | rfl
    | exact (hx' rfl).elim
    | exact (hy' rfl).elim
    | exact ((by decide : (1 : Fin 3) ≠ 0) (h.mp rfl)).elim
    | exact ((by decide : (1 : Fin 3) ≠ 0) (h.mpr rfl)).elim

theorem roles_not_unique : ¬ Unique roles := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1)
    (h 0 1 ((roles_pure 0).mpr (by decide)) ((roles_pure 1).mpr (by decide)))

theorem actPII_not_sufficient : ∃ (A : Type) (m : Profile A), Base m ∧ ActPII m ∧ ¬ Unique m :=
  ⟨Fin 3, roles, roles_base, (actPII_iff_D roles roles_base.1).mpr roles_D, roles_not_unique⟩

-- Global PII is strictly stronger than act PII, even given U.
def inertCopies : Profile (Fin 3) := ⟨fun x => x = 0, fun _ _ => False, fun _ _ => False⟩

theorem inert_pure (x : Fin 3) : PE inertCopies x ↔ x = 0 := by
  exact ⟨fun h => h.1, fun h => ⟨h, fun ⟨_, hd⟩ => hd, fun ⟨_, hr⟩ => hr⟩⟩

theorem inert_base : Base inertCopies := by
  constructor
  · intro x y hx _ nx _ _
    exact (nx ((inert_pure x).mpr hx)).elim
  · exact ⟨0, (inert_pure 0).mpr rfl⟩

theorem inert_unique : Unique inertCopies := by
  intro x y hx hy
  exact ((inert_pure x).mp hx).trans ((inert_pure y).mp hy).symm

theorem inert_not_global : ¬ GlobalPII inertCopies := by
  intro h
  have ha : inertCopies.act 1 ↔ inertCopies.act 2 := by
    change ((1 : Fin 3) = 0) ↔ ((2 : Fin 3) = 0)
    decide
  have ht : Twin inertCopies 1 2 := fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  exact (by decide : (1 : Fin 3) ≠ 2) (h 1 2 ha ht)

theorem global_strict : ∃ (A : Type) (m : Profile A), Base m ∧ Unique m ∧ ActPII m ∧ ¬ GlobalPII m :=
  ⟨Fin 3, inertCopies, inert_base, inert_unique,
    (actPII_iff_D inertCopies inert_base.1).mpr (unique_no_duplicates inertCopies inert_unique),
    inert_not_global⟩

end OIT.IndiscerniblesAudit


/-! PSR for numerical differences: the earlier S0/S1 are kept unchanged.
FactSound is factivity, not a theory of explanation. External witnesses are
non-acts and fact/ground codes are distinct. RoleBridge requires that a
fact-ground pair entails relational discernibility; it does not require
that the ground itself be a distinguishing feature. CoreBridge is stronger:
it requires a witness of constitutive profile separation (not necessarily g).
The actual old S2 requires g itself to separate. These are stipulated
formal reconstructions, not claims about the historical or unrestricted PSR.
-/
namespace OIT.PSRIndiscerniblesAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Twin Base Full Cover InvariantOnBase
  Reduced reduceProfile key quotient_cover base_cover single_clone_cover)
open OIT.ResidualUniquenessAudit (NoDuplicates Evidence reduced_no_duplicates)
open OIT.IndiscerniblesAudit (ActPII actPII_iff_D actPII_implies_D
  twins_no_separation invariant_evidence_reduces invariant_evidence_clones)
open OIT.EvidenceLanguageAudit (cloneProfile cloneMap)

def FactSound {A : Type} (m : Profile A) (Dn : A → A → A → Prop) : Prop :=
  ∀ f x y, Dn f x y → m.act x ∧ m.act y ∧ x ≠ y

def RoleBridge {A : Type} (m : Profile A) (Dn : A → A → A → Prop)
    (Gd : A → A → Prop) : Prop :=
  ∀ x y f g, m.act x → m.act y → Dn f x y → Gd g f → ¬ Twin m x y

def CoreBridge {A : Type} (m : Profile A) (Dn : A → A → A → Prop)
    (Gd : A → A → Prop) : Prop :=
  ∀ x y f g, m.act x → m.act y → Dn f x y → Gd g f → DistinctProfiles m x y

theorem role_bridge_implies_PII {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h0 : S0 m Dn) (h1 : S1 Dn Gd) (hb : RoleBridge m Dn Gd) : ActPII m := by
  intro x y hx hy ht
  classical
  by_contra hn
  obtain ⟨f, hf⟩ := h0 x y hx hy hn
  obtain ⟨g, hg⟩ := h1 f x y hf
  exact hb x y f g hx hy hf hg ht

theorem PII_implies_role_bridge {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (hs : FactSound m Dn) (hi : ActPII m) : RoleBridge m Dn Gd := by
  intro x y f g hx hy hf hg ht
  exact (hs f x y hf).2.2 (hi x y hx hy ht)

theorem exact_role_bridge {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h0 : S0 m Dn) (h1 : S1 Dn Gd) (hs : FactSound m Dn) :
    RoleBridge m Dn Gd ↔ ActPII m :=
  ⟨role_bridge_implies_PII m Dn Gd h0 h1, PII_implies_role_bridge m Dn Gd hs⟩

theorem exact_role_bridge_D {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h0 : S0 m Dn) (h1 : S1 Dn Gd) (hs : FactSound m Dn) (hc : PstarComp m) :
    RoleBridge m Dn Gd ↔ NoDuplicates m :=
  (exact_role_bridge m Dn Gd h0 h1 hs).trans (actPII_iff_D m hc)

theorem core_implies_role {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop) (hc : CoreBridge m Dn Gd) :
    RoleBridge m Dn Gd := by
  intro x y f g hx hy hf hg ht
  exact twins_no_separation m x y ht (hc x y f g hx hy hf hg)

theorem old_S2_implies_core {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop) (h : S2 m Dn Gd) :
    CoreBridge m Dn Gd := by
  intro x y f g hx hy hf hg
  exact ⟨g, h x y f g hx hy hf hg⟩

theorem exact_core_bridge {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h0 : S0 m Dn) (h1 : S1 Dn Gd) (hs : FactSound m Dn) :
    CoreBridge m Dn Gd ↔ Pstar m := by
  constructor
  · intro h x y hx hy hn
    obtain ⟨f, hf⟩ := h0 x y hx hy hn
    obtain ⟨g, hg⟩ := h1 f x y hf
    exact h x y f g hx hy hf hg
  · intro h x y f g hx hy hf hg
    exact h x y hx hy (hs f x y hf).2.2

theorem exact_core_bridge_U {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h0 : S0 m Dn) (h1 : S1 Dn Gd) (hs : FactSound m Dn) (hc : PstarComp m) :
    CoreBridge m Dn Gd ↔ Unique m := by
  constructor
  · intro h
    exact ((pstar_split m).mp ((exact_core_bridge m Dn Gd h0 h1 hs).mp h)).2
  · intro h
    exact (exact_core_bridge m Dn Gd h0 h1 hs).mpr ((pstar_split m).mpr ⟨hc, h⟩)

-- The following extension only stipulates fact/ground tokens and relations.
-- It does not claim their existence provides substantive explanations.
def TwoInert {A : Type} (m : Profile A) : Prop :=
  ∃ f g, ¬ m.act f ∧ ¬ m.act g ∧ f ≠ g

def ExternalFacts {A : Type} (m : Profile A) (Dn : A → A → A → Prop) : Prop :=
  ∀ f x y, Dn f x y → ¬ m.act f

def ExternalGrounds {A : Type} (m : Profile A) (Gd : A → A → Prop) : Prop :=
  ∀ g f, Gd g f → ¬ m.act g ∧ g ≠ f

def WeakPackage {A : Type} (m : Profile A) : Prop :=
  ∃ (Dn : A → A → A → Prop) (Gd : A → A → Prop),
    S0 m Dn ∧ S1 Dn Gd ∧ FactSound m Dn ∧ ExternalFacts m Dn ∧ ExternalGrounds m Gd

theorem weak_extension {A : Type} (m : Profile A) (ht : TwoInert m) : WeakPackage m := by
  obtain ⟨f, g, hf, hg, hne⟩ := ht
  let Dn : A → A → A → Prop := fun t x y => t = f ∧ m.act x ∧ m.act y ∧ x ≠ y
  let Gd : A → A → Prop := fun s t => s = g ∧ t = f
  refine ⟨Dn, Gd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy hn
    exact ⟨f, rfl, hx, hy, hn⟩
  · intro t x y hd
    exact ⟨g, rfl, hd.1⟩
  · intro t x y hd
    exact hd.2
  · intro t x y hd
    exact fun h => hf (hd.1 ▸ h)
  · intro s t hd
    rcases hd with ⟨hs, ht⟩
    subst s
    subst t
    exact ⟨hg, Ne.symm hne⟩

theorem two_inert_cover {A B : Type} (m : Profile A) (n : Profile B) (f : A → B)
    (h : Cover m n f) : TwoInert m ↔ TwoInert n := by
  constructor
  · rintro ⟨u, v, hu, hv, hne⟩
    have nu : ¬ n.act (f u) := fun ha => hu ((h.act_iff u).mpr ha)
    have nv : ¬ n.act (f v) := fun ha => hv ((h.act_iff v).mpr ha)
    exact ⟨f u, f v, nu, nv, fun he => hne ((h.guard_iff u v).mpr
      ⟨he, fun hp => nu hp.1⟩).1⟩
  · rintro ⟨u, v, hu, hv, hne⟩
    obtain ⟨x, rfl⟩ := h.onto u
    obtain ⟨y, rfl⟩ := h.onto v
    exact ⟨x, y, fun ha => hu ((h.act_iff x).mp ha),
      fun ha => hv ((h.act_iff y).mp ha), fun he => hne (congrArg f he)⟩

-- Previous explicit distinct fact/ground model has factivity as well.
theorem explicit_fact_sound : FactSound psrModel dn := by
  intro f x y h
  rcases h with ⟨_, hx, hy⟩ | ⟨_, hx, hy⟩
  · subst x
    subst y
    exact ⟨Or.inl rfl, Or.inr rfl, by decide⟩
  · subst x
    subst y
    exact ⟨Or.inr rfl, Or.inl rfl, by decide⟩

theorem explicit_not_PII : ¬ ActPII psrModel := by
  intro h
  have ht : Twin psrModel 0 1 := fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  exact (by decide : (0 : Fin 6) ≠ 1) (h 0 1 psr_pure_zero.1 psr_pure_one.1 ht)

theorem explicit_not_role_bridge : ¬ RoleBridge psrModel dn gd :=
  fun h => explicit_not_PII (role_bridge_implies_PII psrModel dn gd psr_s0 psr_s1 h)

theorem explicit_base : Base psrModel := by
  refine ⟨?_, ⟨0, psr_pure_zero⟩⟩
  intro x y hx hy hnx hny hn
  exact (hnx ⟨hx, fun ⟨_, hd⟩ => hd, fun ⟨_, hr⟩ => hr⟩).elim

theorem explicit_weak_countermodel : ∃ (A : Type) (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop),
    Base m ∧ S0 m Dn ∧ S1 Dn Gd ∧ FactSound m Dn ∧ ¬ ActPII m :=
  ⟨Fin 6, psrModel, dn, gd, explicit_base, psr_s0, psr_s1, explicit_fact_sound, explicit_not_PII⟩

-- Weak PSR with external tokens leaves PII independent, even after any
-- invariant core evidence, provided two distinct non-act tokens exist.
-- Interpretations of Dn and Gd can change; they are not fixed observations.
theorem weak_PSR_invariant_independent {I : Type} (F : I → Full)
    (hi : ∀ i, InvariantOnBase (F i))
    (hsat : ∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F ∧ TwoInert m) :
    (∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F ∧ WeakPackage m ∧ ActPII m) ∧
    (∃ (A : Type) (m : Profile A), Base m ∧ Evidence m F ∧ WeakPackage m ∧ ¬ ActPII m) := by
  obtain ⟨A, m, hb, he, ht⟩ := hsat
  obtain ⟨a, ha⟩ := hb.2
  have hq := quotient_cover m
  have hqb := (base_cover m (reduceProfile m) (key m) hq).mp hb
  have hqt := (two_inert_cover m (reduceProfile m) (key m) hq).mp ht
  have hc := single_clone_cover m a ha
  have hcb := (base_cover (cloneProfile m a) m (cloneMap a) hc).mpr hb
  have hct := (two_inert_cover (cloneProfile m a) m (cloneMap a) hc).mpr ht
  exact ⟨⟨Reduced m, reduceProfile m, hqb, invariant_evidence_reduces m F hi hb he,
      weak_extension (reduceProfile m) hqt,
      (actPII_iff_D (reduceProfile m) hqb.1).mpr (reduced_no_duplicates m)⟩,
    ⟨A ⊕ Unit, cloneProfile m a, hcb, invariant_evidence_clones m F hi hb he a ha,
      weak_extension (cloneProfile m a) hct,
      fun h => OIT.ResidualUniquenessAudit.clone_has_duplicate m a ha
        (actPII_implies_D (cloneProfile m a) h)⟩⟩

end OIT.PSRIndiscerniblesAudit


/-! Strong PSR audit (candidate). S0/S1 and FactSound are unchanged.
All finite structural conditions concern the explanation graph, not the
semantic adequacy of explanation. Terminal grounds are not difference facts.
WellFounded is a metatheoretic condition; NoChain is first-order. -/
namespace OIT.StrongPSRAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Base Twin)
open OIT.IndiscerniblesAudit (ActPII)
open OIT.PSRIndiscerniblesAudit (FactSound RoleBridge CoreBridge ExternalFacts
  ExternalGrounds explicit_base explicit_fact_sound explicit_not_PII
  exact_role_bridge exact_core_bridge_U)

def IsDifferenceFact {A : Type} (Dn : A → A → A → Prop) (f : A) : Prop :=
  ∃ x y, Dn f x y

def FactFunctional {A : Type} (Dn : A → A → A → Prop) : Prop :=
  ∀ f f' x y, Dn f x y → Dn f' x y → f = f'

def FactSpecific {A : Type} (Dn : A → A → A → Prop) : Prop :=
  ∀ f x y u v, Dn f x y → Dn f u v → x = u ∧ y = v

def GroundFunctional {A : Type} (Gd : A → A → Prop) : Prop :=
  ∀ g h f, Gd g f → Gd h f → g = h

def GroundSpecific {A : Type} (Gd : A → A → Prop) : Prop :=
  ∀ g f t, Gd g f → Gd g t → f = t

def NoChain {A : Type} (Gd : A → A → Prop) : Prop :=
  ∀ x y z, Gd x y → Gd y z → False

def GroundsOnlyFacts {A : Type} (Dn : A → A → A → Prop)
    (Gd : A → A → Prop) : Prop :=
  ∀ g f, Gd g f → IsDifferenceFact Dn f

def GroundNotFact {A : Type} (Dn : A → A → A → Prop)
    (Gd : A → A → Prop) : Prop :=
  ∀ g f, Gd g f → ¬ IsDifferenceFact Dn g

-- No difference fact is primitive. Grounds can be primitive, but are not
-- themselves numerical-difference facts. Every asserted difference fact
-- is grounded, and every explanatory edge is relevant to such a fact.
structure StrongPackage {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop) : Prop where
  coverage : S0 m Dn
  explained : S1 Dn Gd
  factive : FactSound m Dn
  externalFacts : ExternalFacts m Dn
  externalGrounds : ExternalGrounds m Gd
  uniqueFact : FactFunctional Dn
  specificFact : FactSpecific Dn
  uniqueGround : GroundFunctional Gd
  specificGround : GroundSpecific Gd
  onlyFacts : GroundsOnlyFacts Dn Gd
  nonFactGround : GroundNotFact Dn Gd

theorem package_no_primitive_difference {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) :
    ∀ f, IsDifferenceFact Dn f → ∃ g, Gd g f := by
  rintro f ⟨x, y, hf⟩
  exact h.explained f x y hf

theorem package_no_chain {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) : NoChain Gd := by
  intro x y z hxy hyz
  exact h.nonFactGround y z hyz (h.onlyFacts x y hxy)

theorem no_chain_wf {A : Type} (Gd : A → A → Prop)
    (h : NoChain Gd) : WellFounded Gd := by
  constructor
  intro x
  apply Acc.intro
  intro y hy
  apply Acc.intro
  intro z hz
  exact (h z y x hz hy).elim

theorem no_chain_irrefl {A : Type} (Gd : A → A → Prop)
    (h : NoChain Gd) : ∀ x, ¬ Gd x x :=
  fun x hx => h x x x hx hx

theorem no_chain_trans {A : Type} (Gd : A → A → Prop)
    (h : NoChain Gd) : ∀ x y z, Gd x y → Gd y z → Gd x z :=
  fun x y z hxy hyz => (h x y z hxy hyz).elim

theorem package_wf {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) : WellFounded Gd :=
  no_chain_wf Gd (package_no_chain m Dn Gd h)

theorem package_terminal {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) : ∀ g f, Gd g f → ¬ ∃ z, Gd z g := by
  rintro g f hg ⟨z, hz⟩
  exact package_no_chain m Dn Gd h z g f hz hg

-- Concrete model: reuse verified two-act, two-fact, two-ground structure.
theorem explicit_unique_fact : FactFunctional dn := by
  intro f f' x y h k
  rcases h with ⟨hf, hx, hy⟩ | ⟨hf, hx, hy⟩ <;>
    rcases k with ⟨hk, kx, ky⟩ | ⟨hk, kx, ky⟩
  · exact hf.trans hk.symm
  · exact ((by decide : (0 : Fin 6) ≠ 1) (hx.symm.trans kx)).elim
  · exact ((by decide : (1 : Fin 6) ≠ 0) (hx.symm.trans kx)).elim
  · exact hf.trans hk.symm

theorem explicit_specific_fact : FactSpecific dn := by
  intro f x y u v h k
  rcases h with ⟨hf, hx, hy⟩ | ⟨hf, hx, hy⟩ <;>
    rcases k with ⟨hk, ku, kv⟩ | ⟨hk, ku, kv⟩
  · exact ⟨hx.trans ku.symm, hy.trans kv.symm⟩
  · exact ((by decide : (2 : Fin 6) ≠ 3) (hf.symm.trans hk)).elim
  · exact ((by decide : (3 : Fin 6) ≠ 2) (hf.symm.trans hk)).elim
  · exact ⟨hx.trans ku.symm, hy.trans kv.symm⟩

theorem explicit_unique_ground : GroundFunctional gd := by
  intro g h f hg hh
  rcases hg with ⟨hg, hf⟩ | ⟨hg, hf⟩ <;>
    rcases hh with ⟨hh, kf⟩ | ⟨hh, kf⟩
  · exact hg.trans hh.symm
  · exact ((by decide : (2 : Fin 6) ≠ 3) (hf.symm.trans kf)).elim
  · exact ((by decide : (3 : Fin 6) ≠ 2) (hf.symm.trans kf)).elim
  · exact hg.trans hh.symm

theorem explicit_specific_ground : GroundSpecific gd := by
  intro g f t hg ht
  rcases hg with ⟨hg, hf⟩ | ⟨hg, hf⟩ <;>
    rcases ht with ⟨ht, kt⟩ | ⟨ht, kt⟩
  · exact hf.trans kt.symm
  · exact ((by decide : (4 : Fin 6) ≠ 5) (hg.symm.trans ht)).elim
  · exact ((by decide : (5 : Fin 6) ≠ 4) (hg.symm.trans ht)).elim
  · exact hf.trans kt.symm

theorem explicit_external_facts : ExternalFacts psrModel dn := by
  intro f x y hf
  rcases hf with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  · change ¬ ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 1)
    decide
  · change ¬ ((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 1)
    decide

theorem explicit_external_grounds : ExternalGrounds psrModel gd := by
  intro g f h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (¬ ((4 : Fin 6) = 0 ∨ (4 : Fin 6) = 1)) ∧ (4 : Fin 6) ≠ 2
    decide
  · change (¬ ((5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1)) ∧ (5 : Fin 6) ≠ 3
    decide

theorem explicit_only_facts : GroundsOnlyFacts dn gd := by
  intro g f h
  rcases h with ⟨_, hf⟩ | ⟨_, hf⟩
  · exact ⟨0, 1, Or.inl ⟨hf, rfl, rfl⟩⟩
  · exact ⟨1, 0, Or.inr ⟨hf, rfl, rfl⟩⟩

theorem explicit_nonfact_grounds : GroundNotFact dn gd := by
  intro g f h
  rintro ⟨x, y, k⟩
  rcases h with ⟨hg, _⟩ | ⟨hg, _⟩ <;>
    rcases k with ⟨hk, _, _⟩ | ⟨hk, _, _⟩
  · exact (by decide : (4 : Fin 6) ≠ 2) (hg.symm.trans hk)
  · exact (by decide : (4 : Fin 6) ≠ 3) (hg.symm.trans hk)
  · exact (by decide : (5 : Fin 6) ≠ 2) (hg.symm.trans hk)
  · exact (by decide : (5 : Fin 6) ≠ 3) (hg.symm.trans hk)

theorem explicit_strong : StrongPackage psrModel dn gd :=
  ⟨psr_s0, psr_s1, explicit_fact_sound, explicit_external_facts,
    explicit_external_grounds, explicit_unique_fact, explicit_specific_fact,
    explicit_unique_ground, explicit_specific_ground, explicit_only_facts,
    explicit_nonfact_grounds⟩

theorem strong_countermodel : ∃ (A : Type) (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop),
    Base m ∧ StrongPackage m Dn Gd ∧ WellFounded Gd ∧
    NoChain Gd ∧ (∀ x, ¬ Gd x x) ∧
    (∀ x y z, Gd x y → Gd y z → Gd x z) ∧
    ¬ ActPII m ∧ ¬ Unique m := by
  have hn := package_no_chain psrModel dn gd explicit_strong
  exact ⟨Fin 6, psrModel, dn, gd, explicit_base, explicit_strong,
    no_chain_wf gd hn, hn, no_chain_irrefl gd hn, no_chain_trans gd hn,
    explicit_not_PII, psr_not_unique⟩

-- The previously established equivalences survive the strengthened PSR.
theorem strong_role_iff {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) : RoleBridge m Dn Gd ↔ ActPII m :=
  exact_role_bridge m Dn Gd h.coverage h.explained h.factive

theorem strong_core_iff {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) (hb : Base m) : CoreBridge m Dn Gd ↔ Unique m :=
  exact_core_bridge_U m Dn Gd h.coverage h.explained h.factive hb.1

-- A different reading of 'no primitive facts': every demanded item needs
-- a demanded predecessor. With well-foundedness it cannot be nonempty.
theorem closed_demand_empty {A : Type} (Gd : A → A → Prop)
    (Demand : A → Prop) (hw : WellFounded Gd)
    (hs : ∀ x, Demand x → ∃ y, Demand y ∧ Gd y x) : ∀ x, ¬ Demand x := by
  intro x
  have step : ∀ z : A, (∀ y : A, Gd y z → ¬ Demand y) → ¬ Demand z := by
    intro z ih hz
    obtain ⟨y, hy, hr⟩ := hs z hz
    exact ih y hr hy
  exact hw.induction x step

theorem universal_serial_incompatible {A : Type} (Gd : A → A → Prop)
    (hw : WellFounded Gd) (a : A) : ¬ (∀ x, ∃ y, Gd y x) := by
  intro hs
  have hc : ∀ x : A, True → ∃ y, True ∧ Gd y x := by
    intro x _
    obtain ⟨y, hy⟩ := hs x
    exact ⟨y, True.intro, hy⟩
  exact closed_demand_empty Gd (fun _ => True) hw hc a True.intro

end OIT.StrongPSRAudit


/-! Deductive adequacy of reasons for numerical difference.
Reason contents may depend on both tokens (ground, fact) and the two acts.
Sufficiency is entailment over core Base models, not a definition of causal
or metaphysical explanation. Formula families use one common assignment,
so parameters, not just closed sentences, are admitted. No restriction to
finitely many formulas. The full equality language remains available. -/
namespace OIT.PSRAdequacyAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Base Twin Kernel Reduced key key_eq reduceProfile
  Cover quotient_cover base_cover kernel_cover twin_cover Full Eval InvariantOnBase
  kernel_refl kernel_twin)
open OIT.IndiscerniblesAudit (ActPII twins_preserve_pure twins_no_separation)
open OIT.PSRIndiscerniblesAudit (RoleBridge)
open OIT.StrongPSRAudit (StrongPackage strong_role_iff)

-- A semantic reason content may mention a ground and a fact as parameters.
abbrev Content := (A : Type) → Profile A → A → A → A → A → Prop

def Stable (C : Content) : Prop :=
  ∀ (A B : Type) (m : Profile A) (n : Profile B) (f : A → B),
    Base m → Cover m n f → ∀ g t x y,
      C A m g t x y ↔ C B n (f g) (f t) (f x) (f y)

def QuotientStable (C : Content) : Prop :=
  ∀ (A : Type) (m : Profile A), Base m → ∀ g t x y,
    C A m g t x y → C (Reduced m) (reduceProfile m)
      (key m g) (key m t) (key m x) (key m y)

def Sound (C : Content) : Prop :=
  ∀ (A : Type) (m : Profile A), Base m → ∀ g t x y,
    m.act x → m.act y → C A m g t x y → x ≠ y

def Separating (C : Content) : Prop :=
  ∀ (A : Type) (m : Profile A), Base m → ∀ g t x y,
    m.act x → m.act y → C A m g t x y → ¬ Kernel m x y

def Realized {A : Type} (m : Profile A) (Dn : A → A → A → Prop)
    (Gd : A → A → Prop) (C : Content) : Prop :=
  ∀ g t x y, Dn t x y → Gd g t → C A m g t x y

theorem stable_quotient (C : Content) (h : Stable C) : QuotientStable C := by
  intro A m hb g t x y hc
  exact (h A (Reduced m) m (reduceProfile m) (key m) hb
    (quotient_cover m) g t x y).mp hc

-- Only forward preservation under the canonical quotient is needed.
theorem sound_separating (C : Content) (hq : QuotientStable C)
    (hs : Sound C) : Separating C := by
  intro A m hb g t x y hx hy hc hk
  have h := quotient_cover m
  have hbase := (base_cover m (reduceProfile m) (key m) h).mp hb
  have hn := hs (Reduced m) (reduceProfile m) hbase
    (key m g) (key m t) (key m x) (key m y)
    ((h.act_iff x).mp hx) ((h.act_iff y).mp hy) (hq A m hb g t x y hc)
  exact hn ((key_eq m x y).mpr hk)

theorem separating_sound (C : Content) (h : Separating C) : Sound C := by
  intro A m hb g t x y hx hy hc he
  exact h A m hb g t x y hx hy hc (Or.inl he)

theorem exact_adequacy_boundary (C : Content) (hq : QuotientStable C) :
    Sound C ↔ Separating C :=
  ⟨sound_separating C hq, separating_sound C⟩

-- The broadest quotient-stable sound content (on act pairs over Base).
def MaxContent : Content := fun _ m _ _ x y => ¬ Kernel m x y

theorem max_stable : Stable MaxContent := by
  intro A B m n f hb h g t x y
  exact not_congr (kernel_cover m n f h x y)

theorem max_sound : Sound MaxContent :=
  separating_sound MaxContent (fun A m hb g t x y hx hy hc => hc)

theorem maximal_content (C : Content) (hq : QuotientStable C) (hs : Sound C) :
    ∀ (A : Type) (m : Profile A), Base m → ∀ g t x y,
      m.act x → m.act y → C A m g t x y → MaxContent A m g t x y :=
  sound_separating C hq hs

-- On Base, twins among acts are in the kernel. Distinct nonpure twins
-- are forbidden already by the independently stipulated PstarComp.
theorem act_twins_kernel {A : Type} (m : Profile A) (hb : Base m)
    (x y : A) (hx : m.act x) (hy : m.act y) (ht : Twin m x y) : Kernel m x y := by
  classical
  by_cases he : x = y
  · exact Or.inl he
  have hp := twins_preserve_pure m x y ⟨fun _ => hy, fun _ => hx⟩ ht
  by_cases px : PE m x
  · exact Or.inr ⟨px, hp.mp px, ht⟩
  · exact (twins_no_separation m x y ht
      (hb.1 x y hx hy px (fun py => px (hp.mpr py)) he)).elim

theorem max_iff_roles {A : Type} (m : Profile A) (hb : Base m)
    (g t x y : A) (hx : m.act x) (hy : m.act y) :
    MaxContent A m g t x y ↔ ¬ Twin m x y := by
  constructor
  · intro h ht
    exact h (act_twins_kernel m hb x y hx hy ht)
  · intro h hk
    exact h (kernel_twin m hk)

-- The existence of a uniform sound quotient-stable content for all
-- realized explanations is exactly the previous relational bridge.
-- The converse uses a maximal certificate, not a causal explanation.
theorem content_implies_bridge {A : Type} (m : Profile A) (hb : Base m)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (C : Content) (hq : QuotientStable C) (hs : Sound C)
    (hr : Realized m Dn Gd C) : RoleBridge m Dn Gd := by
  intro x y t g hx hy ht hg
  exact (max_iff_roles m hb g t x y hx hy).mp
    (maximal_content C hq hs A m hb g t x y hx hy (hr g t x y ht hg))

theorem bridge_realizes_max {A : Type} (m : Profile A) (hb : Base m)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (hs : OIT.PSRIndiscerniblesAudit.FactSound m Dn)
    (h : RoleBridge m Dn Gd) : Realized m Dn Gd MaxContent := by
  intro g t x y ht hg
  have hh := hs t x y ht
  exact (max_iff_roles m hb g t x y hh.1 hh.2.1).mpr
    (h x y t g hh.1 hh.2.1 ht hg)

theorem exact_content_PII {A : Type} (m : Profile A) (hb : Base m)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) :
    (∃ C : Content, QuotientStable C ∧ Sound C ∧ Realized m Dn Gd C) ↔ ActPII m := by
  constructor
  · rintro ⟨C, hq, hs, hr⟩
    exact (strong_role_iff m Dn Gd h).mp (content_implies_bridge m hb Dn Gd C hq hs hr)
  · intro hi
    exact ⟨MaxContent, stable_quotient MaxContent max_stable, max_sound,
      bridge_realizes_max m hb Dn Gd h.factive ((strong_role_iff m Dn Gd h).mpr hi)⟩

-- The same obstruction works for arbitrary jointly sufficient families
-- of full first-order formulas, with a common assignment of parameters.
def FamilyTrue {A J : Type} (m : Profile A) (F : J → Full) (rho : Nat → A) : Prop :=
  ∀ j, Eval m Eq rho (F j)

def FamilySound {J : Type} (F : J → Full) (i j : Nat) : Prop :=
  ∀ (A : Type) (m : Profile A) (rho : Nat → A), Base m →
    m.act (rho i) → m.act (rho j) → FamilyTrue m F rho → rho i ≠ rho j

theorem family_obstruction {A J : Type} (m : Profile A) (hb : Base m)
    (F : J → Full) (i j : Nat) (hs : FamilySound F i j) (rho : Nat → A)
    (hx : m.act (rho i)) (hy : m.act (rho j))
    (ht : Kernel m (rho i) (rho j)) :
    ¬ FamilyTrue (reduceProfile m) F (fun k => key m (rho k)) := by
  intro hF
  have h := quotient_cover m
  have hn := hs (Reduced m) (reduceProfile m) (fun k => key m (rho k))
    ((base_cover m (reduceProfile m) (key m) h).mp hb)
    ((h.act_iff (rho i)).mp hx) ((h.act_iff (rho j)).mp hy) hF
  exact hn ((key_eq m (rho i) (rho j)).mpr ht)

theorem invariant_family_separates {A J : Type} (m : Profile A) (hb : Base m)
    (F : J → Full) (i j : Nat) (hs : FamilySound F i j)
    (hi : ∀ t, InvariantOnBase (F t)) (rho : Nat → A)
    (hx : m.act (rho i)) (hy : m.act (rho j)) (hF : FamilyTrue m F rho) :
    ¬ Kernel m (rho i) (rho j) := by
  intro hk
  apply family_obstruction m hb F i j hs rho hx hy hk
  intro t
  exact (hi t A (Reduced m) m (reduceProfile m) (key m) hb (quotient_cover m) rho).mp (hF t)

-- Even without assuming invariance in advance, every sufficient true
-- family for two kernel-equivalent acts loses at least one member in the
-- quotient. This is a local test, not a claim of epistemic circularity.
theorem sufficient_family_loses_member {A J : Type} (m : Profile A) (hb : Base m)
    (F : J → Full) (i j : Nat) (hs : FamilySound F i j) (rho : Nat → A)
    (hx : m.act (rho i)) (hy : m.act (rho j)) (hk : Kernel m (rho i) (rho j))
    (hF : FamilyTrue m F rho) : ∃ t, Eval m Eq rho (F t) ∧
      ¬ Eval (reduceProfile m) Eq (fun k => key m (rho k)) (F t) := by
  classical
  by_contra hn
  apply family_obstruction m hb F i j hs rho hx hy hk
  intro t
  by_contra ht
  exact hn ⟨t, hF t, ht⟩

-- Bare numerical inequality is sufficient but not quotient-stable at
-- any kernel-equivalent distinct pair. This separates the logical test
-- from a ban on using the equality symbol in the object language.
def NumericalContent : Content := fun _ _ _ _ x y => x ≠ y

theorem numerical_sound : Sound NumericalContent :=
  fun A m hb g t x y hx hy h => h

theorem numerical_not_stable_at_twins {A : Type} (m : Profile A) (hb : Base m)
    (x y : A) (hx : m.act x) (hy : m.act y) (ht : Twin m x y) (hne : x ≠ y) :
    ¬ QuotientStable NumericalContent := by
  intro h
  exact maximal_content NumericalContent h numerical_sound A m hb x y x y hx hy hne
    (act_twins_kernel m hb x y hx hy ht)

-- Verified strong PSR countermodel cannot be furnished with the stated
-- uniform, quotient-stable deductively sufficient contents.
theorem strong_countermodel_no_adequacy :
    ¬ ∃ C : Content, QuotientStable C ∧ Sound C ∧ Realized psrModel dn gd C := by
  intro h
  exact OIT.PSRIndiscerniblesAudit.explicit_not_PII
    ((exact_content_PII psrModel OIT.PSRIndiscerniblesAudit.explicit_base dn gd
      OIT.StrongPSRAudit.explicit_strong).mp h)

end OIT.PSRAdequacyAudit

-- #print axioms OIT.PSRAdequacyAudit.stable_quotient
-- #print axioms OIT.PSRAdequacyAudit.sound_separating
-- #print axioms OIT.PSRAdequacyAudit.separating_sound
-- #print axioms OIT.PSRAdequacyAudit.exact_adequacy_boundary
-- #print axioms OIT.PSRAdequacyAudit.max_stable
-- #print axioms OIT.PSRAdequacyAudit.max_sound
-- #print axioms OIT.PSRAdequacyAudit.maximal_content
-- #print axioms OIT.PSRAdequacyAudit.act_twins_kernel
-- #print axioms OIT.PSRAdequacyAudit.max_iff_roles
-- #print axioms OIT.PSRAdequacyAudit.content_implies_bridge
-- #print axioms OIT.PSRAdequacyAudit.bridge_realizes_max
-- #print axioms OIT.PSRAdequacyAudit.exact_content_PII
-- #print axioms OIT.PSRAdequacyAudit.family_obstruction
-- #print axioms OIT.PSRAdequacyAudit.invariant_family_separates
-- #print axioms OIT.PSRAdequacyAudit.sufficient_family_loses_member
-- #print axioms OIT.PSRAdequacyAudit.numerical_sound
-- #print axioms OIT.PSRAdequacyAudit.numerical_not_stable_at_twins
-- #print axioms OIT.PSRAdequacyAudit.strong_countermodel_no_adequacy

/-! PSR stability audit: localized transfer and expanded-language objections.
The quotient is taken in the ORIGINAL core signature. Added predicates are
not assumed to descend. No claim of metaphysical necessity or circularity. -/
namespace OIT.PSRStabilityAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Base Twin Kernel Reduced key key_eq reduceProfile
  Cover quotient_cover base_cover repr repr_key key_repr)
open OIT.IndiscerniblesAudit (ActPII)
open OIT.PSRIndiscerniblesAudit (FactSound RoleBridge explicit_base explicit_not_PII)
open OIT.StrongPSRAudit (StrongPackage strong_role_iff explicit_strong)
open OIT.PSRAdequacyAudit (Content QuotientStable Sound Realized MaxContent
  NumericalContent stable_quotient max_stable max_sound bridge_realizes_max numerical_sound)

-- Transfer is required ONLY on realized explanations of kernel pairs.
def LocalTransfer {A : Type} (m : Profile A) (Dn : A → A → A → Prop)
    (Gd : A → A → Prop) (C : Content) : Prop :=
  ∀ g t x y, Dn t x y → Gd g t → Kernel m x y →
    C A m g t x y → C (Reduced m) (reduceProfile m)
      (key m g) (key m t) (key m x) (key m y)

-- Even full soundness on the reduced model is unnecessary: just exclude
-- content that purports to establish distinctness on the diagonal.
def ReducedDiagonalSound {A : Type} (m : Profile A) (C : Content) : Prop :=
  ∀ g t z : Reduced m, (reduceProfile m).act z →
    ¬ C (Reduced m) (reduceProfile m) g t z z

theorem global_implies_local {A : Type} (m : Profile A) (hb : Base m)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop) (C : Content)
    (hq : QuotientStable C) : LocalTransfer m Dn Gd C := by
  intro g t x y _ _ _ hc
  exact hq A m hb g t x y hc

theorem sound_implies_diagonal {A : Type} (m : Profile A) (hb : Base m)
    (C : Content) (hs : Sound C) : ReducedDiagonalSound m C := by
  intro g t z hz hc
  have hbase := (base_cover m (reduceProfile m) (key m) (quotient_cover m)).mp hb
  exact (hs (Reduced m) (reduceProfile m) hbase g t z z hz hz hc) rfl

theorem local_obstruction {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop) (C : Content)
    (hs : FactSound m Dn) (hr : Realized m Dn Gd C)
    (hl : LocalTransfer m Dn Gd C) (hd : ReducedDiagonalSound m C) :
    ∀ g t x y, Dn t x y → Gd g t → ¬ Kernel m x y := by
  intro g t x y ht hg hk
  have hc := hl g t x y ht hg hk (hr g t x y ht hg)
  have he := (key_eq m x y).mpr hk
  have hx := ((quotient_cover m).act_iff x).mp (hs t x y ht).1
  rw [← he] at hc
  exact hd (key m g) (key m t) (key m x) hx hc

theorem PII_implies_local {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop) (C : Content)
    (hs : FactSound m Dn) (hi : ActPII m) : LocalTransfer m Dn Gd C := by
  intro g t x y ht hg hk hc
  have hf := hs t x y ht
  have he : x = y := by
    rcases hk with he | ⟨_, _, htw⟩
    · exact he
    · exact hi x y hf.1 hf.2.1 htw
  exact (hf.2.2 he).elim

-- This exact local criterion needs neither global soundness nor globally
-- stable contents. The converse uses vacuous transfer: no collapsed fact.
theorem exact_local_PII {A : Type} (m : Profile A) (hb : Base m)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) (C : Content)
    (hr : Realized m Dn Gd C) (hd : ReducedDiagonalSound m C) :
    LocalTransfer m Dn Gd C ↔ ActPII m := by
  constructor
  · intro hl
    apply (strong_role_iff m Dn Gd h).mp
    intro x y t g hx hy ht hg htw
    exact local_obstruction m Dn Gd C h.factive hr hl hd g t x y ht hg
      (OIT.PSRAdequacyAudit.act_twins_kernel m hb x y hx hy htw)
  · exact PII_implies_local m Dn Gd C h.factive

theorem numerical_realized {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (hs : FactSound m Dn) : Realized m Dn Gd NumericalContent := by
  intro g t x y ht hg
  exact (hs t x y ht).2.2

theorem exact_existential_local {A : Type} (m : Profile A) (hb : Base m)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) :
    (∃ C : Content, Realized m Dn Gd C ∧ ReducedDiagonalSound m C ∧
      LocalTransfer m Dn Gd C) ↔ ActPII m := by
  constructor
  · rintro ⟨C, hr, hd, hl⟩
    exact (exact_local_PII m hb Dn Gd h C hr hd).mp hl
  · intro hi
    exact ⟨NumericalContent, numerical_realized m Dn Gd h.factive,
      sound_implies_diagonal m hb NumericalContent numerical_sound,
      PII_implies_local m Dn Gd NumericalContent h.factive hi⟩

theorem explicit_local_failure :
    ¬ ∃ C : Content, Realized psrModel dn gd C ∧ ReducedDiagonalSound psrModel C ∧
      LocalTransfer psrModel dn gd C := by
  intro h
  exact explicit_not_PII ((exact_existential_local psrModel explicit_base dn gd explicit_strong).mp h)

-- Alternative objection: transport facts themselves, without any content.
def ImageFacts {A : Type} (m : Profile A) (Dn : A → A → A → Prop)
    (t x y : Reduced m) : Prop :=
  ∃ f u v, Dn f u v ∧ key m f = t ∧ key m u = x ∧ key m v = y

theorem image_contains_original {A : Type} (m : Profile A)
    (Dn : A → A → A → Prop) (t x y : A) (h : Dn t x y) :
    ImageFacts m Dn (key m t) (key m x) (key m y) :=
  ⟨t, x, y, h, rfl, rfl, rfl⟩

theorem image_sound_iff_PII {A : Type} (m : Profile A) (hb : Base m)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) :
    FactSound (reduceProfile m) (ImageFacts m Dn) ↔ ActPII m := by
  constructor
  · intro hs x y hx hy htw
    classical
    by_contra hn
    obtain ⟨t, ht⟩ := h.coverage x y hx hy hn
    have hh := hs (key m t) (key m x) (key m y) (image_contains_original m Dn t x y ht)
    exact hh.2.2 ((key_eq m x y).mpr
      (OIT.PSRAdequacyAudit.act_twins_kernel m hb x y hx hy htw))
  · intro hi t x y ht
    obtain ⟨f, u, v, hf, rfl, rfl, rfl⟩ := ht
    have hh := h.factive f u v hf
    refine ⟨((quotient_cover m).act_iff u).mp hh.1,
      ((quotient_cover m).act_iff v).mp hh.2.1, ?_⟩
    intro he
    have hk := (key_eq m u v).mp he
    rcases hk with he | ⟨_, _, htw⟩
    · exact hh.2.2 he
    · exact hh.2.2 (hi u v hh.1 hh.2.1 htw)

-- No alternative fact relation on this quotient can preserve all original
-- fact incidences and remain factive, unless PII holds in the original.
def FactForward {A : Type} (m : Profile A) (Dn : A → A → A → Prop)
    (E : Reduced m → Reduced m → Reduced m → Prop) : Prop :=
  ∀ t x y, Dn t x y → E (key m t) (key m x) (key m y)

theorem exact_fact_transport {A : Type} (m : Profile A) (hb : Base m)
    (Dn : A → A → A → Prop) (Gd : A → A → Prop)
    (h : StrongPackage m Dn Gd) :
    (∃ E : Reduced m → Reduced m → Reduced m → Prop,
      FactForward m Dn E ∧ FactSound (reduceProfile m) E) ↔ ActPII m := by
  constructor
  · rintro ⟨E, hf, hs⟩
    apply (image_sound_iff_PII m hb Dn Gd h).mp
    intro t x y ht
    obtain ⟨f, u, v, hh, rfl, rfl, rfl⟩ := ht
    exact hs _ _ _ (hf f u v hh)
  · intro hi
    exact ⟨ImageFacts m Dn, image_contains_original m Dn,
      (image_sound_iff_PII m hb Dn Gd h).mpr hi⟩

theorem explicit_fact_transport_failure :
    ¬ ∃ E : Reduced psrModel → Reduced psrModel → Reduced psrModel → Prop,
      FactForward psrModel dn E ∧ FactSound (reduceProfile psrModel) E := by
  intro h
  exact explicit_not_PII ((exact_fact_transport psrModel explicit_base dn gd explicit_strong).mp h)

-- Language expansion: an arbitrary unary marker can distinguish any
-- distinct pair, but can descend to the OLD quotient iff kernel-invariant.
def MarkerInvariant {A : Type} (m : Profile A) (P : A → Prop) : Prop :=
  ∀ x y, Kernel m x y → (P x ↔ P y)

def MarkerDescends {A : Type} (m : Profile A) (P : A → Prop) : Prop :=
  ∃ Q : Reduced m → Prop, ∀ x, P x ↔ Q (key m x)

theorem marker_descends_iff {A : Type} (m : Profile A) (P : A → Prop) :
    MarkerDescends m P ↔ MarkerInvariant m P := by
  constructor
  · rintro ⟨Q, hQ⟩ x y hk
    have he := (key_eq m x y).mpr hk
    exact (hQ x).trans ((by rw [he] : Q (key m x) ↔ Q (key m y)).trans (hQ y).symm)
  · intro h
    exact ⟨fun q => P (repr m q), fun x => h x (repr m (key m x)) (repr_key m x)⟩

theorem marker_separation_iff_distinct {A : Type} (x y : A) :
    (∃ P : A → Prop, P x ∧ ¬ P y) ↔ x ≠ y := by
  constructor
  · rintro ⟨P, hx, hy⟩ he
    exact hy (he ▸ hx)
  · intro hn
    exact ⟨fun z => x = z, rfl, hn⟩

theorem separating_marker_not_descending {A : Type} (m : Profile A)
    (x y : A) (hk : Kernel m x y) (P : A → Prop) (hx : P x) (hy : ¬ P y) :
    ¬ MarkerDescends m P := by
  intro hd
  exact hy (((marker_descends_iff m P).mp hd x y hk).mp hx)

theorem explicit_marker_escape :
    ∃ P : Fin 6 → Prop, P 0 ∧ ¬ P 1 ∧ ¬ MarkerDescends psrModel P := by
  let P : Fin 6 → Prop := fun z => (0 : Fin 6) = z
  have hn : ¬ P 1 := by decide
  have hk : Kernel psrModel 0 1 :=
    Or.inr ⟨psr_pure_zero, psr_pure_one, fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
  exact ⟨P, rfl, hn, separating_marker_not_descending psrModel 0 1 hk P rfl hn⟩

end OIT.PSRStabilityAudit

-- #print axioms OIT.PSRStabilityAudit.global_implies_local
-- #print axioms OIT.PSRStabilityAudit.sound_implies_diagonal
-- #print axioms OIT.PSRStabilityAudit.local_obstruction
-- #print axioms OIT.PSRStabilityAudit.PII_implies_local
-- #print axioms OIT.PSRStabilityAudit.exact_local_PII
-- #print axioms OIT.PSRStabilityAudit.numerical_realized
-- #print axioms OIT.PSRStabilityAudit.exact_existential_local
-- #print axioms OIT.PSRStabilityAudit.explicit_local_failure
-- #print axioms OIT.PSRStabilityAudit.image_contains_original
-- #print axioms OIT.PSRStabilityAudit.image_sound_iff_PII
-- #print axioms OIT.PSRStabilityAudit.exact_fact_transport
-- #print axioms OIT.PSRStabilityAudit.explicit_fact_transport_failure
-- #print axioms OIT.PSRStabilityAudit.marker_descends_iff
-- #print axioms OIT.PSRStabilityAudit.marker_separation_iff_distinct
-- #print axioms OIT.PSRStabilityAudit.separating_marker_not_descending
-- #print axioms OIT.PSRStabilityAudit.explicit_marker_escape

/-! Conservative extension audit.
The old structure consists of Profile, Dn and Gd on the SAME domain.
New unary predicates may be admitted by an arbitrary semantic condition.
Model conservativity is the expansion property for every old Base+Strong
model. Semantic consequence conservativity below quantifies over all
semantic old properties; its converse is NOT asserted for FOL sentences only.
Unique and ActPII themselves are old first-order conditions. No claim of
syntactic definability, epistemic circularity or metaphysical truth follows
from semantic conservativity alone. -/
namespace OIT.PSRConservativeExtensionAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Base Twin Kernel)
open OIT.IndiscerniblesAudit (ActPII)
open OIT.PSRIndiscerniblesAudit (explicit_base explicit_not_PII)
open OIT.StrongPSRAudit (StrongPackage explicit_strong)
open OIT.PSRStabilityAudit (MarkerInvariant MarkerDescends marker_descends_iff
  separating_marker_not_descending)

abbrev OldProperty := (A : Type) → Profile A → (A → A → A → Prop) →
  (A → A → Prop) → Prop
abbrev Admission := (A : Type) → Profile A → (A → A → A → Prop) →
  (A → A → Prop) → (A → Prop) → Prop

def OldEntails (T : OldProperty) : Prop :=
  ∀ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
    Base m → StrongPackage m D G → T A m D G

def NewEntails (E : Admission) (T : OldProperty) : Prop :=
  ∀ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
    Base m → StrongPackage m D G → ∀ P : A → Prop, E A m D G P → T A m D G

def ModelConservative (E : Admission) : Prop :=
  ∀ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
    Base m → StrongPackage m D G → ∃ P : A → Prop, E A m D G P

def SemanticConservative (E : Admission) : Prop :=
  ∀ T : OldProperty, NewEntails E T → OldEntails T

def OldPII : OldProperty := fun _ m _ _ => ActPII m
def OldUnique : OldProperty := fun _ m _ _ => Unique m

theorem old_implies_new (E : Admission) (T : OldProperty) (h : OldEntails T) :
    NewEntails E T := by
  intro A m D G hb hs P hp
  exact h A m D G hb hs

theorem model_implies_semantic (E : Admission) (h : ModelConservative E) :
    SemanticConservative E := by
  intro T ht A m D G hb hs
  obtain ⟨P, hp⟩ := h A m D G hb hs
  exact ht A m D G hb hs P hp

-- The reverse uses an arbitrary semantic property, not necessarily a FOL sentence.
theorem semantic_implies_model (E : Admission) (h : SemanticConservative E) :
    ModelConservative E := by
  let T : OldProperty := fun A m D G => ∃ P : A → Prop, E A m D G P
  have ht : NewEntails E T := by
    intro A m D G hb hs P hp
    exact ⟨P, hp⟩
  exact h T ht

theorem exact_semantic_conservativity (E : Admission) :
    ModelConservative E ↔ SemanticConservative E :=
  ⟨model_implies_semantic E, semantic_implies_model E⟩

theorem conservative_old_boundary (E : Admission) (h : ModelConservative E)
    (T : OldProperty) : NewEntails E T ↔ OldEntails T :=
  ⟨model_implies_semantic E h T, old_implies_new E T⟩

theorem old_not_PII : ¬ OldEntails OldPII := by
  intro h
  exact explicit_not_PII (h (Fin 6) psrModel dn gd explicit_base explicit_strong)

theorem old_not_unique : ¬ OldEntails OldUnique := by
  intro h
  exact psr_not_unique (h (Fin 6) psrModel dn gd explicit_base explicit_strong)

theorem conservative_not_PII (E : Admission) (h : ModelConservative E) :
    ¬ NewEntails E OldPII := by
  intro ht
  exact old_not_PII ((conservative_old_boundary E h OldPII).mp ht)

theorem conservative_not_unique (E : Admission) (h : ModelConservative E) :
    ¬ NewEntails E OldUnique := by
  intro ht
  exact old_not_unique ((conservative_old_boundary E h OldUnique).mp ht)

-- A successful old-PII extension must exclude the explicit old countermodel.
theorem PII_extension_excludes_countermodel (E : Admission)
    (h : NewEntails E OldPII) : ¬ ∃ P : Fin 6 → Prop, E (Fin 6) psrModel dn gd P := by
  rintro ⟨P, hp⟩
  exact explicit_not_PII (h (Fin 6) psrModel dn gd explicit_base explicit_strong P hp)

theorem unique_extension_excludes_countermodel (E : Admission)
    (h : NewEntails E OldUnique) : ¬ ∃ P : Fin 6 → Prop, E (Fin 6) psrModel dn gd P := by
  rintro ⟨P, hp⟩
  exact psr_not_unique (h (Fin 6) psrModel dn gd explicit_base explicit_strong P hp)

-- An arbitrary explicitly determined interpretation on each old model
-- gives a unique marker expansion and is model-conservative. This is a
-- semantic construction; no definability claim for arbitrary F is made.
abbrev MarkerRule := (A : Type) → Profile A → (A → A → A → Prop) →
  (A → A → Prop) → A → Prop

def RuleAdmission (F : MarkerRule) : Admission :=
  fun A m D G P => ∀ x, P x ↔ F A m D G x

theorem rule_model_conservative (F : MarkerRule) : ModelConservative (RuleAdmission F) := by
  intro A m D G hb hs
  exact ⟨F A m D G, fun _ => Iff.rfl⟩

theorem rule_unique_expansion (F : MarkerRule) (A : Type) (m : Profile A)
    (D : A → A → A → Prop) (G : A → A → Prop) (P Q : A → Prop)
    (hp : RuleAdmission F A m D G P) (hq : RuleAdmission F A m D G Q) : P = Q := by
  funext x
  exact propext ((hp x).trans (hq x).symm)

-- Expanded indiscernibility is a different property from OLD PII.
def ExpandedPII {A : Type} (m : Profile A) (P : A → Prop) : Prop :=
  ∀ x y, m.act x → m.act y → Twin m x y → (P x ↔ P y) → x = y

theorem old_PII_implies_expanded {A : Type} (m : Profile A) (P : A → Prop)
    (h : ActPII m) : ExpandedPII m P := by
  intro x y hx hy ht hp
  exact h x y hx hy ht

theorem invariant_expanded_iff_old {A : Type} (m : Profile A) (hb : Base m)
    (P : A → Prop) (h : MarkerInvariant m P) : ExpandedPII m P ↔ ActPII m := by
  constructor
  · intro he x y hx hy ht
    exact he x y hx hy ht (h x y
      (OIT.PSRAdequacyAudit.act_twins_kernel m hb x y hx hy ht))
  · exact old_PII_implies_expanded m P

theorem expanded_escape_not_descending {A : Type} (m : Profile A) (hb : Base m)
    (P : A → Prop) (he : ExpandedPII m P) (hn : ¬ ActPII m) :
    ¬ MarkerDescends m P := by
  intro hd
  exact hn ((invariant_expanded_iff_old m hb P ((marker_descends_iff m P).mp hd)).mp he)

-- A concrete single marker suffices to distinguish the two acts in the
-- existing six-element countermodel. It leaves their old profiles untouched.
theorem explicit_expanded_PII : ExpandedPII psrModel (fun z => (0 : Fin 6) = z) := by
  intro x y hx hy ht hp
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hx.trans hy.symm
  · have h0 : (0 : Fin 6) = x := hx.symm
    exact False.elim ((by decide : (0 : Fin 6) ≠ 1) ((hp.mp h0).trans hy))
  · have h0 : (0 : Fin 6) = y := hy.symm
    exact False.elim ((by decide : (0 : Fin 6) ≠ 1) ((hp.mpr h0).trans hx))
  · exact hx.trans hy.symm

theorem explicit_expansion_not_old :
    ∃ P : Fin 6 → Prop, ExpandedPII psrModel P ∧ ¬ ActPII psrModel ∧
      ¬ Unique psrModel ∧ ¬ MarkerDescends psrModel P := by
  exact ⟨fun z => (0 : Fin 6) = z, explicit_expanded_PII, explicit_not_PII,
    psr_not_unique, expanded_escape_not_descending psrModel explicit_base _
      explicit_expanded_PII explicit_not_PII⟩

-- A marker defined using the old difference-fact relation and parameters
-- can distinguish acts without adding any new primitive fact to the model.
-- This is relative to the OLD FULL PSR signature, NOT to the core quotient.
def FactMarker {A : Type} (D : A → A → A → Prop) (t y : A) : A → Prop :=
  fun x => D t x y

theorem explicit_fact_marker : FactMarker dn 2 1 0 ∧ ¬ FactMarker dn 2 1 1 := by
  constructor
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · intro h
    rcases h with ⟨_, hx, _⟩ | ⟨ht, _, _⟩
    · exact (by decide : (1 : Fin 6) ≠ 0) hx
    · exact (by decide : (2 : Fin 6) ≠ 3) ht

theorem explicit_fact_marker_escape : ¬ MarkerDescends psrModel (FactMarker dn 2 1) := by
  have hk : Kernel psrModel 0 1 :=
    Or.inr ⟨psr_pure_zero, psr_pure_one, fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩⟩
  exact separating_marker_not_descending psrModel 0 1 hk (FactMarker dn 2 1)
    explicit_fact_marker.1 explicit_fact_marker.2

end OIT.PSRConservativeExtensionAudit

-- #print axioms OIT.PSRConservativeExtensionAudit.old_implies_new
-- #print axioms OIT.PSRConservativeExtensionAudit.model_implies_semantic
-- #print axioms OIT.PSRConservativeExtensionAudit.semantic_implies_model
-- #print axioms OIT.PSRConservativeExtensionAudit.exact_semantic_conservativity
-- #print axioms OIT.PSRConservativeExtensionAudit.conservative_old_boundary
-- #print axioms OIT.PSRConservativeExtensionAudit.old_not_PII
-- #print axioms OIT.PSRConservativeExtensionAudit.old_not_unique
-- #print axioms OIT.PSRConservativeExtensionAudit.conservative_not_PII
-- #print axioms OIT.PSRConservativeExtensionAudit.conservative_not_unique
-- #print axioms OIT.PSRConservativeExtensionAudit.PII_extension_excludes_countermodel
-- #print axioms OIT.PSRConservativeExtensionAudit.unique_extension_excludes_countermodel
-- #print axioms OIT.PSRConservativeExtensionAudit.rule_model_conservative
-- #print axioms OIT.PSRConservativeExtensionAudit.rule_unique_expansion
-- #print axioms OIT.PSRConservativeExtensionAudit.old_PII_implies_expanded
-- #print axioms OIT.PSRConservativeExtensionAudit.invariant_expanded_iff_old
-- #print axioms OIT.PSRConservativeExtensionAudit.expanded_escape_not_descending
-- #print axioms OIT.PSRConservativeExtensionAudit.explicit_expanded_PII
-- #print axioms OIT.PSRConservativeExtensionAudit.explicit_expansion_not_old
-- #print axioms OIT.PSRConservativeExtensionAudit.explicit_fact_marker
-- #print axioms OIT.PSRConservativeExtensionAudit.explicit_fact_marker_escape
-- #eval Lean.versionString

/-! Circularity audit.
Semantic strength and justificatory dependence are distinct. The old theory
is Base + StrongPackage; old properties are semantic metalevel predicates.
The dependency graph is a separate, explicitly supplied abstraction of a
unary support chain, not a general epistemic theory. Direct evidence is an
input, not something certified by Lean or by logical equivalence. -/
namespace OIT.PSRCircularityAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Base)
open OIT.PSRIndiscerniblesAudit (CoreBridge explicit_base)
open OIT.StrongPSRAudit (StrongPackage explicit_strong strong_core_iff)
open OIT.PSRConservativeExtensionAudit (OldProperty OldEntails OldUnique old_not_unique)

def RelativeImplies (P Q : OldProperty) : Prop :=
  ∀ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
    Base m → StrongPackage m D G → P A m D G → Q A m D G

def RelativeEquivalent (P Q : OldProperty) : Prop :=
  RelativeImplies P Q ∧ RelativeImplies Q P

def Admissible (P : OldProperty) : Prop :=
  ∃ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
    Base m ∧ StrongPackage m D G ∧ P A m D G

def NewBridge (P Q : OldProperty) : Prop :=
  RelativeImplies P Q ∧ ¬ OldEntails P

def CorePremise : OldProperty := fun _ m D G => CoreBridge m D G

theorem relative_refl (P : OldProperty) : RelativeImplies P P :=
  fun _ _ _ _ _ _ h => h

theorem relative_trans (P Q R : OldProperty) (hp : RelativeImplies P Q)
    (hq : RelativeImplies Q R) : RelativeImplies P R := by
  intro A m D G hb hs h
  exact hq A m D G hb hs (hp A m D G hb hs h)

theorem entailment_transfer (P Q : OldProperty) (h : RelativeImplies P Q)
    (hp : OldEntails P) : OldEntails Q := by
  intro A m D G hb hs
  exact h A m D G hb hs (hp A m D G hb hs)

theorem bridge_must_be_new (P Q : OldProperty) (h : RelativeImplies P Q)
    (hn : ¬ OldEntails Q) : NewBridge P Q :=
  ⟨h, fun hp => hn (entailment_transfer P Q h hp)⟩

theorem equivalent_entailment (P Q : OldProperty) (h : RelativeEquivalent P Q) :
    OldEntails P ↔ OldEntails Q :=
  ⟨entailment_transfer P Q h.1, entailment_transfer Q P h.2⟩

theorem admissibility_transfer (P Q : OldProperty) (h : RelativeImplies P Q)
    (hp : Admissible P) : Admissible Q := by
  obtain ⟨A, m, D, G, hb, hs, hp⟩ := hp
  exact ⟨A, m, D, G, hb, hs, h A m D G hb hs hp⟩

theorem equivalent_admissibility (P Q : OldProperty) (h : RelativeEquivalent P Q) :
    Admissible P ↔ Admissible Q :=
  ⟨admissibility_transfer P Q h.1, admissibility_transfer Q P h.2⟩

-- U is the weakest sufficient property in the relative entailment order.
-- This does not establish that U (or any equivalent premise) is justified.
theorem exact_bridge_equivalence (P Q : OldProperty) (h : RelativeImplies P Q) :
    RelativeEquivalent P Q ↔ RelativeImplies Q P :=
  ⟨fun he => he.2, fun hr => ⟨h, hr⟩⟩

theorem core_equivalent_unique : RelativeEquivalent CorePremise OldUnique := by
  constructor
  · intro A m D G hb hs hc
    exact (strong_core_iff m D G hs hb).mp hc
  · intro A m D G hb hs hu
    exact (strong_core_iff m D G hs hb).mpr hu

theorem core_new_bridge : NewBridge CorePremise OldUnique :=
  bridge_must_be_new CorePremise OldUnique core_equivalent_unique.1 old_not_unique

theorem core_excludes_explicit : ¬ CorePremise (Fin 6) psrModel dn gd := by
  intro hc
  exact psr_not_unique (core_equivalent_unique.1 (Fin 6) psrModel dn gd
    explicit_base explicit_strong hc)

-- Non-vacuity: a one-act model with no difference facts or grounds.
def singletonProfile : Profile Unit where
  act := fun _ => True
  diff := fun _ _ => False
  recv := fun _ _ => False

def singletonD : Unit → Unit → Unit → Prop := fun _ _ _ => False
def singletonG : Unit → Unit → Prop := fun _ _ => False

theorem singleton_base : Base singletonProfile := by
  constructor
  · intro x y hx hy hnx hny hn
    exact (hn (Subsingleton.elim x y)).elim
  · exact ⟨(), True.intro, fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h⟩

theorem singleton_strong : StrongPackage singletonProfile singletonD singletonG := by
  constructor
  · intro x y hx hy hn
    exact (hn (Subsingleton.elim x y)).elim
  · intro f x y h
    exact False.elim h
  · intro f x y h
    exact False.elim h
  · intro f x y h
    exact False.elim h
  · intro g f h
    exact False.elim h
  · intro f f' x y h h'
    exact False.elim h
  · intro f x y u v h h'
    exact False.elim h
  · intro g h f hg hh
    exact False.elim hg
  · intro g f t h h'
    exact False.elim h
  · intro g f h
    exact False.elim h
  · intro g f h
    exact False.elim h

theorem unique_admissible : Admissible OldUnique := by
  refine ⟨Unit, singletonProfile, singletonD, singletonG, singleton_base, singleton_strong, ?_⟩
  intro x y hx hy
  exact Subsingleton.elim x y

theorem core_admissible : Admissible CorePremise :=
  (equivalent_admissibility CorePremise OldUnique core_equivalent_unique).mpr unique_admissible

-- A semantic counterexample to an arbitrary sufficient bridge follows
-- immediately from a counterexample to its target.
theorem bridge_excludes_countermodel (P : OldProperty) (h : RelativeImplies P OldUnique) :
    ¬ P (Fin 6) psrModel dn gd := by
  intro hp
  exact psr_not_unique (h (Fin 6) psrModel dn gd explicit_base explicit_strong hp)

-- Distinct argument nodes may denote relatively equivalent propositions.
-- Edges point FROM a claim TO a claim invoked in its support.
inductive Node where
  | target | bridge | evidence
  deriving DecidableEq

inductive Path {N : Type} (E : N → N → Prop) : N → N → Prop where
  | one {a b : N} : E a b → Path E a b
  | step {a b c : N} : E a b → Path E b c → Path E a c

def CircularBridge (E : Node → Node → Prop) : Prop :=
  E Node.target Node.bridge ∧ Path E Node.bridge Node.target

def TargetIndependent (E : Node → Node → Prop) : Prop :=
  ¬ Path E Node.bridge Node.target

-- Direct evidence is designated independently of this proof graph.
-- A unary chain is grounded when it reaches designated direct evidence.
def Grounded (E : Node → Node → Prop) (Direct : Node → Prop) (a : Node) : Prop :=
  Direct a ∨ ∃ b, Path E a b ∧ Direct b

def LegitimateShape (E : Node → Node → Prop) (Direct : Node → Prop) : Prop :=
  E Node.target Node.bridge ∧ TargetIndependent E ∧ Grounded E Direct Node.bridge

def UnsupportedShape (E : Node → Node → Prop) (Direct : Node → Prop) : Prop :=
  E Node.target Node.bridge ∧ TargetIndependent E ∧ ¬ Grounded E Direct Node.bridge

theorem circular_not_independent (E : Node → Node → Prop) (h : CircularBridge E) :
    ¬ TargetIndependent E := fun hi => hi h.2

theorem circular_target_loop (E : Node → Node → Prop) (h : CircularBridge E) :
    Path E Node.target Node.target := Path.step h.1 h.2

theorem exact_circular_or_independent (E : Node → Node → Prop)
    (h : E Node.target Node.bridge) : CircularBridge E ∨ TargetIndependent E := by
  classical
  by_cases hp : Path E Node.bridge Node.target
  · exact Or.inl ⟨h, hp⟩
  · exact Or.inr hp

-- An equivalent bridge is used in three distinct argument shapes.
inductive GoodEdge : Node → Node → Prop where
  | useBridge : GoodEdge Node.target Node.bridge
  | useEvidence : GoodEdge Node.bridge Node.evidence

inductive BareEdge : Node → Node → Prop where
  | useBridge : BareEdge Node.target Node.bridge

inductive LoopEdge : Node → Node → Prop where
  | useBridge : LoopEdge Node.target Node.bridge
  | useTarget : LoopEdge Node.bridge Node.target

def DirectEvidence (n : Node) : Prop := n = Node.evidence

def NoEvidence (_ : Node) : Prop := False

-- A ranking establishes no path back to the target for the good graph.
def rank : Node → Nat
  | .target => 2
  | .bridge => 1
  | .evidence => 0

theorem good_edge_decreases {a b : Node} (h : GoodEdge a b) : rank b < rank a := by
  cases h <;> decide

theorem bare_edge_decreases {a b : Node} (h : BareEdge a b) : rank b < rank a := by
  cases h <;> decide

theorem path_decreases {N : Type} (E : N → N → Prop) (r : N → Nat)
    (h : ∀ a b, E a b → r b < r a) {a b : N} (p : Path E a b) : r b < r a := by
  induction p with
  | one e => exact h _ _ e
  | step e p ih => exact Nat.lt_trans ih (h _ _ e)

theorem good_independent : TargetIndependent GoodEdge := by
  intro hp
  have h := path_decreases GoodEdge rank (fun _ _ e => good_edge_decreases e) hp
  exact (by decide : ¬ rank Node.target < rank Node.bridge) h

theorem bare_independent : TargetIndependent BareEdge := by
  intro hp
  have h := path_decreases BareEdge rank (fun _ _ e => bare_edge_decreases e) hp
  exact (by decide : ¬ rank Node.target < rank Node.bridge) h

theorem good_grounded : Grounded GoodEdge DirectEvidence Node.bridge :=
  Or.inr ⟨Node.evidence, Path.one GoodEdge.useEvidence, rfl⟩

theorem bare_ungrounded : ¬ Grounded BareEdge NoEvidence Node.bridge := by
  rintro (h | ⟨b, hp, h⟩)
  · exact h
  · exact h

theorem good_legitimate_shape : LegitimateShape GoodEdge DirectEvidence :=
  ⟨GoodEdge.useBridge, good_independent, good_grounded⟩

theorem bare_unsupported_shape : UnsupportedShape BareEdge NoEvidence :=
  ⟨BareEdge.useBridge, bare_independent, bare_ungrounded⟩

theorem loop_circular_shape : CircularBridge LoopEdge :=
  ⟨LoopEdge.useBridge, Path.one LoopEdge.useTarget⟩

-- The same semantic equivalence and novelty are compatible with each
-- graph. This is a separation of formal notions, not evidence for CorePremise.
theorem same_bridge_three_shapes :
    RelativeEquivalent CorePremise OldUnique ∧ NewBridge CorePremise OldUnique ∧
      Admissible CorePremise ∧ LegitimateShape GoodEdge DirectEvidence ∧
      UnsupportedShape BareEdge NoEvidence ∧ CircularBridge LoopEdge :=
  ⟨core_equivalent_unique, core_new_bridge, core_admissible, good_legitimate_shape,
    bare_unsupported_shape, loop_circular_shape⟩

end OIT.PSRCircularityAudit

-- #print axioms OIT.PSRCircularityAudit.relative_refl
-- #print axioms OIT.PSRCircularityAudit.relative_trans
-- #print axioms OIT.PSRCircularityAudit.entailment_transfer
-- #print axioms OIT.PSRCircularityAudit.bridge_must_be_new
-- #print axioms OIT.PSRCircularityAudit.equivalent_entailment
-- #print axioms OIT.PSRCircularityAudit.admissibility_transfer
-- #print axioms OIT.PSRCircularityAudit.equivalent_admissibility
-- #print axioms OIT.PSRCircularityAudit.exact_bridge_equivalence
-- #print axioms OIT.PSRCircularityAudit.core_equivalent_unique
-- #print axioms OIT.PSRCircularityAudit.core_new_bridge
-- #print axioms OIT.PSRCircularityAudit.core_excludes_explicit
-- #print axioms OIT.PSRCircularityAudit.singleton_base
-- #print axioms OIT.PSRCircularityAudit.singleton_strong
-- #print axioms OIT.PSRCircularityAudit.unique_admissible
-- #print axioms OIT.PSRCircularityAudit.core_admissible
-- #print axioms OIT.PSRCircularityAudit.bridge_excludes_countermodel
-- #print axioms OIT.PSRCircularityAudit.circular_not_independent
-- #print axioms OIT.PSRCircularityAudit.circular_target_loop
-- #print axioms OIT.PSRCircularityAudit.exact_circular_or_independent
-- #print axioms OIT.PSRCircularityAudit.good_edge_decreases
-- #print axioms OIT.PSRCircularityAudit.bare_edge_decreases
-- #print axioms OIT.PSRCircularityAudit.path_decreases
-- #print axioms OIT.PSRCircularityAudit.good_independent
-- #print axioms OIT.PSRCircularityAudit.bare_independent
-- #print axioms OIT.PSRCircularityAudit.good_grounded
-- #print axioms OIT.PSRCircularityAudit.bare_ungrounded
-- #print axioms OIT.PSRCircularityAudit.good_legitimate_shape
-- #print axioms OIT.PSRCircularityAudit.bare_unsupported_shape
-- #print axioms OIT.PSRCircularityAudit.loop_circular_shape
-- #print axioms OIT.PSRCircularityAudit.same_bridge_three_shapes
-- #eval Lean.versionString

/-! Epistemic grounding audit.
Acyclicity, semantic strength, and independently warranted starting points
are separate. A semantic alias test is a diagnostic, not a definition of
begging the question. Derivations below have finite unary/binary support
rules; designation of trusted premises remains an external input.
Quantification over OldProperty is metatheoretic. -/
namespace OIT.PSREpistemicGroundingAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Base)
open OIT.StrongPSRAudit (StrongPackage explicit_strong)
open OIT.PSRIndiscerniblesAudit (explicit_base)
open OIT.PSRConservativeExtensionAudit (OldProperty OldEntails OldUnique old_not_unique)
open OIT.PSRCircularityAudit (RelativeImplies RelativeEquivalent Admissible
  CorePremise core_equivalent_unique Node Path GoodEdge DirectEvidence
  TargetIndependent LegitimateShape good_independent good_legitimate_shape
  relative_refl entailment_transfer)

def Joint (P Q : OldProperty) : OldProperty :=
  fun A m D G => P A m D G ∧ Q A m D G

def JointTruth (Roots : OldProperty → Prop) : OldProperty :=
  fun A m D G => ∀ P, Roots P → P A m D G

-- Every step must be sound relative to the old theory. Both subproofs of
-- a binary step must be grounded, not just one path to a designated leaf.
inductive GroundProof (Roots : OldProperty → Prop) : OldProperty → Prop where
  | leaf {P : OldProperty} : Roots P → GroundProof Roots P
  | unary {P Q : OldProperty} : GroundProof Roots P →
      RelativeImplies P Q → GroundProof Roots Q
  | binary {P Q R : OldProperty} : GroundProof Roots P → GroundProof Roots Q →
      RelativeImplies (Joint P Q) R → GroundProof Roots R

theorem ground_sound {Roots : OldProperty → Prop} {P : OldProperty}
    (h : GroundProof Roots P) : RelativeImplies (JointTruth Roots) P := by
  induction h with
  | leaf hr =>
      intro A m D G hb hs hall
      exact hall _ hr
  | unary hp hi ih =>
      intro A m D G hb hs hall
      exact hi A m D G hb hs (ih A m D G hb hs hall)
  | binary hp hq hi ihp ihq =>
      intro A m D G hb hs hall
      exact hi A m D G hb hs ⟨ihp A m D G hb hs hall, ihq A m D G hb hs hall⟩

theorem old_roots_cannot_add_consequence {Roots : OldProperty → Prop}
    {P : OldProperty} (h : GroundProof Roots P)
    (hr : ∀ Q, Roots Q → OldEntails Q) : OldEntails P := by
  intro A m D G hb hs
  exact ground_sound h A m D G hb hs (fun Q hQ => hr Q hQ A m D G hb hs)

theorem unique_requires_new_root {Roots : OldProperty → Prop}
    (h : GroundProof Roots OldUnique) : ∃ Q, Roots Q ∧ ¬ OldEntails Q := by
  classical
  by_contra hn
  apply old_not_unique
  apply old_roots_cannot_add_consequence h
  intro Q hQ
  by_contra hnot
  exact hn ⟨Q, hQ, hnot⟩

theorem unique_roots_exclude_explicit {Roots : OldProperty → Prop}
    (h : GroundProof Roots OldUnique) :
    ¬ JointTruth Roots (Fin 6) psrModel dn gd := by
  intro hr
  exact psr_not_unique (ground_sound h (Fin 6) psrModel dn gd explicit_base explicit_strong hr)

theorem explicit_countermodel_rejects_some_root {Roots : OldProperty → Prop}
    (h : GroundProof Roots OldUnique) :
    ∃ Q, Roots Q ∧ ¬ Q (Fin 6) psrModel dn gd := by
  classical
  by_contra hn
  apply unique_roots_exclude_explicit h
  intro Q hQ
  by_contra hnot
  exact hn ⟨Q, hQ, hnot⟩

-- A check for each leaf separately: it admits some old model in which
-- the target is false. This is NOT independence of their conjunction.
def CompatibleWithNegation (P T : OldProperty) : Prop :=
  Admissible (fun A m D G => P A m D G ∧ ¬ T A m D G)

theorem compatible_not_sufficient {P T : OldProperty}
    (h : CompatibleWithNegation P T) : ¬ RelativeImplies P T := by
  intro hi
  obtain ⟨A, m, D, G, hb, hs, hp, hn⟩ := h
  exact hn (hi A m D G hb hs hp)

theorem equivalent_not_compatible {P T : OldProperty}
    (h : RelativeEquivalent P T) : ¬ CompatibleWithNegation P T := by
  intro hc
  exact compatible_not_sufficient hc h.1

theorem jointly_compatible_blocks_ground_proof {Roots : OldProperty → Prop}
    {T : OldProperty} (hc : CompatibleWithNegation (JointTruth Roots) T) :
    ¬ GroundProof Roots T := by
  intro h
  exact compatible_not_sufficient hc (ground_sound h)

theorem unique_joint_roots_not_compatible {Roots : OldProperty → Prop}
    (h : GroundProof Roots OldUnique) :
    ¬ CompatibleWithNegation (JointTruth Roots) OldUnique :=
  fun hc => jointly_compatible_blocks_ground_proof hc h

-- An acyclic, apparently grounded support graph can have a terminal
-- claim that is just an alias of the target. This does not decide whether
-- that terminal claim in fact has independent evidence outside the graph.
def AliasLabel : Node → OldProperty
  | .target => OldUnique
  | .bridge => CorePremise
  | .evidence => OldUnique

def EdgeSound (E : Node → Node → Prop) (L : Node → OldProperty) : Prop :=
  ∀ a b, E a b → RelativeImplies (L b) (L a)

def AliasRoot (E : Node → Node → Prop) (Direct : Node → Prop)
    (L : Node → OldProperty) : Prop :=
  ∃ n, Direct n ∧ Path E Node.bridge n ∧ RelativeEquivalent (L n) (L Node.target)

theorem alias_edges_sound : EdgeSound GoodEdge AliasLabel := by
  intro a b h
  cases h with
  | useBridge => exact core_equivalent_unique.1
  | useEvidence => exact core_equivalent_unique.2

theorem alias_root_exists : AliasRoot GoodEdge DirectEvidence AliasLabel := by
  exact ⟨Node.evidence, rfl, Path.one GoodEdge.useEvidence,
    relative_refl OldUnique, relative_refl OldUnique⟩

theorem acyclic_shape_hides_alias :
    LegitimateShape GoodEdge DirectEvidence ∧ EdgeSound GoodEdge AliasLabel ∧
      AliasRoot GoodEdge DirectEvidence AliasLabel :=
  ⟨good_legitimate_shape, alias_edges_sound, alias_root_exists⟩

theorem alias_root_rejects_explicit :
    ¬ AliasLabel Node.evidence (Fin 6) psrModel dn gd := psr_not_unique

-- Same semantic evidence, same proof, different externally designated
-- roots. Formal derivability is conditional on the designation.
def AliasOnly (P : OldProperty) : Prop := P = OldUnique

def OldOnly (P : OldProperty) : Prop := OldEntails P

theorem alias_ground_proof : GroundProof AliasOnly OldUnique :=
  GroundProof.unary
    (GroundProof.unary (GroundProof.leaf (show AliasOnly OldUnique from rfl))
      core_equivalent_unique.2) core_equivalent_unique.1

theorem old_only_no_unique_proof : ¬ GroundProof OldOnly OldUnique := by
  intro h
  exact old_not_unique (old_roots_cannot_add_consequence h (fun _ hp => hp))

theorem same_target_different_root_designation :
    GroundProof AliasOnly OldUnique ∧ ¬ GroundProof OldOnly OldUnique :=
  ⟨alias_ground_proof, old_only_no_unique_proof⟩

-- Generic propositional example (not an additional metaphysical model).
-- Each leaf alone admits a counterexample to T, but the pair entails T.
def ToyLeft (w : Bool × Bool) : Prop := w.1 = true

def ToyRight (w : Bool × Bool) : Prop := w.2 = true

def ToyTarget (w : Bool × Bool) : Prop := ToyLeft w ∧ ToyRight w

theorem toy_left_compatible : ∃ w, ToyLeft w ∧ ¬ ToyTarget w := by
  exact ⟨(true, false), rfl, fun h => Bool.noConfusion h.2⟩

theorem toy_right_compatible : ∃ w, ToyRight w ∧ ¬ ToyTarget w := by
  exact ⟨(false, true), rfl, fun h => Bool.noConfusion h.1⟩

theorem toy_joint_sufficient : ∀ w, ToyLeft w → ToyRight w → ToyTarget w :=
  fun _ hl hr => ⟨hl, hr⟩

theorem toy_individually_not_sufficient :
    (¬ ∀ w, ToyLeft w → ToyTarget w) ∧ (¬ ∀ w, ToyRight w → ToyTarget w) := by
  constructor
  · intro h
    obtain ⟨w, hl, hn⟩ := toy_left_compatible
    exact hn (h w hl)
  · intro h
    obtain ⟨w, hr, hn⟩ := toy_right_compatible
    exact hn (h w hr)

theorem toy_joint_nonvacuous : ∃ w, ToyTarget w := ⟨(true, true), rfl, rfl⟩

end OIT.PSREpistemicGroundingAudit

-- #print axioms OIT.PSREpistemicGroundingAudit.ground_sound
-- #print axioms OIT.PSREpistemicGroundingAudit.old_roots_cannot_add_consequence
-- #print axioms OIT.PSREpistemicGroundingAudit.unique_requires_new_root
-- #print axioms OIT.PSREpistemicGroundingAudit.unique_roots_exclude_explicit
-- #print axioms OIT.PSREpistemicGroundingAudit.explicit_countermodel_rejects_some_root
-- #print axioms OIT.PSREpistemicGroundingAudit.compatible_not_sufficient
-- #print axioms OIT.PSREpistemicGroundingAudit.equivalent_not_compatible
-- #print axioms OIT.PSREpistemicGroundingAudit.jointly_compatible_blocks_ground_proof
-- #print axioms OIT.PSREpistemicGroundingAudit.unique_joint_roots_not_compatible
-- #print axioms OIT.PSREpistemicGroundingAudit.alias_edges_sound
-- #print axioms OIT.PSREpistemicGroundingAudit.alias_root_exists
-- #print axioms OIT.PSREpistemicGroundingAudit.acyclic_shape_hides_alias
-- #print axioms OIT.PSREpistemicGroundingAudit.alias_root_rejects_explicit
-- #print axioms OIT.PSREpistemicGroundingAudit.alias_ground_proof
-- #print axioms OIT.PSREpistemicGroundingAudit.old_only_no_unique_proof
-- #print axioms OIT.PSREpistemicGroundingAudit.same_target_different_root_designation
-- #print axioms OIT.PSREpistemicGroundingAudit.toy_left_compatible
-- #print axioms OIT.PSREpistemicGroundingAudit.toy_right_compatible
-- #print axioms OIT.PSREpistemicGroundingAudit.toy_joint_sufficient
-- #print axioms OIT.PSREpistemicGroundingAudit.toy_individually_not_sufficient
-- #print axioms OIT.PSREpistemicGroundingAudit.toy_joint_nonvacuous
-- #eval Lean.versionString

/-! Minimal premise audit. Finite indexed premise families, relative to the
same old PSR base. Minimality means inclusion-minimal, not least logical
strength or epistemic warrant. OldProperty is a metatheoretic semantic
predicate, not a quantifier in the object language. -/
namespace OIT.PSRMinimalPremiseAudit
open OIT.GeneralIndividuationAudit
open OIT.PSRConservativeExtensionAudit (OldProperty OldEntails OldUnique old_not_unique)
open OIT.PSRCircularityAudit (RelativeImplies RelativeEquivalent Admissible
  CorePremise relative_refl relative_trans core_equivalent_unique unique_admissible
  bridge_excludes_countermodel singletonProfile singletonD singletonG singleton_base singleton_strong)
open OIT.PSRIndiscerniblesAudit (explicit_base)
open OIT.StrongPSRAudit (StrongPackage explicit_strong)
open OIT.FormulaBoundaryAudit (Base)

def Holds {I : Type} (L : I → OldProperty) (s : Finset I) : OldProperty :=
  fun A m D G => ∀ i ∈ s, L i A m D G

def Sufficient {I : Type} (L : I → OldProperty) (s : Finset I) (T : OldProperty) : Prop :=
  RelativeImplies (Holds L s) T

def Minimal {I : Type} (L : I → OldProperty) (s : Finset I) (T : OldProperty) : Prop :=
  Sufficient L s T ∧ ∀ t : Finset I, t ⊆ s → t ≠ s → ¬ Sufficient L t T

def Essential {I : Type} (L : I → OldProperty) (s : Finset I) (T : OldProperty) : Prop :=
  ∀ [DecidableEq I], ∀ i ∈ s, ¬ Sufficient L (s.erase i) T

theorem holds_subset {I : Type} (L : I → OldProperty) {s t : Finset I}
    (h : t ⊆ s) : RelativeImplies (Holds L s) (Holds L t) := by
  intro A m D G hb hs hall i hi
  exact hall i (h hi)

theorem sufficient_mono {I : Type} (L : I → OldProperty) {s t : Finset I}
    {T : OldProperty} (h : t ⊆ s) (ht : Sufficient L t T) : Sufficient L s T :=
  relative_trans _ _ _ (holds_subset L h) ht

theorem empty_iff_old {I : Type} (L : I → OldProperty) (T : OldProperty) :
    Sufficient L ∅ T ↔ OldEntails T := by
  constructor
  · intro h A m D G hb hs
    exact h A m D G hb hs (by simp [Holds])
  · intro h A m D G hb hs _
    exact h A m D G hb hs

theorem minimal_implies_essential {I : Type} (L : I → OldProperty) (s : Finset I)
    (T : OldProperty) (h : Minimal L s T) : Essential L s T := by
  intro inst i hi
  apply h.2 (s.erase i) (Finset.erase_subset i s)
  intro he
  have hm : i ∈ s.erase i := by
    rw [he]
    exact hi
  simpa using hm

theorem essential_implies_minimal {I : Type} (L : I → OldProperty) (s : Finset I)
    (T : OldProperty) (hs : Sufficient L s T) (he : Essential L s T) : Minimal L s T := by
  classical
  refine ⟨hs, ?_⟩
  intro t ht hne hts
  have hex : ∃ i ∈ s, i ∉ t := by
    by_contra hn
    apply hne
    ext i
    constructor
    · exact fun hi => ht hi
    · intro hi
      by_contra hnot
      exact hn ⟨i, hi, hnot⟩
  obtain ⟨i, hi, hni⟩ := hex
  have hsub : t ⊆ s.erase i := by
    intro j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_, ht hj⟩
    intro hji
    exact hni (hji ▸ hj)
  exact he i hi (sufficient_mono L hsub hts)

theorem exact_minimal {I : Type} (L : I → OldProperty) (s : Finset I)
    (T : OldProperty) : Minimal L s T ↔ Sufficient L s T ∧ Essential L s T :=
  ⟨fun h => ⟨h.1, minimal_implies_essential L s T h⟩,
    fun h => essential_implies_minimal L s T h.1 h.2⟩

-- Minimize cardinality among sufficient subsets of a given finite family.
-- This implies inclusion-minimality; not every inclusion-minimal family
-- necessarily has minimum cardinality.
theorem exists_minimal_subset {I : Type} (L : I → OldProperty) (s : Finset I)
    (T : OldProperty) (hs : Sufficient L s T) :
    ∃ t : Finset I, t ⊆ s ∧ Minimal L t T := by
  classical
  let P : Nat → Prop := fun n => ∃ t : Finset I, t ⊆ s ∧ Sufficient L t T ∧ t.card = n
  have hex : ∃ n, P n := ⟨s.card, s, fun _ h => h, hs, rfl⟩
  obtain ⟨t, hts, ht, hc⟩ := Nat.find_spec hex
  refine ⟨t, hts, ht, ?_⟩
  intro u hut hne hu
  have hP : P u.card := ⟨u, fun i hi => hts (hut hi), hu, rfl⟩
  have hle : Nat.find hex ≤ u.card := Nat.find_min' hex hP
  have hcard : t.card ≤ u.card := by
    calc
      t.card = Nat.find hex := hc
      _ ≤ u.card := hle
  exact hne (Finset.eq_of_subset_of_card_le hut hcard)

theorem minimal_unique_nonempty {I : Type} (L : I → OldProperty) (s : Finset I)
    (h : Minimal L s OldUnique) : s ≠ ∅ := by
  intro he
  subst s
  exact old_not_unique ((empty_iff_old L OldUnique).mp h.1)

-- For each essential premise there is a countermodel to the target after
-- removal, in which that very premise is false. No claim of epistemic warrant.
theorem essential_countermodel {I : Type} [DecidableEq I] (L : I → OldProperty)
    (s : Finset I) (T : OldProperty) (hs : Sufficient L s T)
    (i : I) (hi : i ∈ s) (he : ¬ Sufficient L (s.erase i) T) :
    ∃ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
      Base m ∧ StrongPackage m D G ∧ Holds L (s.erase i) A m D G ∧
        ¬ L i A m D G ∧ ¬ T A m D G := by
  classical
  by_contra hn
  apply he
  intro A m D G hb hstrong hrest
  by_contra hnot
  have hni : ¬ L i A m D G := by
    intro hp
    apply hnot
    apply hs A m D G hb hstrong
    intro j hj
    by_cases hji : j = i
    · subst j
      exact hp
    · exact hrest j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  exact hn ⟨A, m, D, G, hb, hstrong, hrest, hni, hnot⟩

theorem minimal_each_has_countermodel {I : Type} [DecidableEq I] (L : I → OldProperty)
    (s : Finset I) (T : OldProperty) (hm : Minimal L s T) (i : I) (hi : i ∈ s) :
    ∃ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
      Base m ∧ StrongPackage m D G ∧ Holds L (s.erase i) A m D G ∧
        ¬ L i A m D G ∧ ¬ T A m D G :=
  essential_countermodel L s T hm.1 i hi (minimal_implies_essential L s T hm i hi)

theorem sufficient_unique_excludes_explicit {I : Type} (L : I → OldProperty)
    (s : Finset I) (h : Sufficient L s OldUnique) :
    ¬ Holds L s (Fin 6) psrModel dn gd :=
  bridge_excludes_countermodel _ h

theorem sufficient_unique_rejects_member {I : Type} (L : I → OldProperty)
    (s : Finset I) (h : Sufficient L s OldUnique) :
    ∃ i ∈ s, ¬ L i (Fin 6) psrModel dn gd := by
  classical
  by_contra hn
  apply sufficient_unique_excludes_explicit L s h
  intro i hi
  by_contra hni
  exact hn ⟨i, hi, hni⟩

theorem minimal_unique_requires_new_member {I : Type} (L : I → OldProperty)
    (s : Finset I) (h : Minimal L s OldUnique) : ∃ i ∈ s, ¬ OldEntails (L i) := by
  obtain ⟨i, hi, hn⟩ := sufficient_unique_rejects_member L s h.1
  exact ⟨i, hi, fun he => hn (he (Fin 6) psrModel dn gd explicit_base explicit_strong)⟩

-- A premise implied by the remaining premises is redundant.
theorem entailed_member_redundant {I : Type} [DecidableEq I] (L : I → OldProperty)
    (s : Finset I) (T : OldProperty) (i : I) (hs : Sufficient L s T)
    (hr : RelativeImplies (Holds L (s.erase i)) (L i)) : Sufficient L (s.erase i) T := by
  intro A m D G hb hstrong hrest
  apply hs A m D G hb hstrong
  intro j hj
  by_cases hji : j = i
  · subst j
    exact hr A m D G hb hstrong hrest
  · exact hrest j (Finset.mem_erase.mpr ⟨hji, hj⟩)

theorem old_member_redundant {I : Type} [DecidableEq I] (L : I → OldProperty)
    (s : Finset I) (T : OldProperty) (i : I) (hs : Sufficient L s T)
    (ho : OldEntails (L i)) : Sufficient L (s.erase i) T :=
  entailed_member_redundant L s T i hs (fun A m D G hb hstrong _ => ho A m D G hb hstrong)

theorem minimal_all_members_new {I : Type} (L : I → OldProperty) (s : Finset I)
    (T : OldProperty) (h : Minimal L s T) : ∀ i ∈ s, ¬ OldEntails (L i) := by
  classical
  intro i hi ho
  exact minimal_implies_essential L s T h i hi (old_member_redundant L s T i h.1 ho)

-- Weakest means every admissible sufficient candidate entails this bridge.
def Weakest (Allowed : OldProperty → Prop) (T B : OldProperty) : Prop :=
  Allowed B ∧ RelativeImplies B T ∧ ∀ P, Allowed P → RelativeImplies P T → RelativeImplies P B

def AllAllowed (_ : OldProperty) : Prop := True

theorem target_weakest (T : OldProperty) : Weakest AllAllowed T T :=
  ⟨True.intro, relative_refl T, fun _ _ h => h⟩

theorem weakest_equivalent_if_target_allowed {Allowed : OldProperty → Prop}
    {T B : OldProperty} (hT : Allowed T) (h : Weakest Allowed T B) : RelativeEquivalent B T :=
  ⟨h.2.1, h.2.2 T hT (relative_refl T)⟩

theorem equivalent_is_weakest {Allowed : OldProperty → Prop} {T B : OldProperty}
    (hB : Allowed B) (h : RelativeEquivalent B T) : Weakest Allowed T B :=
  ⟨hB, h.1, fun P _ hp => relative_trans P T B hp h.2⟩

theorem exact_unrestricted_weakest (T B : OldProperty) :
    Weakest AllAllowed T B ↔ RelativeEquivalent B T :=
  ⟨weakest_equivalent_if_target_allowed True.intro, equivalent_is_weakest True.intro⟩

theorem weakest_unique_up_to_equivalence {Allowed : OldProperty → Prop}
    {T B C : OldProperty} (hb : Weakest Allowed T B) (hc : Weakest Allowed T C) :
    RelativeEquivalent B C :=
  ⟨hc.2.2 B hb.1 hb.2.1, hb.2.2 C hc.1 hc.2.1⟩

theorem core_is_weakest : Weakest AllAllowed OldUnique CorePremise :=
  equivalent_is_weakest True.intro core_equivalent_unique

theorem no_inequivalent_unrestricted_weakest :
    ¬ ∃ B, Weakest AllAllowed OldUnique B ∧ ¬ RelativeEquivalent B OldUnique := by
  rintro ⟨B, h, hn⟩
  exact hn ((exact_unrestricted_weakest OldUnique B).mp h)

-- An independent example: restricting the allowed candidates can make a
-- strictly stronger property weakest, or leave no weakest property at all.
-- Use a general world space, rather than changing the PSR model class.
def ToyImpl (P Q : Nat → Prop) : Prop := ∀ w, P w → Q w

def ToyTarget (w : Nat) : Prop := w = 1 ∨ w = 2

def ToyLeft (w : Nat) : Prop := w = 1

def ToyRight (w : Nat) : Prop := w = 2

def ToyWeakest (Allowed : (Nat → Prop) → Prop) (B : Nat → Prop) : Prop :=
  Allowed B ∧ ToyImpl B ToyTarget ∧ ∀ P, Allowed P → ToyImpl P ToyTarget → ToyImpl P B

theorem restricted_singleton_strict_weakest :
    ToyWeakest (fun P => P = ToyLeft) ToyLeft ∧ ¬ ToyImpl ToyTarget ToyLeft := by
  constructor
  · refine ⟨rfl, fun _ h => Or.inl h, ?_⟩
    intro P hp _ w hw
    subst P
    exact hw
  · intro h
    have he : (2 : Nat) = 1 := h 2 (Or.inr rfl)
    omega

theorem restricted_two_no_weakest :
    ¬ ∃ B, ToyWeakest (fun P => P = ToyLeft ∨ P = ToyRight) B := by
  rintro ⟨B, hb, _, hw⟩
  rcases hb with he | he
  · subst B
    have h : (2 : Nat) = 1 := hw ToyRight (Or.inr rfl) (fun _ h => Or.inr h) 2 rfl
    omega
  · subst B
    have h : (1 : Nat) = 2 := hw ToyLeft (Or.inl rfl) (fun _ h => Or.inl h) 1 rfl
    omega

end OIT.PSRMinimalPremiseAudit

-- #print axioms OIT.PSRMinimalPremiseAudit.holds_subset
-- #print axioms OIT.PSRMinimalPremiseAudit.sufficient_mono
-- #print axioms OIT.PSRMinimalPremiseAudit.empty_iff_old
-- #print axioms OIT.PSRMinimalPremiseAudit.minimal_implies_essential
-- #print axioms OIT.PSRMinimalPremiseAudit.essential_implies_minimal
-- #print axioms OIT.PSRMinimalPremiseAudit.exact_minimal
-- #print axioms OIT.PSRMinimalPremiseAudit.exists_minimal_subset
-- #print axioms OIT.PSRMinimalPremiseAudit.minimal_unique_nonempty
-- #print axioms OIT.PSRMinimalPremiseAudit.essential_countermodel
-- #print axioms OIT.PSRMinimalPremiseAudit.minimal_each_has_countermodel
-- #print axioms OIT.PSRMinimalPremiseAudit.sufficient_unique_excludes_explicit
-- #print axioms OIT.PSRMinimalPremiseAudit.sufficient_unique_rejects_member
-- #print axioms OIT.PSRMinimalPremiseAudit.minimal_unique_requires_new_member
-- #print axioms OIT.PSRMinimalPremiseAudit.entailed_member_redundant
-- #print axioms OIT.PSRMinimalPremiseAudit.old_member_redundant
-- #print axioms OIT.PSRMinimalPremiseAudit.minimal_all_members_new
-- #print axioms OIT.PSRMinimalPremiseAudit.target_weakest
-- #print axioms OIT.PSRMinimalPremiseAudit.weakest_equivalent_if_target_allowed
-- #print axioms OIT.PSRMinimalPremiseAudit.equivalent_is_weakest
-- #print axioms OIT.PSRMinimalPremiseAudit.exact_unrestricted_weakest
-- #print axioms OIT.PSRMinimalPremiseAudit.weakest_unique_up_to_equivalence
-- #print axioms OIT.PSRMinimalPremiseAudit.core_is_weakest
-- #print axioms OIT.PSRMinimalPremiseAudit.no_inequivalent_unrestricted_weakest
-- #print axioms OIT.PSRMinimalPremiseAudit.restricted_singleton_strict_weakest
-- #print axioms OIT.PSRMinimalPremiseAudit.restricted_two_no_weakest
-- #eval Lean.versionString

/-! Bridge incomparability audit.
The bridges below are semantic properties of the existing Base + StrongPackage
models. The two concrete alternatives are deliberately synthetic first-order
strengthenings of uniqueness, not rival historical Thomistic arguments.
Admissibility means satisfiability relative to the base, not epistemic warrant.
-/
namespace OIT.PSRBridgeIncomparabilityAudit
open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Base)
open OIT.StrongPSRAudit (StrongPackage)
open OIT.PSRConservativeExtensionAudit (OldProperty OldEntails OldUnique old_not_unique)
open OIT.PSRCircularityAudit (RelativeImplies RelativeEquivalent Admissible NewBridge
  relative_refl relative_trans bridge_must_be_new admissibility_transfer
  singletonProfile singletonD singletonG singleton_base singleton_strong)
open OIT.PSRMinimalPremiseAudit (Weakest)

def Both (P Q : OldProperty) : OldProperty :=
  fun A m D G => P A m D G ∧ Q A m D G

def Either (P Q : OldProperty) : OldProperty :=
  fun A m D G => P A m D G ∨ Q A m D G

def Neg (P : OldProperty) : OldProperty := fun A m D G => ¬ P A m D G

def Incomparable (P Q : OldProperty) : Prop :=
  ¬ RelativeImplies P Q ∧ ¬ RelativeImplies Q P

def StrictlyStronger (P Q : OldProperty) : Prop :=
  RelativeImplies P Q ∧ ¬ RelativeImplies Q P

theorem failure_iff_witness (P Q : OldProperty) :
    (¬ RelativeImplies P Q) ↔ Admissible (Both P (Neg Q)) := by
  classical
  constructor
  · intro hn
    by_contra hw
    apply hn
    intro A m D G hb hs hp
    by_contra hq
    exact hw ⟨A, m, D, G, hb, hs, hp, hq⟩
  · rintro ⟨A, m, D, G, hb, hs, hp, hn⟩ hi
    exact hn (hi A m D G hb hs hp)

theorem incomparable_iff_witnesses (P Q : OldProperty) :
    Incomparable P Q ↔ Admissible (Both P (Neg Q)) ∧ Admissible (Both Q (Neg P)) :=
  ⟨fun h => ⟨(failure_iff_witness P Q).mp h.1, (failure_iff_witness Q P).mp h.2⟩,
   fun h => ⟨(failure_iff_witness P Q).mpr h.1, (failure_iff_witness Q P).mpr h.2⟩⟩

theorem incomparable_admissible (P Q : OldProperty) (h : Incomparable P Q) :
    Admissible P ∧ Admissible Q := by
  obtain ⟨hP, hQ⟩ := (incomparable_iff_witnesses P Q).mp h
  exact ⟨admissibility_transfer _ _ (fun _ _ _ _ _ _ h => h.1) hP,
    admissibility_transfer _ _ (fun _ _ _ _ _ _ h => h.1) hQ⟩

theorem either_left (P Q : OldProperty) : RelativeImplies P (Either P Q) :=
  fun _ _ _ _ _ _ h => Or.inl h

theorem either_right (P Q : OldProperty) : RelativeImplies Q (Either P Q) :=
  fun _ _ _ _ _ _ h => Or.inr h

theorem either_least_common_weakening (P Q T : OldProperty) :
    RelativeImplies (Either P Q) T ↔ RelativeImplies P T ∧ RelativeImplies Q T := by
  constructor
  · intro h
    exact ⟨relative_trans _ _ _ (either_left P Q) h,
      relative_trans _ _ _ (either_right P Q) h⟩
  · rintro ⟨hp, hq⟩ A m D G hb hs (h | h)
    · exact hp A m D G hb hs h
    · exact hq A m D G hb hs h

theorem either_strictly_weaker (P Q : OldProperty) (h : Incomparable P Q) :
    StrictlyStronger P (Either P Q) ∧ StrictlyStronger Q (Either P Q) := by
  exact ⟨⟨either_left P Q, fun he => h.2 (relative_trans _ _ _ (either_right P Q) he)⟩,
    ⟨either_right P Q, fun he => h.1 (relative_trans _ _ _ (either_left P Q) he)⟩⟩

theorem incomparable_sufficient_strict (P Q T : OldProperty)
    (hp : RelativeImplies P T) (hq : RelativeImplies Q T) (h : Incomparable P Q) :
    StrictlyStronger P T ∧ StrictlyStronger Q T :=
  ⟨⟨hp, fun ht => h.2 (relative_trans _ _ _ hq ht)⟩,
    ⟨hq, fun ht => h.1 (relative_trans _ _ _ hp ht)⟩⟩

theorem both_greatest_common_strengthening (P Q T : OldProperty) :
    RelativeImplies T (Both P Q) ↔ RelativeImplies T P ∧ RelativeImplies T Q := by
  constructor
  · intro h
    exact ⟨fun A m D G hb hs ht => (h A m D G hb hs ht).1,
      fun A m D G hb hs ht => (h A m D G hb hs ht).2⟩
  · rintro ⟨hp, hq⟩ A m D G hb hs ht
    exact ⟨hp A m D G hb hs ht, hq A m D G hb hs ht⟩

theorem incompatible_no_admissible_common_strengthening (P Q R : OldProperty)
    (hn : ¬ Admissible (Both P Q)) (hp : RelativeImplies R P)
    (hq : RelativeImplies R Q) : ¬ Admissible R := by
  intro hr
  exact hn (admissibility_transfer _ _ ((both_greatest_common_strengthening P Q R).mpr ⟨hp, hq⟩) hr)

theorem only_two_no_weakest (P Q T : OldProperty) (hp : RelativeImplies P T)
    (hq : RelativeImplies Q T) (hi : Incomparable P Q) :
    ¬ ∃ B, Weakest (fun R => R = P ∨ R = Q) T B := by
  rintro ⟨B, hb, _, hw⟩
  rcases hb with he | he
  · subst B
    exact hi.2 (hw Q (Or.inr rfl) hq)
  · subst B
    exact hi.1 (hw P (Or.inl rfl) hp)

theorem add_disjunction_weakest (P Q T : OldProperty) (hp : RelativeImplies P T)
    (hq : RelativeImplies Q T) :
    Weakest (fun R => R = P ∨ R = Q ∨ R = Either P Q) T (Either P Q) := by
  refine ⟨Or.inr (Or.inr rfl), (either_least_common_weakening P Q T).mpr ⟨hp, hq⟩, ?_⟩
  intro R hr _
  rcases hr with he | he | he
  · subst R
    exact either_left P Q
  · subst R
    exact either_right P Q
  · subst R
    exact relative_refl _

-- Concrete models: one designated act, with any number of non-act objects.
-- Empty difference/reception and fact/ground relations are allowed because
-- the strong package demands facts only for pairs of distinct acts.
def pointProfile {A : Type} (a : A) : Profile A where
  act := fun x => x = a
  diff := fun _ _ => False
  recv := fun _ _ => False

def emptyD (A : Type) : A → A → A → Prop := fun _ _ _ => False
def emptyG (A : Type) : A → A → Prop := fun _ _ => False

theorem point_base {A : Type} (a : A) : Base (pointProfile a) := by
  constructor
  · intro x y hx hy _ _ hn
    change x = a at hx
    change y = a at hy
    exact (hn (hx.trans hy.symm)).elim
  · exact ⟨a, rfl, fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h⟩

theorem point_strong {A : Type} (a : A) : StrongPackage (pointProfile a) (emptyD A) (emptyG A) := by
  constructor
  · intro x y hx hy hn
    change x = a at hx
    change y = a at hy
    exact (hn (hx.trans hy.symm)).elim
  · intro f x y h
    exact False.elim h
  · intro f x y h
    exact False.elim h
  · intro f x y h
    exact False.elim h
  · intro g f h
    exact False.elim h
  · intro f f' x y h h'
    exact False.elim h
  · intro f x y u v h h'
    exact False.elim h
  · intro g h f hg hh
    exact False.elim hg
  · intro g f t h h'
    exact False.elim h
  · intro g f h
    exact False.elim h
  · intro g f h
    exact False.elim h

theorem point_unique {A : Type} (a : A) : Unique (pointProfile a) := by
  intro x y hx hy
  have hxa : x = a := hx.1
  have hya : y = a := hy.1
  exact hxa.trans hya.symm

-- These are first-order semantic conditions, using the existing act predicate.
def AllActs : OldProperty := fun _ m _ _ => ∀ x, m.act x

def BridgeAll : OldProperty := Both OldUnique AllActs

def BridgeNotAll : OldProperty := Both OldUnique (Neg AllActs)

theorem all_sufficient : RelativeImplies BridgeAll OldUnique :=
  fun _ _ _ _ _ _ h => h.1

theorem not_all_sufficient : RelativeImplies BridgeNotAll OldUnique :=
  fun _ _ _ _ _ _ h => h.1

theorem all_witness : Admissible (Both BridgeAll (Neg BridgeNotAll)) := by
  refine ⟨Unit, singletonProfile, singletonD, singletonG, singleton_base, singleton_strong, ?_⟩
  have hu : Unique singletonProfile := fun x y _ _ => Subsingleton.elim x y
  have ha : AllActs Unit singletonProfile singletonD singletonG := fun _ => True.intro
  exact ⟨⟨hu, ha⟩, fun h => h.2 ha⟩

theorem not_all_witness : Admissible (Both BridgeNotAll (Neg BridgeAll)) := by
  refine ⟨Bool, pointProfile false, emptyD Bool, emptyG Bool, point_base false, point_strong false, ?_⟩
  have hu : Unique (pointProfile false) := point_unique false
  have hn : ¬ AllActs Bool (pointProfile false) (emptyD Bool) (emptyG Bool) := by
    intro h
    have he : true = false := h true
    cases he
  exact ⟨⟨hu, hn⟩, fun h => hn h.2⟩

theorem concrete_incomparable : Incomparable BridgeAll BridgeNotAll :=
  (incomparable_iff_witnesses _ _).mpr ⟨all_witness, not_all_witness⟩

theorem concrete_admissible : Admissible BridgeAll ∧ Admissible BridgeNotAll :=
  incomparable_admissible _ _ concrete_incomparable

theorem concrete_strict : StrictlyStronger BridgeAll OldUnique ∧
    StrictlyStronger BridgeNotAll OldUnique :=
  incomparable_sufficient_strict _ _ _ all_sufficient not_all_sufficient concrete_incomparable

theorem concrete_new_bridges : NewBridge BridgeAll OldUnique ∧ NewBridge BridgeNotAll OldUnique :=
  ⟨bridge_must_be_new _ _ all_sufficient old_not_unique,
   bridge_must_be_new _ _ not_all_sufficient old_not_unique⟩

theorem concrete_no_joint_model : ¬ Admissible (Both BridgeAll BridgeNotAll) := by
  rintro ⟨A, m, D, G, hb, hs, hp, hq⟩
  exact hq.2 hp.2

theorem concrete_disjunction_equivalent : RelativeEquivalent (Either BridgeAll BridgeNotAll) OldUnique := by
  classical
  refine ⟨(either_least_common_weakening _ _ _).mpr ⟨all_sufficient, not_all_sufficient⟩, ?_⟩
  intro A m D G hb hs hu
  by_cases ha : AllActs A m D G
  · exact Or.inl ⟨hu, ha⟩
  · exact Or.inr ⟨hu, ha⟩

theorem concrete_no_weakest : ¬ ∃ B, Weakest (fun R => R = BridgeAll ∨ R = BridgeNotAll) OldUnique B :=
  only_two_no_weakest _ _ _ all_sufficient not_all_sufficient concrete_incomparable

theorem concrete_disjunction_weakest :
    Weakest (fun R => R = BridgeAll ∨ R = BridgeNotAll ∨ R = Either BridgeAll BridgeNotAll)
      OldUnique (Either BridgeAll BridgeNotAll) :=
  add_disjunction_weakest _ _ _ all_sufficient not_all_sufficient

end OIT.PSRBridgeIncomparabilityAudit

-- #print axioms OIT.PSRBridgeIncomparabilityAudit.failure_iff_witness
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.incomparable_iff_witnesses
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.incomparable_admissible
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.either_left
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.either_right
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.either_least_common_weakening
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.either_strictly_weaker
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.incomparable_sufficient_strict
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.both_greatest_common_strengthening
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.incompatible_no_admissible_common_strengthening
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.only_two_no_weakest
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.add_disjunction_weakest
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.point_base
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.point_strong
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.point_unique
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.all_sufficient
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.not_all_sufficient
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.all_witness
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.not_all_witness
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_incomparable
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_admissible
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_strict
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_new_bridges
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_no_joint_model
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_disjunction_equivalent
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_no_weakest
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_disjunction_weakest
-- #eval Lean.versionString

/-! Evidence selection audit.
Evidence is an OldProperty interpreted over the existing Base + StrongPackage
models. Survival means joint satisfiability, not probability, truth in the
actual world, or epistemic warrant. Selection means one candidate survives
and the other does not. The concrete alternatives are synthetic, not historical
Thomistic theses. All quantification over properties is metatheoretic. -/
namespace OIT.PSREvidenceSelectionAudit
open OIT.PSRConservativeExtensionAudit (OldProperty OldEntails OldUnique)
open OIT.PSRCircularityAudit (RelativeImplies RelativeEquivalent Admissible
  admissibility_transfer relative_refl)
open OIT.PSRBridgeIncomparabilityAudit (Both Either Neg BridgeAll BridgeNotAll
  AllActs concrete_admissible concrete_no_joint_model concrete_disjunction_equivalent
  all_sufficient not_all_sufficient)

def Survives (E B : OldProperty) : Prop := Admissible (Both E B)

def Selects (E P Q : OldProperty) : Prop := Survives E P ∧ ¬ Survives E Q

def Underdetermined (E P Q : OldProperty) : Prop := Survives E P ∧ Survives E Q

def CommonEvidence (E P Q : OldProperty) : Prop :=
  RelativeImplies P E ∧ RelativeImplies Q E

theorem survives_symmetric (E B : OldProperty) : Survives E B ↔ Survives B E := by
  constructor
  · rintro ⟨A, m, D, G, hb, hs, he, hB⟩
    exact ⟨A, m, D, G, hb, hs, hB, he⟩
  · rintro ⟨A, m, D, G, hb, hs, hB, he⟩
    exact ⟨A, m, D, G, hb, hs, he, hB⟩

theorem survival_evidence_mono (E F B : OldProperty) (h : RelativeImplies E F) :
    Survives E B → Survives F B := by
  rintro ⟨A, m, D, G, hb, hs, he, hB⟩
  exact ⟨A, m, D, G, hb, hs, h A m D G hb hs he, hB⟩

theorem survival_bridge_mono (E P Q : OldProperty) (h : RelativeImplies P Q) :
    Survives E P → Survives E Q := by
  rintro ⟨A, m, D, G, hb, hs, he, hp⟩
  exact ⟨A, m, D, G, hb, hs, he, h A m D G hb hs hp⟩

theorem equivalent_evidence_same_survival (E F B : OldProperty)
    (h : RelativeEquivalent E F) : Survives E B ↔ Survives F B :=
  ⟨survival_evidence_mono E F B h.1, survival_evidence_mono F E B h.2⟩

theorem common_preserves (E B : OldProperty) (h : RelativeImplies B E)
    (ha : Admissible B) : Survives E B := by
  obtain ⟨A, m, D, G, hb, hs, hB⟩ := ha
  exact ⟨A, m, D, G, hb, hs, h A m D G hb hs hB, hB⟩

theorem common_underdetermines (E P Q : OldProperty) (h : CommonEvidence E P Q)
    (hp : Admissible P) (hq : Admissible Q) : Underdetermined E P Q :=
  ⟨common_preserves E P h.1 hp, common_preserves E Q h.2 hq⟩

theorem underdetermined_no_selection (E P Q : OldProperty)
    (h : Underdetermined E P Q) : ¬ Selects E P Q ∧ ¬ Selects E Q P :=
  ⟨fun s => s.2 h.2, fun s => s.2 h.1⟩

theorem old_evidence_underdetermines (E P Q : OldProperty) (he : OldEntails E)
    (hp : Admissible P) (hq : Admissible Q) : Underdetermined E P Q := by
  apply common_underdetermines E P Q _ hp hq
  exact ⟨fun A m D G hb hs _ => he A m D G hb hs,
    fun A m D G hb hs _ => he A m D G hb hs⟩

-- Eliminating a candidate is equivalent to entailing its negation.
theorem excludes_iff_negation (E B : OldProperty) :
    (¬ Survives E B) ↔ RelativeImplies E (Neg B) := by
  constructor
  · intro hn A m D G hb hs he hB
    exact hn ⟨A, m, D, G, hb, hs, he, hB⟩
  · rintro h ⟨A, m, D, G, hb, hs, he, hB⟩
    exact h A m D G hb hs he hB

theorem selection_needs_new_evidence (E P Q : OldProperty)
    (hq : Admissible Q) (h : Selects E P Q) : ¬ OldEntails E := by
  intro he
  obtain ⟨A, m, D, G, hb, hs, hQ⟩ := hq
  exact h.2 ⟨A, m, D, G, hb, hs, he A m D G hb hs, hQ⟩

theorem selection_not_common (E P Q : OldProperty) (hq : Admissible Q)
    (h : Selects E P Q) : ¬ RelativeImplies Q E :=
  fun he => h.2 (common_preserves E Q he hq)

theorem selection_consistent (E P Q : OldProperty) (h : Selects E P Q) :
    Admissible E := by
  obtain ⟨A, m, D, G, hb, hs, he, hp⟩ := h.1
  exact ⟨A, m, D, G, hb, hs, he⟩

theorem selection_persists_if_survives (E F P Q : OldProperty)
    (hf : RelativeImplies F E) (h : Selects E P Q) (hp : Survives F P) :
    Selects F P Q :=
  ⟨hp, fun hq => h.2 (survival_evidence_mono F E Q hf hq)⟩

-- If the evidence guarantees an exhaustive disjunction, eliminating Q
-- forces P, provided the evidence itself is satisfiable.
theorem exhaustive_selection_entails (E P Q : OldProperty)
    (hex : RelativeImplies E (Either P Q)) (h : Selects E P Q) :
    RelativeImplies E P := by
  intro A m D G hb hs he
  rcases hex A m D G hb hs he with hp | hq
  · exact hp
  · exact False.elim (h.2 ⟨A, m, D, G, hb, hs, he, hq⟩)

theorem consistent_decision_selects (E P Q : OldProperty) (ha : Admissible E)
    (hp : RelativeImplies E P) (hq : RelativeImplies E (Neg Q)) : Selects E P Q := by
  obtain ⟨A, m, D, G, hb, hs, he⟩ := ha
  exact ⟨⟨A, m, D, G, hb, hs, he, hp A m D G hb hs he⟩,
    (excludes_iff_negation E Q).mpr hq⟩

theorem exact_exhaustive_selection (E P Q : OldProperty)
    (hex : RelativeImplies E (Either P Q)) : Selects E P Q ↔
    Admissible E ∧ RelativeImplies E P ∧ RelativeImplies E (Neg Q) := by
  constructor
  · intro h
    exact ⟨selection_consistent E P Q h, exhaustive_selection_entails E P Q hex h,
      (excludes_iff_negation E Q).mp h.2⟩
  · rintro ⟨ha, hp, hq⟩
    exact consistent_decision_selects E P Q ha hp hq

-- Concrete application: accepting uniqueness does not settle whether all
-- objects are acts. The additional evidence AllActs or its negation does.
theorem target_underdetermines : Underdetermined OldUnique BridgeAll BridgeNotAll :=
  common_underdetermines _ _ _ ⟨all_sufficient, not_all_sufficient⟩
    concrete_admissible.1 concrete_admissible.2

theorem target_selects_neither :
    ¬ Selects OldUnique BridgeAll BridgeNotAll ∧
    ¬ Selects OldUnique BridgeNotAll BridgeAll :=
  underdetermined_no_selection _ _ _ target_underdetermines

theorem all_evidence_selects : Selects AllActs BridgeAll BridgeNotAll := by
  refine ⟨common_preserves _ _ (fun _ _ _ _ _ _ h => h.2) concrete_admissible.1, ?_⟩
  rintro ⟨A, m, D, G, hb, hs, he, hQ⟩
  exact hQ.2 he

theorem not_all_evidence_selects : Selects (Neg AllActs) BridgeNotAll BridgeAll := by
  refine ⟨common_preserves _ _ (fun _ _ _ _ _ _ h => h.2) concrete_admissible.2, ?_⟩
  rintro ⟨A, m, D, G, hb, hs, he, hQ⟩
  exact he hQ.2

theorem discriminators_not_old : ¬ OldEntails AllActs ∧ ¬ OldEntails (Neg AllActs) :=
  ⟨selection_needs_new_evidence _ _ _ concrete_admissible.2 all_evidence_selects,
    selection_needs_new_evidence _ _ _ concrete_admissible.1 not_all_evidence_selects⟩

theorem target_plus_all_decides : RelativeEquivalent (Both OldUnique AllActs) BridgeAll :=
  ⟨relative_refl _, relative_refl _⟩

theorem target_plus_not_all_decides : RelativeEquivalent (Both OldUnique (Neg AllActs)) BridgeNotAll :=
  ⟨relative_refl _, relative_refl _⟩

-- The concrete candidates exhaust the target models, so evidence that
-- entails the target selects a candidate exactly when it decides that side.
theorem sufficient_evidence_exact_selection (E : OldProperty)
    (he : RelativeImplies E OldUnique) : Selects E BridgeAll BridgeNotAll ↔
    Admissible E ∧ RelativeImplies E AllActs := by
  constructor
  · intro h
    have hex : RelativeImplies E (Either BridgeAll BridgeNotAll) := by
      intro A m D G hb hs hE
      exact concrete_disjunction_equivalent.2 A m D G hb hs (he A m D G hb hs hE)
    have hp := exhaustive_selection_entails E BridgeAll BridgeNotAll hex h
    exact ⟨selection_consistent _ _ _ h, fun A m D G hb hs hE => (hp A m D G hb hs hE).2⟩
  · rintro ⟨ha, hA⟩
    apply consistent_decision_selects E BridgeAll BridgeNotAll ha
    · intro A m D G hb hs hE
      exact ⟨he A m D G hb hs hE, hA A m D G hb hs hE⟩
    · intro A m D G hb hs hE hQ
      exact hQ.2 (hA A m D G hb hs hE)

end OIT.PSREvidenceSelectionAudit

-- #print axioms OIT.PSREvidenceSelectionAudit.survives_symmetric
-- #print axioms OIT.PSREvidenceSelectionAudit.survival_evidence_mono
-- #print axioms OIT.PSREvidenceSelectionAudit.survival_bridge_mono
-- #print axioms OIT.PSREvidenceSelectionAudit.equivalent_evidence_same_survival
-- #print axioms OIT.PSREvidenceSelectionAudit.common_preserves
-- #print axioms OIT.PSREvidenceSelectionAudit.common_underdetermines
-- #print axioms OIT.PSREvidenceSelectionAudit.underdetermined_no_selection
-- #print axioms OIT.PSREvidenceSelectionAudit.old_evidence_underdetermines
-- #print axioms OIT.PSREvidenceSelectionAudit.excludes_iff_negation
-- #print axioms OIT.PSREvidenceSelectionAudit.selection_needs_new_evidence
-- #print axioms OIT.PSREvidenceSelectionAudit.selection_not_common
-- #print axioms OIT.PSREvidenceSelectionAudit.selection_consistent
-- #print axioms OIT.PSREvidenceSelectionAudit.selection_persists_if_survives
-- #print axioms OIT.PSREvidenceSelectionAudit.exhaustive_selection_entails
-- #print axioms OIT.PSREvidenceSelectionAudit.consistent_decision_selects
-- #print axioms OIT.PSREvidenceSelectionAudit.exact_exhaustive_selection
-- #print axioms OIT.PSREvidenceSelectionAudit.target_underdetermines
-- #print axioms OIT.PSREvidenceSelectionAudit.target_selects_neither
-- #print axioms OIT.PSREvidenceSelectionAudit.all_evidence_selects
-- #print axioms OIT.PSREvidenceSelectionAudit.not_all_evidence_selects
-- #print axioms OIT.PSREvidenceSelectionAudit.discriminators_not_old
-- #print axioms OIT.PSREvidenceSelectionAudit.target_plus_all_decides
-- #print axioms OIT.PSREvidenceSelectionAudit.target_plus_not_all_decides
-- #print axioms OIT.PSREvidenceSelectionAudit.sufficient_evidence_exact_selection
-- #eval Lean.versionString

/-! Symmetry of evidence and alternatives.
A swap of admissible scenarios is a metatheoretic transformation, not
necessarily an isomorphism of the underlying first-order structures.
The concrete two-scenario example is restricted to its two witnesses;
no symmetry of the entire PSR model class is inferred from that example.
-/
namespace OIT.PSRSymmetryAudit
universe u
open OIT.GeneralIndividuationAudit (Profile)
open OIT.FormulaBoundaryAudit (Base)
open OIT.StrongPSRAudit (StrongPackage)
open OIT.PSRConservativeExtensionAudit (OldProperty OldUnique)
open OIT.PSRCircularityAudit (RelativeImplies Admissible singletonProfile singletonD
  singletonG singleton_base singleton_strong)
open OIT.PSRBridgeIncomparabilityAudit (Both Either Neg AllActs BridgeAll BridgeNotAll
  pointProfile emptyD emptyG point_base point_strong point_unique)
open OIT.PSREvidenceSelectionAudit (Survives Selects Underdetermined)

-- Generic model-space theorems, independent of the PSR interpretation.
def SatOn {X : Type u} (E P : X → Prop) : Prop := ∃ x, E x ∧ P x

def EntailsOn {X : Type u} (E P : X → Prop) : Prop := ∀ x, E x → P x

structure SwapOn {X : Type u} (s : X → X) (E P Q : X → Prop) : Prop where
  evidence : ∀ x, E x → E (s x)
  left : ∀ x, P x → Q (s x)
  right : ∀ x, Q x → P (s x)

theorem swap_survival {X : Type u} (s : X → X) (E P Q : X → Prop)
    (h : SwapOn s E P Q) : SatOn E P ↔ SatOn E Q := by
  constructor
  · rintro ⟨x, he, hp⟩
    exact ⟨s x, h.evidence x he, h.left x hp⟩
  · rintro ⟨x, he, hq⟩
    exact ⟨s x, h.evidence x he, h.right x hq⟩

theorem swap_no_selection {X : Type u} (s : X → X) (E P Q : X → Prop)
    (h : SwapOn s E P Q) :
    ¬ (SatOn E P ∧ ¬ SatOn E Q) ∧ ¬ (SatOn E Q ∧ ¬ SatOn E P) :=
  ⟨fun a => a.2 ((swap_survival s E P Q h).mp a.1),
   fun a => a.2 ((swap_survival s E P Q h).mpr a.1)⟩

theorem exhaustive_nonempty_survives {X : Type u} (E P Q : X → Prop)
    (he : ∃ x, E x) (hex : ∀ x, E x → P x ∨ Q x) :
    SatOn E P ∨ SatOn E Q := by
  obtain ⟨x, hx⟩ := he
  rcases hex x hx with hp | hq
  · exact Or.inl ⟨x, hx, hp⟩
  · exact Or.inr ⟨x, hx, hq⟩

theorem swap_both_survive {X : Type u} (s : X → X) (E P Q : X → Prop)
    (h : SwapOn s E P Q) (he : ∃ x, E x)
    (hex : ∀ x, E x → P x ∨ Q x) : SatOn E P ∧ SatOn E Q := by
  have hs := swap_survival s E P Q h
  rcases exhaustive_nonempty_survives E P Q he hex with hp | hq
  · exact ⟨hp, hs.mp hp⟩
  · exact ⟨hs.mpr hq, hq⟩

theorem exclusive_both_not_entailed {X : Type u} (E P Q : X → Prop)
    (hd : ∀ x, P x → Q x → False) (h : SatOn E P ∧ SatOn E Q) :
    ¬ EntailsOn E P ∧ ¬ EntailsOn E Q := by
  constructor
  · intro hp
    obtain ⟨x, he, hq⟩ := h.2
    exact hd x (hp x he) hq
  · intro hq
    obtain ⟨x, he, hp⟩ := h.1
    exact hd x hp (hq x he)

theorem symmetric_exhaustive_indeterminacy {X : Type u} (s : X → X)
    (E P Q : X → Prop) (h : SwapOn s E P Q) (he : ∃ x, E x)
    (hex : ∀ x, E x → P x ∨ Q x) (hd : ∀ x, P x → Q x → False) :
    (¬ EntailsOn E P ∧ ¬ EntailsOn E Q) :=
  exclusive_both_not_entailed E P Q hd (swap_both_survive s E P Q h he hex)

-- Involutivity upgrades forward preservation to an equivalence.
theorem involutive_evidence_iff {X : Type u} (s : X → X) (E : X → Prop)
    (hi : ∀ x, s (s x) = x) (h : ∀ x, E x → E (s x)) :
    ∀ x, E x ↔ E (s x) := by
  intro x
  refine ⟨h x, ?_⟩
  intro he
  have hh := h (s x) he
  rw [hi x] at hh
  exact hh

theorem involutive_alternative_iff {X : Type u} (s : X → X) (E P Q : X → Prop)
    (hi : ∀ x, s (s x) = x) (h : SwapOn s E P Q) :
    ∀ x, P x ↔ Q (s x) := by
  intro x
  refine ⟨h.left x, ?_⟩
  intro hq
  have hh := h.right (s x) hq
  rw [hi x] at hh
  exact hh

theorem invariant_refinement {X : Type u} (s : X → X) (E F P Q : X → Prop)
    (h : SwapOn s E P Q) (hf : ∀ x, F x → F (s x)) :
    SwapOn s (fun x => E x ∧ F x) P Q :=
  ⟨fun x a => ⟨h.evidence x a.1, hf x a.2⟩, h.left, h.right⟩

-- Selection after adding F exhibits a specific failure of F-preservation.
theorem selection_breaks_refinement {X : Type u} (s : X → X) (E F P Q : X → Prop)
    (h : SwapOn s E P Q)
    (hs : SatOn (fun x => E x ∧ F x) P ∧ ¬ SatOn (fun x => E x ∧ F x) Q) :
    ∃ x, E x ∧ F x ∧ P x ∧ ¬ F (s x) := by
  obtain ⟨x, ⟨he, hf⟩, hp⟩ := hs.1
  exact ⟨x, he, hf, hp, fun hfs => hs.2 ⟨s x, ⟨h.evidence x he, hfs⟩, h.left x hp⟩⟩

-- Bundle precisely the old model class. No new ontological premise.
structure Scenario where
  carrier : Type
  profile : Profile carrier
  facts : carrier → carrier → carrier → Prop
  ground : carrier → carrier → Prop
  base : Base profile
  strong : StrongPackage profile facts ground

def EvalOld (P : OldProperty) (w : Scenario) : Prop :=
  P w.carrier w.profile w.facts w.ground

theorem survival_bridge (E P : OldProperty) :
    Survives E P ↔ SatOn (EvalOld E) (EvalOld P) := by
  constructor
  · rintro ⟨A, m, D, G, hb, hs, he, hp⟩
    exact ⟨⟨A, m, D, G, hb, hs⟩, he, hp⟩
  · rintro ⟨w, he, hp⟩
    exact ⟨w.carrier, w.profile, w.facts, w.ground, w.base, w.strong, he, hp⟩

theorem entailment_bridge (E P : OldProperty) :
    RelativeImplies E P ↔ EntailsOn (EvalOld E) (EvalOld P) := by
  constructor
  · intro h w he
    exact h w.carrier w.profile w.facts w.ground w.base w.strong he
  · intro h A m D G hb hs he
    exact h ⟨A, m, D, G, hb, hs⟩ he

theorem old_swap_survival (s : Scenario → Scenario) (E P Q : OldProperty)
    (h : SwapOn s (EvalOld E) (EvalOld P) (EvalOld Q)) : Survives E P ↔ Survives E Q :=
  ⟨fun hp => (survival_bridge E Q).mpr ((swap_survival s _ _ _ h).mp ((survival_bridge E P).mp hp)),
   fun hq => (survival_bridge E P).mpr ((swap_survival s _ _ _ h).mpr ((survival_bridge E Q).mp hq))⟩

theorem old_swap_no_selection (s : Scenario → Scenario) (E P Q : OldProperty)
    (h : SwapOn s (EvalOld E) (EvalOld P) (EvalOld Q)) :
    ¬ Selects E P Q ∧ ¬ Selects E Q P :=
  ⟨fun a => a.2 ((old_swap_survival s E P Q h).mp a.1),
   fun a => a.2 ((old_swap_survival s E P Q h).mpr a.1)⟩

theorem old_swap_underdetermined (s : Scenario → Scenario) (E P Q : OldProperty)
    (h : SwapOn s (EvalOld E) (EvalOld P) (EvalOld Q)) (he : Admissible E)
    (hex : RelativeImplies E (Either P Q)) : Underdetermined E P Q := by
  obtain ⟨A, m, D, G, hb, hs, hE⟩ := he
  have hnon : ∃ w : Scenario, EvalOld E w := ⟨⟨A, m, D, G, hb, hs⟩, hE⟩
  have hx : ∀ w : Scenario, EvalOld E w → EvalOld P w ∨ EvalOld Q w := by
    intro w hw
    exact hex w.carrier w.profile w.facts w.ground w.base w.strong hw
  have hh := swap_both_survive s _ _ _ h hnon hx
  exact ⟨(survival_bridge E P).mpr hh.1, (survival_bridge E Q).mpr hh.2⟩

theorem old_swap_indeterminacy (s : Scenario → Scenario) (E P Q : OldProperty)
    (h : SwapOn s (EvalOld E) (EvalOld P) (EvalOld Q)) (he : Admissible E)
    (hex : RelativeImplies E (Either P Q)) (hd : ¬ Admissible (Both P Q)) :
    ¬ RelativeImplies E P ∧ ¬ RelativeImplies E Q := by
  have hh := old_swap_underdetermined s E P Q h he hex
  constructor
  · intro hp
    obtain ⟨A, m, D, G, hb, hs, hE, hQ⟩ := hh.2
    exact hd ⟨A, m, D, G, hb, hs, hp A m D G hb hs hE, hQ⟩
  · intro hq
    obtain ⟨A, m, D, G, hb, hs, hE, hP⟩ := hh.1
    exact hd ⟨A, m, D, G, hb, hs, hP, hq A m D G hb hs hE⟩

-- A concrete involution on a two-element witness space, not all models.
def allScenario : Scenario :=
  ⟨Unit, singletonProfile, singletonD, singletonG, singleton_base, singleton_strong⟩
def notAllScenario : Scenario :=
  ⟨Bool, pointProfile false, emptyD Bool, emptyG Bool, point_base false, point_strong false⟩
def witness : Bool → Scenario
  | false => allScenario
  | true => notAllScenario

def W (P : OldProperty) (b : Bool) : Prop := EvalOld P (witness b)

theorem witness_all : W BridgeAll false := by
  change OIT.GeneralIndividuationAudit.Unique singletonProfile ∧
    (∀ x : Unit, singletonProfile.act x)
  have hu : OIT.GeneralIndividuationAudit.Unique singletonProfile := by
    intro x y _ _
    exact Subsingleton.elim x y
  exact ⟨hu, fun _ => True.intro⟩

theorem witness_not_all : W BridgeNotAll true := by
  refine ⟨point_unique false, ?_⟩
  intro h
  have he : true = false := h true
  cases he

theorem witness_left_iff (b : Bool) : W BridgeAll b ↔ b = false := by
  cases b
  · exact ⟨fun _ => rfl, fun _ => witness_all⟩
  · constructor
    · intro h
      exact (witness_not_all.2 h.2).elim
    · intro h
      cases h

theorem witness_right_iff (b : Bool) : W BridgeNotAll b ↔ b = true := by
  cases b
  · constructor
    · intro h
      exact (h.2 witness_all.2).elim
    · intro h
      cases h
  · exact ⟨fun _ => rfl, fun _ => witness_not_all⟩

theorem witness_unique (b : Bool) : W OldUnique b := by
  cases b
  · exact witness_all.1
  · exact witness_not_all.1

theorem witness_involution (b : Bool) : Bool.not (Bool.not b) = b := by
  cases b <;> rfl

theorem witness_swap : SwapOn Bool.not (W OldUnique) (W BridgeAll) (W BridgeNotAll) := by
  constructor
  · intro b _
    exact witness_unique (Bool.not b)
  · intro b hb
    have he := (witness_left_iff b).mp hb
    subst b
    exact witness_not_all
  · intro b hb
    have he := (witness_right_iff b).mp hb
    subst b
    exact witness_all

theorem witness_no_selection :
    ¬ (SatOn (W OldUnique) (W BridgeAll) ∧ ¬ SatOn (W OldUnique) (W BridgeNotAll)) ∧
    ¬ (SatOn (W OldUnique) (W BridgeNotAll) ∧ ¬ SatOn (W OldUnique) (W BridgeAll)) :=
  swap_no_selection _ _ _ _ witness_swap

theorem witness_marker_breaks : ¬ (∀ b, W AllActs b → W AllActs (Bool.not b)) := by
  intro h
  exact witness_not_all.2 (h false witness_all.2)

-- Any onto act-preserving map preserves the all-acts sentence. Thus the
-- witness exchange above is not an isomorphism in the original signature.
theorem allacts_onto_invariant {A B : Type} (m : Profile A) (n : Profile B)
    (f : A → B) (ho : ∀ y, ∃ x, f x = y)
    (ha : ∀ x, m.act x ↔ n.act (f x)) : (∀ x, m.act x) ↔ (∀ y, n.act y) := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := ho y
    exact (ha x).mp (h x)
  · intro h x
    exact (ha x).mpr (h (f x))

theorem concrete_no_onto_act_preserving :
    ¬ ∃ f : Unit → Bool, (∀ y, ∃ x, f x = y) ∧
      (∀ x, singletonProfile.act x ↔ (pointProfile false).act (f x)) := by
  rintro ⟨f, ho, ha⟩
  have hh := (allacts_onto_invariant singletonProfile (pointProfile false) f ho ha).mp
    (fun _ => True.intro)
  have he : true = false := hh true
  cases he

end OIT.PSRSymmetryAudit


-- Recover ten previously truncated axiom reports.
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.not_all_sufficient
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.all_witness
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.not_all_witness
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_incomparable
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_admissible
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_strict
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_new_bridges
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_no_joint_model
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_disjunction_equivalent
-- #print axioms OIT.PSRBridgeIncomparabilityAudit.concrete_no_weakest

-- New checks only.
-- #print axioms OIT.PSRSymmetryAudit.swap_survival
-- #print axioms OIT.PSRSymmetryAudit.swap_no_selection
-- #print axioms OIT.PSRSymmetryAudit.exhaustive_nonempty_survives
-- #print axioms OIT.PSRSymmetryAudit.swap_both_survive
-- #print axioms OIT.PSRSymmetryAudit.exclusive_both_not_entailed
-- #print axioms OIT.PSRSymmetryAudit.symmetric_exhaustive_indeterminacy
-- #print axioms OIT.PSRSymmetryAudit.involutive_evidence_iff
-- #print axioms OIT.PSRSymmetryAudit.involutive_alternative_iff
-- #print axioms OIT.PSRSymmetryAudit.invariant_refinement
-- #print axioms OIT.PSRSymmetryAudit.selection_breaks_refinement
-- #print axioms OIT.PSRSymmetryAudit.survival_bridge
-- #print axioms OIT.PSRSymmetryAudit.entailment_bridge
-- #print axioms OIT.PSRSymmetryAudit.old_swap_survival
-- #print axioms OIT.PSRSymmetryAudit.old_swap_no_selection
-- #print axioms OIT.PSRSymmetryAudit.old_swap_underdetermined
-- #print axioms OIT.PSRSymmetryAudit.old_swap_indeterminacy
-- #print axioms OIT.PSRSymmetryAudit.witness_all
-- #print axioms OIT.PSRSymmetryAudit.witness_not_all
-- #print axioms OIT.PSRSymmetryAudit.witness_left_iff
-- #print axioms OIT.PSRSymmetryAudit.witness_right_iff
-- #print axioms OIT.PSRSymmetryAudit.witness_unique
-- #print axioms OIT.PSRSymmetryAudit.witness_involution
-- #print axioms OIT.PSRSymmetryAudit.witness_swap
-- #print axioms OIT.PSRSymmetryAudit.witness_no_selection
-- #print axioms OIT.PSRSymmetryAudit.witness_marker_breaks
-- #print axioms OIT.PSRSymmetryAudit.allacts_onto_invariant
-- #print axioms OIT.PSRSymmetryAudit.concrete_no_onto_act_preserving
-- #eval Lean.versionString

/-! Generalized model-space symmetry. The index and transformation types
may be infinite. Forward preservation suffices; no group axioms or new
ontological assumptions are built in. Quantification over indexed properties
and transformations is metatheoretic, not object-language second-order logic. -/
namespace OIT.PSRGeneralizedSymmetryAudit
universe u v w
open OIT.PSRSymmetryAudit (Scenario EvalOld survival_bridge entailment_bridge)
open OIT.PSRConservativeExtensionAudit (OldProperty)
open OIT.PSRCircularityAudit (RelativeImplies Admissible)
open OIT.PSREvidenceSelectionAudit (Survives)

def SurvivesAt {X : Type u} {I : Type v} (E : X → Prop) (P : I → X → Prop)
    (i : I) : Prop := ∃ x, E x ∧ P i x

def EntailsAt {X : Type u} {I : Type v} (E : X → Prop) (P : I → X → Prop)
    (i : I) : Prop := ∀ x, E x → P i x

def Exhaustive {X : Type u} {I : Type v} (E : X → Prop) (P : I → X → Prop) : Prop :=
  ∀ x, E x → ∃ i, P i x

def Exclusive {X : Type u} {I : Type v} (E : X → Prop) (P : I → X → Prop) : Prop :=
  ∀ x, E x → ∀ i j, P i x → P j x → i = j

def Selected {X : Type u} {I : Type v} (E : X → Prop) (P : I → X → Prop)
    (i : I) : Prop := SurvivesAt E P i ∧ ∀ j, SurvivesAt E P j → j = i

structure Respects {X : Type u} {I : Type v} {G : Type w}
    (E : X → Prop) (P : I → X → Prop) (s : G → X → X) (a : G → I → I) : Prop where
  evidence : ∀ g x, E x → E (s g x)
  alternative : ∀ g i x, E x → P i x → P (a g i) (s g x)

inductive Reach {I : Type v} {G : Type w} (a : G → I → I) (i : I) : I → Prop where
  | refl : Reach a i i
  | step {j : I} (h : Reach a i j) (g : G) : Reach a i (a g j)

def TransitiveMoves {I : Type v} {G : Type w} (a : G → I → I) : Prop :=
  ∀ i j, Reach a i j

theorem step_survives {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) (g : G) (i : I) (hi : SurvivesAt E P i) :
    SurvivesAt E P (a g i) := by
  obtain ⟨x, he, hp⟩ := hi
  exact ⟨s g x, h.evidence g x he, h.alternative g i x he hp⟩

theorem reach_survives {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) {i j : I} (hr : Reach a i j) (hi : SurvivesAt E P i) :
    SurvivesAt E P j := by
  induction hr with
  | refl => exact hi
  | step _ g ih => exact step_survives h g _ ih

theorem mutual_reach_survival {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) {i j : I} (hij : Reach a i j) (hji : Reach a j i) :
    SurvivesAt E P i ↔ SurvivesAt E P j :=
  ⟨reach_survives h hij, reach_survives h hji⟩

theorem exhaustive_has_survivor {X : Type u} {I : Type v}
    {E : X → Prop} {P : I → X → Prop} (he : ∃ x, E x) (hx : Exhaustive E P) :
    ∃ i, SurvivesAt E P i := by
  obtain ⟨x, hex⟩ := he
  obtain ⟨i, hp⟩ := hx x hex
  exact ⟨i, x, hex, hp⟩

theorem transitive_all_survive {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) (ht : TransitiveMoves a) (he : ∃ x, E x)
    (hx : Exhaustive E P) : ∀ j, SurvivesAt E P j := by
  obtain ⟨i, hi⟩ := exhaustive_has_survivor he hx
  intro j
  exact reach_survives h (ht i j) hi

theorem distinct_survivor_blocks_entailment {X : Type u} {I : Type v}
    {E : X → Prop} {P : I → X → Prop} (hd : Exclusive E P) {i j : I}
    (hne : i ≠ j) (hj : SurvivesAt E P j) : ¬ EntailsAt E P i := by
  intro hi
  obtain ⟨x, he, hp⟩ := hj
  exact hne (hd x he i j (hi x he) hp)

theorem exclusive_entailment_blocks_other {X : Type u} {I : Type v}
    {E : X → Prop} {P : I → X → Prop} (hd : Exclusive E P) {i j : I}
    (hi : EntailsAt E P i) (hj : SurvivesAt E P j) : j = i := by
  obtain ⟨x, he, hp⟩ := hj
  exact hd x he j i hp (hi x he)

theorem selection_iff_entailment {X : Type u} {I : Type v}
    {E : X → Prop} {P : I → X → Prop} (he : ∃ x, E x)
    (hx : Exhaustive E P) (hd : Exclusive E P) (i : I) :
    Selected E P i ↔ EntailsAt E P i := by
  constructor
  · intro hs x hex
    obtain ⟨j, hj⟩ := hx x hex
    have eq := hs.2 j ⟨x, hex, hj⟩
    rw [← eq]
    exact hj
  · intro hi
    obtain ⟨x, hex⟩ := he
    exact ⟨⟨x, hex, hi x hex⟩, fun _ hj => exclusive_entailment_blocks_other hd hi hj⟩

theorem selection_fixed {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) {i : I} (hi : Selected E P i) : ∀ g, a g i = i := by
  intro g
  exact hi.2 _ (step_survives h g i hi.1)

theorem selected_reach_singleton {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) {i j : I} (hi : Selected E P i) (hr : Reach a i j) : j = i :=
  hi.2 j (reach_survives h hr hi.1)

theorem moving_blocks_selection {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) (i : I) (g : G) (hm : a g i ≠ i) : ¬ Selected E P i := by
  intro hi
  exact hm (selection_fixed h hi g)

theorem transitive_no_selection {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) (ht : TransitiveMoves a) (hn : ∀ i : I, ∃ j, j ≠ i) :
    ∀ i, ¬ Selected E P i := by
  intro i hi
  obtain ⟨j, hj⟩ := hn i
  exact hj (selected_reach_singleton h hi (ht i j))

theorem transitive_no_entailment {X : Type u} {I : Type v} {G : Type w}
    {E : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) (ht : TransitiveMoves a) (hn : ∀ i : I, ∃ j, j ≠ i)
    (he : ∃ x, E x) (hx : Exhaustive E P) (hd : Exclusive E P) :
    ∀ i, ¬ EntailsAt E P i := by
  intro i hi
  exact transitive_no_selection h ht hn i ((selection_iff_entailment he hx hd i).mpr hi)

-- Refinement by new evidence: any preserving transformation remains valid.
theorem refinement_respects {X : Type u} {I : Type v} {G : Type w}
    {E F : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) (hf : ∀ g x, E x → F x → F (s g x)) :
    Respects (fun x => E x ∧ F x) P s a :=
  ⟨fun g x hx => ⟨h.evidence g x hx.1, hf g x hx.1 hx.2⟩,
   fun g i x hx hp => h.alternative g i x hx.1 hp⟩

-- Every transformation that moves a selected alternative has a concrete
-- failure of new-evidence preservation, at any surviving witness.
theorem selection_breaks_every_mover {X : Type u} {I : Type v} {G : Type w}
    {E F : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) {i : I} (hs : Selected (fun x => E x ∧ F x) P i)
    (g : G) (hm : a g i ≠ i) :
    ∀ x, E x → F x → P i x → ¬ F (s g x) := by
  intro x he hf hp hfs
  exact hm (hs.2 _ ⟨s g x, ⟨h.evidence g x he, hfs⟩, h.alternative g i x he hp⟩)

theorem selection_break_witness {X : Type u} {I : Type v} {G : Type w}
    {E F : X → Prop} {P : I → X → Prop} {s : G → X → X} {a : G → I → I}
    (h : Respects E P s a) {i : I} (hs : Selected (fun x => E x ∧ F x) P i)
    (g : G) (hm : a g i ≠ i) : ∃ x, E x ∧ F x ∧ P i x ∧ ¬ F (s g x) := by
  obtain ⟨x, ⟨he, hf⟩, hp⟩ := hs.1
  exact ⟨x, he, hf, hp, selection_breaks_every_mover h hs g hm x he hf hp⟩

-- Lift the results to the previous PSR class of bundled scenarios.
def OldFamily {I : Type v} (P : I → OldProperty) (i : I) (x : Scenario) : Prop :=
  EvalOld (P i) x

theorem old_family_survives {I : Type v} (E : OldProperty) (P : I → OldProperty) (i : I) :
    Survives E (P i) ↔ SurvivesAt (EvalOld E) (OldFamily P) i :=
  survival_bridge E (P i)

theorem old_family_entails {I : Type v} (E : OldProperty) (P : I → OldProperty) (i : I) :
    RelativeImplies E (P i) ↔ EntailsAt (EvalOld E) (OldFamily P) i :=
  entailment_bridge E (P i)

theorem old_transitive_survival {I : Type v} {G : Type w}
    (E : OldProperty) (P : I → OldProperty) (s : G → Scenario → Scenario) (a : G → I → I)
    (h : Respects (EvalOld E) (OldFamily P) s a) (ht : TransitiveMoves a)
    (he : Admissible E) (hx : Exhaustive (EvalOld E) (OldFamily P)) :
    ∀ i, Survives E (P i) := by
  obtain ⟨A, m, D, Gd, hb, hs, hE⟩ := he
  have hnon : ∃ x : Scenario, EvalOld E x := ⟨⟨A, m, D, Gd, hb, hs⟩, hE⟩
  intro i
  exact (old_family_survives E P i).mpr (transitive_all_survive h ht hnon hx i)

theorem old_transitive_indeterminacy {I : Type v} {G : Type w}
    (E : OldProperty) (P : I → OldProperty) (s : G → Scenario → Scenario) (a : G → I → I)
    (h : Respects (EvalOld E) (OldFamily P) s a) (ht : TransitiveMoves a)
    (hn : ∀ i : I, ∃ j, j ≠ i) (he : Admissible E)
    (hx : Exhaustive (EvalOld E) (OldFamily P)) (hd : Exclusive (EvalOld E) (OldFamily P)) :
    ∀ i, Survives E (P i) ∧ ¬ RelativeImplies E (P i) := by
  obtain ⟨A, m, D, Gd, hb, hs, hE⟩ := he
  have hnon : ∃ x : Scenario, EvalOld E x := ⟨⟨A, m, D, Gd, hb, hs⟩, hE⟩
  intro i
  exact ⟨(old_family_survives E P i).mpr (transitive_all_survive h ht hnon hx i),
    fun hi => transitive_no_entailment h ht hn hnon hx hd i ((old_family_entails E P i).mp hi)⟩

-- Infinite witness space: integer labels, translated by integer offsets.
-- This is a generic example, not an asserted symmetry of historical theories.
def IntEvidence (_ : Int) : Prop := True
def IntAlternative (i x : Int) : Prop := x = i
def Translate (g x : Int) : Int := x + g

theorem int_respects : Respects IntEvidence IntAlternative Translate Translate := by
  constructor
  · intro g x hx
    exact True.intro
  · intro g i x hx hp
    change x = i at hp
    change x + g = i + g
    rw [hp]

theorem int_transitive : TransitiveMoves Translate := by
  intro i j
  have h : Translate (j - i) i = j := by
    change i + (j - i) = j
    omega
  rw [← h]
  have hr : Reach Translate i i := Reach.refl
  exact Reach.step hr (j - i)

theorem int_exhaustive : Exhaustive IntEvidence IntAlternative :=
  fun x _ => ⟨x, rfl⟩

theorem int_exclusive : Exclusive IntEvidence IntAlternative := by
  intro x hx i j hi hj
  change x = i at hi
  change x = j at hj
  exact hi.symm.trans hj

theorem int_has_other (i : Int) : ∃ j : Int, j ≠ i := by
  refine ⟨i + 1, ?_⟩
  omega

theorem int_all_indeterminate : ∀ i,
    SurvivesAt IntEvidence IntAlternative i ∧ ¬ EntailsAt IntEvidence IntAlternative i := by
  have he : ∃ x, IntEvidence x := ⟨0, True.intro⟩
  intro i
  exact ⟨transitive_all_survive int_respects int_transitive he int_exhaustive i,
    transitive_no_entailment int_respects int_transitive int_has_other he int_exhaustive int_exclusive i⟩

theorem int_no_selection : ∀ i, ¬ Selected IntEvidence IntAlternative i :=
  transitive_no_selection int_respects int_transitive int_has_other

theorem int_singleton_refinement_selects (k : Int) :
    Selected (fun x => IntEvidence x ∧ x = k) IntAlternative k := by
  constructor
  · exact ⟨k, ⟨True.intro, rfl⟩, rfl⟩
  · rintro j ⟨x, ⟨_, hx⟩, hj⟩
    change x = j at hj
    exact hj.symm.trans hx

theorem int_refinement_breaks_nonzero (k g : Int) (hg : g ≠ 0) : ¬ Translate g k = k := by
  change ¬ k + g = k
  omega

end OIT.PSRGeneralizedSymmetryAudit

-- #print axioms OIT.PSRGeneralizedSymmetryAudit.step_survives
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.reach_survives
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.mutual_reach_survival
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.exhaustive_has_survivor
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.transitive_all_survive
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.distinct_survivor_blocks_entailment
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.exclusive_entailment_blocks_other
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.selection_iff_entailment
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.selection_fixed
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.selected_reach_singleton
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.moving_blocks_selection
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.transitive_no_selection
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.transitive_no_entailment
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.refinement_respects
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.selection_breaks_every_mover
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.selection_break_witness
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.old_family_survives
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.old_family_entails
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.old_transitive_survival
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.old_transitive_indeterminacy
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_respects
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_transitive
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_exhaustive
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_exclusive
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_has_other
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_all_indeterminate
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_no_selection
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_singleton_refinement_selects
-- #print axioms OIT.PSRGeneralizedSymmetryAudit.int_refinement_breaks_nonzero
-- #eval Lean.versionString


/-! Universal semantic boundary audit. The generic layer quantifies over a
model space, not over predicates inside the object language. Its bridge
conditions do not certify independent epistemic warrant. The PSR application
inherits exactly the earlier Base and StrongPackage; OldUnique means at most
one PE, not existence of a PE. -/
namespace OIT.UniversalBoundaryAudit
universe u v w
open OIT.PSRConservativeExtensionAudit (OldProperty OldEntails OldUnique Admission
  ModelConservative NewEntails old_not_unique conservative_not_unique)
open OIT.PSRCircularityAudit (RelativeImplies RelativeEquivalent Admissible NewBridge
  CorePremise core_equivalent_unique core_admissible unique_admissible bridge_must_be_new)
open OIT.PSRMinimalPremiseAudit (Holds Sufficient Minimal Weakest AllAllowed
  exists_minimal_subset minimal_all_members_new exact_unrestricted_weakest)
open OIT.PSRBridgeIncomparabilityAudit (Both Neg BridgeAll BridgeNotAll Incomparable
  concrete_incomparable)
open OIT.PSREvidenceSelectionAudit (Underdetermined target_underdetermines)
open OIT.PSRSymmetryAudit (Scenario EvalOld)
open OIT.PSRGeneralizedSymmetryAudit (Respects TransitiveMoves Exhaustive Exclusive
  SurvivesAt EntailsAt Selected OldFamily old_transitive_indeterminacy
  selection_break_witness)

def Entails {X : Type u} (G T : X → Prop) : Prop := ∀ x, G x → T x

def Indeterminate {X : Type u} (G T : X → Prop) : Prop :=
  (∃ x, G x ∧ T x) ∧ (∃ x, G x ∧ ¬ T x)

def Bridge {X : Type u} (G B T : X → Prop) : Prop :=
  ∀ x, G x → B x → T x

def Nonvacuous {X : Type u} (G B : X → Prop) : Prop := ∃ x, G x ∧ B x

def LeastBridge {X : Type u} (G B T : X → Prop) : Prop :=
  Bridge G B T ∧ ∀ C : X → Prop, Bridge G C T → Bridge G C B

-- The exact classical boundary between sufficiency and countermodels.
theorem bridge_iff_no_countermodel {X : Type u} (G B T : X → Prop) :
    Bridge G B T ↔ ¬ ∃ x, G x ∧ B x ∧ ¬ T x := by
  classical
  constructor
  · rintro h ⟨x, hg, hb, hn⟩
    exact hn (h x hg hb)
  · intro h x hg hb
    by_contra hn
    exact h ⟨x, hg, hb, hn⟩

theorem indeterminate_iff_neither {X : Type u} (G T : X → Prop) :
    Indeterminate G T ↔ ¬ Entails G T ∧ ¬ Entails G (fun x => ¬ T x) := by
  classical
  constructor
  · rintro ⟨⟨x, hg, ht⟩, ⟨y, hy, hn⟩⟩
    exact ⟨fun h => hn (h y hy), fun h => h x hg ht⟩
  · rintro ⟨hp, hn⟩
    constructor
    · by_contra h
      apply hn
      intro x hg ht
      exact h ⟨x, hg, ht⟩
    · by_contra h
      apply hp
      intro x hg
      by_contra ht
      exact h ⟨x, hg, ht⟩

theorem bridge_excludes_every_countermodel {X : Type u} {G B T : X → Prop}
    (h : Bridge G B T) : ∀ x, G x → ¬ T x → ¬ B x :=
  fun x hg hn hb => hn (h x hg hb)

theorem indeterminate_bridge_new {X : Type u} {G B T : X → Prop}
    (hi : Indeterminate G T) (hb : Bridge G B T) : ¬ Entails G B := by
  rintro he
  obtain ⟨x, hg, hn⟩ := hi.2
  exact hn (hb x hg (he x hg))

-- Unrestricted least sufficient content is exactly the target modulo G.
theorem exact_least_bridge {X : Type u} (G B T : X → Prop) :
    LeastBridge G B T ↔ ∀ x, G x → (B x ↔ T x) := by
  constructor
  · intro h x hg
    exact ⟨h.1 x hg, h.2 T (fun _ _ ht => ht) x hg⟩
  · intro h
    exact ⟨fun x hg hb => (h x hg).mp hb,
      fun C hc x hg hc' => (h x hg).mpr (hc x hg hc')⟩

theorem least_bridge_nonvacuous {X : Type u} {G B T : X → Prop}
    (hi : Indeterminate G T) (hl : LeastBridge G B T) : Nonvacuous G B := by
  obtain ⟨x, hg, ht⟩ := hi.1
  exact ⟨x, hg, ((exact_least_bridge G B T).mp hl x hg).mpr ht⟩

-- Every finite model-space restriction preserving every old model
-- (indeed every refinement with a witness over each model) preserves entailment.
theorem conservative_refinement_boundary {X : Type u} {Y : Type v}
    (G T : X → Prop) (R : X → Y → Prop)
    (hc : ∀ x, G x → ∃ y, R x y) :
    (∀ x y, G x → R x y → T x) ↔ Entails G T := by
  constructor
  · intro h x hg
    obtain ⟨y, hr⟩ := hc x hg
    exact h x y hg hr
  · intro h x y hg _
    exact h x hg

-- Under a conservative refinement, both sides of indeterminacy survive.
theorem conservative_refinement_indeterminate {X : Type u} {Y : Type v}
    (G T : X → Prop) (R : X → Y → Prop)
    (hc : ∀ x, G x → ∃ y, R x y) (hi : Indeterminate G T) :
    (∃ x y, G x ∧ R x y ∧ T x) ∧ (∃ x y, G x ∧ R x y ∧ ¬ T x) := by
  obtain ⟨⟨x, hx, ht⟩, ⟨z, hz, hn⟩⟩ := hi
  obtain ⟨y, hy⟩ := hc x hx
  obtain ⟨w, hw⟩ := hc z hz
  exact ⟨⟨x, y, hx, hy, ht⟩, ⟨z, w, hz, hw, hn⟩⟩

-- If an admissible bridge establishes the target, indeterminacy of the
-- target need not imply that the bridge itself is determined by the target.
theorem target_evidence_preserves_bridges {X : Type u} {I : Type v}
    (G T : X → Prop) (P : I → X → Prop)
    (hs : ∀ i, Bridge G (P i) T)
    (ha : ∀ i, Nonvacuous G (P i)) :
    ∀ i, SurvivesAt (fun x => G x ∧ T x) P i := by
  intro i
  obtain ⟨x, hg, hp⟩ := ha i
  exact ⟨x, ⟨hg, hs i x hg hp⟩, hp⟩

theorem target_evidence_no_selection {X : Type u} {I : Type v}
    (G T : X → Prop) (P : I → X → Prop)
    (hs : ∀ i, Bridge G (P i) T) (ha : ∀ i, Nonvacuous G (P i))
    (hn : ∀ i : I, ∃ j, j ≠ i) : ∀ i, ¬ Selected (fun x => G x ∧ T x) P i := by
  intro i h
  obtain ⟨j, hj⟩ := hn i
  exact hj (h.2 j (target_evidence_preserves_bridges G T P hs ha j))

-- Integrated generic synthesis: an indeterminate target needs new bridge
-- content; a least bridge is equivalent to the target; selecting a bridge
-- among alternatives that respect the old evidence breaks every mover.
theorem universal_boundary {X : Type u} {I : Type v} {K : Type w}
    (G T B F : X → Prop) (P : I → X → Prop)
    (s : K → X → X) (a : K → I → I)
    (hi : Indeterminate G T) (hb : Bridge G B T) (hl : LeastBridge G B T)
    (hr : Respects (fun x => G x ∧ T x) P s a)
    {i : I} (hsel : Selected (fun x => (G x ∧ T x) ∧ F x) P i) :
    (¬ Entails G B) ∧ (∀ x, G x → (B x ↔ T x)) ∧
    (∀ k, a k i ≠ i → ∃ x, (G x ∧ T x) ∧ F x ∧ P i x ∧ ¬ F (s k x)) := by
  exact ⟨indeterminate_bridge_new hi hb, (exact_least_bridge G B T).mp hl,
    fun k hk => selection_break_witness hr hsel k hk⟩

-- Specialization to the verified PSR scenario class.
def AllScenarios (_ : Scenario) : Prop := True

theorem old_entails_iff_generic (T : OldProperty) :
    OldEntails T ↔ Entails AllScenarios (EvalOld T) := by
  constructor
  · intro h x _
    exact h x.carrier x.profile x.facts x.ground x.base x.strong
  · intro h A m D G hb hs
    exact h ⟨A, m, D, G, hb, hs⟩ True.intro

theorem old_admissible_iff_generic (T : OldProperty) :
    Admissible T ↔ Nonvacuous AllScenarios (EvalOld T) := by
  constructor
  · rintro ⟨A, m, D, G, hb, hs, ht⟩
    exact ⟨⟨A, m, D, G, hb, hs⟩, True.intro, ht⟩
  · rintro ⟨x, _, ht⟩
    exact ⟨x.carrier, x.profile, x.facts, x.ground, x.base, x.strong, ht⟩

theorem old_bridge_iff_generic (B T : OldProperty) :
    RelativeImplies B T ↔ Bridge AllScenarios (EvalOld B) (EvalOld T) := by
  constructor
  · intro h x _ hb
    exact h x.carrier x.profile x.facts x.ground x.base x.strong hb
  · intro h A m D G hb hs hB
    exact h ⟨A, m, D, G, hb, hs⟩ True.intro hB

theorem psr_target_indeterminate : Indeterminate AllScenarios (EvalOld OldUnique) := by
  classical
  constructor
  · exact (old_admissible_iff_generic OldUnique).mp unique_admissible
  · by_contra hn
    apply old_not_unique
    apply (old_entails_iff_generic OldUnique).mpr
    intro x hx
    by_contra ht
    exact hn ⟨x, hx, ht⟩

theorem psr_every_bridge_new (B : OldProperty) (h : RelativeImplies B OldUnique) :
    ¬ OldEntails B :=
  (bridge_must_be_new B OldUnique h old_not_unique).2

theorem psr_minimal_bridge_family {I : Type} (L : I → OldProperty) (s : Finset I)
    (hs : Sufficient L s OldUnique) (ha : Admissible (Holds L s)) :
    ∃ t : Finset I, t ⊆ s ∧ Minimal L t OldUnique ∧
      Admissible (Holds L t) ∧ ∀ i ∈ t, ¬ OldEntails (L i) := by
  obtain ⟨t, ht, hm⟩ := exists_minimal_subset L s OldUnique hs
  obtain ⟨A, m, D, G, hb, hstrong, hall⟩ := ha
  exact ⟨t, ht, hm, ⟨A, m, D, G, hb, hstrong, fun i hi => hall i (ht hi)⟩,
    minimal_all_members_new L t OldUnique hm⟩

theorem psr_unrestricted_least (B : OldProperty) :
    Weakest AllAllowed OldUnique B ↔ RelativeEquivalent B OldUnique :=
  exact_unrestricted_weakest OldUnique B

theorem psr_symmetry_boundary {I : Type v} {K : Type w}
    (E : OldProperty) (P : I → OldProperty) (s : K → Scenario → Scenario) (a : K → I → I)
    (hr : Respects (EvalOld E) (OldFamily P) s a) (ht : TransitiveMoves a)
    (hn : ∀ i : I, ∃ j, j ≠ i) (he : Admissible E)
    (hx : Exhaustive (EvalOld E) (OldFamily P)) (hd : Exclusive (EvalOld E) (OldFamily P)) :
    ∀ i, OIT.PSREvidenceSelectionAudit.Survives E (P i) ∧ ¬ RelativeImplies E (P i) :=
  old_transitive_indeterminacy E P s a hr ht hn he hx hd

-- A single theorem records the concrete boundary without asserting that
-- artificial example bridges are independently justified historical theories.
theorem psr_concrete_boundary :
    Indeterminate AllScenarios (EvalOld OldUnique) ∧
    Admissible CorePremise ∧ RelativeEquivalent CorePremise OldUnique ∧
    Weakest AllAllowed OldUnique CorePremise ∧
    Incomparable BridgeAll BridgeNotAll ∧
    Underdetermined OldUnique BridgeAll BridgeNotAll ∧
    (∀ B : OldProperty, RelativeImplies B OldUnique → ¬ OldEntails B) ∧
    (∀ E : Admission, ModelConservative E → ¬ NewEntails E OldUnique) := by
  exact ⟨psr_target_indeterminate, core_admissible, core_equivalent_unique,
    (psr_unrestricted_least CorePremise).mpr core_equivalent_unique,
    concrete_incomparable, target_underdetermines, psr_every_bridge_new,
    conservative_not_unique⟩

end OIT.UniversalBoundaryAudit

-- #print axioms OIT.UniversalBoundaryAudit.bridge_iff_no_countermodel
-- #print axioms OIT.UniversalBoundaryAudit.indeterminate_iff_neither
-- #print axioms OIT.UniversalBoundaryAudit.bridge_excludes_every_countermodel
-- #print axioms OIT.UniversalBoundaryAudit.indeterminate_bridge_new
-- #print axioms OIT.UniversalBoundaryAudit.exact_least_bridge
-- #print axioms OIT.UniversalBoundaryAudit.least_bridge_nonvacuous
-- #print axioms OIT.UniversalBoundaryAudit.conservative_refinement_boundary
-- #print axioms OIT.UniversalBoundaryAudit.conservative_refinement_indeterminate
-- #print axioms OIT.UniversalBoundaryAudit.target_evidence_preserves_bridges
-- #print axioms OIT.UniversalBoundaryAudit.target_evidence_no_selection
-- #print axioms OIT.UniversalBoundaryAudit.universal_boundary
-- #print axioms OIT.UniversalBoundaryAudit.old_entails_iff_generic
-- #print axioms OIT.UniversalBoundaryAudit.old_admissible_iff_generic
-- #print axioms OIT.UniversalBoundaryAudit.old_bridge_iff_generic
-- #print axioms OIT.UniversalBoundaryAudit.psr_target_indeterminate
-- #print axioms OIT.UniversalBoundaryAudit.psr_every_bridge_new
-- #print axioms OIT.UniversalBoundaryAudit.psr_minimal_bridge_family
-- #print axioms OIT.UniversalBoundaryAudit.psr_unrestricted_least
-- #print axioms OIT.UniversalBoundaryAudit.psr_symmetry_boundary
-- #print axioms OIT.UniversalBoundaryAudit.psr_concrete_boundary
-- #eval Lean.versionString

/-! Gel–Schmid audit: first-order semantic reconstructions, not a full
translation of Thomistic metaphysics or an assessment of abductive merits.
Sources: Gel, Religious Studies 58 (2022), 846–856, DOI 10.1017/S0034412521000482;
Schmid, Religious Studies 59 (2023), 63–77, section on explanatory power;
Gel, Religious Studies 59 (2023), 836–851, DOI 10.1017/S0034412522000713.
The separation relation represents a fixed admissible class of features.
The final reply's modal argument is not formalized here. OwnEssence is an
individual-valued proxy, not a theory of universals or divine simplicity.
The GSA reconstruction assumes distinct concrete rivals are wholly distinct
for the relevant causal contribution; no two-cycle is a separate premise.
-/
namespace OIT.GelSchmidAudit

def AtMostOne {A : Type} (P : A → Prop) : Prop :=
  ∀ x y, P x → P y → x = y

def RequiresSep {A : Type} (P : A → Prop) (D : A → A → Prop) : Prop :=
  ∀ x y, P x → P y → x ≠ y → D x y

def NoSep {A : Type} (P : A → Prop) (D : A → A → Prop) : Prop :=
  ∀ x y, P x → P y → ¬ D x y

theorem gel_valid {A : Type} (Act Esse : A → Prop) (D : A → A → Prop)
    (hAE : ∀ x, Act x → Esse x) (hN : NoSep Esse D)
    (hR : RequiresSep Esse D) : AtMostOne Act := by
  classical
  intro x y hx hy
  by_contra hn
  exact hN x y (hAE x hx) (hAE y hy) (hR x y (hAE x hx) (hAE y hy) hn)

theorem exact_individuation_bridge {A : Type} (P : A → Prop) (D : A → A → Prop)
    (hN : NoSep P D) : RequiresSep P D ↔ AtMostOne P := by
  constructor
  · exact gel_valid P P D (fun _ h => h) hN
  · intro h x y hx hy hn
    exact (hn (h x y hx hy)).elim

theorem pure_uniqueness_transfer {A : Type} (Act Esse : A → Prop)
    (hAE : ∀ x, Act x → Esse x) (hE : AtMostOne Esse) : AtMostOne Act :=
  fun x y hx hy => hE x y (hAE x hx) (hAE y hy)

-- Two pure esse objects in a model with no admitted differentiators.
theorem explicit_no_separation : NoSep (fun _ : Bool => True) (fun _ _ => False) :=
  fun _ _ _ _ h => h

theorem explicit_not_unique : ¬ AtMostOne (fun _ : Bool => True) := by
  intro h
  have e : false = true := h false true True.intro True.intro
  cases e

theorem explicit_missing_bridge : ¬ RequiresSep (fun _ : Bool => True) (fun _ _ => False) :=
  fun h => explicit_not_unique ((exact_individuation_bridge _ _ explicit_no_separation).mp h)

-- A differentiating feature is not automatically an added constituent.
-- The feature token may be identical to its bearer.
def FeatureDifference {A : Type} (H : A → A → Prop) (x y : A) : Prop :=
  ∃ f, H f x ∧ ¬ H f y

def DifferenceImpliesComposition {A : Type} (D : A → A → Prop) (C : A → Prop) : Prop :=
  ∀ x y, D x y → C x ∨ C y

theorem simple_argument_valid {A : Type} (Act C : A → Prop) (D : A → A → Prop)
    (hS : ∀ x, Act x → ¬ C x) (hR : RequiresSep Act D)
    (hC : DifferenceImpliesComposition D C) : AtMostOne Act := by
  classical
  intro x y hx hy
  by_contra hn
  exact (hC x y (hR x y hx hy hn)).elim (hS x hx) (hS y hy)

theorem self_feature_separates {A : Type} (x y : A) (hn : x ≠ y) :
    FeatureDifference (fun f z => f = z) x y :=
  ⟨x, rfl, hn⟩

theorem self_features_no_composition :
    RequiresSep (fun _ : Bool => True) (FeatureDifference (fun f z => f = z)) ∧
    (∀ x : Bool, ¬ (False : Prop)) ∧
    ¬ DifferenceImpliesComposition (FeatureDifference (fun f z : Bool => f = z)) (fun _ => False) := by
  refine ⟨fun x y _ _ hn => self_feature_separates x y hn, fun _ h => h, ?_⟩
  intro h
  have hn : false ≠ true := by decide
  exact (h false true (self_feature_separates false true hn)).elim id id

-- A distinctness witness via identity-dependent features is not claimed
-- to be a qualitative distinction or an acceptable Thomistic feature.
-- Own-essence identity and common-essence identity are distinct conditions.
def OwnIdentity {A : Type} (P : A → Prop) (ess : A → A) : Prop :=
  ∀ x, P x → x = ess x

def SharedEssence {A : Type} (P : A → Prop) (ess : A → A) : Prop :=
  ∀ x y, P x → P y → ess x = ess y

theorem own_and_shared_unique {A : Type} (P : A → Prop) (ess : A → A)
    (ho : OwnIdentity P ess) (hs : SharedEssence P ess) : AtMostOne P :=
  fun x y hx hy => (ho x hx).trans ((hs x y hx hy).trans (ho y hy).symm)

theorem unique_shared_essence {A : Type} (P : A → Prop) (ess : A → A)
    (h : AtMostOne P) : SharedEssence P ess :=
  fun x y hx hy => congrArg ess (h x y hx hy)

theorem exact_shared_essence {A : Type} (P : A → Prop) (ess : A → A)
    (ho : OwnIdentity P ess) : SharedEssence P ess ↔ AtMostOne P :=
  ⟨own_and_shared_unique P ess ho, unique_shared_essence P ess⟩

theorem own_identity_countermodel :
    OwnIdentity (fun _ : Bool => True) id ∧
    ¬ SharedEssence (fun _ : Bool => True) id ∧
    ¬ AtMostOne (fun _ : Bool => True) := by
  have ho : OwnIdentity (fun _ : Bool => True) id := fun _ _ => rfl
  exact ⟨ho, fun h => explicit_not_unique (own_and_shared_unique _ _ ho h), explicit_not_unique⟩

-- Distinct persons can map to one being; not a complete Trinity model.
theorem being_identity_not_person_identity :
    ∃ b : Bool → Unit, (∀ x y, b x = b y) ∧ ∃ x y, x ≠ y ∧ b x = b y := by
  exact ⟨fun _ => (), fun _ _ => rfl, false, true, by decide, rfl⟩

-- A separate route in Gel's reply, following Leftow: exclusive universal
-- causal source. Model only the contribution relation and no two-cycle.
def GSA {A : Type} (Concrete : A → Prop) (C : A → A → Prop) (x : A) : Prop :=
  Concrete x ∧ ∀ y, Concrete y → x ≠ y → C x y ∧ ∀ z, C z y → z = x

theorem gsa_unique_no_cycle {A : Type} (Concrete : A → Prop) (C : A → A → Prop)
    (hc : ∀ x y, C x y → ¬ C y x) : AtMostOne (GSA Concrete C) := by
  classical
  intro x y hx hy
  by_contra hn
  exact hc x y (hx.2 y hy.1 hn).1 (hy.2 x hx.1 (Ne.symm hn)).1

theorem perfect_gsa_unique {A : Type} (Perfect Concrete : A → Prop) (C : A → A → Prop)
    (hp : ∀ x, Perfect x → GSA Concrete C x)
    (hc : ∀ x y, C x y → ¬ C y x) : AtMostOne Perfect :=
  pure_uniqueness_transfer Perfect (GSA Concrete C) hp (gsa_unique_no_cycle Concrete C hc)

theorem perfect_without_gsa_countermodel :
    ¬ AtMostOne (fun _ : Bool => True) ∧
    (∀ x y : Bool, False → ¬ False) :=
  ⟨explicit_not_unique, fun _ _ h => False.elim h⟩

-- If at least one first cause exists and all first causes satisfy the
-- chosen uniqueness predicate, at-most-one gives exactly one first cause.
theorem first_cause_count {A : Type} (First P : A → Prop)
    (hex : ∃ x, First x) (hP : ∀ x, First x → P x)
    (hu : AtMostOne P) : ∃ x, First x ∧ ∀ y, First y → y = x := by
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, hx, fun y hy => hu y x (hP y hy) (hP x hx)⟩

-- Integrate the existing, specifically formalized strong PSR package.
open OIT.GeneralIndividuationAudit
open OIT.PSRIndiscerniblesAudit (explicit_base)
open OIT.StrongPSRAudit (StrongPackage explicit_strong)
open OIT.FormulaBoundaryAudit (Base)

theorem old_core_no_separation {A : Type} (m : Profile A) :
    NoSep (PE m) (DistinctProfiles m) :=
  fun x y hx hy => pure_no_separation m x y hx hy

theorem old_core_exact_bridge {A : Type} (m : Profile A) :
    RequiresSep (PE m) (DistinctProfiles m) ↔ OIT.GeneralIndividuationAudit.Unique m :=
  exact_individuation_bridge (PE m) (DistinctProfiles m) (old_core_no_separation m)

theorem strong_psr_missing_gel_bridge :
    Base psrModel ∧ StrongPackage psrModel dn gd ∧
    NoSep (PE psrModel) (DistinctProfiles psrModel) ∧
    ¬ RequiresSep (PE psrModel) (DistinctProfiles psrModel) ∧
    ¬ OIT.GeneralIndividuationAudit.Unique psrModel := by
  exact ⟨explicit_base, explicit_strong, old_core_no_separation psrModel,
    fun h => psr_not_unique ((old_core_exact_bridge psrModel).mp h), psr_not_unique⟩

end OIT.GelSchmidAudit

-- #print axioms OIT.GelSchmidAudit.gel_valid
-- #print axioms OIT.GelSchmidAudit.exact_individuation_bridge
-- #print axioms OIT.GelSchmidAudit.pure_uniqueness_transfer
-- #print axioms OIT.GelSchmidAudit.explicit_no_separation
-- #print axioms OIT.GelSchmidAudit.explicit_not_unique
-- #print axioms OIT.GelSchmidAudit.explicit_missing_bridge
-- #print axioms OIT.GelSchmidAudit.simple_argument_valid
-- #print axioms OIT.GelSchmidAudit.self_feature_separates
-- #print axioms OIT.GelSchmidAudit.self_features_no_composition
-- #print axioms OIT.GelSchmidAudit.own_and_shared_unique
-- #print axioms OIT.GelSchmidAudit.unique_shared_essence
-- #print axioms OIT.GelSchmidAudit.exact_shared_essence
-- #print axioms OIT.GelSchmidAudit.own_identity_countermodel
-- #print axioms OIT.GelSchmidAudit.being_identity_not_person_identity
-- #print axioms OIT.GelSchmidAudit.gsa_unique_no_cycle
-- #print axioms OIT.GelSchmidAudit.perfect_gsa_unique
-- #print axioms OIT.GelSchmidAudit.perfect_without_gsa_countermodel
-- #print axioms OIT.GelSchmidAudit.first_cause_count
-- #print axioms OIT.GelSchmidAudit.old_core_no_separation
-- #print axioms OIT.GelSchmidAudit.old_core_exact_bridge
-- #print axioms OIT.GelSchmidAudit.strong_psr_missing_gel_bridge
-- #eval Lean.versionString

/-! Gel strongest-defense audit. Source: Gel, Religious Studies 59 (2023),
836–851, DOI 10.1017/S0034412522000713, sections on simplicity and perfection,
and n. 24. GSA and the no-cycle premise are source-inspired reconstructions.
The common-effect argument and the received-token scheme below are new
steelman variants, not quotations or claims that Gel explicitly used them.
All predicates/functions are fixed first-order interpretations; theorems
quantify over interpretations in the metatheory. No modal argument is tested.
-/
namespace OIT.GelStrongestDefenseAudit
open OIT.GelSchmidAudit (AtMostOne RequiresSep NoSep GSA OwnIdentity SharedEssence)

-- A weaker source-property: every other concrete substance depends on x.
-- Neither exclusive causal contribution nor a discernibility premise is used.
def UniversalSource {A : Type} (Concrete : A → Prop) (C : A → A → Prop) (x : A) : Prop :=
  Concrete x ∧ ∀ y, Concrete y → x ≠ y → C x y

def NoTwoCycle {A : Type} (C : A → A → Prop) : Prop :=
  ∀ x y, C x y → ¬ C y x

theorem gsa_implies_universal {A : Type} (Concrete : A → Prop) (C : A → A → Prop)
    (x : A) (h : GSA Concrete C x) : UniversalSource Concrete C x :=
  ⟨h.1, fun y hy hn => (h.2 y hy hn).1⟩

theorem universal_source_unique {A : Type} (Concrete : A → Prop) (C : A → A → Prop)
    (hc : NoTwoCycle C) : AtMostOne (UniversalSource Concrete C) := by
  classical
  intro x y hx hy
  by_contra hn
  exact hc x y (hx.2 y hy.1 hn) (hy.2 x hx.1 (Ne.symm hn))

theorem perfect_universal_unique {A : Type} (Perfect Concrete : A → Prop) (C : A → A → Prop)
    (hp : ∀ x, Perfect x → UniversalSource Concrete C x) (hc : NoTwoCycle C) :
    AtMostOne Perfect :=
  fun x y hx hy => universal_source_unique Concrete C hc x y (hp x hx) (hp y hy)

-- A two-element model where even exclusive GSA holds for both rivals.
-- This isolates the prohibition on reciprocal causation as a real premise.
def reciprocal (x y : Bool) : Prop := x ≠ y

theorem reciprocal_gsa (x : Bool) : GSA (fun _ : Bool => True) reciprocal x := by
  refine ⟨True.intro, ?_⟩
  intro y _ hn
  refine ⟨hn, ?_⟩
  intro z hz
  cases x <;> cases y <;> cases z <;> simp_all [reciprocal]

theorem reciprocal_not_no_cycle : ¬ NoTwoCycle reciprocal := by
  intro h
  exact h false true (by decide : false ≠ true) (by decide : true ≠ false)

theorem reciprocal_gsa_not_unique : ¬ AtMostOne (GSA (fun _ : Bool => True) reciprocal) := by
  intro h
  have e : false = true := h false true (reciprocal_gsa false) (reciprocal_gsa true)
  cases e

-- An alternative steelman: no need to assume each candidate causes its rival.
-- A shared effect with a unique source suffices, if each candidate causes it.
def CommonEffect {A : Type} (P : A → Prop) (C : A → A → Prop) (e : A) : Prop :=
  ∀ x, P x → C x e

def ExclusiveEffect {A : Type} (C : A → A → Prop) (e : A) : Prop :=
  ∀ x y, C x e → C y e → x = y

theorem common_exclusive_unique {A : Type} (P : A → Prop) (C : A → A → Prop) (e : A)
    (ha : CommonEffect P C e) (he : ExclusiveEffect C e) : AtMostOne P :=
  fun x y hx hy => he x y (ha x hx) (ha y hy)

-- Exclusivity only among the chosen candidates is exactly uniqueness,
-- given the common-effect assumption. Global exclusivity is stronger.
def CandidateExclusive {A : Type} (P : A → Prop) (C : A → A → Prop) (e : A) : Prop :=
  ∀ x y, P x → P y → C x e → C y e → x = y

theorem exact_candidate_exclusivity {A : Type} (P : A → Prop) (C : A → A → Prop) (e : A)
    (ha : CommonEffect P C e) : CandidateExclusive P C e ↔ AtMostOne P := by
  constructor
  · intro h x y hx hy
    exact h x y hx hy (ha x hx) (ha y hy)
  · intro h x y hx hy _ _
    exact h x y hx hy

inductive ToyNode where
  | left | right | effect
  deriving DecidableEq

def ToyRoot : ToyNode → Prop
  | .left => True
  | .right => True
  | .effect => False

def ToyCause (x y : ToyNode) : Prop := ToyRoot x ∧ y = .effect

theorem toy_common_effect : CommonEffect ToyRoot ToyCause ToyNode.effect :=
  fun _ h => ⟨h, rfl⟩

theorem toy_no_cycle : NoTwoCycle ToyCause := by
  intro x y h hy
  have hh : y = ToyNode.effect := h.2
  subst y
  exact hy.1

theorem toy_roots_plural : ¬ AtMostOne ToyRoot := by
  intro h
  have e : ToyNode.left = ToyNode.right := h ToyNode.left ToyNode.right True.intro True.intro
  cases e

theorem toy_not_exclusive : ¬ ExclusiveEffect ToyCause ToyNode.effect :=
  fun h => toy_roots_plural (common_exclusive_unique ToyRoot ToyCause _ toy_common_effect h)

theorem toy_exclusive_not_needed_for_no_cycle :
    NoTwoCycle ToyCause ∧ CommonEffect ToyRoot ToyCause ToyNode.effect ∧ ¬ AtMostOne ToyRoot :=
  ⟨toy_no_cycle, toy_common_effect, toy_roots_plural⟩

-- Perfection as maximality vs strict superiority. Maximality permits ties.
def Maximal {A : Type} (Better : A → A → Prop) (x : A) : Prop := ∀ y, ¬ Better y x

def StrictBest {A : Type} (Better : A → A → Prop) (x : A) : Prop :=
  ∀ y, x ≠ y → Better x y

theorem strict_best_unique {A : Type} (Better : A → A → Prop) (h : NoTwoCycle Better) :
    AtMostOne (StrictBest Better) := by
  classical
  intro x y hx hy
  by_contra hn
  exact h x y (hx y hn) (hy x (Ne.symm hn))

theorem maximal_tie_countermodel :
    NoTwoCycle (fun _ _ : Bool => False) ∧
    (∀ x : Bool, Maximal (fun _ _ => False) x) ∧
    ¬ AtMostOne (Maximal (fun _ _ : Bool => False)) := by
  refine ⟨fun _ _ h => False.elim h, fun _ _ h => h, ?_⟩
  intro h
  have e : false = true := h false true (fun _ hf => hf) (fun _ hf => hf)
  cases e

theorem maximal_and_strict_best_unique {A : Type} (Better : A → A → Prop) (x y : A)
    (hx : StrictBest Better x) (hy : Maximal Better y) : x = y := by
  classical
  by_contra hn
  exact hy x (hx y hn)

-- A reception-based variant inspired by Gel n. 24: the act is multiplied
-- only via reception. The pairwise bridge is deliberately explicit.
open OIT.GeneralIndividuationAudit (Profile PE Received psrModel dn gd psr_not_unique)
open OIT.FormulaBoundaryAudit (Base)
open OIT.StrongPSRAudit (StrongPackage explicit_strong)
open OIT.PSRIndiscerniblesAudit (explicit_base)

def MultiplicationNeedsReception {A : Type} (m : Profile A) : Prop :=
  ∀ x y, m.act x → m.act y → x ≠ y → Received m x ∨ Received m y

def PureMultiplicationNeedsReception {A : Type} (m : Profile A) : Prop :=
  ∀ x y, PE m x → PE m y → x ≠ y → Received m x ∨ Received m y

theorem reception_bridge_unique {A : Type} (m : Profile A)
    (h : PureMultiplicationNeedsReception m) : OIT.GeneralIndividuationAudit.Unique m := by
  classical
  intro x y hx hy
  by_contra hn
  exact (h x y hx hy hn).elim hx.2.2 hy.2.2

theorem exact_pure_reception_bridge {A : Type} (m : Profile A) :
    PureMultiplicationNeedsReception m ↔ OIT.GeneralIndividuationAudit.Unique m := by
  constructor
  · exact reception_bridge_unique m
  · intro h x y hx hy hn
    exact (hn (h x y hx hy)).elim

theorem general_reception_implies_pure {A : Type} (m : Profile A)
    (h : MultiplicationNeedsReception m) : PureMultiplicationNeedsReception m :=
  fun x y hx hy hn => h x y hx.1 hy.1 hn

theorem psr_missing_reception_bridge : Base psrModel ∧ StrongPackage psrModel dn gd ∧
    ¬ MultiplicationNeedsReception psrModel := by
  refine ⟨explicit_base, explicit_strong, ?_⟩
  intro h
  exact psr_not_unique (reception_bridge_unique psrModel (general_reception_implies_pure psrModel h))

end OIT.GelStrongestDefenseAudit

#print axioms OIT.GelStrongestDefenseAudit.gsa_implies_universal
#print axioms OIT.GelStrongestDefenseAudit.universal_source_unique
#print axioms OIT.GelStrongestDefenseAudit.perfect_universal_unique
#print axioms OIT.GelStrongestDefenseAudit.reciprocal_gsa
#print axioms OIT.GelStrongestDefenseAudit.reciprocal_not_no_cycle
#print axioms OIT.GelStrongestDefenseAudit.reciprocal_gsa_not_unique
#print axioms OIT.GelStrongestDefenseAudit.common_exclusive_unique
#print axioms OIT.GelStrongestDefenseAudit.exact_candidate_exclusivity
#print axioms OIT.GelStrongestDefenseAudit.toy_common_effect
#print axioms OIT.GelStrongestDefenseAudit.toy_no_cycle
#print axioms OIT.GelStrongestDefenseAudit.toy_roots_plural
#print axioms OIT.GelStrongestDefenseAudit.toy_not_exclusive
#print axioms OIT.GelStrongestDefenseAudit.toy_exclusive_not_needed_for_no_cycle
#print axioms OIT.GelStrongestDefenseAudit.strict_best_unique
#print axioms OIT.GelStrongestDefenseAudit.maximal_tie_countermodel
#print axioms OIT.GelStrongestDefenseAudit.maximal_and_strict_best_unique
#print axioms OIT.GelStrongestDefenseAudit.reception_bridge_unique
#print axioms OIT.GelStrongestDefenseAudit.exact_pure_reception_bridge
#print axioms OIT.GelStrongestDefenseAudit.general_reception_implies_pure
#print axioms OIT.GelStrongestDefenseAudit.psr_missing_reception_bridge
#eval Lean.versionString


/-! Joint satisfiability audit, motivated by the ex falso objection.
Each packet is a conjunction of the actual named premises used in a
specified reconstruction. We do NOT conjoin mutually rival metaphysical
hypotheses or claim satisfiability of the entirety of Aquinas or Gel.
Witnesses are concrete finite interpretations. The strong PSR is the
specific 11-field structural package already defined, not unrestricted PSR.
The causal graph and the explanation graph are distinct relations.
-/
namespace OIT.JointSatisfiabilityAudit

open OIT.GeneralIndividuationAudit
open OIT.FormulaBoundaryAudit (Base)
open OIT.PSRIndiscerniblesAudit (CoreBridge explicit_base)
open OIT.StrongPSRAudit (StrongPackage explicit_strong NoChain package_no_chain
  no_chain_wf no_chain_irrefl no_chain_trans strong_core_iff)
open OIT.GelSchmidAudit (AtMostOne NoSep RequiresSep GSA OwnIdentity SharedEssence
  DifferenceImpliesComposition)
open OIT.GelStrongestDefenseAudit (NoTwoCycle UniversalSource CommonEffect ExclusiveEffect
  Maximal StrictBest MultiplicationNeedsReception)

def GeneralPacket {A : Type} (m : Profile A) : Prop :=
  P m ∧ Pstar m ∧ (∃ x, PE m x)

theorem general_joint_satisfiable :
    ∃ (A : Type) (m : Profile A), GeneralPacket m ∧ Unique m :=
  ⟨Fin 3, positive, ⟨pstar_implies_p positive positive_pstar, positive_pstar,
    ⟨0, positive_pure⟩⟩, positive_unique⟩

theorem general_nonvacuous :
    GeneralPacket positive ∧ ∃ x y, positive.act x ∧ positive.act y ∧ x ≠ y :=
  ⟨⟨pstar_implies_p positive positive_pstar, positive_pstar, ⟨0, positive_pure⟩⟩,
    0, 1, True.intro, True.intro, by decide⟩

theorem restricted_joint_independence :
    (∃ (A : Type) (m : Profile A), Base m ∧ Unique m) ∧
    (∃ (A : Type) (m : Profile A), Base m ∧ ¬ Unique m) := by
  obtain ⟨⟨A, m, hc, he, hu⟩, ⟨B, n, hd, hf, hn⟩⟩ := relative_independence
  exact ⟨⟨A, m, ⟨hc, he⟩, hu⟩, ⟨B, n, ⟨hd, hf⟩, hn⟩⟩

def PSRPacket {A : Type} (m : Profile A) (D : A → A → A → Prop)
    (G : A → A → Prop) : Prop :=
  Base m ∧ StrongPackage m D G ∧ WellFounded G ∧ NoChain G ∧
    (∀ x, ¬ G x x) ∧ (∀ x y z, G x y → G y z → G x z)

theorem psr_packet_of_strong {A : Type} (m : Profile A) (D : A → A → A → Prop)
    (G : A → A → Prop) (hb : Base m) (hs : StrongPackage m D G) :
    PSRPacket m D G := by
  have hn := package_no_chain m D G hs
  exact ⟨hb, hs, no_chain_wf G hn, hn, no_chain_irrefl G hn, no_chain_trans G hn⟩

-- Preserve the two act codes and every difference-fact and ground edge.
-- Only act 1 receives an added-difference profile; act 0 remains pure.
def separatedPSR : Profile (Fin 6) where
  act := psrModel.act
  diff := fun d x => d = 1 ∧ x = 1
  recv := fun _ _ => False

theorem separated_pure_zero : PE separatedPSR 0 := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    exact (by decide : (0 : Fin 6) ≠ 1) hd.2
  · rintro ⟨r, hr⟩
    exact hr

theorem separated_nonpure_one : ¬ PE separatedPSR 1 :=
  fun h => h.2.1 ⟨1, rfl, rfl⟩

theorem separated_pure_iff (x : Fin 6) : PE separatedPSR x ↔ x = 0 := by
  constructor
  · intro hx
    have ha : x = 0 ∨ x = 1 := hx.1
    rcases ha with h | h
    · exact h
    · subst x
      exact (separated_nonpure_one hx).elim
  · intro h
    subst x
    exact separated_pure_zero

theorem separated_nonpure_iff (x : Fin 6) (ha : separatedPSR.act x)
    (hp : ¬ PE separatedPSR x) : x = 1 := by
  change x = 0 ∨ x = 1 at ha
  rcases ha with h | h
  · exact (hp ((separated_pure_iff x).mpr h)).elim
  · exact h

theorem separated_base : Base separatedPSR := by
  refine ⟨?_, ⟨0, separated_pure_zero⟩⟩
  intro x y hx hy hnx hny hne
  exact (hne ((separated_nonpure_iff x hx hnx).trans
    (separated_nonpure_iff y hy hny).symm)).elim

theorem separated_unique : Unique separatedPSR :=
  fun x y hx hy => ((separated_pure_iff x).mp hx).trans
    ((separated_pure_iff y).mp hy).symm

-- Every one of the 11 strong PSR fields is retained. Fields involving
-- the profile refer only to the act predicate, which is unchanged.
theorem separated_strong : StrongPackage separatedPSR dn gd :=
  ⟨explicit_strong.coverage, explicit_strong.explained, explicit_strong.factive,
    explicit_strong.externalFacts, explicit_strong.externalGrounds,
    explicit_strong.uniqueFact, explicit_strong.specificFact,
    explicit_strong.uniqueGround, explicit_strong.specificGround,
    explicit_strong.onlyFacts, explicit_strong.nonFactGround⟩

theorem separated_core_bridge : CoreBridge separatedPSR dn gd :=
  (strong_core_iff separatedPSR dn gd separated_strong separated_base).mpr separated_unique

theorem separated_general : Pstar separatedPSR :=
  (pstar_split separatedPSR).mpr ⟨separated_base.1, separated_unique⟩

theorem psr_positive_joint :
    PSRPacket separatedPSR dn gd ∧ CoreBridge separatedPSR dn gd ∧
    GeneralPacket separatedPSR ∧ Unique separatedPSR :=
  ⟨psr_packet_of_strong separatedPSR dn gd separated_base separated_strong,
    separated_core_bridge,
    ⟨pstar_implies_p separatedPSR separated_general, separated_general,
      ⟨0, separated_pure_zero⟩⟩, separated_unique⟩

-- The positive witness actually has two distinct acts, two difference
-- facts and two distinct grounds, rather than vacuous coverage.
theorem psr_positive_nonvacuous :
    separatedPSR.act 0 ∧ separatedPSR.act 1 ∧ (0 : Fin 6) ≠ 1 ∧
    dn 2 0 1 ∧ dn 3 1 0 ∧ gd 4 2 ∧ gd 5 3 ∧ (4 : Fin 6) ≠ 5 :=
  ⟨Or.inl rfl, Or.inr rfl, by decide, Or.inl ⟨rfl, rfl, rfl⟩,
    Or.inr ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
    Or.inr ⟨rfl, rfl⟩, by decide⟩

theorem psr_negative_joint :
    PSRPacket psrModel dn gd ∧ ¬ CoreBridge psrModel dn gd ∧ ¬ Unique psrModel :=
  ⟨psr_packet_of_strong psrModel dn gd explicit_base explicit_strong,
    fun h => psr_not_unique ((strong_core_iff psrModel dn gd explicit_strong explicit_base).mp h),
    psr_not_unique⟩

theorem strong_joint_independence :
    (∃ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
      PSRPacket m D G ∧ Unique m) ∧
    (∃ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
      PSRPacket m D G ∧ ¬ Unique m) :=
  ⟨⟨Fin 6, separatedPSR, dn, gd, psr_positive_joint.1, separated_unique⟩,
   ⟨Fin 6, psrModel, dn, gd, psr_negative_joint.1, psr_not_unique⟩⟩

theorem strong_with_bridge_satisfiable :
    ∃ (A : Type) (m : Profile A) (D : A → A → A → Prop) (G : A → A → Prop),
      PSRPacket m D G ∧ CoreBridge m D G :=
  ⟨Fin 6, separatedPSR, dn, gd, psr_positive_joint.1, separated_core_bridge⟩

-- Gel reconstruction: all three premises, existence, and a genuinely
-- distinct non-candidate in the domain. Not a full historical theory.
def GelPacket {A : Type} (Act Esse : A → Prop) (D : A → A → Prop) : Prop :=
  (∀ x, Act x → Esse x) ∧ NoSep Esse D ∧ RequiresSep Esse D ∧ (∃ x, Act x)

theorem gel_joint_satisfiable :
    GelPacket (PE separatedPSR) (PE separatedPSR) (DistinctProfiles separatedPSR) ∧
      AtMostOne (PE separatedPSR) :=
  ⟨⟨fun _ h => h, OIT.GelSchmidAudit.old_core_no_separation separatedPSR,
    (OIT.GelSchmidAudit.old_core_exact_bridge separatedPSR).mpr separated_unique,
    ⟨0, separated_pure_zero⟩⟩, separated_unique⟩

def OwnPacket {A : Type} (P : A → Prop) (e : A → A) : Prop :=
  OwnIdentity P e ∧ SharedEssence P e ∧ (∃ x, P x)

theorem essence_joint_satisfiable :
    OwnPacket (PE separatedPSR) id ∧ AtMostOne (PE separatedPSR) :=
  ⟨⟨fun _ _ => rfl,
    OIT.GelSchmidAudit.unique_shared_essence (PE separatedPSR) id separated_unique,
    ⟨0, separated_pure_zero⟩⟩, separated_unique⟩

def SimplePacket {A : Type} (P C : A → Prop) (D : A → A → Prop) : Prop :=
  (∀ x, P x → ¬ C x) ∧ RequiresSep P D ∧
    DifferenceImpliesComposition D C ∧ (∃ x, P x)

theorem simplicity_joint_satisfiable :
    SimplePacket (PE separatedPSR) (Added separatedPSR)
      (fun x y => Added separatedPSR x ∨ Added separatedPSR y) ∧
      AtMostOne (PE separatedPSR) := by
  refine ⟨⟨fun x hx => hx.2.1, ?_, fun _ _ h => h,
    ⟨0, separated_pure_zero⟩⟩, separated_unique⟩
  intro x y hx hy hn
  exact (hn (separated_unique x y hx hy)).elim

-- A real asymmetric causal edge in a two-object model.
def Candidate (x : Bool) : Prop := x = false
def Concrete (_ : Bool) : Prop := True
def Cause (x y : Bool) : Prop := x = false ∧ y = true

theorem cause_no_two_cycle : NoTwoCycle Cause := by
  intro x y h k
  exact (by decide : (false : Bool) ≠ true) (h.1.symm.trans k.2)

theorem candidate_gsa : ∀ x, Candidate x → GSA Concrete Cause x := by
  intro x hx
  change x = false at hx
  subst x
  refine ⟨True.intro, ?_⟩
  intro y _ hn
  have hy : y = true := by
    cases y
    · exact (hn rfl).elim
    · rfl
  exact ⟨⟨rfl, hy⟩, fun z hz => hz.1⟩

theorem gsa_joint_satisfiable :
    (∀ x, Candidate x → GSA Concrete Cause x) ∧ NoTwoCycle Cause ∧
      (∃ x, Candidate x) ∧ Cause false true ∧ AtMostOne Candidate :=
  ⟨candidate_gsa, cause_no_two_cycle, ⟨false, rfl⟩, ⟨rfl, rfl⟩,
    OIT.GelSchmidAudit.perfect_gsa_unique Candidate Concrete Cause candidate_gsa cause_no_two_cycle⟩

theorem universal_joint_satisfiable :
    (∀ x, Candidate x → UniversalSource Concrete Cause x) ∧
      NoTwoCycle Cause ∧ (∃ x, Candidate x) ∧ Cause false true :=
  ⟨fun x hx => OIT.GelStrongestDefenseAudit.gsa_implies_universal Concrete Cause x
    (candidate_gsa x hx), cause_no_two_cycle, ⟨false, rfl⟩, ⟨rfl, rfl⟩⟩

theorem common_effect_joint_satisfiable :
    CommonEffect Candidate Cause true ∧ ExclusiveEffect Cause true ∧
      (∃ x, Candidate x) ∧ Cause false true ∧ AtMostOne Candidate :=
  ⟨fun x hx => ⟨hx, rfl⟩, fun x y hx hy => hx.1.trans hy.1.symm,
    ⟨false, rfl⟩, ⟨rfl, rfl⟩,
    fun x y hx hy => hx.trans hy.symm⟩

theorem perfection_joint_satisfiable :
    NoTwoCycle Cause ∧ StrictBest Cause false ∧ Maximal Cause false ∧
      AtMostOne (StrictBest Cause) := by
  refine ⟨cause_no_two_cycle, ?_, ?_,
    OIT.GelStrongestDefenseAudit.strict_best_unique Cause cause_no_two_cycle⟩
  · intro y hn
    cases y
    · exact (hn rfl).elim
    · exact ⟨rfl, rfl⟩
  · intro y hy
    exact (by decide : (false : Bool) ≠ true) hy.2

theorem reception_joint_satisfiable :
    MultiplicationNeedsReception separatedPSR ↔ False := by
  -- This particular positive PSR model has a nonpure but unreceived act.
  -- The GENERAL reception claim is stronger than pure uniqueness.
  constructor
  · intro h
    have hr := h 0 1 (Or.inl rfl) (Or.inr rfl) (by decide)
    rcases hr with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hr
    · exact hr
  · exact False.elim

-- Positive witness for the GENERAL reception bridge: act 1 is received.
def receivedProfile : Profile Bool where
  act := fun _ => True
  diff := fun _ _ => False
  recv := fun x r => x = true ∧ r = false

theorem received_pure : PE receivedProfile false :=
  ⟨True.intro, fun ⟨_, h⟩ => h,
    fun ⟨_, h⟩ => (by decide : (false : Bool) ≠ true) h.1⟩

theorem received_general_bridge : MultiplicationNeedsReception receivedProfile := by
  intro x y _ _ hn
  cases x <;> cases y
  · exact (hn rfl).elim
  · exact Or.inr ⟨false, rfl, rfl⟩
  · exact Or.inl ⟨false, rfl, rfl⟩
  · exact (hn rfl).elim

theorem received_joint_satisfiable :
    MultiplicationNeedsReception receivedProfile ∧ (∃ x, PE receivedProfile x) ∧
      receivedProfile.act false ∧ receivedProfile.act true ∧
      Unique receivedProfile :=
  ⟨received_general_bridge, ⟨false, received_pure⟩, True.intro, True.intro,
    OIT.GelStrongestDefenseAudit.reception_bridge_unique receivedProfile
      (OIT.GelStrongestDefenseAudit.general_reception_implies_pure receivedProfile
        received_general_bridge)⟩

-- Satisfiability is a semantic witness, not just absence of sorryAx.
theorem packet_not_ex_falso {W : Type} (Packet : W → Prop)
    (h : ∃ w, Packet w) : ¬ (∀ w, Packet w → False) := by
  intro hn
  obtain ⟨w, hw⟩ := h
  exact hn w hw

theorem inconsistent_packet_ex_falso {W : Type} (Packet Q : W → Prop)
    (h : ¬ ∃ w, Packet w) : ∀ w, Packet w → Q w :=
  fun w hw => (h ⟨w, hw⟩).elim

end OIT.JointSatisfiabilityAudit

#print axioms OIT.JointSatisfiabilityAudit.general_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.general_nonvacuous
#print axioms OIT.JointSatisfiabilityAudit.restricted_joint_independence
#print axioms OIT.JointSatisfiabilityAudit.psr_packet_of_strong
#print axioms OIT.JointSatisfiabilityAudit.separated_pure_zero
#print axioms OIT.JointSatisfiabilityAudit.separated_nonpure_one
#print axioms OIT.JointSatisfiabilityAudit.separated_pure_iff
#print axioms OIT.JointSatisfiabilityAudit.separated_nonpure_iff
#print axioms OIT.JointSatisfiabilityAudit.separated_base
#print axioms OIT.JointSatisfiabilityAudit.separated_unique
#print axioms OIT.JointSatisfiabilityAudit.separated_strong
#print axioms OIT.JointSatisfiabilityAudit.separated_core_bridge
#print axioms OIT.JointSatisfiabilityAudit.separated_general
#print axioms OIT.JointSatisfiabilityAudit.psr_positive_joint
#print axioms OIT.JointSatisfiabilityAudit.psr_positive_nonvacuous
#print axioms OIT.JointSatisfiabilityAudit.psr_negative_joint
#print axioms OIT.JointSatisfiabilityAudit.strong_joint_independence
#print axioms OIT.JointSatisfiabilityAudit.strong_with_bridge_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.gel_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.essence_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.simplicity_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.cause_no_two_cycle
#print axioms OIT.JointSatisfiabilityAudit.candidate_gsa
#print axioms OIT.JointSatisfiabilityAudit.gsa_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.universal_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.common_effect_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.perfection_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.reception_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.received_pure
#print axioms OIT.JointSatisfiabilityAudit.received_general_bridge
#print axioms OIT.JointSatisfiabilityAudit.received_joint_satisfiable
#print axioms OIT.JointSatisfiabilityAudit.packet_not_ex_falso
#print axioms OIT.JointSatisfiabilityAudit.inconsistent_packet_ex_falso
#eval Lean.versionString
