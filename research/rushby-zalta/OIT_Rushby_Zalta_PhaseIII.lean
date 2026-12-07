import Lean

/-!
Phase III: Generalized Entitlement Audit.
An OIT extension, NOT a definition attributed to Rushby, Oppenheimer or Zalta.
X is a space of interpretations, I indexes evidential sources (not sentences).
The caller supplies provenance eligibility. No claim is made that this policy
decides real epistemic entitlement or that extensional equivalence is circularity.
No object-language quantification over predicates is needed.
-/
namespace OIT.RushbyZaltaPhaseIII

universe u v
abbrev Formula (X : Type u) := X → Prop
def Entails {X : Type u} (p q : Formula X) : Prop := ∀ x, p x → q x
def Ind {X : Type u} (p q : Formula X) : Prop :=
  (∃ x, p x ∧ q x) ∧ (∃ x, p x ∧ ¬ q x)
def Strict {X : Type u} (b q c : Formula X) : Prop :=
  ∀ x, b x → (q x ↔ c x)

def Basis {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (allowed : I → Prop) : Formula X :=
  fun x => b x ∧ ∀ i, allowed i → src i x
def Clean {I : Type v} (licensed dependent : I → Prop) : I → Prop :=
  fun i => licensed i ∧ ¬ dependent i

def Supported {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (allowed : I → Prop)
    (q : Formula X) : Prop := Entails (Basis b src allowed) q

theorem basis_antitone {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (a d : I → Prop)
    (h : ∀ i, a i → d i) :
    Entails (Basis b src d) (Basis b src a) := by
  intro x hx
  exact ⟨hx.1, fun i hi => hx.2 i (h i hi)⟩

theorem support_monotone {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (a d : I → Prop)
    (q : Formula X) (h : ∀ i, a i → d i) :
    Supported b src a q → Supported b src d q := by
  intro ha x hx
  exact ha x (basis_antitone b src a d h x hx)

theorem clean_implies_full {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (l d : I → Prop)
    (q : Formula X) :
    Supported b src (Clean l d) q → Supported b src l q := by
  exact support_monotone b src (Clean l d) l q (fun _ h => h.1)

theorem clean_consistent {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (l d : I → Prop)
    (h : ∃ x, Basis b src l x) : ∃ x, Basis b src (Clean l d) x := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, basis_antitone b src (Clean l d) l (fun _ hi => hi.1) x hx⟩

theorem strict_support_exact {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (a : I → Prop)
    (q c : Formula X) (h : Strict b q c) :
    Supported b src a q ↔ Supported b src a c := by
  constructor
  · intro hq x hx
    exact (h x hx.1).mp (hq x hx)
  · intro hc x hx
    exact (h x hx.1).mpr (hc x hx)

theorem support_failure_exact {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (a : I → Prop)
    (q : Formula X) :
    ¬ Supported b src a q ↔ ∃ x, Basis b src a x ∧ ¬ q x := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro he
    apply hn
    intro x hx
    apply Classical.byContradiction
    intro hq
    exact he ⟨x, hx, hq⟩
  · rintro ⟨x, hx, hn⟩ hs
    exact hn (hs x hx)

-- Non-vacuous full support, but no clean support, forces genuine
-- indeterminacy after deleting all sources marked goal-dependent.
theorem deletion_indeterminacy {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (l d : I → Prop)
    (q : Formula X)
    (hc : ∃ x, Basis b src l x)
    (hf : Supported b src l q)
    (hn : ¬ Supported b src (Clean l d) q) :
    Ind (Basis b src (Clean l d)) q := by
  obtain ⟨x, hx⟩ := hc
  exact ⟨⟨x, basis_antitone b src (Clean l d) l (fun _ hi => hi.1) x hx,
    hf x hx⟩, (support_failure_exact b src (Clean l d) q).mp hn⟩

-- Every clean countermodel of a fully supported target is excluded by
-- at least one licensed, goal-dependent source.
theorem excluded_source_witness {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (l d : I → Prop)
    (q : Formula X) (hf : Supported b src l q)
    (x : X) (hx : Basis b src (Clean l d) x) (hn : ¬ q x) :
    ∃ i, l i ∧ d i ∧ ¬ src i x := by
  classical
  apply Classical.byContradiction
  intro he
  apply hn
  apply hf x
  refine ⟨hx.1, ?_⟩
  intro i hi
  by_cases hd : d i
  · apply Classical.byContradiction
    intro hs
    exact he ⟨i, hi, hd, hs⟩
  · exact hx.2 i ⟨hi, hd⟩

-- Exact countermodel hitting condition, for an arbitrary selected source set.
theorem support_hitting_exact {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (a : I → Prop)
    (q : Formula X) :
    Supported b src a q ↔
    (∀ x, b x → ¬ q x → ∃ i, a i ∧ ¬ src i x) := by
  classical
  constructor
  · intro hs x hb hn
    apply Classical.byContradiction
    intro he
    apply hn
    apply hs x
    refine ⟨hb, ?_⟩
    intro i hi
    apply Classical.byContradiction
    intro hsi
    exact he ⟨i, hi, hsi⟩
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    obtain ⟨i, hi, hsi⟩ := h x hx.1 hn
    exact hsi (hx.2 i hi)

-- If all clean sources together fail, no subset of them can suffice.
theorem no_clean_subset {X : Type u} {I : Type v}
    (b : Formula X) (src : I → Formula X) (l d a : I → Prop)
    (q : Formula X) (h : ∀ i, a i → Clean l d i)
    (hn : ¬ Supported b src (Clean l d) q) :
    ¬ Supported b src a q := by
  intro ha
  exact hn (support_monotone b src a (Clean l d) q h ha)

-- A clean support certificate is not automatically a historically
-- or epistemically justified source policy. Semantic redundancy alone
-- cannot recover provenance: two contexts can have identical full basis.
def toyBase : Formula Bool := fun _ => True
def toyTarget : Formula Bool := fun x => x = true
def toySource : Unit → Formula Bool := fun _ => toyTarget
def allLicensed : Unit → Prop := fun _ => True
def toyDependent (s : Bool) : Unit → Prop := fun _ => s = false

theorem toy_full_support : Supported toyBase toySource allLicensed toyTarget := by
  intro x hx
  exact hx.2 () True.intro

theorem toy_full_consistent : ∃ x, Basis toyBase toySource allLicensed x := by
  exact ⟨true, True.intro, fun _ _ => rfl⟩

theorem toy_clean_support_exact (s : Bool) :
    Supported toyBase toySource (Clean allLicensed (toyDependent s)) toyTarget
      ↔ s = true := by
  cases s
  · constructor
    · intro hs
      have hb : Basis toyBase toySource (Clean allLicensed (toyDependent false)) false := by
        refine ⟨True.intro, ?_⟩
        intro i hi
        exact False.elim (hi.2 rfl)
      have hh := hs false hb
      change false = true at hh
      cases hh
    · intro h
      cases h
  · constructor
    · intro _
      rfl
    · intro _ x hx
      exact hx.2 () ⟨True.intro, by intro h; cases h⟩

theorem toy_clean_split :
    Supported toyBase toySource (Clean allLicensed (toyDependent true)) toyTarget ∧
    ¬ Supported toyBase toySource (Clean allLicensed (toyDependent false)) toyTarget := by
  constructor
  · exact (toy_clean_support_exact true).mpr rfl
  · intro h
    have hh := (toy_clean_support_exact false).mp h
    cases hh

theorem toy_deletion_indeterminate :
    Ind (Basis toyBase toySource (Clean allLicensed (toyDependent false))) toyTarget :=
  deletion_indeterminacy toyBase toySource allLicensed (toyDependent false)
    toyTarget toy_full_consistent toy_full_support toy_clean_split.2

-- A classifier observing only the FULL basis and the target cannot
-- distinguish these two source histories. This is not an undecidability theorem.
theorem no_provenance_blind_classifier :
    ¬ ∃ k : Formula Bool → Formula Bool → Prop,
      ∀ s : Bool, k (Basis toyBase toySource allLicensed) toyTarget ↔
        Supported toyBase toySource (Clean allLicensed (toyDependent s)) toyTarget := by
  rintro ⟨k, hk⟩
  have h := (hk true).mpr toy_clean_split.1
  exact toy_clean_split.2 ((hk false).mp h)

#print axioms basis_antitone
#print axioms support_monotone
#print axioms clean_implies_full
#print axioms clean_consistent
#print axioms strict_support_exact
#print axioms support_failure_exact
#print axioms deletion_indeterminacy
#print axioms excluded_source_witness
#print axioms support_hitting_exact
#print axioms no_clean_subset
#print axioms toy_full_support
#print axioms toy_full_consistent
#print axioms toy_clean_support_exact
#print axioms toy_clean_split
#print axioms toy_deletion_indeterminate
#print axioms no_provenance_blind_classifier
end OIT.RushbyZaltaPhaseIII
