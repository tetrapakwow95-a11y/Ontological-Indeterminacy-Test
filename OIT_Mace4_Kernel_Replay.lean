import Mathlib

/-! Finite model replay of the 33 actual MACE4 interpretations in the
successful fifth-cycle artifact 16071505637, CI run 47843664473.
ZIP SHA256: cd0458bc24cf6788940a5dfdbd45fa9a3e36218ff3e2202b111d0dcd5b89decb.
Every original model has domain size 2, represented by Bool.
Predicate IDs in order: conceivable/1, maximal/1, real_exists/1,
unique_max/1, greater/2, Object/1, Relation1/1, Ex1/2, Ex2/3, Is_the/2.
Constant IDs: none_greater, conceivable, greater_than, e, id, g.
Variables x,y,z,F,u are 0,1,2,3,4. Bit k of a table is the value at
row-major tuple index k, first argument most significant.
Unused symbols are assigned arbitrary zero values; no original formula
references the extra Skolem symbols. The transcription of input syntax
and interpretation tables is trusted, not a certified external parser.
The Lean kernel checks evaluation and its connection to FOL semantics,
not PROVER9's proof derivations or the newer pending common-target run.
-/
namespace OIT.Mace4Replay

set_option maxRecDepth 10000
set_option maxHeartbeats 0

inductive Term where
  | v : Nat → Term
  | c : Nat → Term

inductive Formula where
  | atom : Nat → List Term → Formula
  | eq : Term → Term → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | iffF : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  | ex : Nat → Formula → Formula

structure Model where
  const : Nat → Bool
  rel : Nat → List Bool → Bool

def termVal (m : Model) (e : Nat → Bool) : Term → Bool
  | .v i => e i
  | .c i => m.const i

def bind (e : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool :=
  fun j => if j = i then b else e j

def eval (m : Model) (e : Nat → Bool) : Formula → Bool
  | .atom r ts => m.rel r (ts.map (termVal m e))
  | .eq a b => decide (termVal m e a = termVal m e b)
  | .neg p => !(eval m e p)
  | .conj p q => eval m e p && eval m e q
  | .disj p q => eval m e p || eval m e q
  | .imp p q => !(eval m e p) || eval m e q
  | .iffF p q => decide (eval m e p = eval m e q)
  | .all i p => eval m (bind e i false) p && eval m (bind e i true) p
  | .ex i p => eval m (bind e i false) p || eval m (bind e i true) p

def Holds (m : Model) (e : Nat → Bool) : Formula → Prop
  | .atom r ts => m.rel r (ts.map (termVal m e)) = true
  | .eq a b => termVal m e a = termVal m e b
  | .neg p => ¬ Holds m e p
  | .conj p q => Holds m e p ∧ Holds m e q
  | .disj p q => Holds m e p ∨ Holds m e q
  | .imp p q => Holds m e p → Holds m e q
  | .iffF p q => Holds m e p ↔ Holds m e q
  | .all i p => ∀ b : Bool, Holds m (bind e i b) p
  | .ex i p => ∃ b : Bool, Holds m (bind e i b) p

theorem eval_correct (m : Model) (e : Nat → Bool) (f : Formula) :
    eval m e f = true ↔ Holds m e f := by
  induction f generalizing e with
  | atom r ts => exact Iff.rfl
  | eq a b => simp [eval, Holds]
  | neg p ih =>
    cases hp : eval m e p <;> simp [eval, Holds, ← ih e, hp]
  | conj p q ihp ihq =>
    cases hp : eval m e p <;> cases hq : eval m e q <;>
      simp [eval, Holds, ← ihp e, ← ihq e, hp, hq]
  | disj p q ihp ihq =>
    cases hp : eval m e p <;> cases hq : eval m e q <;>
      simp [eval, Holds, ← ihp e, ← ihq e, hp, hq]
  | imp p q ihp ihq =>
    cases hp : eval m e p <;> cases hq : eval m e q <;>
      simp [eval, Holds, ← ihp e, ← ihq e, hp, hq]
  | iffF p q ihp ihq =>
    cases hp : eval m e p <;> cases hq : eval m e q <;>
      simp [eval, Holds, ← ihp e, ← ihq e, hp, hq]
  | all i p ih =>
    simp only [eval, Holds, Bool.and_eq_true, ih]
    exact ⟨fun h b => by cases b with
      | false => exact h.1
      | true => exact h.2, fun h => ⟨h false, h true⟩⟩
  | ex i p ih =>
    simp only [eval, Holds, Bool.or_eq_true, ih]
    constructor
    · rintro (h | h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · rintro ⟨b, h⟩
      cases b with
      | false => exact Or.inl h
      | true => exact Or.inr h

def f0 : Formula := (.all 0 (.iffF (.atom 1 [(.v 0)]) (.conj (.atom 0 [(.v 0)]) (.neg (.ex 1 (.conj (.atom 4 [(.v 1), (.v 0)]) (.atom 0 [(.v 1)])))))))
def f1 : Formula := (.all 0 (.iffF (.atom 3 [(.v 0)]) (.conj (.atom 1 [(.v 0)]) (.all 1 (.imp (.atom 1 [(.v 1)]) (.eq (.v 1) (.v 0)))))))
def f2 : Formula := (.neg (.ex 0 (.conj (.atom 3 [(.v 0)]) (.atom 2 [(.v 0)]))))
def f3 : Formula := (.ex 0 (.conj (.atom 3 [(.v 0)]) (.atom 2 [(.v 0)])))
def f4 : Formula := (.all 0 (.all 1 (.disj (.atom 4 [(.v 0), (.v 1)]) (.disj (.atom 4 [(.v 1), (.v 0)]) (.eq (.v 0) (.v 1))))))
def f5 : Formula := (.ex 0 (.atom 1 [(.v 0)]))
def f6 : Formula := (.imp (.neg (.ex 0 (.conj (.atom 3 [(.v 0)]) (.atom 2 [(.v 0)])))) (.all 0 (.imp (.atom 3 [(.v 0)]) (.ex 1 (.conj (.atom 4 [(.v 1), (.v 0)]) (.atom 0 [(.v 1)]))))))
def f7 : Formula := (.imp (.neg (.ex 0 (.conj (.atom 3 [(.v 0)]) (.atom 2 [(.v 0)])))) (.ex 0 (.conj (.atom 3 [(.v 0)]) (.ex 1 (.conj (.atom 4 [(.v 1), (.v 0)]) (.atom 0 [(.v 1)]))))))
def f8 : Formula := (.all 0 (.imp (.conj (.atom 3 [(.v 0)]) (.neg (.atom 2 [(.v 0)]))) (.ex 1 (.conj (.atom 4 [(.v 1), (.v 0)]) (.atom 0 [(.v 1)])))))
def f9 : Formula := .neg f7
def f10 : Formula := (.all 3 (.imp (.atom 6 [(.v 3)]) (.imp (.ex 1 (.conj (.conj (.atom 5 [(.v 1)]) (.atom 7 [(.v 3), (.v 1)])) (.all 2 (.imp (.atom 5 [(.v 2)]) (.imp (.atom 7 [(.v 3), (.v 2)]) (.eq (.v 2) (.v 1))))))) (.ex 4 (.conj (.atom 5 [(.v 4)]) (.atom 9 [(.v 4), (.v 3)]))))))
def f11 : Formula := (.all 3 (.imp (.atom 6 [(.v 3)]) (.imp (.ex 0 (.conj (.atom 5 [(.v 0)]) (.atom 9 [(.v 0), (.v 3)]))) (.all 1 (.imp (.atom 5 [(.v 1)]) (.imp (.atom 9 [(.v 1), (.v 3)]) (.atom 7 [(.v 3), (.v 1)])))))))
def f12 : Formula := (.all 0 (.all 3 (.imp (.atom 9 [(.v 0), (.v 3)]) (.conj (.atom 6 [(.v 3)]) (.atom 5 [(.v 0)])))))
def f13 : Formula := (.all 0 (.imp (.atom 5 [(.v 0)]) (.iffF (.atom 7 [(.c 0), (.v 0)]) (.conj (.atom 7 [(.c 1), (.v 0)]) (.neg (.ex 1 (.conj (.conj (.atom 5 [(.v 1)]) (.atom 8 [(.c 2), (.v 1), (.v 0)])) (.atom 7 [(.c 1), (.v 1)]))))))))
def f14 : Formula := (.ex 0 (.conj (.atom 5 [(.v 0)]) (.atom 7 [(.c 0), (.v 0)])))
def f15 : Formula := (.imp (.ex 0 (.conj (.atom 5 [(.v 0)]) (.atom 7 [(.c 0), (.v 0)]))) (.ex 0 (.conj (.conj (.atom 5 [(.v 0)]) (.atom 7 [(.c 0), (.v 0)])) (.all 1 (.imp (.atom 5 [(.v 1)]) (.imp (.atom 7 [(.c 0), (.v 1)]) (.eq (.v 1) (.v 0))))))))
def f16 : Formula := (.all 0 (.imp (.atom 5 [(.v 0)]) (.imp (.conj (.atom 9 [(.v 0), (.c 0)]) (.neg (.atom 7 [(.c 3), (.v 0)]))) (.ex 1 (.conj (.conj (.atom 5 [(.v 1)]) (.atom 8 [(.c 2), (.v 1), (.v 0)])) (.atom 7 [(.c 1), (.v 1)]))))))
def f17 : Formula := (.atom 9 [(.c 5), (.c 0)])
def f18 : Formula := (.atom 7 [(.c 3), (.c 5)])
def f19 : Formula := .neg f18
def f20 : Formula := (.atom 6 [(.c 0)])
def f21 : Formula := (.imp (.neg (.ex 0 (.conj (.conj (.atom 5 [(.v 0)]) (.atom 9 [(.v 0), (.c 0)])) (.atom 7 [(.c 3), (.v 0)])))) (.all 0 (.imp (.conj (.atom 5 [(.v 0)]) (.atom 9 [(.v 0), (.c 0)])) (.ex 1 (.conj (.conj (.atom 5 [(.v 1)]) (.atom 8 [(.c 2), (.v 1), (.v 0)])) (.atom 7 [(.c 1), (.v 1)]))))))
def f22 : Formula := (.imp (.ex 0 (.conj (.atom 5 [(.v 0)]) (.atom 7 [(.c 0), (.v 0)]))) (.ex 0 (.conj (.conj (.atom 5 [(.v 0)]) (.atom 7 [(.c 0), (.v 0)])) (.all 1 (.imp (.atom 5 [(.v 1)]) (.imp (.atom 7 [(.c 0), (.v 1)]) (.atom 8 [(.c 4), (.v 1), (.v 0)])))))))
def f23 : Formula := (.all 0 (.all 3 (.imp (.conj (.atom 5 [(.v 0)]) (.atom 6 [(.v 3)])) (.iffF (.atom 9 [(.v 0), (.v 3)]) (.conj (.atom 7 [(.v 3), (.v 0)]) (.all 2 (.imp (.conj (.atom 5 [(.v 2)]) (.atom 7 [(.v 3), (.v 2)])) (.atom 8 [(.c 4), (.v 0), (.v 2)]))))))))
def f24 : Formula := (.all 0 (.all 1 (.imp (.conj (.atom 5 [(.v 0)]) (.atom 5 [(.v 1)])) (.iffF (.atom 8 [(.c 4), (.v 0), (.v 1)]) (.eq (.v 0) (.v 1))))))
def f25 : Formula := (.neg (.all 0 (.all 1 (.imp (.conj (.atom 5 [(.v 0)]) (.atom 5 [(.v 1)])) (.disj (.disj (.atom 8 [(.c 2), (.v 0), (.v 1)]) (.atom 8 [(.c 2), (.v 1), (.v 0)])) (.eq (.v 0) (.v 1)))))))
def f26 : Formula := (.ex 0 (.conj (.conj (.atom 5 [(.v 0)]) (.atom 9 [(.v 0), (.c 0)])) (.atom 7 [(.c 3), (.v 0)])))
def f27 : Formula := .neg f26

-- Common-target archive 16073897583, SHA256
-- df8d6a96b954671c40731226362099ca68aeffa35bf204060e03da8f86f15cfa.
def f28 : Formula := .ex 0 (.conj (.conj (.conj (.atom 5 [.v 0]) (.atom 7 [.c 0,.v 0])) (.atom 7 [.c 3,.v 0])) (.all 1 (.imp (.conj (.atom 5 [.v 1]) (.atom 7 [.c 0,.v 1])) (.eq (.v 1) (.v 0)))))
def f29 : Formula := .neg f28
def f30 : Formula := .neg f20

def formulaBank : List Formula :=
  [f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,f28,f29,f30]

def lookupFormula (i : Nat) : Formula :=
  formulaBank[i]?.getD (.neg (.eq (.v 0) (.v 0)))

structure Witness where
  name : String
  consts : List Nat
  tables : List Nat
  formulas : List Nat

def tupleIndex (xs : List Bool) : Nat :=
  xs.foldl (fun a b => a*2 + if b then 1 else 0) 0

def Witness.model (w : Witness) : Model :=
  {const := fun i => w.consts[i]?.getD 0 == 1,
   rel := fun r xs => (w.tables[r]?.getD 0).testBit (tupleIndex xs)}

def Witness.check (w : Witness) : Bool :=
  w.formulas.all fun i => eval w.model (fun _ => false) (lookupFormula i)

def witnesses : List Witness := [
  { name := "C_mask_0_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,0,0,0,0,0], formulas := [0,1,2] },
  { name := "C_mask_0_positive.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,0,0,0,0,0,0], formulas := [0,1,3] },
  { name := "C_mask_1_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,4,0,0,0,0,0], formulas := [0,1,4,2] },
  { name := "C_mask_1_positive.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,4,0,0,0,0,0], formulas := [0,1,4,3] },
  { name := "C_mask_2_negative.out", consts := [0,0,0,0,0,0], tables := [1,1,0,1,0,0,0,0,0,0], formulas := [0,1,5,2] },
  { name := "C_mask_2_positive.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,0,0,0,0,0,0], formulas := [0,1,5,3] },
  { name := "C_mask_3_negative.out", consts := [0,0,0,0,0,0], tables := [1,1,0,1,4,0,0,0,0,0], formulas := [0,1,4,5,2] },
  { name := "C_mask_3_positive.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,4,0,0,0,0,0], formulas := [0,1,4,5,3] },
  { name := "C_mask_4_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,0,0,0,0,0], formulas := [0,1,6,2] },
  { name := "C_mask_4_positive.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,0,0,0,0,0,0], formulas := [0,1,6,3] },
  { name := "C_mask_5_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,4,0,0,0,0,0], formulas := [0,1,4,6,2] },
  { name := "C_mask_5_positive.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,4,0,0,0,0,0], formulas := [0,1,4,6,3] },
  { name := "C_mask_6_negative.out", consts := [0,0,0,0,0,0], tables := [3,3,0,0,0,0,0,0,0,0], formulas := [0,1,5,6,2] },
  { name := "C_mask_6_positive.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,0,0,0,0,0,0], formulas := [0,1,5,6,3] },
  { name := "C_mask_7_positive.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,4,0,0,0,0,0], formulas := [0,1,4,5,6,3] },
  { name := "D_live.out", consts := [0,0,0,0,0,0], tables := [1,1,1,1,0,0,0,0,0,0], formulas := [0,1,7] },
  { name := "old_without_denotation_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,0,0,0,0,0], formulas := [0,1,8,2] },
  { name := "scope_gap_witness.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,0,0,0,0,0], formulas := [0,1,6,9] },
  { name := "source-lattice/B_full_positive.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,1,1,1,0,1], formulas := [10,11,12,13,14,15,16,17,18] },
  { name := "source-lattice/B_omit_defMax_negative.out", consts := [1,0,0,0,0,0], tables := [0,0,0,0,0,3,2,6,4,2], formulas := [10,11,12,14,15,16,17,19] },
  { name := "source-lattice/B_omit_desc2_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,3,1,2,4,1], formulas := [10,12,13,14,15,16,17,19] },
  { name := "source-lattice/B_omit_nameG_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,2,0,2,0,0], formulas := [10,11,12,13,14,15,16,19] },
  { name := "source-lattice/B_omit_p2_negative.out", consts := [0,0,0,1,0,0], tables := [0,0,0,0,0,1,1,1,0,1], formulas := [10,11,12,13,14,15,17,19] },
  { name := "source-lattice/B_omit_sortIsThe_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,2,0,2,0,1], formulas := [10,11,13,14,15,16,17,19] },
  { name := "source-lattice/C_full_not_connected.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,3,1,1,144,1], formulas := [13,20,14,21,22,23,24,25,26] },
  { name := "source-lattice/C_full_positive.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,1,1,1,16,1], formulas := [13,20,14,21,22,23,24,26] },
  { name := "source-lattice/C_omit_bridge_negative.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,3,1,3,80,0], formulas := [13,20,14,21,22,23,27] },
  { name := "source-lattice/C_omit_defMax_negative.out", consts := [1,0,0,0,1,0], tables := [0,0,0,0,0,3,2,6,148,2], formulas := [20,14,21,22,23,24,27] },
  { name := "source-lattice/C_omit_lemma2_negative.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,3,1,3,144,0], formulas := [13,20,14,21,23,24,27] },
  { name := "source-lattice/C_omit_p1_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,0,1,0,0,0], formulas := [13,20,21,22,23,24,27] },
  { name := "source-lattice/C_omit_p2_negative.out", consts := [0,0,0,1,1,0], tables := [0,0,0,0,0,1,1,1,16,1], formulas := [13,20,14,22,23,24,27] },
  { name := "source-lattice/C_omit_sortNG_negative.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,1,0,1,16,0], formulas := [13,14,21,22,23,24,27] },
  { name := "source-lattice/C_omit_uniqueEx_negative.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,1,1,1,16,0], formulas := [13,20,14,21,22,24,27] }
]

theorem witness_count : witnesses.length = 33 := by decide
theorem formula_count : (witnesses.map fun w => w.formulas.length).sum = 192 := by decide

-- Kernel reduction only: no native_decide, no external oracle.
theorem replay_all : witnesses.all Witness.check = true := by decide

theorem all_models_satisfy (w : Witness) (hw : w ∈ witnesses)
    (i : Nat) (hi : i ∈ w.formulas) :
    Holds w.model (fun _ => false) (lookupFormula i) := by
  have hall : ∀ w ∈ witnesses, w.check = true := by
    simpa only [List.all_eq_true] using replay_all
  have hrow : ∀ i ∈ w.formulas,
      eval w.model (fun _ => false) (lookupFormula i) = true := by
    simpa only [Witness.check, List.all_eq_true] using hall w hw
  exact (eval_correct w.model (fun _ => false) (lookupFormula i)).mp (hrow i hi)

#print axioms OIT.Mace4Replay.eval_correct
#print axioms OIT.Mace4Replay.witness_count
#print axioms OIT.Mace4Replay.formula_count
#print axioms OIT.Mace4Replay.replay_all
#print axioms OIT.Mace4Replay.all_models_satisfy


def commonWitnesses : List Witness := [
  { name := "source-lattice/B_common_full_positive.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,1,1,1,0,1], formulas := [10,11,12,13,14,15,16,17,28] },
  { name := "source-lattice/B_common_omit_defMax_negative.out", consts := [1,0,0,0,0,0], tables := [0,0,0,0,0,3,2,6,4,2], formulas := [10,11,12,14,15,16,17,29] },
  { name := "source-lattice/B_common_omit_desc2_negative.out", consts := [0,0,0,1,0,0], tables := [0,0,0,0,0,3,1,6,0,1], formulas := [10,12,13,14,15,16,17,29] },
  { name := "source-lattice/B_common_omit_lemma2_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,3,1,3,0,1], formulas := [10,11,12,13,14,16,17,29] },
  { name := "source-lattice/B_common_omit_nameG_negative.out", consts := [0,0,0,1,0,0], tables := [0,0,0,0,0,1,0,1,0,0], formulas := [10,11,12,13,14,15,16,29] },
  { name := "source-lattice/B_common_omit_p2_negative.out", consts := [0,0,0,1,0,0], tables := [0,0,0,0,0,1,1,1,0,1], formulas := [10,11,12,13,14,15,17,29] },
  { name := "source-lattice/B_common_omit_sortIsThe_negative.out", consts := [0,0,0,1,0,0], tables := [0,0,0,0,0,2,0,2,0,1], formulas := [10,11,13,14,15,16,17,29] },
  { name := "source-lattice/B_common_unnamed_sorted_live.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,1,1,1,0,1], formulas := [10,11,12,13,14,15,16,20,28] },
  { name := "source-lattice/B_common_unnamed_unsorted_negative.out", consts := [0,0,0,1,0,0], tables := [0,0,0,0,0,1,0,1,0,0], formulas := [10,11,12,13,14,15,16,30,29] },
  { name := "source-lattice/C_common_full_positive.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,1,1,1,16,1], formulas := [13,20,14,21,22,23,24,28] },
  { name := "source-lattice/C_common_omit_bridge_negative.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,3,1,3,240,5], formulas := [13,20,14,21,22,23,29] },
  { name := "source-lattice/C_common_omit_defMax_negative.out", consts := [1,0,0,0,1,0], tables := [0,0,0,0,0,3,2,6,148,2], formulas := [20,14,21,22,23,24,29] },
  { name := "source-lattice/C_common_omit_lemma2_negative.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,3,1,3,144,0], formulas := [13,20,14,21,23,24,29] },
  { name := "source-lattice/C_common_omit_p1_negative.out", consts := [0,0,0,0,0,0], tables := [0,0,0,0,0,0,1,0,0,0], formulas := [13,20,21,22,23,24,29] },
  { name := "source-lattice/C_common_omit_p2_negative.out", consts := [0,0,0,1,1,0], tables := [0,0,0,0,0,1,1,1,16,1], formulas := [13,20,14,22,23,24,29] },
  { name := "source-lattice/C_common_omit_sortNG_negative.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,1,0,1,16,0], formulas := [13,14,21,22,23,24,29] },
  { name := "source-lattice/C_common_omit_uniqueEx_negative.out", consts := [0,0,0,0,1,0], tables := [0,0,0,0,0,1,1,1,16,0], formulas := [13,20,14,21,22,24,29] }
]

theorem common_count : commonWitnesses.length = 17 := by decide
theorem common_formula_count :
    (commonWitnesses.map fun w => w.formulas.length).sum = 132 := by decide
theorem common_replay : commonWitnesses.all Witness.check = true := by decide

theorem common_models_satisfy (w : Witness) (hw : w ∈ commonWitnesses)
    (i : Nat) (hi : i ∈ w.formulas) :
    Holds w.model (fun _ => false) (lookupFormula i) := by
  have hall : ∀ w ∈ commonWitnesses, w.check = true := by
    simpa only [List.all_eq_true] using common_replay
  have hrow : ∀ i ∈ w.formulas,
      eval w.model (fun _ => false) (lookupFormula i) = true := by
    simpa only [Witness.check, List.all_eq_true] using hall w hw
  exact (eval_correct w.model (fun _ => false) (lookupFormula i)).mp (hrow i hi)

#print axioms OIT.Mace4Replay.common_count
#print axioms OIT.Mace4Replay.common_formula_count
#print axioms OIT.Mace4Replay.common_replay
#print axioms OIT.Mace4Replay.common_models_satisfy

end OIT.Mace4Replay
