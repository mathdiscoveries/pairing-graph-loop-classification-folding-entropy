/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Endpoints
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # A weighted count excluding adjacent opening and closing endpoints -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- The symbols 0, 1 and 2 encode a gap, opening and closing. -/
def shape {n : ℕ} (M : Finset (Fin n × Fin n)) (i : Fin n) : Fin 3 :=
  if i ∈ gaps M then 0 else if i ∈ M.image Prod.fst then 1 else 2

theorem shape_open {n : ℕ} (M : Finset (Fin n × Fin n)) (i : Fin n) :
    shape M i = 1 ↔ i ∈ M.image Prod.fst := by
  unfold shape
  split
  · rename_i h
    have : i ∉ M.image Prod.fst := fun hi => Finset.mem_compl.mp h (Finset.mem_union_left _ hi)
    simp [this]
  · split <;> simp_all

theorem shape_gap {n : ℕ} (M : Finset (Fin n × Fin n)) (i : Fin n) :
    shape M i = 0 ↔ i ∈ gaps M := by
  unfold shape
  split_ifs <;> simp_all

/-- The marker weight per position. -/
def wt (x : ℝ) (a : Fin 3) := if a = 0 then (1-x)^2 else x

/-- Weight conditional on the previous symbol. Forbid an opening at
the end of the word or immediately before a closing. -/
def mass (x : ℝ) (a : Fin 3) : {n : ℕ} → (Fin n → Fin 3) → ℝ
  | 0, _ => if a = 1 then 0 else 1
  | n+1, w => (if a = 1 ∧ w 0 = 2 then 0 else wt x (w 0)) *
      mass x (w 0) (fun i : Fin n => w i.succ)

theorem mass_nonneg {x : ℝ} (hx : 0 < x) (a : Fin 3) {n : ℕ} (w : Fin n → Fin 3) :
    0 ≤ mass x a w := by
  induction n generalizing a with
  | zero => simp [mass]; split <;> norm_num
  | succ n ih =>
    rw [mass]
    exact mul_nonneg (by unfold wt; split_ifs <;> positivity) (ih _ _)

/-- The two possible residual budgets after an opening and after any other symbol. -/
theorem mass_le {x : ℝ} (hx : 0 < x) (hu : x < 1) (a : Fin 3) (n : ℕ) :
    ∑ w : Fin n → Fin 3, mass x a w ≤ if a = 1 then 1-x else 1 := by
  induction n generalizing a with
  | zero =>
    simp [mass]
    split <;> linarith
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)),Fintype.sum_prod_type]
    refine le_trans (b := ∑ b : Fin 3, (if a = 1 ∧ b = 2 then 0 else wt x b) *
      (if b = 1 then 1-x else 1)) ?_ ?_
    · refine Finset.sum_le_sum fun b _ => ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih b)
        (show 0 ≤ if a = 1 ∧ b = 2 then 0 else wt x b by unfold wt; split_ifs <;> positivity))
      rw [Finset.mul_sum]
      exact le_of_eq (Finset.sum_congr rfl fun w _ => by simp [mass,Fin.consEquiv])
    · fin_cases a <;> norm_num [Fin.sum_univ_succ,wt] <;> linarith

theorem mass_eq (x : ℝ) (a : Fin 3) {n : ℕ} (w : Fin n → Fin 3)
    (ha : a = 1 → ∃ i : Fin n, i.val = 0 ∧ w i ≠ 2)
    (hw : ∀ i, w i = 1 → ∃ j : Fin n, j.val = i.val + 1 ∧ w j ≠ 2) :
    mass x a w = ∏ i, wt x (w i) := by
  induction n generalizing a with
  | zero =>
    have hn : a ≠ 1 := fun e => Fin.elim0 (ha e).choose
    simp [mass,hn]
  | succ n ih =>
    have hn : ¬ (a = 1 ∧ w 0 = 2) := by
      rintro ⟨e,h⟩
      obtain ⟨i,hi,h'⟩ := ha e
      exact h' ((congrArg w (Fin.ext hi)).trans h)
    rw [mass,if_neg hn,Fin.prod_univ_succ]
    congr 1
    apply ih
    · intro e
      obtain ⟨j,hj,h'⟩ := hw 0 e
      have hj0 : j.val = 1 := hj
      let k : Fin n := ⟨0,by omega⟩
      have he : k.succ = j := Fin.ext (by simp [k,hj0])
      exact ⟨k,rfl,by rw [he]; exact h'⟩
    · intro i e
      obtain ⟨j,hj,h'⟩ := hw i.succ e
      simp only [Fin.val_succ] at hj
      let k : Fin n := ⟨i.val+1,by omega⟩
      exact ⟨k,rfl,by rw [show k.succ = j from Fin.ext (by simp [k,hj])]; exact h'⟩

end PolymerFolding
