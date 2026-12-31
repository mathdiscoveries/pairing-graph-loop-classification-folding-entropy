/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Weighted

/-! # Shape weights for arbitrary positive minimum loops -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- Weight available when the next c positions cannot close a pair. -/
def budget (y a : ℝ) (c : ℕ) := (y^c + a) / (1+a)

/-- An opening resets the number of positions where a closing is forbidden.
The final weight requires this count to have reached zero. -/
def massL (l : ℕ) (x y : ℝ) (c : ℕ) : {n : ℕ} → (Fin n → Fin 3) → ℝ
  | 0, _ => if c = 0 then 1 else 0
  | n+1, w => (if w 0 = 0 then y else if w 0 = 1 ∨ c = 0 then x else 0) *
      massL l x y (if w 0 = 1 then l else c-1) (fun i : Fin n => w i.succ)

variable {l n m s : ℕ} {x y a : ℝ}

theorem massL_pos (hx : 0 < x) (hy : 0 < y) (c : ℕ) (w : Fin n → Fin 3) :
    0 ≤ massL l x y c w := by
  induction n generalizing c with
  | zero => simp [massL]; split <;> norm_num
  | succ n ih =>
    rw [massL]
    exact mul_nonneg (by split_ifs <;> positivity) (ih _ _)

theorem budget_reset (ha : 0 ≤ a) (he : a^2 = y^l) :
    budget y a l = a := by
  rw [budget,← he,div_eq_iff (by positivity)]
  ring

theorem massL_bound (hy : 0 < y) (ha : 0 ≤ a) (hx : 0 < x)
    (he : a^2 = y^l) (hr : x * (1+a) = 1-y) (c n : ℕ) :
    ∑ w : Fin n → Fin 3, massL l x y c w ≤ budget y a c := by
  have h0 : budget y a 0 = 1 := by simp [budget,ne_of_gt (show 0 < 1+a by positivity)]
  have h1 := budget_reset ha he
  induction n generalizing c with
  | zero =>
    simp [massL]
    split
    · subst c; exact h0.ge
    · unfold budget; positivity
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)),Fintype.sum_prod_type]
    refine le_trans (b := ∑ b : Fin 3,
      (if b = 0 then y else if b = 1 ∨ c = 0 then x else 0) *
        budget y a (if b = 1 then l else c-1)) ?_ ?_
    · refine Finset.sum_le_sum fun b _ => ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih (if b = 1 then l else c-1))
        (show 0 ≤ if b = 0 then y else if b = 1 ∨ c = 0 then x else 0 by split_ifs <;> positivity))
      rw [Finset.mul_sum]
      exact le_of_eq (Finset.sum_congr rfl fun w _ => by simp [massL,Fin.consEquiv])
    · cases c with
      | zero => norm_num [Fin.sum_univ_succ,h0,h1]; linarith
      | succ c =>
        norm_num [Fin.sum_univ_succ,h1]
        unfold budget
        rw [pow_succ]
        field_simp
        <;> nlinarith [congrArg (fun z => z*a) hr]

theorem massL_eq (l : ℕ) (x y : ℝ) (c : ℕ) (w : Fin n → Fin 3)
    (hc : c ≤ n) (hc' : ∀ i : Fin n, i.val < c → w i ≠ 2)
    (hp : ∀ i, w i = 1 → i.val + l < n ∧
      ∀ j, i < j → j.val ≤ i.val + l → w j ≠ 2) :
    massL l x y c w = ∏ i, if w i = 0 then y else x := by
  induction n generalizing c with
  | zero => simp [massL, show c = 0 by omega]
  | succ n ih =>
    rw [massL,Fin.prod_univ_succ]
    congr 1
    · have : w 0 ≠ 2 ∨ c = 0 := or_iff_not_imp_right.mpr fun h => hc' 0 (by simp; omega)
      generalize w 0 = k at this ⊢
      fin_cases k <;> simp at this ⊢ <;> simp [this]
    · apply ih
      · split
        · rename_i h
          simpa using (hp 0 h).1
        · omega
      · intro i hi
        split at hi
        · rename_i h
          exact (hp 0 h).2 i.succ (Fin.succ_pos _) (by simp; omega)
        · exact hc' _ (by simp; omega)
      · intro i e
        obtain ⟨hi,g⟩ := hp i.succ e
        simp only [Fin.val_succ] at hi
        exact ⟨by omega,fun j h hj => g j.succ (Fin.succ_lt_succ_iff.mpr h) (by simp; omega)⟩

end PolymerFolding
