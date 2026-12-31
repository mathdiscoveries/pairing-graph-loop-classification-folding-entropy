/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Levels

/-! # Counting terminal shifts by degree -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Shift

open Finset

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem bad_row (R : α → α → Prop) [DecidableRel R] (x : α) :
    ∑ y, bit (¬ R x y) = (Fintype.card α : ℝ) - degree R x := by
  have e (y) : bit (¬ R x y) = 1 - bit (R x y) := by
    by_cases h : R x y <;> simp [bit,h]
  simp only [e,sum_sub_distrib,row_bit,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem degree_total (R : α → α → Prop) [DecidableRel R] :
    ∑ x, (degree R x : ℝ) = pairingD R := by simp [pairingD]

theorem bad_total (hne : ∃ x y, R x y) :
    ∑ x, (degree R x : ℝ) * (Fintype.card α - (degree R x : ℝ)) =
      2*pairingB R*pairingD R := by
  have hD := edges_pos hne
  unfold pairingB
  field_simp

/-- A single shift needs only the marginal in the first terminal letter. -/
theorem S_row (hne : ∃ x y, R x y) (B : ℕ) (x : α) :
    ∑ y, S R B x y = ((Fintype.card α : ℝ) - degree R x + B*(2*pairingB R)) *
      (pairingD R : ℝ)^B := by
  induction B generalizing x with
  | zero => simp only [S_zero,bad_row,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one]
  | succ B ih =>
    simp only [S_step R B,sum_add_distrib,← sum_mul,bad_row]
    have e : (∑ y, ∑ a, bit (R a y) * ∑ b, S R B a b) =
        (2*pairingB R*pairingD R + pairingD R*(B*(2*pairingB R))) * (pairingD R : ℝ)^B := by
      rw [sum_comm]
      simp_rw [← sum_mul,row_bit,ih,← mul_assoc]
      simp only [← sum_mul,mul_add,sum_add_distrib,bad_total hne,degree_total]
      ring
    rw [e,pow_succ]
    push_cast
    ring

/-- Number of shifts stopped by a newly added terminal letter. -/
def stopped (R : α → α → Prop) (B : ℕ) (y : α) :=
  ∑ a, bit (¬ R a y) * ∑ b, S R B a b

theorem stop_sum (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (B : ℕ) :
    ∑ y, (degree R y : ℝ) * stopped R B y =
      (r₂ R + B*4*pairingB R^2) * (pairingD R : ℝ)^(B+1) := by
  have hD : 0 < (pairingD R : ℝ) := by exact_mod_cast edges_pos hne
  let w (a : α) := ∑ y, if R y a then (0:ℝ) else degree R y
  have e : (∑ y, (degree R y : ℝ) * stopped R B y) =
      ∑ a, w a * ∑ b, S R B a b := by
    unfold stopped
    conv => lhs; arg 2; ext y; rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    unfold w
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : R a y
    · simp [bit,h,hs _ _ h]
    · have f : ¬ R y a := fun g => h (hs _ _ g)
      simp [bit,h,f]
  have hw : ∑ a, w a = 2*pairingB R*pairingD R := by
    unfold w
    rw [sum_comm,← bad_total hne]
    refine sum_congr rfl fun y _ => ?_
    rw [← bad_row,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : R y a <;> simp [bit,h]
  have hw' : (∑ a, w a * ((Fintype.card α : ℝ) - degree R a)) = r₂ R * pairingD R := by
    rw [r₂,div_mul_cancel₀ _ hD.ne']
    exact sum_congr rfl fun a _ => mul_comm _ _
  rw [e]
  simp_rw [S_row hne,← mul_assoc]
  rw [← sum_mul]
  simp only [mul_add,sum_add_distrib,← sum_mul,hw',hw,pow_succ]
  ring

end Shift
end PolymerFolding
