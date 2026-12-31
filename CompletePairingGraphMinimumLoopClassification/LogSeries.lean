/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Tail
public import CompletePairingGraphMinimumLoopClassification.Linear
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A uniform logarithm bound with the exact two-defect coefficient -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

/-- A cubic remainder valid up to the boundary of the unit interval. -/
theorem log_cubic {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |log (1+u) - u + u^2/2| ≤ 2*u^3 := by
  by_cases h : u < 1/2
  · have h' : |-u| < 1 := by rw [abs_neg,abs_of_nonneg hu]; linarith
    have hh := abs_log_sub_add_sum_range_le h' 2
    rw [abs_neg,abs_of_nonneg hu,sub_neg_eq_add] at hh
    norm_num [Finset.sum_range_succ] at hh
    have g := hh.trans (show u^3/(1-u) ≤ 2*u^3 by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-2*u) (pow_nonneg hu 3)])
    rw [abs_le] at g ⊢
    constructor <;> linarith
  · have hhi := log_le_sub_one_of_pos (show 0 < 1+u by positivity)
    have hlo := log_le_sub_one_of_pos (show 0 < (1+u)⁻¹ by positivity)
    rw [log_inv] at hlo
    have hlow := mul_le_mul_of_nonneg_right hlo (show 0 ≤ 1+u by positivity)
    rw [sub_mul,inv_mul_cancel₀ (by positivity)] at hlow
    have hn : 0 ≤ log (1+u) := log_nonneg (by linarith)
    have hsq : u^2 ≤ 2*u^3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 2*u-1) (sq_nonneg u)]
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hhi hu]

/-- Cancellation of the square of the linear coefficient. -/
theorem log_control {u w z t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (h₁ : u ≤ 2*t)
    (h₂ : u-w ≤ 2*t^2) (h₃ : 0 ≤ u-w-z) (h₄ : u-w-z ≤ 2*t^3) :
    |log (1+u) - (w + z - w^2/2)| ≤ 22*t^3 := by
  have hu : 0 ≤ u := by linarith
  have hl := (log_cubic hu (by linarith)).trans
    (show 2*u^3 ≤ 16*t^3 by nlinarith [pow_le_pow_left₀ hu h₁ 3])
  have ha := mul_le_mul h₂ (show u+w ≤ 4*t by linarith) (by linarith) (by positivity)
  rw [abs_le] at hl ⊢
  constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ u-w) (show 0 ≤ u+w by linarith),
    pow_nonneg ht 3]

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {B : ℕ} {x : ℝ}

/-- The logarithm estimate applies throughout the interval between the
quadratic truncation and the full series. The two-defect count is retained. -/
theorem block_log (hs : ∀ a b, R a b → R b a) (hne : ∃ a b, R a b) (hb : 0 < B)
    (hx : 0 < x) (hq : (Fintype.card α : ℝ)*B*x ≤ 1/4) (Y : ℝ)
    (hlo : ∑ j ∈ Finset.range 3, ((blocks R B j).card : ℝ)*x^j ≤ Y)
    (hhi : Y ≤ series (blocks R B) x) :
    |log (Y / (pairingD R : ℝ)^B) - (4*pairingB R*B*x +
      ((blocks R B 2).card : ℝ)*x^2/(pairingD R : ℝ)^B - (4*pairingB R*B*x)^2/2)| ≤
      22*(2*B*Fintype.card α*x)^3 := by
  have hp : 0 < (pairingD R : ℝ)^B := by have := edges_pos hne; positivity
  have h₁ := (block_tail R hb hx hq 1).2
  have h₂ := (block_tail R hb hx hq 2).2
  have h₃ := (block_tail R hb hx hq 3).2
  have hw : 0 ≤ ((blocks R B 1).card : ℝ)*x := by positivity
  norm_num [Finset.sum_range_succ,zero_defect R hb,one_defect hs hne hb] at h₁ h₂ h₃ hlo hw
  let u := Y / (pairingD R : ℝ)^B - 1
  rw [show Y / (pairingD R : ℝ)^B = 1+u by unfold u; ring]
  apply log_control (t := 2*B*Fintype.card α*x) (by positivity) (by linarith)
    (nonneg_of_mul_nonneg_left (by convert hw using 1; ring) hp) (by positivity)
  all_goals
    unfold u
    field_simp
    linarith

end PolymerFolding
