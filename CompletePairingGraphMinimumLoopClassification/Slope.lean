/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.LoopBound
public import CompletePairingGraphMinimumLoopClassification.Stem

/-! # The leading logarithmic term for minimum loops at least two -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {l : ℕ}

/-- An explicit one-sided bound from the loop constraint on shapes. -/
theorem slope_upper (hne : ∃ x y, R x y) (hl : 2 ≤ l) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    G_fold R l t ≤ log (pairingD R) + t * log (1/t) +
      (1 + log (Fintype.card α) + log 5)*t := by
  let y := t/(4+t)
  have hy : 0 < y := by unfold y; positivity
  have hy' : y < 1 := by unfold y; rw [div_lt_iff₀ (by positivity)]; linarith
  let a := √(y^l)
  have he : a^2 = y^l := sq_sqrt (by positivity)
  have ha : 0 ≤ a := sqrt_nonneg _
  have hay : a ≤ y := by
    have hh : y^l ≤ y^2 := pow_le_pow_of_le_one hy.le hy'.le hl
    nlinarith
  let x := (1-y)/(1+a)
  have hx : 0 < x := div_pos (by linarith) (by positivity)
  have hr : x*(1+a) = 1-y := div_mul_cancel₀ _ (by positivity)
  have hi : 1/(1+t/2) ≤ x := by
    calc
      _ = (1-y)/(1+y) := by unfold y; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have h := log_le_log (by positivity) hi
  rw [log_div (by positivity) (by positivity),log_one] at h
  have h₁ := log_le_sub_one_of_pos (show 0 < 1+t/2 by positivity)
  have h₂ := log_le_log (show 0 < 4+t by positivity) (show 4+t ≤ 5 by linarith)
  refine (loop_rate hne hx hy ha he hr ht).trans ?_
  rw [show y = _ from (rfl : y = t/(4+t)),log_div ht.ne' (by positivity),
    log_div one_ne_zero ht.ne',log_one]
  linarith [mul_le_mul_of_nonneg_left h₂ ht.le]

/-- For positive b and each loop of length at least two, the coefficient
of t log(1/t) is one. This estimate leaves the linear term undetermined. -/
theorem leading_slope (hne : ∃ x y, R x y) (hb : 0 < pairingB R) (hl : 2 ≤ l) :
    (fun t => G_fold R l t - (log (pairingD R) + t*log (1/t))) =O[𝓝[>] (0 : ℝ)]
      (fun t => t) := by
  let C := 1 + log (Fintype.card α) + log 5
  let E := -log (2*pairingB R)
  apply Asymptotics.IsBigO.of_bound (max C E)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  have h := stem_rate hne hb l ht hu
  rw [log_div (by positivity) ht.ne'] at h
  have h' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le)
    (log_nonpos (by linarith : 0 ≤ 1-t) (by linarith))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_le]
  constructor
  · have he := mul_le_mul_of_nonneg_right (le_max_right C E) ht.le
    unfold E at he ⊢
    rw [log_div one_ne_zero ht.ne',log_one]
    linarith
  · have he := mul_le_mul_of_nonneg_right (le_max_left C E) ht.le
    unfold C at he ⊢
    linarith [slope_upper hne hl ht hu]

end PolymerFolding
