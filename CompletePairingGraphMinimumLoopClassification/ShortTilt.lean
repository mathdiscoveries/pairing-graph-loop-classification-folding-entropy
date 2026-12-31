/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Choose

/-! # From a linear pressure to a logarithmic entropy term -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {d r c J K y t g M : ℝ}

theorem log_tangent (ht : 0 < t) (hy : 0 < y) (hc : 0 < c) (hr : 0 < r) :
    r*t*log (c*exp 1/t) + r*t*log y ≤ r*c*y := by
  have h := log_le_sub_one_of_pos (show 0 < c*y/t by positivity)
  rw [log_div (by positivity) ht.ne',log_mul hc.ne' hy.ne'] at h
  rw [log_div (by positivity) ht.ne',log_mul hc.ne' (exp_pos _).ne',log_exp]
  have u := mul_le_mul_of_nonneg_left h (show 0 ≤ r*t by positivity)
  rw [mul_sub _ _ 1,mul_one,show r*t*(c*y/t)=r*c*y by field_simp] at u
  linarith

theorem short_scale (ht : 0 < t) (ht1 : t ≤ 1) (hy : 0 < y) (hc : 0 < c) (hr : 0 < r)
    (hu : g ≤ d + r*t*log (c*exp 1/t) + K*t^2)
    (hl : d+r*c*y ≤ g+r*t*log y + J*y^2*log (1/y))
    (hs : J*(log (1/y)*y) ≤ r*c/2) :
    y ≤ (4*(r*log 4+|K|)/(r*c))*t := by
  have h := log_tangent ht hy (show 0 < c/4 by positivity) hr
  rw [show c/4*exp 1/t=c*exp 1/t/4 by ring,log_div (by positivity) (by norm_num : (4:ℝ)≠0)] at h
  have k := mul_le_mul (le_abs_self K) (show t^2 ≤ t by nlinarith) (sq_nonneg _) (abs_nonneg K)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hs hy.le]

theorem small_log_loss (ht : 0 < t) (hy : 0 < y) (hm : y ≤ M*t) (hlt : 1 ≤ log (1/t)) :
    y^2*log (1/y) ≤ (M^2+M)*t^2*log (1/t) := by
  have h := log_le_sub_one_of_pos (div_pos ht hy)
  rw [log_div ht.ne' hy.ne'] at h
  have u := mul_le_mul_of_nonneg_left h (sq_nonneg y)
  rw [mul_sub _ _ 1,mul_one,show y^2*(t/y)=t*y by field_simp] at u
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hm 2)
    (zero_le_one.trans hlt)
  have m := mul_le_mul_of_nonneg_left hm ht.le
  have e := mul_le_mul_of_nonneg_left hlt (mul_pos ht hy).le
  have z := mul_le_mul_of_nonneg_right m (zero_le_one.trans hlt)
  rw [one_div,log_inv] at hlt v e z ⊢
  rw [one_div,log_inv]
  linarith [sq_nonneg y]

theorem short_law {f Y : ℝ → ℝ} (hc : 0 < c) (hr : 0 < r) (hj : 0 ≤ J)
    (hy : Tendsto Y (𝓝[>] 0) (𝓝[>] 0))
    (hu : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ≤ d+r*t*log (c*exp 1/t)+K*t^2)
    (hl : ∀ᶠ t : ℝ in 𝓝[>] 0, d+r*c*Y t ≤ f t+r*t*log (Y t)+J*(Y t)^2*log (1/Y t)) :
    (fun t => f t - (d+r*t*log (c*exp 1/t))) =O[𝓝[>] (0:ℝ)]
      (fun t => t^2*log (1/t)) := by
  let M := 4*(r*log 4+|K|)/(r*c)
  have h := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  simp only [rpow_one] at h
  have h' := ((h.comp hy).const_mul (-J)).eventually
    (gt_mem_nhds (show -J*0 < r*c/2 by rw [mul_zero];positivity))
  apply IsBigO.of_bound (max |K| (J*(M^2+M)))
  filter_upwards [hu,hl,h',hy.eventually self_mem_nhdsWithin,self_mem_nhdsWithin,
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with t u l s y ht hlg ht1
  change 0 < t at ht
  change 0 < Y t at y
  change -J*(log (Y t)*Y t) < r*c/2 at s
  have hm : Y t ≤ M*t := short_scale ht (le_of_lt ht1) y hc hr u l
    (by rw [one_div,log_inv];linarith)
  have hlt : 1 ≤ log (1/t) := by rw [one_div,log_inv];linarith
  have he := mul_le_mul_of_nonneg_left (small_log_loss ht y hm hlt) hj
  have h0 : 0 ≤ t^2*log (1/t) := mul_nonneg (sq_nonneg _) (zero_le_one.trans hlt)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0,abs_le]
  constructor
  · linarith [log_tangent ht y hc hr,mul_le_mul_of_nonneg_right
      (le_max_right |K| (J*(M^2+M))) h0]
  · linarith [mul_le_mul (le_abs_self K) (le_mul_of_one_le_right (sq_nonneg t) hlt)
      (sq_nonneg t) (abs_nonneg K),mul_le_mul_of_nonneg_right
      (le_max_left |K| (J*(M^2+M))) h0]

end PolymerFolding
