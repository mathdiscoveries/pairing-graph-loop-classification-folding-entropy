/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Vanish
public import CompletePairingGraphMinimumLoopClassification.Slope
public import CompletePairingGraphMinimumLoopClassification.Scale

/-! # Location of the supporting weight and a global logarithmic inequality -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {x t b k M : ℝ} {l : ℕ}

theorem weight_scale (hne : ∃ x y, R x y) (hb : 0 < pairingB R) (hl : 2 ≤ l) :
    ∃ M : ℝ, 0 < M ∧ ∀ t x : ℝ, 0 < t → t < 1/2 → 0 < x →
      G_fold R l (2*t) + 2*t*log x ≤ G_fold R l t + t*log x → x ≤ M*t := by
  let C := 1 + log (Fintype.card α) + log 5
  refine ⟨exp (C-2*log (pairingB R)),exp_pos _,fun t x ht hu hx e => ?_⟩
  have a := stem_rate hne hb l (show 0 < 2*t by positivity) (by linarith)
  have z := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-2*t by linarith)
    (log_nonpos (by linarith : 0 ≤ 1-2*t) (by linarith))
  rw [show 2*pairingB R/(2*t) = pairingB R/t by field_simp,log_div hb.ne' ht.ne'] at a
  have g := slope_upper hne hl ht (by linarith)
  rw [log_div one_ne_zero ht.ne',log_one] at g
  rw [← log_le_log_iff hx (by positivity),log_mul (by positivity) ht.ne',log_exp]
  unfold C
  apply le_of_mul_le_mul_left _ ht
  linarith

/-- Tilt the tangent to the logarithm by the secant of the quadratic term. -/
theorem tilt_lower (ht : 0 < t) (hx : 0 < x) (hb : 0 < b)
    (hm : |k*(x+t/b)/b| ≤ M*t) (hs : M*t ≤ 1/2) :
    t*log (b*exp 1/t) + (k/b^2)*t^2 ≤
      b*x + k*x^2 - t*log x + 2*M^2*t^3 := by
  let z := k*(x+t/b)/b
  have hz : |z| ≤ 1/2 := hm.trans hs
  have hy : 0 < 1+z := by linarith [(abs_le.mp hz).1]
  have h := log_le_sub_one_of_pos (show 0 < (b*x/t)*(1+z) by positivity)
  rw [log_mul (by positivity) hy.ne',log_div (by positivity) ht.ne',log_mul hb.ne' hx.ne'] at h
  have g := (abs_le.mp (perturb_log hz)).2
  have z2 : z^2 ≤ (M*t)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hm 2
  have p : z-log (1+z) ≤ 2*(M*t)^2 := by
    have f := mul_le_mul_of_nonneg_right hz (sq_nonneg |z|)
    rw [pow_succ |z|,sq_abs] at g
    rw [sq_abs] at f
    nlinarith
  have u := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ ht.ne'] at u
  rw [log_div (by positivity) ht.ne',log_mul hb.ne' (exp_pos _).ne',log_exp]
  have eq : (b*x-t)*z = k*x^2 - k/b^2*t^2 := by unfold z;field_simp;ring
  linarith [mul_le_mul_of_nonneg_left p ht.le]

end PolymerFolding
