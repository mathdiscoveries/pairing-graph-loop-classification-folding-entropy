/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Tilt

/-! # Quadratic depletion from the cubic branching term -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {h a Z k b x q m z : ℝ}

theorem tilt_cost (hh : 0 < h) (hh1 : h ≤ 1) (hm : 0 ≤ m) (hz : 0 ≤ Z)
    (hu : |z-m*h| ≤ Z*h^2) (hs : (m+Z)*h ≤ 1/2) :
    |z| ≤ 1/2 ∧ z-log (1+z) ≤ m^2/2*h^2 + (m*Z+Z^2+2*(m+Z)^3)*h^3 := by
  have v : |z| ≤ m*h+Z*h^2 := by rw [abs_le];constructor <;>
      linarith [(abs_le.mp hu).1,(abs_le.mp hu).2,mul_nonneg hm hh.le]
  have w := v.trans (show m*h+Z*h^2 ≤ (m+Z)*h by
    linarith [mul_le_mul_of_nonneg_left (show h^2 ≤ h by nlinarith) hz])
  have e := (abs_le.mp (perturb_log (w.trans hs))).2
  have u := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at u
  refine ⟨w.trans hs,?_⟩
  linarith [pow_le_pow_left₀ (abs_nonneg _) w 3,
    mul_le_mul_of_nonneg_left hh1 (show 0 ≤ Z^2*h^3 by positivity),
    show 0 ≤ Z^2*h^3 by positivity]

theorem cubic_tangent (hh : 0 < h) (ha : 0 < a) (hq : 0 < q) (hx : 0 < x)
    (he : a^2*b=q) :
    3*a^3*h*b*x-a^3*h^3 ≤ 2*(√(q*x))^3 := by
  have v := mul_nonneg (sq_nonneg (√(q*x)-a*h))
    (show 0 ≤ 2*√(q*x)+a*h by positivity)
  have e : a^3*h*b*x = a*h*(√(q*x))^2 := by
    rw [sq_sqrt (by positivity),← he];ring
  linarith

set_option maxHeartbeats 600000 in
theorem cubic_tilt (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 < a) (hq : 0 < q) (hx : 0 < x)
    (hb : 0 < b) (he : a^2*b=q) (hz : 0 ≤ Z)
    (hu : |k*(x+h^2/b)/b| ≤ Z*h^2) (hs : (3*a^3+Z)*h ≤ 1/2) :
    h^2*log (b*exp 1/h^2) + 2*a^3*h^3 + (k/b^2-9/2*a^6)*(h^2)^2 ≤
    b*x+k*x^2+2*(√(q*x))^3-h^2*log x+
      (3*a^3*Z+Z^2+2*(3*a^3+Z)^3)*h^5 := by
  let z := k*(x+h^2/b)/b+3*a^3*h
  obtain ⟨v,w⟩ := tilt_cost (z := z) hh hh1 (by positivity) hz
    (by unfold z;rw [add_sub_cancel_right];exact hu) hs
  have hy : 0 < 1+z := by linarith [(abs_le.mp v).1]
  have ht : 0 < h^2 := by positivity
  have r := log_le_sub_one_of_pos (show 0 < (b*x/h^2)*(1+z) by positivity)
  rw [log_mul (by positivity) hy.ne',log_div (by positivity) ht.ne',log_mul hb.ne' hx.ne'] at r
  have u := mul_le_mul_of_nonneg_left r ht.le
  rw [mul_sub _ _ 1,mul_one,show h^2*(b*x/h^2*(1+z))=b*x*(1+z) by field_simp] at u
  rw [log_div (by positivity) ht.ne',log_mul hb.ne' (exp_pos _).ne',log_exp]
  have eq : (b*x-h^2)*z = k*x^2-k/b^2*(h^2)^2 + (b*x-h^2)*(3*a^3*h) := by
    unfold z;field_simp;ring
  linarith only [u,eq,mul_le_mul_of_nonneg_left w ht.le,cubic_tangent hh ha hq hx he]

end PolymerFolding
