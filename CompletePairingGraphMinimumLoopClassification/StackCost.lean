/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Truncate

/-! # Cost of the fixed stacks in the supporting value -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset Real
variable {x z a D d L U : ℝ} {B K : ℕ}

theorem power_loss (h : 0 < D) (g : 0 < d) (v : log d ≤ log D + U) (m : ℕ) :
    1-m*U ≤ (D/d)^m := by
  have e := log_le_sub_one_of_pos (div_pos h g)
  rw [log_div h.ne' g.ne'] at e
  have t := one_add_mul_le_pow (show -2 ≤ D/d-1 by linarith [div_pos h g]) m
  rw [show 1+(D/d-1)=D/d by ring] at t
  nlinarith [mul_le_mul_of_nonneg_left (show -U ≤ D/d-1 by linarith) (Nat.cast_nonneg (α := ℝ) m)]

theorem stack_cost (hx : 0 < x) (hx1 : x ≤ 1/100)
    (hD : 0 < D) (hd : 0 < d) (hz : x ≤ z) (ha : 2*x^2 ≤ a)
    (hU : 0 ≤ U) (hL : log z⁻¹ ≤ log D+U) (h : log d ≤ log D+U)
    (hs : x+5*B*U ≤ 1/2) (hk : 1 ≤ (K:ℝ)*x^4)
    (e : 2*a*((1-x^2/z)*((D/d)^(2*B)*(z*D)^(3*B)*∑ i ∈ range (K+1), (z*d)^i)) ≤ 1+x) :
    log d + 2*a - (2*a*(2*x+5*B*U)+x^4) ≤ -log z := by
  have hz0 := hx.trans_le hz
  have ha0 : 0 < a := by nlinarith
  have p : x^2/z ≤ x := (div_le_iff₀ hz0).mpr (by nlinarith)
  have v : 1-(2*(B:ℝ))*U ≤ (D/d)^(2*B) := by
    simpa using power_loss hD hd h (2*B)
  have w : 1-(3*(B:ℝ))*U ≤ (z*D)^(3*B) := by
    simpa [div_inv_eq_mul,mul_comm D z] using power_loss hD (inv_pos.mpr hz0) hL (3*B)
  have t := product_error (show 0 ≤ 1-x^2/z by linarith) (by positivity) (by positivity)
    hx.le (by positivity) (by positivity) (by linarith : 1-x ≤ 1-x^2/z) v w
  rw [show x+2*B*U+3*B*U=x+5*B*U by ring] at t
  have f : 2*x^2 ≤ 2*a*(1-(x+5*B*U)) := by nlinarith
  have g := truncated_log hx hx1 (mul_pos hz0 hd) f hk (by
    apply le_trans _ e
    rw [← mul_assoc (1-x^2/z),← mul_assoc (2*a)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity))
      (sum_nonneg fun _ _ => by positivity))
  rw [log_mul hz0.ne' hd.ne'] at g
  have z₁ := (div_le_iff₀' (by positivity : 0 < 1+x)).mpr g
  have z₂ : 2*a*(1-(2*x+5*B*U)) ≤ 2*a*(1-(x+5*B*U))/(1+x) := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [show 0 ≤ x*(5*B*U) by positivity]
  linarith

end PolymerFolding
