/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Budget

/-! # Explicit supersolutions near zero fugacity -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {y r a : ℝ} {B : ℕ}

theorem gap_power (hy : 0 < y) (hb : 0 < B) (he : r = B*y) (hu : r ≤ 1/64) :
    (1-y)⁻¹ ≤ 1+4*r ∧ (1-y)⁻¹^(2*B) ≤ 1+4*r := by
  have hy' : y ≤ r := by
    rw [he]
    exact le_mul_of_one_le_left hy.le (by exact_mod_cast hb)
  have h := one_add_mul_le_pow (show -2 ≤ -y by linarith) (2*B)
  push_cast at h
  have h1 : 1-2*r ≤ (1-y)^(2*B) := by rw [he];simpa only [sub_eq_add_neg] using
    (show 1-2*(B*y) ≤ (1+-y)^(2*B) by linarith)
  have h0 : 0 < 1-y := by linarith
  have h2 : (1-y)⁻¹^(2*B) ≤ 1+4*r := by
    rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1+4*r by linarith)]
  exact ⟨(le_self_pow₀ ((one_le_inv₀ h0).mpr (by linarith)) (by omega : 2*B ≠ 0)).trans h2,h2⟩

theorem sixth_power (hr : 0 ≤ r) (hu : r ≤ 1/64) :
    (1+4*r)^6 ≤ 1+48*r := by
  have h := one_add_mul_le_pow (show -2 ≤ -(4*r) by linarith) 6
  push_cast at h
  have hi := pow_le_pow_left₀ (show 0 ≤ (1+4*r)*(1+-(4*r)) by
    apply mul_nonneg <;> linarith) (show (1+4*r)*(1+-(4*r)) ≤ 1 by nlinarith) 6
  rw [mul_pow,one_pow] at hi
  apply le_of_mul_le_mul_left _ (show 0 < 1-24*r by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (1+4*r)^6 by positivity)]

theorem small_tree (ha : 0 < a) (har : a ≤ r) (hu : r ≤ 1/64) :
    let p := 1+4*r
    let ε := a*(2+60*r)
    (p * ε⁻¹)*(a^2*p + p*(a*p*(p*(a*p*p^2)))) ≤ a*p ∧
    p + p*(a*p*p^2) ≤ p^2 ∧ 0 < ε ∧ ε ≤ 3*a := by
  intro p ε
  have hr := ha.trans_le har
  have hp : 1 ≤ p := by unfold p;linarith
  have hp6 : p^6 ≤ 1+48*r := sixth_power hr.le hu
  have hp3 : p^3 ≤ 2 := (pow_le_pow_right₀ hp (by decide : 3 ≤ 6)).trans (by linarith)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨?_,?_,he,?_⟩
  · calc
      _ = a*p*(a*(p+p^6))/ε := by ring
      _ ≤ a*p := by
        rw [div_le_iff₀ he]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha.le) (by positivity)
        unfold p at *
        linarith
  · have h := mul_le_mul_of_nonneg_left hp3 ha.le
    have hh : 1+a*p^3 ≤ p := by unfold p at *;linarith
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ p)]
  · unfold ε
    nlinarith

end PolymerFolding
