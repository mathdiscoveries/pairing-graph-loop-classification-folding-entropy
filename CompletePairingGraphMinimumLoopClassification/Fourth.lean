/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Small

/-! # Rounding the inverse fourth root -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {q u C a : ℝ} {l B : ℕ}

theorem ceil_scale (hu : 0 < u) (hu1 : u ≤ 1) :
    0 < ⌈1/u⌉₊ ∧ 1 ≤ (⌈1/u⌉₊:ℝ)*u ∧ (⌈1/u⌉₊:ℝ)*u ≤ 2 := by
  have h0 := one_div_pos.mpr hu
  have hi := Nat.ceil_lt_add_one h0.le
  exact ⟨Nat.ceil_pos.mpr h0,(div_le_iff₀ hu).mp (Nat.le_ceil _),
    by nlinarith [mul_le_mul_of_nonneg_right hi.le hu.le,div_mul_cancel₀ 1 hu.ne']⟩

theorem fourth_errors (hq : 0 < q) (hu : 0 < u) (hu1 : u ≤ 1)
    (hc : 0 ≤ C) (ha : 0 < a) (ha3 : a ≤ (√q * u^2)^3)
    (hb : 1 ≤ (B:ℝ)*u) (hb' : (B:ℝ)*u ≤ 2) :
    C*(u^4)^2/B + 176*q^3*B^2*(u^4)^3 + 78*a*(B*(q*u^4)) ≤
      (C+704*q^3+156*q*(√q)^3)*u^9 := by
  have hb0 : 0 < (B:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (B:ℝ)*u) hu.le
  have e1 : C*(u^4)^2/B ≤ C*u^9 := by
    rw [div_le_iff₀ hb0]
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ C*u^8 by positivity)]
  have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb' 2)
    (show 0 ≤ 176*q^3*u^10 by positivity)
  have e3 := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 704*q^3*u^9 by positivity)
  have e4 := mul_le_mul_of_nonneg_right (mul_le_mul ha3 hb' (by positivity) (by positivity))
    (show 0 ≤ 78*q*u^3 by positivity)
  linarith

theorem fourth_id (hu : 0 < u) : (u^4)^((9:ℝ)/4) = u^9 := by
  rw [← rpow_natCast_mul hu.le]
  norm_num

end PolymerFolding
