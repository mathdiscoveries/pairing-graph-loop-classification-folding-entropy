/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Small

/-! # Inverting a truncated geometric sum -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset Real
variable {x y z a D d L U : ℝ} {B K : ℕ}

theorem geo_inverse (h : 0 ≤ y) (p : y ≤ 1) (K : ℕ) :
    1 ≤ (1-y+1/((K:ℝ)+1))*(∑ i ∈ range (K+1), y^i) := by
  have g : ∑ _i ∈ range (K+1), y^(K+1) ≤ ∑ i ∈ range (K+1), y^i :=
    sum_le_sum fun i hi => pow_le_pow_of_le_one h p (mem_range.mp hi).le
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at g
  rw [add_mul,mul_neg_geom_sum,one_div,← div_eq_inv_mul]
  have b := (le_div_iff₀' (by positivity : 0 < (K:ℝ)+1)).mpr g
  linarith

theorem truncated_log (hx : 0 < x) (hx1 : x ≤ 1/100)
    (hy : 0 < y) (ha : 2*x^2 ≤ a) (hk : 1 ≤ (K:ℝ)*x^4)
    (e : a*(∑ i ∈ range (K+1), y^i) ≤ 1+x) :
    a ≤ (1+x)*( -log y + x^4) := by
  have h : y ≤ 1 := by
    by_contra! u
    have s : ∑ _i ∈ range (K+1), (1:ℝ) ≤ ∑ i ∈ range (K+1), y^i :=
      sum_le_sum fun _ _ => one_le_pow₀ u.le
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at s
    have t := (mul_le_mul ha s (by positivity) (by nlinarith)).trans e
    have b : (1+x)*x^2 ≤ (1+1/100 : ℝ)*(1/100)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right t (sq_nonneg x)]
  have z : 1/((K:ℝ)+1) ≤ x^4 := (div_le_iff₀' (by positivity)).mpr
    (by nlinarith [show 0 ≤ x^4 by positivity])
  have c : 0 ≤ 1-y+1/((K:ℝ)+1) := by
    have : 0 ≤ 1-y := by linarith
    positivity
  calc
    _ ≤ a*((1-y+1/((K:ℝ)+1))*(∑ i ∈ range (K+1), y^i)) :=
      le_mul_of_one_le_right (by nlinarith) (geo_inverse hy.le h _)
    _ = (a*(∑ i ∈ range (K+1), y^i))*(1-y+1/((K:ℝ)+1)) := by ring
    _ ≤ _ := mul_le_mul e (by linarith [log_le_sub_one_of_pos hy]) c (by positivity)

theorem product_error {u v w p q r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (e : 1-p ≤ u) (f : 1-q ≤ v) (g : 1-r ≤ w) :
    1-(p+q+r) ≤ u*(v*w) := by
  have aux {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (s : 1-x ≤ a) (t : 1-y ≤ b) : 1-(x+y) ≤ a*b := by
    by_cases k : 1 ≤ x
    · nlinarith
    nlinarith [mul_le_mul t s (by linarith) hb]
  rw [add_assoc]
  exact aux hu (by positivity) hp (by positivity) e (aux hv hw hq hr f g)

end PolymerFolding
