/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.TreeMass
public import CompletePairingGraphMinimumLoopClassification.Discount

/-! # Catalan growth forces a bound on the edge sum -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {x z a W : ℝ} {j B K : ℕ}

theorem catalan_weight (a W : ℝ) (ha : 0 < a) (hw : 0 ≤ W) (j : ℕ) :
    (2*a*W)^(2*j+1)*a ≤ 2*((2*(j:ℝ)+1)*(j+1))*
      (catalan j*W^(2*j+1)*(a^2)^(j+1)) := by
  have q : (4:ℝ)^j ≤ (2*(j:ℝ)+1)*(j+1)*catalan j := by
    have e := Nat.four_pow_le_two_mul_add_one_mul_centralBinom j
    rw [catalan_eq_centralBinom_div]
    have d := Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom j)
    exact_mod_cast (show 4^j ≤ (2*j+1)*(j+1)*(j.centralBinom/(j+1)) by
      rw [Nat.mul_assoc,d];exact e)
  calc
    _ = 4^j * (2*W^(2*j+1)*(a^2)^(j+1)) := by
      rw [pow_succ,pow_mul,pow_succ (a^2),show (2*a*W)^2=4*a^2*W^2 by ring,
        mul_pow,mul_pow,pow_succ W (2*j),pow_mul]
      ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_right q (by positivity :
        0 ≤ 2*W^(2*j+1)*(a^2)^(j+1)))
      exact le_of_eq (by ring)

theorem polynomial_cut (hx : 0 < x) (hx1 : x ≤ 1/100) (h : x^2 ≤ a)
    (hk : 1 ≤ (K:ℝ)*x^4) (hc : 1 ≤ K)
    (e : (2*a*W)^(2*(16*K)+1)*a ≤ 2*((2*((16*K:ℕ):ℝ)+1)*(((16*K:ℕ):ℝ)+1))*
      (2*((((10000*K^2:ℕ):ℝ))+1)^2)) :
    2*a*W ≤ 1+x := by
  by_contra! w
  have k : (1:ℝ) ≤ K := by exact_mod_cast hc
  have kp : 0 < (K:ℝ) := by linarith
  have b : (K:ℝ)*x ≤ (1+x)^K :=
    le_trans (by linarith : (K:ℝ)*x ≤ 1+K*x) (one_add_mul_le_pow (by linarith) K)
  have c : ((K:ℝ)*x)^16*x^2 ≤ (2*a*W)^(2*(16*K)+1)*a := by
    refine mul_le_mul ?_ h (by positivity) (by have : 0 < 2*a*W := (by linarith);positivity)
    calc
      _ ≤ ((1+x)^K)^16 := by gcongr
      _ = (1+x)^(16*K) := by rw [← pow_mul,mul_comm K]
      _ ≤ _ := by
        apply le_trans (pow_le_pow_right₀ (show 1 ≤ 1+x by linarith)
          (show 16*K ≤ 2*(16*K)+1 by omega))
        gcongr
  push_cast at e
  have d : ((K:ℝ)*x)^16*x^2 ≤ 10^13*(K:ℝ)^6 := by
    apply (c.trans e).trans
    calc
      _ ≤ 2*(33*(K:ℝ)*(17*K))*(2*(10001*(K:ℝ)^2)^2) := by
        have := one_le_pow₀ k (n := 2)
        gcongr <;> linarith
      _ ≤ _ := by ring_nf;gcongr;norm_num
  have v : (1:ℝ) ≤ 10^13*x^22 := by
    apply (mul_le_mul_iff_left₀ (show 0 < (K:ℝ)^6 by positivity)).mp
    calc
      _ ≤ (K:ℝ)^6*(K*x^4)^10 := by rw [mul_comm 1];exact mul_le_mul_of_nonneg_left (one_le_pow₀ hk) (by positivity)
      _ = x^22*(((K:ℝ)*x)^16*x^2) := by ring
      _ ≤ x^22*(10^13*(K:ℝ)^6) := by gcongr
      _ = _ := by ring
  have t : 10^13*x^22 ≤ (10:ℝ)^13*(1/100)^22 := by gcongr
  exact (by norm_num : ¬ (1:ℝ) ≤ 10^13*(1/100)^22) (v.trans t)

end PolymerFolding
