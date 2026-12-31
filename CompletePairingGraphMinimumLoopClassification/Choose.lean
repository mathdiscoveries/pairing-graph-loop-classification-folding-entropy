/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import CompletePairingGraphMinimumLoopClassification.Fourth

/-! # Block lengths for branching trees -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

theorem block_scales {P q K : ℝ} (hp : 1 ≤ P) (hq : 2 ≤ q) (hk : 0 < K) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 1 ≤ log (1/x) ∧ x ≤ 1 ∧
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ u^4=x ∧ P*log (1/x)*u ≤ 1 ∧ √q*u^2 ≤ 1 ∧
      ∀ B : ℕ, (B:ℝ)*u ≤ 2 → (B:ℝ)^2*x ≤ 4 ∧ q*B*x ≤ 1/4 ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ 4 → let a := (√q*u^2)^l
        2*x^2 ≤ a ∧ a^2=(q*x)^l ∧ x+5*B*(K*x+2*a) ≤ 1/2 := by
  have hq0 : 0 < q := by linarith
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := id0.rpow_const (p := (1:ℝ)/4) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at hu
  have h1 := ((hu.pow 3).const_mul (2*q)).eventually
    (gt_mem_nhds (show 2*q*0^3 < 1/4 by norm_num))
  have h2 := ((hu.pow 2).const_mul (√q)).eventually
    (gt_mem_nhds (show √q*0^2 < 1 by simp))
  have h3 := (hu.const_mul (1+10*K+20*√q)).eventually
    (gt_mem_nhds (show (1+10*K+20*√q)*0 < 1/2 by norm_num))
  have h4 := ((tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1/4 by norm_num)).const_mul
    (-P)).eventually (gt_mem_nhds (show -P*0 < 1 by simp))
  filter_upwards [self_mem_nhdsWithin,h1,h2,h3,h4,hu.eventually (gt_mem_nhds zero_lt_one),
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))]
    with x hx hy hz ht hv hu1 hx'
  change 0 < x at hx
  let u := x^((1:ℝ)/4)
  have hu0 : 0 < u := by unfold u;positivity
  have he : u^4=x := by
    unfold u
    rw [← rpow_mul_natCast hx.le];norm_num
  change u < 1 at hu1
  change 2*q*u^3 < 1/4 at hy
  change √q*u^2 < 1 at hz
  change (1+10*K+20*√q)*u < 1/2 at ht
  change -P*(log x*u) < 1 at hv
  have hx1 : x ≤ 1 := by rw [← he];exact pow_le_one₀ hu0.le hu1.le
  refine ⟨by rw [one_div,log_inv];linarith,hx1,u,hu0,hu1.le,he,
    by rw [one_div,log_inv];linarith,hz.le,?_⟩
  intro B hb
  rw [← he]
  have h2u := pow_le_one₀ hu0.le hu1.le (n := 2)
  have h3u := pow_le_one₀ hu0.le hu1.le (n := 3)
  refine ⟨by linarith [pow_le_pow_left₀ (by positivity) hb 2,
    mul_le_mul_of_nonneg_left h2u (sq_nonneg ((B:ℝ)*u))],
    by linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ q*u^3 by positivity)],?_⟩
  intro l hl hl'
  dsimp only
  have e : (√q*u^2)^2=q*u^4 := by rw [mul_pow,sq_sqrt hq0.le];ring
  have a := pow_le_pow_of_le_one (by positivity) hz.le hl
  rw [pow_one] at a
  refine ⟨?_,by rw [← pow_mul,mul_comm l, pow_mul,e],?_⟩
  · apply le_trans _ (pow_le_pow_of_le_one (by positivity) hz.le hl')
    rw [show (4:ℕ)=2*2 from rfl, pow_mul (√q*u^2),e,mul_pow]
    convert mul_le_mul_of_nonneg_right (show 2 ≤ q^2 by nlinarith)
      (sq_nonneg (u^4)) using 1
  · have a1 := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) B)
    have a2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ √q*u by positivity)
    have a3 := mul_le_mul_of_nonneg_right hb (show 0 ≤ K*u^3 by positivity)
    linarith [mul_le_mul_of_nonneg_left h2u (show 0 ≤ K*u by positivity),
      mul_le_mul_of_nonneg_left h3u hu0.le]

end PolymerFolding
