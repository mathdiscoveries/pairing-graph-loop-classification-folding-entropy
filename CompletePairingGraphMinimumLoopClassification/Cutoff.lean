/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Fourth

/-! # Polynomial tree sizes and logarithmic run lengths -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {x δ θ : ℝ} {B K : ℕ}

theorem cutoff_polynomial (hx : 0 < x) (hx1 : x ≤ 1/1000)
    (hk : (K:ℝ)*x^4 ≤ 2) :
    (2*((10000*K^2:ℕ):ℝ)+1)^4*x^40 ≤ 1/2 := by
  push_cast
  have b : x^8 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have y : (2*(10000*(K:ℝ)^2)+1)*x^8 ≤ 80001 := by
    linarith [pow_le_pow_left₀ (by positivity) hk 2]
  calc
    _ = ((2*(10000*(K:ℝ)^2)+1)*x^8)^4*x^8 := by ring
    _ ≤ (80001:ℝ)^4*(1/1000)^8 := by gcongr
    _ ≤ _ := by norm_num

theorem cutoff_exists (hδ : 0 < δ) (hδ' : δ < 1) (hθ : 0 ≤ θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1/1000 → 1 ≤ log (1/x) →
    ∀ B : ℕ, C*log (1/x) ≤ B → (B:ℝ)^2*x ≤ 4 →
    ∃ r K : ℕ, 0 < r ∧ 2*(256*r) ≤ B ∧ B ≤ K ∧
      (2*((10000*K^2:ℕ):ℝ)+1)^4 * δ^r ≤ 1/2 ∧ 1 ≤ (K:ℝ)*x^4 ∧ θ^(B/9) ≤ x := by
  let y := max δ θ
  have hy : 0 < y := lt_of_lt_of_le hδ (le_max_left _ _)
  have h1 : y < 1 := max_lt hδ' hθ'
  have ht := log_neg hy h1
  let t := -log y
  have h : 0 < t := by unfold t;linarith
  refine ⟨512*(40/t+1),by linarith [show 0 < 40/t by positivity],
    fun x hx hx1 hx2 B hb hb' => ?_⟩
  let r := B/512
  let K := ⌈1/x^4⌉₊
  have e : B ≤ 512*r+511 := by unfold r;omega
  have e' : (B:ℝ) ≤ 512*r+511 := by exact_mod_cast e
  have v : 40/t*log (1/x) ≤ (r:ℝ) := by linarith
  have g : 0 < (r:ℝ) := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) v
  have hr : 0 < r := by exact_mod_cast g
  have c : y^r ≤ x^40 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    rw [div_mul_eq_mul_div,div_le_iff₀ h,one_div,log_inv] at v
    unfold t at v
    norm_num
    linarith
  have xx : x^4 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  obtain ⟨_,k,k'⟩ := ceil_scale (show 0 < x^4 by positivity) xx
  have hbk : B ≤ K := by
    have a : (B:ℝ)*x ≤ 4 := by
      have : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by unfold r at hr;omega)
      nlinarith [mul_le_mul_of_nonneg_right (show (B:ℝ) ≤ (B:ℝ)^2 by nlinarith) hx.le]
    have t₁ : x^3 ≤ (1/1000:ℝ)^3 := by gcongr
    have t₂ : (B:ℝ)*x^4 ≤ 1 := by
      linarith [mul_le_mul a t₁ (by positivity) (by norm_num)]
    exact_mod_cast (le_of_mul_le_mul_right (t₂.trans k) (show 0 < x^4 by positivity))
  refine ⟨r,K,hr,by unfold r;omega,hbk,?_,k,?_⟩
  · exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hδ.le (le_max_left δ θ) r).trans c)
      (by positivity)).trans (cutoff_polynomial hx hx1 k')
  · have b : r ≤ B/9 := by unfold r;omega
    exact (pow_le_pow_of_le_one hθ hθ'.le b).trans
      (((pow_le_pow_left₀ hθ (le_max_right δ θ) r).trans c).trans
        (pow_le_of_le_one hx.le (by linarith) (by decide)))

end PolymerFolding
