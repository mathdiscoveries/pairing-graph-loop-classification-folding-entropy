/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Choose

/-! # Logarithmic losses for short loops -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {x y q K C P a b k : ℝ} {B : ℕ}

theorem short_loss (hx : 0 < x) (hx1 : x ≤ 1) (hxy : x ≤ y) (hq : 0 < q)
    (hk : 0 < K) (hc : 0 ≤ C) (hp : 1 ≤ P) (hl : 1 ≤ log (1/x))
    (hb : 1 ≤ (B:ℝ)) (hb' : (B:ℝ) ≤ 2*P*log (1/x)) (hv : (B:ℝ)^2*x ≤ 4)
    (ha : 0 ≤ a) (ha' : a ≤ q*y) :
    C*x^2/B + 176*q^3*B^2*x^3 + (2*a*(2*x+5*B*(K*x+2*a))+x^4) - k*x^2 ≤
    (C+704*q^3+2*q*(2+10*P*(K+2*q))+1+|k|)*y^2*log (1/x) := by
  have hy := hx.trans_le hxy
  have hp0 : 0 < P := by linarith
  have hl0 : 0 < log (1/x) := by linarith
  have he := pow_le_pow_left₀ hx.le hxy 2
  have g : x^2 ≤ y^2*log (1/x) := he.trans (le_mul_of_one_le_right (sq_nonneg _) hl)
  have e := div_le_self (show 0 ≤ C*x^2 by positivity) hb
  have c := mul_le_mul_of_nonneg_left g hc
  have d := mul_le_mul_of_nonneg_left hv (show 0 ≤ 176*q^3*x^2 by positivity)
  have w := mul_le_mul_of_nonneg_left g (show 0 ≤ 704*q^3 by positivity)
  have u : 2*x+5*B*(K*x+2*a) ≤ (2+10*P*(K+2*q))*y*log (1/x) := by
    have s : K*x+2*a ≤ (K+2*q)*y := by nlinarith
    have v := mul_le_mul hb' s (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hl hy.le]
  have r := mul_le_mul ha' u (by positivity) (by positivity)
  have m : x^4 ≤ x^2 := pow_le_pow_of_le_one hx.le hx1 (by decide)
  have n := mul_le_mul_of_nonneg_right (neg_le_abs k) (sq_nonneg x)
  have p := mul_le_mul_of_nonneg_left g (abs_nonneg k)
  linarith

end PolymerFolding
