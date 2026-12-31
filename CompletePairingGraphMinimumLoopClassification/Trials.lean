/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Scale

/-! # Quadratic depletion and the higher-loop variational bounds -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {a h v M : ℝ}

/-- The square term retains the dependence on the trial perturbation.
At v = −3a³h it vanishes. -/
theorem three_square (hh : 0 < h) (ha : 0 < a) (hv : |v| ≤ 1/2)
    (hm : |v| ≤ M*h) (c : ℝ) :
    |reduced 3 a h c v - (2*a^3*h^3 + (c-9/2*a^6)*h^4 + h^2/2*(v+3*a^3*h)^2)| ≤
      (2*M^3+3*|c| * M+6*a^3*M^2)*h^5 := by
  obtain ⟨h₁,h₂⟩ := branch_three hv
  have h₃ : v^2 ≤ (M*h)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg v) hm 2
  have h₄ := mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num)))
      (by positivity : 0 ≤ 2*(a*h)^3)
  have h₅ := mul_nonneg (by positivity : 0 ≤ 2*(a*h)^3) h₁
  have hc := core_error hh hv hm c
  rw [abs_le] at hc ⊢
  unfold reduced
  rw [mul_pow (a*h)]
  constructor <;> linarith only [hc.1,hc.2,h₄,h₅,mul_nonneg
    (by positivity : 0 ≤ 6*a^3*M^2) (by positivity : 0 ≤ h^5)]

/-- At loop four the branching term has exactly the same perturbation
factor as the stem term. -/
theorem four_square (hh : 0 < h) (hv : |v| ≤ 1/2) (hm : |v| ≤ M*h) (a c : ℝ) :
    |reduced 4 a h c v - (h^2*v^2/2 + (c+2*a^4)*h^4)| ≤
      (2*M^3+3*|c+2*a^4| * M)*h^5 := by
  have e : reduced 4 a h c v = core h (c+2*a^4) v := by
    unfold reduced core
    rw [mul_pow (a*h),show (√(1+v))^4 = (1+v)^2 by
      rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_sqrt (by rw [abs_le] at hv; linarith)]]
    ring
  rw [e]
  exact core_error hh hv hm _

/-- Discard the nonnegative branching and square terms for a lower bound,
and use zero perturbation as the upper trial for every loop at least five. -/
theorem long_trial {l : ℕ} (hl : 5 ≤ l) (hh : 0 < h) (ha : 0 < a) (he : a*h ≤ 1)
    (hv : |v| ≤ 1/2) (hm : |v| ≤ M*h) (c : ℝ) :
    c*h^4 - (2*M^3+3*|c| * M)*h^5 ≤ reduced l a h c v ∧
      reduced l a h c 0 ≤ c*h^4 + 2*a^5*h^5 := by
  have hc := core_error hh hv hm c
  rw [abs_le] at hc
  constructor
  · unfold reduced
    linarith [show 0 ≤ h^2*v^2 by positivity,show 0 ≤ 2*(a*h*√(1+v))^l by positivity]
  · have g := pow_le_pow_of_le_one (by positivity : 0 ≤ a*h) he hl
    simp only [reduced,core,add_zero,log_one,sub_self,mul_zero,one_pow,mul_one,zero_add,sqrt_one]
    rw [mul_pow a h 5] at g
    linarith

end PolymerFolding
