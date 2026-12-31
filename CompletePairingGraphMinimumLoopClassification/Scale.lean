/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Scaling the variational expression at the square root of the density -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

/-- The part of the rescaled objective independent of branching.
Here h = √t, v is the relative perturbation of t/(4b), and c is the stem coefficient. -/
def core (h c v : ℝ) := h^2 * (v - log (1+v)) + c*h^4*(1+v)^2

/-- After removal of the leading term, a = √(q/(4b)). -/
def reduced (l : ℕ) (a h c v : ℝ) :=
  core h c v + 2*(a*h*√(1+v))^l

theorem rescale (l : ℕ) {q b h v : ℝ} (hq : 0 < q) (hb : 0 < b)
    (hh : 0 < h) (hv : 0 < 1+v) (k : ℝ) :
    let x := h^2/(4*b)*(1+v)
    4*b*x + k*x^2 + 2*(q*x)^((l:ℝ)/2) - h^2*log x =
      h^2*log (4*b*exp 1/h^2) + reduced l (√(q/(4*b))) h (k/(16*b^2)) v := by
  intro x
  have hx : 0 < x := by unfold x; positivity
  have e : q*x = q/(4*b)*h^2*(1+v) := by unfold x; ring
  rw [rpow_div_two_eq_sqrt _ (by positivity),rpow_natCast,e,
    sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq hh.le]
  unfold reduced core x
  rw [log_mul (by positivity) hv.ne',log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_mul (by positivity : (4*b:ℝ) ≠ 0) (exp_pos 1).ne',log_exp]
  field_simp
  ring

variable {h v M : ℝ}

theorem perturb_square (hv : |v| ≤ 1/2) : |(1+v)^2 - 1| ≤ 3*|v| := by
  rw [show (1+v)^2 - 1 = (2+v)*v by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le] at hv ⊢
  constructor <;> linarith

theorem perturb_log (hv : |v| ≤ 1/2) :
    |v - log (1+v) - v^2/2| ≤ 2*|v|^3 := by
  have hh := abs_log_sub_add_sum_range_le (show |-v| < 1 by rw [abs_neg]; linarith) 2
  rw [abs_neg,sub_neg_eq_add] at hh
  norm_num [Finset.sum_range_succ] at hh
  have h' := hh.trans (show |v|^3/(1-|v|) ≤ 2*|v|^3 by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-2*|v|) (pow_nonneg (abs_nonneg v) 3)])
  rw [abs_le] at h' ⊢
  constructor <;> linarith

/-- Explicit fifth-order error from the logarithm and the stem term. -/
theorem core_error (hh : 0 < h) (hv : |v| ≤ 1/2) (hm : |v| ≤ M*h) (c : ℝ) :
    |core h c v - (h^2*v^2/2 + c*h^4)| ≤ (2*M^3+3*|c| * M)*h^5 := by
  have h₁ := (perturb_log hv).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hm 3) (by norm_num))
  have h₂ := (perturb_square hv).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  rw [show core h c v - (h^2*v^2/2 + c*h^4) =
    h^2*(v-log (1+v)-v^2/2) + (c*h^4)*((1+v)^2-1) by unfold core; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < h^2),
    abs_of_pos (by positivity : 0 < h^4)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
  exact le_of_eq (by ring)

/-- The tangent to the three-loop term also gives a global lower bound here. -/
theorem branch_three (hv : |v| ≤ 1/2) :
    0 ≤ (√(1+v))^3 - (1+3*v/2) ∧ (√(1+v))^3 - (1+3*v/2) ≤ 3*v^2 := by
  rw [abs_le] at hv
  let z := √(1+v)
  have hz : 0 ≤ z := sqrt_nonneg _
  have e : z^2 = 1+v := sq_sqrt (by linarith)
  have hl : z ≤ 2 := by nlinarith
  have e' : z^3 - (1+3*v/2) = (z-1)^2*(z+1/2) := by nlinarith
  have hv' : (z-1)^2 ≤ v^2 := by
    rw [show v = (z-1)*(z+1) by nlinarith,mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  change 0 ≤ z^3 - _ ∧ z^3 - _ ≤ _
  rw [e']
  exact ⟨by positivity,by nlinarith [mul_nonneg (sq_nonneg (z-1)) (show 0 ≤ 2-z by linarith)]⟩

end PolymerFolding
