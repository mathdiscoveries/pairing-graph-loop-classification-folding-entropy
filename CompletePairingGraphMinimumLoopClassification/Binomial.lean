/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Mode
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # A lower entropy estimate from a single binomial term -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

/-- Total log weight per unit size after rescaling both counts. -/
def binRate (k c a b : ℝ) :=
  a * log k + b * log c + (a+b) * log (a+b) - a * log a - b * log b

theorem bin_cont (k c : ℝ) : Continuous (fun p : ℝ × ℝ => binRate k c p.1 p.2) := by
  unfold binRate
  fun_prop

theorem bin_lower {j d m k c N : ℕ}
    (hj : 0 < j) (hd : 0 < d) (hm : 0 < m) (hk : 0 < k) (hc : 0 < c)
    (h : (j+d).choose j * (k^j * c^d) ≤ N) :
    binRate k c (j / (m : ℝ)) (d / (m : ℝ)) - log ((j:ℝ)+d+1) / m ≤
      (m : ℝ)⁻¹ * log N := by
  have h1 : 0 < (j+d).choose j := Nat.choose_pos (by omega)
  have h2 := log_le_log (show 0 < ((j : ℝ)+d)^(j+d) by positivity)
    (show ((j : ℝ)+d)^(j+d) ≤ ((j:ℝ)+d+1)*((j:ℝ)^j * (d:ℝ)^d * (j+d).choose j)
      by exact_mod_cast mode_bound j d hj hd)
  have h3 := log_le_log (show 0 < ((j+d).choose j : ℝ) * ((k:ℝ)^j * (c:ℝ)^d) by positivity)
    (show ((j+d).choose j : ℝ) * ((k:ℝ)^j * (c:ℝ)^d) ≤ N by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow,log_pow,log_pow,Nat.cast_add] at h2
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow] at h3
  rw [binRate, ← add_div, log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  field_simp
  linarith

theorem bin_error {n : ℕ → ℕ} {x : ℝ} (hx : 0 < x)
    (hn : Tendsto (fun m : ℕ => (n m : ℝ)/m) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => log ((n m:ℝ)+1)/m) atTop (𝓝 0) := by
  have hi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun m : ℕ => ((n m:ℝ)+1)/m) atTop (𝓝 x) := by
    simpa only [add_div,one_div,add_zero] using hn.add hi
  have ht := (hi.mul (he.log hx.ne')).sub (continuous_mul_log.continuousAt.tendsto.comp hi)
  simp only [zero_mul, sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  change (m:ℝ)⁻¹ * log (((n m:ℝ)+1)/m) - (m:ℝ)⁻¹ * log (m:ℝ)⁻¹ = _
  rw [log_div (by positivity) (by positivity),log_inv]
  ring

end PolymerFolding
