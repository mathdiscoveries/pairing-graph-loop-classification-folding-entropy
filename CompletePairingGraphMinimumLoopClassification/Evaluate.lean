/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.LongUpper
public import CompletePairingGraphMinimumLoopClassification.Trials

/-! # Evaluating the upper estimate at a moving trial point -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem trial_upper (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) (V : ℝ) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, |V*√t| ≤ 1/2 ∧ ∀ l : ℕ, 3 ≤ l →
    G_fold R l t ≤ log (pairingD R) + t*log (4*pairingB R*exp 1/t) +
      reduced l (√(Fintype.card α/(4*pairingB R))) (√t) (cStemConst R) (V*√t) +
      K*t^((9:ℝ)/4) := by
  obtain ⟨K,hk,hK⟩ := long_upper hs hne hrank
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  let b := pairingB R
  have hb0 : 0 < b := hb
  refine ⟨K*(2/(4*b))^((9:ℝ)/4),?_⟩
  let x := fun t : ℝ => t/(4*b)*(1+V*√t)
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv : Tendsto (fun t : ℝ => V*√t) (𝓝[>] 0) (𝓝 0) := by
    simpa using id0.sqrt.const_mul V
  have hv' : ∀ᶠ t : ℝ in 𝓝[>] 0, |V*√t| ≤ 1/2 := by
    exact hv.abs.eventually (ge_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))
  have hp : Tendsto x (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [x] using (id0.div_const (4*b)).mul (hv.const_add 1)
    · filter_upwards [hv',self_mem_nhdsWithin] with t he ht
      change 0 < t at ht
      exact mul_pos (div_pos ht (by positivity)) (by linarith [(abs_le.mp he).1])
  filter_upwards [hv',self_mem_nhdsWithin,hp.eventually hK] with t he ht hg
  change 0 < t at ht
  refine ⟨he,fun l hl => ?_⟩
  have hv0 : 0 < 1+V*√t := by linarith [(abs_le.mp he).1]
  have eq := rescale l (by positivity : 0 < (Fintype.card α : ℝ)) hb
    (sqrt_pos_of_pos ht) hv0 (kappa R)
  dsimp only at eq
  rw [sq_sqrt ht.le] at eq
  have h := hg l hl t ht
  rw [show x t = t/(4*pairingB R)*(1+V*√t) from rfl,eq] at h
  have hxl : x t ≤ 2/(4*b)*t := by
    unfold x
    exact (mul_le_mul_of_nonneg_left (show 1+V*√t ≤ 2 by linarith [(abs_le.mp he).2])
      (by positivity : 0 ≤ t/(4*b))).trans_eq (by ring)
  have hl' := mul_le_mul_of_nonneg_left (rpow_le_rpow
    (show 0 ≤ x t from (mul_pos (div_pos ht (by positivity)) hv0).le) hxl
    (show (0:ℝ) ≤ 9/4 by norm_num)) hk
  rw [mul_rpow (by positivity) ht.le] at hl'
  unfold cStemConst
  dsimp only [x,b] at hl' ⊢
  linarith

theorem fifth_error {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (√t)^5 ≤ t^((9:ℝ)/4) := by
  rw [← rpow_natCast,← rpow_div_two_eq_sqrt _ ht.le]
  exact rpow_le_rpow_of_exponent_ge ht hu (by norm_num)

end PolymerFolding
