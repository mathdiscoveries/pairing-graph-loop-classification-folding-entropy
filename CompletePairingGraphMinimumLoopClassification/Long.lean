/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Tilt
public import CompletePairingGraphMinimumLoopClassification.StemPressure
public import CompletePairingGraphMinimumLoopClassification.Sharp

/-! # The two-sided expansion for loops of length at least five -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {l : ℕ}

/-- All loops of length at least two admit the stem contribution. -/
theorem stem_lower (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) (hl : 2 ≤ l) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
    log (pairingD R) + t*log (4*pairingB R*exp 1/t) + cStemConst R*t^2 ≤
      G_fold R l t + K*t^(9/4:ℝ) := by
  obtain ⟨x,hx,h⟩ := vanishing_weight hq hs hne hb (by omega : 0 < l)
  obtain ⟨C,hc,hC⟩ := stem_pressure hs hne hr hb
  obtain ⟨M,hm,hM⟩ := weight_scale hne hb hl
  let b := 4*pairingB R
  have hb' : 0 < b := by unfold b; positivity
  let Z := |kappa R| *(M+1/b)/b
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz := (h0.const_mul Z).eventually (gt_mem_nhds (show Z*0 < 1/2 by norm_num))
  refine ⟨C*M^(9/4:ℝ) + 2*Z^2,?_⟩
  filter_upwards [hx.eventually hC,hz,self_mem_nhdsWithin,
    h0.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t p z ht hu
  change 0 < t at ht
  change t < 1/2 at hu
  obtain ⟨htx,_,g,hf⟩ := h t ht
  have f := p l _ hf
  have a := hM t _ ht hu htx (g (2*t) (by positivity))
  have s : |kappa R*(x t+t/b)/b| ≤ Z*t := by
    rw [abs_div,abs_mul,abs_of_pos hb',abs_of_pos (show 0 < x t + t/b by positivity)]
    calc
      _ ≤ |kappa R| *(M*t+t/b)/b := by gcongr
      _ = _ := by unfold Z;ring
  have r := tilt_lower ht htx hb' s (le_of_lt z)
  have u := mul_le_mul_of_nonneg_left (rpow_le_rpow htx.le a (by norm_num : (0:ℝ) ≤ 9/4)) hc
  rw [mul_rpow hm.le ht.le] at u
  have e : t^3 ≤ t^(9/4:ℝ) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge ht (by linarith) (by norm_num)
  rw [show cStemConst R = kappa R/b^2 by unfold cStemConst b;ring]
  unfold b at r ⊢
  linarith [mul_le_mul_of_nonneg_left e (sq_nonneg Z)]

/-- A stronger remainder without logarithms for every fixed long loop. -/
theorem long_expansion (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) (hl : 5 ≤ l) :
    (fun t => G_fold R l t - (log (pairingD R) +
        t * log (4 * pairingB R * exp 1 / t) + cStemConst R * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (9 / 4 : ℝ)) := by
  obtain ⟨K,hK⟩ := stem_lower hq hs hne hr hb (by omega : 2 ≤ l)
  obtain ⟨J,hJ⟩ := loop_long_upper hs hne hr hb
  apply IsBigO.of_bound (max K J)
  filter_upwards [hK,hJ,self_mem_nhdsWithin] with t g f ht
  change 0 < t at ht
  have y : 0 ≤ t^(9/4:ℝ) := by positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg y,abs_le]
  constructor <;> linarith [f l hl,mul_le_mul_of_nonneg_right (le_max_left K J) y,
    mul_le_mul_of_nonneg_right (le_max_right K J) y]

theorem loop_long (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) (hl : 5 ≤ l) :
    (fun t => G_fold R l t - (log (pairingD R) +
        t * log (4 * pairingB R * exp 1 / t) + cStemConst R * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (9 / 4 : ℝ) * log (1 / t) ^ 3) := by
  apply (long_expansion hq hs hne hr hb hl).trans
  apply IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/exp 1 by positivity))] with t ht hu
  change 0 < t at ht
  have h : 1 ≤ log (1/t) := (le_log_iff_exp_le (by positivity)).mpr
    ((le_div_iff₀ ht).mpr ((lt_div_iff₀' (exp_pos _)).mp hu).le)
  rw [one_mul,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_pow₀ h).trans
    ((le_abs_self _).trans (by rw [Real.norm_eq_abs])))

end PolymerFolding
