/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Main
public import CompletePairingGraphMinimumLoopClassification.Short
public import CompletePairingGraphMinimumLoopClassification.Quartic
public import CompletePairingGraphMinimumLoopClassification.Cubic
public import CompletePairingGraphMinimumLoopClassification.Long

/-! # Classification by pairing graph and minimum loop length -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

theorem expansion_of_bounds {f g : ℝ → ℝ}
    (lo : ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≤ f t+K*t^(9/4:ℝ))
    (hi : ∃ J : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, f t ≤ g t+J*t^(9/4:ℝ)) :
    (fun t => f t-g t) =O[𝓝[>] (0:ℝ)] (fun t => t^(9/4:ℝ)*Real.log (1/t)^3) := by
  have e : (fun t => f t-g t) =O[𝓝[>] (0:ℝ)] (fun t => t^(9/4:ℝ)) := by
      obtain ⟨K,hK⟩ := lo
      obtain ⟨J,hJ⟩ := hi
      apply IsBigO.of_bound (max K J)
      filter_upwards [hK,hJ,self_mem_nhdsWithin] with t a b ht
      change 0 < t at ht
      have y : 0 ≤ t^(9/4:ℝ) := by positivity
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg y,abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_right (le_max_left K J) y,
        mul_le_mul_of_nonneg_right (le_max_right K J) y]
  apply e.trans
  apply IsBigO.of_bound 1
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))]
    with t ht
  have h : 1 ≤ Real.log (1/t) := by rw [one_div,Real.log_inv];linarith
  rw [one_mul,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_pow₀ h).trans
    ((le_abs_self _).trans (by rw [Real.norm_eq_abs])))

/-- Existence and the three spectral alternatives, with the six minimum-loop
regimes and the two DNA stem coefficients. -/
theorem dna_folding_entropy_rate_loop_trichotomy.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) :
    (∀ l : ℕ, ∀ t : ℝ, 0 < t → ∃ g : ℝ,
      Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊)) atTop (𝓝 g)) ∧
    (pairingB R = 0 → ∀ l, ∀ t : ℝ, 0 < t → G_fold R l t = (2 + t) * Real.log (Fintype.card α)) ∧
    (0 < pairingB R ∧ spectralRadiusSq R = pairingD R →
      (∀ l₁ l₂, ∀ t : ℝ, 0 < t → G_fold R l₁ t = G_fold R l₂ t) ∧
      ∃ k : ℕ, 1 ≤ k ∧ k < Fintype.card α ∧ ∀ t : ℝ, 0 < t → G_fold R 0 t =
        if t < 2 * (((Fintype.card α : ℝ) - k) / k) then
          2 * Real.log k + t * Real.log ((Fintype.card α : ℝ) - k) +
            (2 + t) * Real.log (2 + t) - 2 * Real.log 2 - t * Real.log t
        else (2 + t) * Real.log (Fintype.card α)) ∧
    (0 < spectralRadiusSq R ∧ spectralRadiusSq R < pairingD R →
      (liminf (G_fold R 0) (𝓝[>] (0 : ℝ)) ≥
        1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace) ∧
        1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace) >
          Real.log (pairingD R)) ∧
      (fun t => G_fold R 1 t - (Real.log (pairingD R) +
        2 * t * Real.log (Real.sqrt (Fintype.card α) * Real.exp 1 / t)))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
      (fun t => G_fold R 2 t - (Real.log (pairingD R) +
        t * Real.log ((4 * pairingB R + 2 * Fintype.card α) * Real.exp 1 / t)))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
      (fun t => G_fold R 3 t - (Real.log (pairingD R) +
        t * Real.log (4 * pairingB R * Real.exp 1 / t) +
        2 * (Fintype.card α / (4 * pairingB R)) ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) +
        c3Const R * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (9 / 4 : ℝ) * Real.log (1 / t) ^ 3) ∧
      (fun t => G_fold R 4 t - (Real.log (pairingD R) +
        t * Real.log (4 * pairingB R * Real.exp 1 / t) + c4Const R * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (9 / 4 : ℝ) * Real.log (1 / t) ^ 3) ∧
      (∀ l ≥ 5, (fun t => G_fold R l t - (Real.log (pairingD R) +
        t * Real.log (4 * pairingB R * Real.exp 1 / t) + cStemConst R * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (9 / 4 : ℝ) * Real.log (1 / t) ^ 3)) ∧
      cStemConst R_WC = 1 / 18 ∧ cStemConst R_wobble = -920 / 6517) := by
  obtain ⟨a,b,c,d⟩ := endpoint_classification hq R hsym hne
  refine ⟨a,b,c,fun h => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hr,hb,_⟩ := graph_classes hq R hsym hne
  have r := hr.mpr h
  have p := hb r
  refine ⟨(d h).1,loop_one hq hsym hne r p,loop_two hq hsym hne r p,?_,?_,
    fun _ hl => loop_long hq hsym hne r p hl,wc_data.2.2.2.2.2,wobble_data.2.2.2.2.2⟩
  · apply expansion_of_bounds
    · exact three_lower hq hsym hne r p
    · exact loop_three_upper hsym hne r p
  · apply expansion_of_bounds
    · exact four_lower hq hsym hne r p
    · exact loop_four_upper hsym hne r p

set_option maxHeartbeats 1000000 in
/-- Part 4.4. Counts, bulge parameters, coefficients, loop-three endpoints
and the small-gap expansions for loops one and two in both DNA models. -/
theorem dna_specializations :
    adjacency R_WC ^ 2 = 1 ∧ pairingD R_WC = 4 ∧ pairingB R_WC = 3 / 2 ∧
    c3Const R_WC = -23 / 18 ∧ c4Const R_WC = 17 / 18 ∧ cStemConst R_WC = 1 / 18 ∧
    Tendsto (G_fold R_WC 3) (𝓝[>] 0) (𝓝 (Real.log 4)) ∧
    (fun t => G_fold R_WC 1 t - (Real.log 4 + 2 * t * Real.log (2 * Real.exp 1 / t)))
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
    (fun t => G_fold R_WC 2 t - (Real.log 4 + t * Real.log (14 * Real.exp 1 / t)))
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
    (adjacency R_wobble).rank = 4 ∧ pairingD R_wobble = 6 ∧ pairingB R_wobble = 7 / 6 ∧
    c3Const R_wobble = -19388 / 6517 ∧ c4Const R_wobble = 8656 / 6517 ∧
    cStemConst R_wobble = -920 / 6517 ∧
    Tendsto (G_fold R_wobble 3) (𝓝[>] 0) (𝓝 (Real.log 6)) ∧
    (fun t => G_fold R_wobble 1 t - (Real.log 6 + 2 * t * Real.log (2 * Real.exp 1 / t)))
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
    (fun t => G_fold R_wobble 2 t - (Real.log 6 + t * Real.log (38 / 3 * Real.exp 1 / t)))
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) := by
  obtain ⟨w,d,b,c,i,j⟩ := wc_data
  obtain ⟨r,d',b',c',i',j'⟩ := wobble_data
  have hw : ∀ x y, R_WC x y → R_WC y x := by unfold R_WC; grind
  have hv : ∀ x y, R_wobble x y → R_wobble y x := by unfold R_wobble R_WC; grind
  have e : ∃ x y, R_WC x y := ⟨0,1,Or.inl ⟨rfl,rfl⟩⟩
  have f : ∃ x y, R_wobble x y := ⟨0,1,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
  have a : 2 ≤ (adjacency R_WC).rank := by
    have hall : ∀ d : DecidableEq (Fin 4), letI := d; adjacency R_WC ^ 2 = 1 := by
      intro d
      rw [Subsingleton.elim d (instDecidableEqFin 4)]
      exact w
    rw [(involutive_coefficients (α := Fin 4) (by decide) R_WC hw e
      (hall (fun a b => Classical.propDecidable (a = b)))).1];decide
  have a' : 2 ≤ (adjacency R_wobble).rank := by rw [r];decide
  have p : 0 < pairingB R_WC := by rw [b];norm_num
  have p' : 0 < pairingB R_wobble := by rw [b'];norm_num
  have z : Real.sqrt 4 = 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num),Real.sqrt_nonneg 4]
  refine ⟨w,d,b,c,i,j,dna_limits.1,?_,?_,r,d',b',c',i',j',dna_limits.2,?_,?_⟩
  · simpa [d,z] using loop_one (by decide) hw e a p
  · have v := loop_two (by decide) hw e a p
    norm_num [d,b] at v ⊢
    exact v
  · simpa [d',z] using loop_one (by decide) hv f a' p'
  · have v := loop_two (by decide) hv f a' p'
    norm_num [d',b'] at v ⊢
    exact v

end PolymerFolding
