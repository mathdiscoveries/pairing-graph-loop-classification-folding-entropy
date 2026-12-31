/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.ShortTilt
public import CompletePairingGraphMinimumLoopClassification.ShortPressure
public import CompletePairingGraphMinimumLoopClassification.Vanish
public import CompletePairingGraphMinimumLoopClassification.Upper
public import CompletePairingGraphMinimumLoopClassification.FiniteUpper

/-! # The two short-loop expansions -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem loop_one (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    (fun t => G_fold R 1 t - (log (pairingD R) +
      2*t*log (√(Fintype.card α)*exp 1/t))) =O[𝓝[>] (0:ℝ)] (fun t => t^2*log (1/t)) := by
  obtain ⟨J,hj,p⟩ := short_pressure hq hs hne hr hb
  obtain ⟨x,hx,h⟩ := vanishing_weight hq hs hne hb (by decide : 0 < 1)
  have hq' : 2 ≤ (Fintype.card α:ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (Fintype.card α:ℝ) := by linarith
  have hy : Tendsto (fun t => √(x t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_iff.mp hx).1.sqrt
    · filter_upwards [self_mem_nhdsWithin] with t ht using sqrt_pos_of_pos (h t ht).1
  refine short_law (K := 2) (by positivity) (by norm_num) (show 0 ≤ 2*J by positivity) hy ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using loop_one_upper hne (by decide) ht
  filter_upwards [self_mem_nhdsWithin,hx.eventually p] with t ht g
  obtain ⟨a,b,_,cap⟩ := h t ht
  have u : x t ≤ √(x t) := by nlinarith [sq_sqrt a.le,sqrt_nonneg (x t)]
  have v : √(Fintype.card α) ≤ (Fintype.card α:ℝ) := by nlinarith [sq_sqrt hq0.le]
  have e := g 1 le_rfl (by decide) _ u (by
    rw [pow_one,sqrt_mul hq0.le];exact mul_le_mul_of_nonneg_right v (sqrt_nonneg _)) _ cap
  rw [pow_one,sqrt_mul hq0.le,one_div,log_inv] at e
  rw [one_div,log_inv,log_sqrt a.le]
  linarith [mul_pos hb a]

theorem loop_two (hq : 2 ≤ Fintype.card α) (hs : ∀ i j, R i j → R j i)
    (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) :
    (fun t => G_fold R 2 t - (log (pairingD R) +
      t*log ((4*pairingB R+2*Fintype.card α)*exp 1/t))) =O[𝓝[>] (0:ℝ)]
        (fun t => t^2*log (1/t)) := by
  obtain ⟨J,hj,p⟩ := short_pressure hq hs hne hr hb
  obtain ⟨x,hx,h⟩ := vanishing_weight hq hs hne hb (by decide : 0 < 2)
  obtain ⟨K,hk⟩ := loop_two_upper hs hne hr hb
  have h' : ∀ᶠ t : ℝ in 𝓝[>] 0,
      log (pairingD R)+1*(4*pairingB R+2*Fintype.card α)*x t ≤
        G_fold R 2 t+1*t*log (x t)+J*(x t)^2*log (1/x t) := by
    filter_upwards [self_mem_nhdsWithin,hx.eventually p] with t ht g
    obtain ⟨a,_,_,cap⟩ := h t ht
    have e := g 2 (by decide) (by decide) _ le_rfl (by rw [sq_sqrt (by positivity)]) _ cap
    rw [sq_sqrt (by positivity)] at e
    linarith
  simpa only [one_mul] using short_law (d := log (pairingD R)) (c := 4*pairingB R+2*Fintype.card α) (f := G_fold R 2) (K := K) (by positivity)
    zero_lt_one hj hx (by simpa only [one_mul] using hk) h'

end PolymerFolding
