/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Jump
public import CompletePairingGraphMinimumLoopClassification.Rational
public import CompletePairingGraphMinimumLoopClassification.DNA
public import CompletePairingGraphMinimumLoopClassification.Simple
public import CompletePairingGraphMinimumLoopClassification.Upper
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Entropy formulas for rank one and the endpoint dichotomy -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- Positive-density existence, exact rates for the two rank-one classes,
and the endpoint bounds on both sides of the minimum-loop transition. -/
theorem endpoint_classification.{u} {α : Type u} [Fintype α]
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
      ∀ l : ℕ, 0 < l → Tendsto (G_fold R l) (𝓝[>] 0) (𝓝 (Real.log (pairingD R)))) := by
  obtain ⟨_,_,_,_,_,_,_,_,hf,hc,_,hr,hb,_⟩ := graph_classes hq R hsym hne
  refine ⟨fun l t ht => ⟨_,(limit_sup hne l ht).1⟩,
    fun hz l _ ht => complete_rate hne (hf.mpr hz) l ht,?_,?_⟩
  · intro h
    obtain ⟨S,hS,hp,hR⟩ := hc.mpr h
    obtain ⟨h1,h2,_,_,_,H⟩ := clique_rate hq R hsym hne S hS hp hR
    refine ⟨fun i j t ht => ((H i).1 t ht).trans ((H j).1 t ht).symm,
      S.card,h1,h2,?_⟩
    intro t ht
    rw [← mul_div_assoc 2 ((Fintype.card α:ℝ) - S.card) (S.card:ℝ)]
    exact (H 0).1 t ht
  · intro h
    have hg := hr.mpr h
    obtain ⟨g,ht,_,H⟩ := jump_criterion hq R hsym hne (hb hg)
    rw [ht.liminf_eq]
    exact ⟨H hg,fun l hl => positive_loop_limit hq hsym hne hl⟩

/-- Both DNA endpoints follow directly from the sparse encoding. -/
theorem dna_limits :
    Tendsto (G_fold R_WC 3) (𝓝[>] 0) (𝓝 (Real.log 4)) ∧
    Tendsto (G_fold R_wobble 3) (𝓝[>] 0) (𝓝 (Real.log 6)) := by
  have hw : ∀ x y, R_WC x y → R_WC y x := by unfold R_WC; grind
  have hb : ∀ x y, R_wobble x y → R_wobble y x := by unfold R_wobble R_WC; grind
  have e : ∃ x y, R_WC x y := ⟨0,1,Or.inl ⟨rfl,rfl⟩⟩
  have f : ∃ x y, R_wobble x y := ⟨0,1,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
  constructor
  · simpa [wc_data.2.1] using positive_loop_limit (by decide) hw e (show 0 < 3 by decide)
  · simpa [wobble_edges] using positive_loop_limit (by decide) hb f (show 0 < 3 by decide)

end PolymerFolding
