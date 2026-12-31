/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Four
public import CompletePairingGraphMinimumLoopClassification.Clique

/-! # The zero-loop jump -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

theorem jump_bound {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
    (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    {g : ℝ} (hg : Tendsto (G_fold R 0) (𝓝[>] 0) (𝓝 g))
    (hr : 2 ≤ (adjacency R).rank) :
    1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace) ≤ g ∧
    Real.log (pairingD R) <
      1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace) := by
  haveI : Nonempty α := ⟨hne.choose⟩
  have hd : 0 < (pairingD R : ℝ) := by exact_mod_cast edges_pos hne
  have hf : (pairingD R:ℝ)^2 < 2*(pairingD R:ℝ)^2 - (adjacency R ^ 4).trace := by
    linarith [fourth_trace hs hne hr]
  constructor
  · apply ge_of_tendsto hg
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [(limit_sup hne 0 ht').2.1]
    refine le_trans ?_ (le_csSup ?_ ⟨2,?_,rfl⟩)
    · push_cast
      rw [one_div]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.log_le_log ((pow_pos hd 2).trans hf)
      exact (four_count hs).trans (Nat.cast_le.mpr (count_mono R 0 2 (Nat.zero_le _)))
    · refine ⟨(2+t)*Real.log (Fintype.card α),?_⟩
      rintro _ ⟨n,hn,rfl⟩
      exact (rate_bounds hne 0 ht' n hn).2
    · norm_num [Set.mem_Ici]
  · have h := Real.log_lt_log (pow_pos hd 2) hf
    rw [Real.log_pow] at h
    push_cast at h
    linarith

/-- Part 3.1. The zero-loop jump criterion for b positive and the explicit
trace bound on the actual right limit in Class III. -/
theorem jump_criterion.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (hb : 0 < pairingB R) :
    ∃ g : ℝ, Tendsto (G_fold R 0) (𝓝[>] 0) (𝓝 g) ∧
      (Real.log (pairingD R) < g ↔ 2 ≤ (adjacency R).rank) ∧
      (2 ≤ (adjacency R).rank →
        1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace) ≤ g ∧
        Real.log (pairingD R) <
          1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace)) := by
  obtain ⟨g,_,hg⟩ := (rate_properties hq R hsym hne 0).2.2.2.2.2
  have H := jump_bound hsym hne hg
  refine ⟨g,hg,⟨?_,fun hr => (H hr).2.trans_le (H hr).1⟩,H⟩
  intro h
  obtain ⟨_,_,_,_,hc,_,_,_,hf,_⟩ := graph_classes hq R hsym hne
  rcases hc with full|⟨S,hS,hp,hR⟩|hr
  · exact (hb.ne' (hf.mp full)).elim
  · have ht := ((clique_rate hq R hsym hne S hS hp hR).2.2.2.2.2 0).2.1
    exact (h.ne' (tendsto_nhds_unique hg ht)).elim
  · exact hr

end PolymerFolding
