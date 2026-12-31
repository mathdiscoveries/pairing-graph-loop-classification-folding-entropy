/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Guards

/-! # Exponential growth of the two coupled chain counts -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] [Inhabited α] {R : α → α → Prop} [DecidableRel R]
  {B : ℕ} {x d : ℝ}

/-- A geometric subsolution of the two recurrences. -/
theorem chain_growth {A H : ℕ → ℝ} {D Y W : ℝ} (hD : 1 ≤ D) (hd : D ≤ d)
    (hb : 0 < B) (hw : 0 ≤ W) (hy : W ≤ Y)
    (a : ∀ m, 1 ≤ A m) (h : ∀ m, 0 ≤ H m)
    (u : ∀ m, A m * (Y-W) + H m * W ≤ A (m+B))
    (v : ∀ m, A m + H m * (D^9-1) ≤ H (m+9))
    (e : d^B ≤ Y - W * (d^9-D^9)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, c*d^m ≤ A m := by
  have hd' := hD.trans hd
  have hd0 : 0 < d := by linarith
  have hD0 : 0 < D := by linarith
  let c := (d^(B+18))⁻¹
  let g := 1 - (d^9-D^9)
  have hc : 0 < c := by unfold c; positivity
  have h9 := sub_nonneg.mpr (one_le_pow₀ (n := 9) hD)
  have s (m : ℕ) (hm : m ≤ B+18) : c*d^m ≤ 1 := by
    unfold c; rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact pow_le_pow_right₀ hd' hm
  refine ⟨c,hc,fun m => And.left (b := 9 ≤ m → c*d^m*g ≤ H m) ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    constructor
    · by_cases z : m ≤ B+18
      · exact (s _ z).trans (a _)
      have i := ih (m-B) (by omega)
      have p := add_le_add (mul_le_mul_of_nonneg_right i.1 (sub_nonneg.mpr hy))
        (mul_le_mul_of_nonneg_right (i.2 (by omega)) hw)
      have t := p.trans (u (m-B))
      rw [Nat.sub_add_cancel (by omega : B ≤ m)] at t
      apply le_trans _ t
      have r := mul_le_mul_of_nonneg_left e (show 0 ≤ c*d^(m-B) by positivity)
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : B ≤ m)] at r
      unfold g
      linarith
    · intro hm
      have t := v (m-9)
      rw [Nat.sub_add_cancel hm] at t
      by_cases z : m ≤ B+18
      · have hg : g ≤ 1 := sub_le_self _ (sub_nonneg.mpr (pow_le_pow_left₀ hD0.le hd _))
        exact (mul_le_of_le_one_right (by positivity) hg).trans
          ((s _ z).trans ((a _).trans ((le_add_of_nonneg_right (mul_nonneg (h _) h9)).trans t)))
      have i := ih (m-9) (by omega)
      apply le_trans _ ((add_le_add i.1
        (mul_le_mul_of_nonneg_right (i.2 (by omega)) h9)).trans t)
      have r := mul_nonneg (show 0 ≤ c*d^(m-9) by positivity) (sq_nonneg (d^9-D^9))
      rw [show c*d^m = c*d^(m-9)*d^9 by rw [mul_assoc,← pow_add,Nat.sub_add_cancel hm]]
      unfold g
      linarith

theorem growth_bound (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hx : 0 < x) (hb : 0 < B) (hd : (pairingD R : ℝ) ≤ d)
    (e : d^B ≤ pairMass x B (shortCuts R B) - charge R B x * (d^9-(pairingD R : ℝ)^9)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, c*d^m ≤ pairMass x m (chains R m) := by
  have hD : (1:ℝ) ≤ pairingD R := by exact_mod_cast (show 1 ≤ pairingD R from edges_pos hne)
  apply chain_growth hD hd hb (pairMass_nonneg hx _ _) _ _ (fun _ => pairMass_nonneg hx _ _)
    (chain_step_lower hs hx hb) (guard_lower hs hne hr hx) e
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  · intro m
    have sub : strands R m 0 ⊆ chains R m := by
      rintro ⟨u,v⟩ hv
      obtain ⟨p,l,r⟩ := strands_full hv
      exact mem_chains.mpr ⟨p,by simp [defect,l,r,two_mul]⟩
    apply le_trans _ (show pairMass x m (strands R m 0) ≤ pairMass x m (chains R m) from
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [straight_mass hx (Finset.Subset.refl _),straight_card,Nat.cast_pow]
    exact one_le_pow₀ hD

end PolymerFolding
