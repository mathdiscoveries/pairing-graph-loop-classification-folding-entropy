/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Rate
public import CompletePairingGraphMinimumLoopClassification.Resolvent

/-! # Four-letter words and strictness of the trace bound -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- A rank gap gives strict inequality termwise on every nonzero eigenspace. -/
theorem fourth_trace (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) : (adjacency R ^ 4).trace < (pairingD R:ℝ)^2 := by
  let h := hermitian_adj hs
  let f := h.eigenvalues
  let D : ℝ := pairingD R
  have hD : 0 < D := by unfold D; exact_mod_cast edges_pos hne
  have he : ∑ i, f i ^ 2 = D := by
    rw [← trace_powers h]
    simp [Matrix.trace, adj_diag hs, D, pairingD]
  have hf (i : α) : f i ^ 2 < D := by
    obtain ⟨_,hle,_,heq⟩ := spectral_test hs hne
    apply lt_of_le_of_lt _ (lt_of_le_of_ne hle (mt heq.mpr (by omega)))
    unfold spectralRadiusSq
    rw [h.spectrum_real_eq_range_eigenvalues]
    exact le_csSup (((Set.finite_range _).image _).bddAbove) ⟨_,⟨i,rfl⟩,rfl⟩
  have hn : ∃ i, f i ≠ 0 := by
    by_contra! hc
    simp [hc] at he
    exact hD.ne he
  obtain ⟨i,hi⟩ := hn
  rw [trace_powers h]
  calc
    _ < ∑ j, f j ^ 2 * D := by
      apply Finset.sum_lt_sum
      · intro j _
        change f j ^ 4 ≤ _
        rw [show f j ^ 4 = f j ^ 2 * f j ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (hf j).le (sq_nonneg _)
      · refine ⟨i,Finset.mem_univ _,?_⟩
        change f i ^ 4 < _
        rw [show f i ^ 4 = f i ^ 2 * f i ^ 2 by ring]
        exact mul_lt_mul_of_pos_left (hf i) (sq_pos_of_ne_zero hi)
    _ = _ := by rw [← Finset.sum_mul, he, sq]

theorem four_count (hs : ∀ x y, R x y → R y x) :
    2*(pairingD R:ℝ)^2 - (adjacency R ^ 4).trace ≤ (N_fold R 0 2 0:ℝ) := by
  let A := adjacency R
  let P (a : α × α × α × α) :=
    (R a.1 a.2.1 ∧ R a.2.2.1 a.2.2.2) ∨ (R a.1 a.2.2.2 ∧ R a.2.1 a.2.2.1)
  let w (a : α × α × α × α) := ![a.1,a.2.1,a.2.2.1,a.2.2.2]
  have hw (a : α × α × α × α) (ha : P a) : ∃ M, IsFold R 0 (w a) M ∧ M.card = 2 := by
    rcases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · refine ⟨{(0,1),(2,3)},⟨?_,by decide⟩,by decide⟩
      simp [w,h₁,h₂]
    · refine ⟨{(0,3),(1,2)},⟨?_,by decide⟩,by decide⟩
      simp [w,h₁,h₂]
  let F (a : Subtype P) : Accepted R 0 2 4 := ⟨w a.val,hw _ a.property⟩
  have hi : Function.Injective F := by
    intro a b e
    have eq : w a.val = w b.val := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext (congrFun eq 0)
      (Prod.ext (congrFun eq 1) (Prod.ext (congrFun eq 2) (congrFun eq 3))))
  have hc : Nat.card (Subtype P) ≤ N_fold R 0 2 0 := Nat.card_le_card_of_injective F hi
  apply le_trans _ (Nat.cast_le.mpr hc : (Nat.card (Subtype P):ℝ) ≤ _)
  have e : ∑ i, ∑ j, A i j = (pairingD R:ℝ) := by
    unfold pairingD degree
    push_cast
    simp [A,adjacency]
  have h₁ : (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l) = (pairingD R:ℝ)^2 := by
    simp_rw [← Finset.mul_sum]
    rw [e]
    simp_rw [← Finset.sum_mul]
    rw [e,sq]
  have h₂ : (∑ i, ∑ j, ∑ k, ∑ l, A i l * A j k) = (pairingD R:ℝ)^2 := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [e,← Finset.sum_mul,e,sq]
  have h₃ : (∑ i, ∑ j, ∑ k, ∑ l, A i l * A l k * A k j * A j i) =
      (adjacency R ^ 4).trace := by
    change _ = (A ^ 4).trace
    rw [show A ^ 4 = A * A * A * A by rw [show (4:ℕ)=2+1+1 by decide,pow_succ,pow_succ,sq]]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply, Finset.sum_mul]
  have ht (x y : α) : A x y = A y x := congrArg
    (fun M : Matrix α α ℝ => M y x) (adj_symm hs)
  rw [two_mul]
  nth_rw 1 [← h₁]
  rw [← h₂, ← h₃,Nat.card_eq_fintype_card,Fintype.card_subtype,
    ← Finset.sum_boole]
  simp only [Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [ht l k,ht k j,ht j i]
  by_cases h1 : R i j <;> by_cases h2 : R k l <;> by_cases h3 : R i l <;>
    by_cases h4 : R j k <;> norm_num [P,A,adjacency,h1,h2,h3,h4]

end PolymerFolding
