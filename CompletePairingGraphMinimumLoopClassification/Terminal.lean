/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Intersection

/-! # Bounding the terminal intersection uniformly in the block length -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Shift

open Finset

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem partial_trace (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) (W : Matrix α α ℝ) :
    ∃ C : ℝ, ∀ B : ℕ, |∑ d ∈ range (B+1),
      (Wᵀ * adjacency R^d * N R * adjacency R^d).trace / (pairingD R : ℝ)^d| ≤ C := by
  obtain ⟨E,f,he,ht,hf⟩ := eigenbasis_data hs hne hrank
  let r (i j : α) := f i * f j / (pairingD R : ℝ)
  have hpow (d : ℕ) : (Wᵀ * adjacency R ^ d * N R * adjacency R ^ d).trace /
      (pairingD R : ℝ) ^ d = ∑ i, ∑ j, (E W j i * E (N R) j i) * r j i ^ d := by
    rw [mul_assoc (Wᵀ * adjacency R ^ d), mul_assoc Wᵀ, ← mul_assoc (adjacency R ^ d),
      trace_basis E ht]
    simp only [Finset.sum_div, map_mul, map_pow, he, Matrix.diagonal_pow,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, r, div_pow, mul_pow]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have exchange (g : α → ℕ → ℝ) (B : ℕ) :
      (∑ d ∈ range (B+1), ∑ i, g i d) = ∑ i, ∑ d ∈ range (B+1), g i d := sum_comm
  simp_rw [hpow,exchange]
  apply sum_uniform
  intro i
  apply sum_uniform
  intro j
  have hr : |r j i| < 1 := by simpa only [Real.norm_eq_abs] using hf j i
  have hp : 0 < 1-r j i := by linarith [(abs_lt.mp hr).2]
  refine ⟨|E W j i * E (N R) j i| * (2/(1-r j i)),fun B => ?_⟩
  rw [← mul_sum,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,geom_sum_mul_neg]
  have h : |r j i^(B+1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hr.le
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem terminal_bound (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    ∃ C : ℝ, ∀ B : ℕ, |(∑ x, ∑ y, J R B x y) / (pairingD R : ℝ)^B| ≤ C := by
  let W := Matrix.of (fun _ _ : α => (1:ℝ))
  obtain ⟨C,h⟩ := partial_trace hs hne hrank W
  refine ⟨C, fun B => ?_⟩
  have g := h B
  rw [← matrix_test hs hne W B] at g
  simpa only [W,Matrix.of_apply,one_mul] using g

/-- The cost of both shifts at a mismatch, normalized by the perfect count. -/
def cost (R : α → α → Prop) [DecidableRel R] (B : ℕ) :=
  (∑ x, ∑ y, bit (¬ R x y) * J R B x y) / (pairingD R : ℝ)^B

theorem cost_bound (hs : ∀ i j, R i j → R j i) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    ∃ C : ℝ, ∀ B : ℕ, |(∑ c ∈ range (B+1), cost R c) - B*pairingS R| ≤ C := by
  have hN : (N R)ᵀ = N R := by
    unfold N
    rw [Matrix.transpose_sub,adj_symm hs]
    rfl
  have e (c) : cost R c = ∑ d ∈ range (c+1),
      (N R * adjacency R^d * N R * adjacency R^d).trace / (pairingD R : ℝ)^d := by
    have e := matrix_test hs hne (N R) c
    rw [hN] at e
    simpa only [cost,N_apply] using e
  simp_rw [e]
  exact overlap_error hs hne hrank

end Shift
end PolymerFolding
