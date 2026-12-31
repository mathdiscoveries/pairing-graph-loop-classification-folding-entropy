/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Levels
public import CompletePairingGraphMinimumLoopClassification.Overlap

/-! # The intersection matrix as a truncated resolvent -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Shift

open Finset

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- Zero-one matrix of forbidden ordered pairs. -/
def N (R : α → α → Prop) [DecidableRel R] :=
  Matrix.of (fun _ _ : α => (1 : ℝ)) - adjacency R

theorem N_apply (R : α → α → Prop) [DecidableRel R] (x y : α) :
    N R x y = bit (¬ R x y) := by
  by_cases h : R x y <;> simp [N,adjacency,bit,h]

theorem J_zero (hs : ∀ i j, R i j → R j i) : J R 0 = N R := by
  ext x y
  have e (a b : α) : bit (left R 0 a b [] []) = bit (¬ R a b) := by
    simpa only [S,levels,sum_singleton] using S_zero R a b
  simp only [J,Matrix.of_apply,levels,sum_singleton,joint,e,N_apply]
  have f : R y x ↔ R x y := ⟨hs _ _,hs _ _⟩
  rw [f]
  by_cases p : R x y <;> simp [bit,p]

theorem matrix_step (hs : ∀ i j, R i j → R j i) (B : ℕ) :
    J R (B+1) = (pairingD R : ℝ)^(B+1) • N R + adjacency R * J R B * adjacency R := by
  ext x y
  rw [J_step hs,Matrix.add_apply,Matrix.smul_apply,N_apply,smul_eq_mul,mul_comm,
    Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [J_symm R B a b,bit_edge,bit_edge]
  ring

theorem truncated (hs : ∀ i j, R i j → R j i) (hne : ∃ a b, R a b) (B : ℕ) :
    let A := adjacency R
    let D : ℝ := pairingD R
    J R B = D^B • ∑ d ∈ range (B+1), (D^d)⁻¹ • (A^d * N R * A^d) := by
  intro A D
  have hD : D ≠ 0 := by have := edges_pos hne; unfold D; positivity
  induction B with
  | zero => simp [J_zero hs]
  | succ B ih =>
    rw [matrix_step hs B,ih]
    conv => rhs; rw [sum_range_succ',smul_add,add_comm]
    simp only [pow_zero,inv_one,one_smul,one_mul,mul_one]
    congr 1
    rw [Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,
      Finset.smul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul,
      show D^(B+1)*(D^(d+1))⁻¹ = D^B*(D^d)⁻¹ by rw [pow_succ,pow_succ D d]; field_simp]
    congr 1
    change A * (A^d * N R * A^d) * A = A^(d+1) * N R * A^(d+1)
    rw [pow_succ' A d]
    conv => rhs; arg 2; rw [← pow_succ',pow_succ]
    simp only [mul_assoc]

/-- Test the intersection matrix against an arbitrary weight, including
the nonedge matrix and the constant matrix. -/
theorem matrix_test (hs : ∀ i j, R i j → R j i) (hne : ∃ a b, R a b)
    (W : Matrix α α ℝ) (B : ℕ) :
    (∑ x, ∑ y, W x y * J R B x y) / (pairingD R : ℝ)^B =
      ∑ d ∈ range (B+1), (Wᵀ * adjacency R^d * N R * adjacency R^d).trace /
        (pairingD R : ℝ)^d := by
  have hD : 0 < (pairingD R : ℝ)^B := by have := edges_pos hne; positivity
  have e : (∑ x, ∑ y, W x y * J R B x y) = (Wᵀ * J R B).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    rw [sum_comm]
  rw [e,truncated hs hne B,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    mul_div_cancel_left₀ _ hD.ne',Finset.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,div_eq_inv_mul]
  simp only [mul_assoc]

end Shift
end PolymerFolding
