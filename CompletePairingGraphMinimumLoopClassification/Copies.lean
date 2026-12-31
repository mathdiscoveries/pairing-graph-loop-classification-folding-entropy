/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Algebra
public import Mathlib.Data.Fintype.Prod

/-! # Counting labelled copies in the degree sums and resolvent -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] (R : α → α → Prop) [DecidableRel R] (r : ℕ)

theorem copy_degree (x : α × Fin r) :
    degree (blowUp R r) x = r * degree R x.1 := by
  unfold degree
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : R x.1 y <;> simp [blowUp, hx]

theorem copy_edges : pairingD (blowUp R r) = r ^ 2 * pairingD R := by
  simp [pairingD, Fintype.sum_prod_type, copy_degree, Finset.mul_sum, sq, mul_assoc]

theorem copy_moments (hr : 1 ≤ r) :
    pairingB (blowUp R r) = r * pairingB R ∧
    g₂ (blowUp R r) = (r : ℝ)^2 * g₂ R ∧
    r₂ (blowUp R r) = (r : ℝ)^2 * r₂ R := by
  have h : (r : ℝ) ≠ 0 := by positivity
  have hsum (v : α × Fin r) :
      (∑ x, if blowUp R r x v then (0 : ℝ) else (degree (blowUp R r) x : ℝ)) =
      (r : ℝ)^2 * ∑ x, if R x v.1 then 0 else (degree R x : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : R x v.1 <;> simp [copy_degree, blowUp, hx, sq, mul_assoc]
  unfold pairingB g₂ r₂
  simp_rw [hsum]
  let g (y : α) := ∑ x, if R x y then (0 : ℝ) else (degree R x : ℝ)
  change _ ∧ _ ∧ (∑ v : α × Fin r, ((Fintype.card (α × Fin r) : ℝ) - degree (blowUp R r) v) *
    ((r : ℝ)^2 * g v.1)) / pairingD (blowUp R r) = (r : ℝ)^2 * ((∑ v, ((Fintype.card α : ℝ) - degree R v) * g v) / pairingD R)
  simp only [copy_edges, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type,
    copy_degree, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [div_eq_mul_inv, mul_inv_rev, Finset.sum_mul, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro x _ <;> field_simp <;> ring

/-- Lift a matrix to a block matrix constant on each pair of fibres. -/
def copyMatrix (X : Matrix α α ℝ) : Matrix (α × Fin r) (α × Fin r) ℝ :=
  X.submatrix Prod.fst Prod.fst

theorem copy_mul (X Y : Matrix α α ℝ) :
    copyMatrix r X * copyMatrix r Y = (r : ℝ) • copyMatrix r (X * Y) := by
  ext i j
  simp [copyMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]

omit [Fintype α] in
theorem copy_adj : adjacency (blowUp R r) = copyMatrix r (adjacency R) := by
  ext i j
  by_cases hx : R i.1 j.1 <;> simp [adjacency, blowUp, copyMatrix,hx]

theorem copy_resolvent (hs : ∀ i j, R i j → R j i) (hr : 1 ≤ r)
    (Y : Matrix α α ℝ)
    (hy : Y - (pairingD R : ℝ)⁻¹ • (adjacency R * Y * adjacency R) =
      Matrix.of (fun _ _ : α => (1 : ℝ)) - adjacency R) :
    pairingS (blowUp R r) = (r : ℝ)^2 * pairingS R := by
  have h : (r : ℝ) ≠ 0 := by positivity
  let N := Matrix.of (fun _ _ : α => (1 : ℝ)) - adjacency R
  have hn : Matrix.of (fun _ _ : α × Fin r => (1 : ℝ)) - adjacency (blowUp R r) =
      copyMatrix r N := by rw [copy_adj]; rfl
  have he : copyMatrix r Y - (pairingD (blowUp R r) : ℝ)⁻¹ •
      (adjacency (blowUp R r) * copyMatrix r Y * adjacency (blowUp R r)) =
      Matrix.of (fun _ _ : α × Fin r => (1 : ℝ)) - adjacency (blowUp R r) := by
    rw [hn, copy_adj, copy_mul, Matrix.smul_mul, copy_mul, copy_edges, Nat.cast_mul,
      Nat.cast_pow, smul_smul, smul_smul, mul_assoc, show ((r : ℝ)^2 * pairingD R)⁻¹ * (r * (r : ℝ)) =
        (pairingD R : ℝ)⁻¹ by rw [mul_inv_rev, mul_assoc, ← sq, inv_mul_cancel₀ (pow_ne_zero _ h), mul_one]]
    exact congrArg (copyMatrix r) hy
  rw [evalS (R := blowUp R r) (fun i j => hs i.1 j.1) _ he, evalS hs _ hy, hn,
    show (copyMatrix r Y)ᵀ = copyMatrix r Yᵀ from rfl, copy_mul, Matrix.trace_smul]
  change (r : ℝ) * (copyMatrix r (Yᵀ * N)).trace = (r : ℝ)^2 * (Yᵀ * N).trace
  simp [Matrix.trace, copyMatrix, Fintype.sum_prod_type, Finset.mul_sum, sq, mul_assoc]

end PolymerFolding
