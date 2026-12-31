/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Definitions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Adjacency identities and evaluation of the Frobenius resolvent -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

omit [Fintype α] in
theorem adj_symm (hs : ∀ x y, R x y → R y x) : (adjacency R)ᵀ = adjacency R := by
  ext x y
  simp [adjacency, show R y x ↔ R x y from ⟨hs y x, hs x y⟩]

theorem adj_diag (hs : ∀ x y, R x y → R y x) (x : α) :
    (adjacency R ^ 2) x x = degree R x := by
  rw [sq, ← adj_symm hs, Matrix.mul_apply]
  unfold degree
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : R x y
  · simp [adjacency, h, hs x y h]
  · simp [adjacency, h]

theorem resolvent_symm (hs : ∀ x y, R x y → R y x) (X Y : Matrix α α ℝ) :
    let A := adjacency R
    let L := fun Z => Z - (pairingD R : ℝ)⁻¹ • (A * Z * A)
    Matrix.trace (Xᵀ * L Y) = Matrix.trace ((L X)ᵀ * Y) := by
  dsimp
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, adj_symm hs,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (adjacency R)]
  simp only [Matrix.mul_assoc]

/-- A single preimage suffices to evaluate S by moving the operator across the trace. -/
theorem evalS (hs : ∀ x y, R x y → R y x) (Y : Matrix α α ℝ)
    (hy : Y - (pairingD R : ℝ)⁻¹ • (adjacency R * Y * adjacency R) =
      Matrix.of (fun _ _ : α => (1 : ℝ)) - adjacency R) :
    pairingS R = Matrix.trace (Yᵀ * (Matrix.of (fun _ _ : α => (1 : ℝ)) - adjacency R)) := by
  let N := Matrix.of (fun _ _ : α => (1 : ℝ)) - adjacency R
  let L := fun X => X - (pairingD R : ℝ)⁻¹ • (adjacency R * X * adjacency R)
  have h : L (Function.invFun L N) = N := Function.invFun_eq ⟨Y, hy⟩
  have e : Matrix.trace (Yᵀ * L (Function.invFun L N)) =
      Matrix.trace ((L Y)ᵀ * Function.invFun L N) := resolvent_symm hs _ _
  rw [h, show L Y = N from hy] at e
  exact e.symm

theorem full_rank_of_inverse {A B : Matrix α α ℝ} (h : A * B = 1) :
    A.rank = Fintype.card α := by
  have hr := Matrix.rank_mul_le_left A B
  rw [h, Matrix.rank_one] at hr
  exact le_antisymm A.rank_le_card_width hr

theorem regular_data (hs : ∀ x y, R x y → R y x) (d : ℕ)
    (hd : ∀ x, degree R x = d) (hp : 0 < Fintype.card α * d) :
    let q : ℝ := Fintype.card α
    let J := Matrix.of (fun _ _ : α => (1 : ℝ))
    pairingD R = Fintype.card α * d ∧ pairingB R = (q - d) / 2 ∧
    g₂ R = (q - d) ^ 2 ∧ r₂ R = (q - d) ^ 2 ∧
    adjacency R * J = (d : ℝ) • J ∧ J * adjacency R = (d : ℝ) • J := by
  have hD : pairingD R = Fintype.card α * d := by simp [pairingD, hd]
  have he : 0 < (Fintype.card α : ℝ) * d := by exact_mod_cast hp
  have hv (v : α) : (∑ x, if R x v then 0 else (degree R x : ℝ)) =
      (Fintype.card α - (d : ℝ)) * d := by
    have key : (∑ x, if R x v then (1 : ℝ) else 0) = d := by
      rw [← hd v, degree]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      simp only [show R x v ↔ R v x from ⟨hs x v, hs v x⟩]
    rw [sub_mul, ← show (∑ _ : α, (d : ℝ)) = (Fintype.card α : ℝ) * d by simp,
      ← congrArg (fun z : ℝ => z * d) key, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : R x v <;> simp [h, hd]
  dsimp
  have hm : adjacency R * Matrix.of (fun _ _ : α => (1 : ℝ)) =
      (d : ℝ) • Matrix.of (fun _ _ : α => (1 : ℝ)) := by
    ext i j
    simp [Matrix.mul_apply, adjacency]
    rw [← hd i, degree]
    simp
  have hc : 0 < (Fintype.card α : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (by intro e; rw [← e, zero_mul] at he; exact lt_irrefl _ he)
  have hd0 : 0 < (d : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (by intro e; rw [← e, mul_zero] at he; exact lt_irrefl _ he)
  refine ⟨hD, ?_, ?_, ?_, hm, ?_⟩
  · simp [pairingB, hd, hD]
    field_simp
  · simp [g₂, hd, hD]
    field_simp
  · simp only [r₂, hv]
    simp [hd, hD]
    field_simp
  · have ht := congrArg Matrix.transpose hm
    rw [Matrix.transpose_mul, Matrix.transpose_smul, adj_symm hs] at ht
    exact ht

end PolymerFolding
