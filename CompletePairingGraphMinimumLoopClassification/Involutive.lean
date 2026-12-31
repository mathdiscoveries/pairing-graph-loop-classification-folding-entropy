/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Algebra

/-! # Involutive pairing graphs, allowing fixed points -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- Part 4.2. Involutive pairings, including fixed points, with the exact
threshold for a positive stem coefficient. -/
theorem involutive_coefficients.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hinv : adjacency R ^ 2 = 1) :
    let q : ℝ := Fintype.card α
    (adjacency R).rank = Fintype.card α ∧ (∀ x, degree R x = 1) ∧
    pairingD R = Fintype.card α ∧ pairingB R = (q - 1) / 2 ∧ pairingS R = q ^ 2 ∧
    cStemConst R = (q ^ 2 - 4 * q + 2) / (4 * (q - 1) ^ 2) ∧
    c4Const R = (3 * q ^ 2 - 4 * q + 2) / (4 * (q - 1) ^ 2) ∧ 0 < c4Const R ∧
    c3Const R = -(5 * q ^ 3 + 20 * q ^ 2 - 24 * q + 8) / (16 * (q - 1) ^ 3) ∧
    c3Const R < 0 ∧ (cStemConst R < 0 ↔ Fintype.card α = 2 ∨ Fintype.card α = 3) ∧
    (0 < cStemConst R ↔ 4 ≤ Fintype.card α) := by
  clear hne
  let q : ℝ := Fintype.card α
  have hq' : 2 ≤ q := by unfold q; exact_mod_cast hq
  have h0 : 0 < q := by linarith
  have h1 : 0 < q - 1 := by linarith
  have hd (x : α) : degree R x = 1 := by
    have e := adj_diag hsym x
    rw [hinv, Matrix.one_apply_eq] at e
    exact_mod_cast e.symm
  obtain ⟨hD, hb, hg, hr, hA, hJ⟩ := regular_data hsym 1 hd (by omega)
  simp only [mul_one, Nat.cast_one, one_smul] at hD hb hg hr hA hJ
  let J := Matrix.of (fun _ _ : α => (1 : ℝ))
  let N := J - adjacency R
  rw [sq] at hinv
  have hS : pairingS R = q ^ 2 := by
    have hAN : adjacency R * N * adjacency R = N := by
      unfold N J
      rw [Matrix.mul_sub, hA, hinv, Matrix.sub_mul, hJ, one_mul]
    have hN : Nᵀ = N := by rw [show N = J - adjacency R from rfl,
      Matrix.transpose_sub, adj_symm hsym]; rfl
    have hJJ : J * J = q • J := by ext i j; simp [Matrix.mul_apply, J, q]
    have htr : Matrix.trace J = q := by simp [Matrix.trace, J, q]
    rw [evalS hsym ((q / (q - 1)) • N)]
    · change Matrix.trace (((q / (q - 1)) • N)ᵀ * N) = _
      rw [Matrix.transpose_smul, hN, Matrix.smul_mul, Matrix.trace_smul]
      unfold N
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hJJ, hJ, hA, hinv]
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      rw [htr]
      change q / (q - 1) * (q * q - q - (q - q)) = q ^ 2
      field_simp [h1.ne', h0.ne']
      <;> ring
    · rw [Matrix.mul_smul, Matrix.smul_mul, hAN, hD, smul_smul, ← sub_smul]
      have e : q / (q - 1) - q⁻¹ * (q / (q - 1)) = 1 := by field_simp [h1.ne', h0.ne']
      rw [e, one_smul]
  dsimp only
  refine ⟨full_rank_of_inverse hinv, hd, hD, hb, hS, ?_⟩
  have hstem : cStemConst R = (q ^ 2 - 4 * q + 2) / (4 * (q - 1) ^ 2) := by
    rw [cStemConst, kappa, hg, hr, hb, hS]
    unfold q at *
    field_simp [h1.ne', h0.ne']
    <;> ring
  have hfour : c4Const R = (3 * q ^ 2 - 4 * q + 2) / (4 * (q - 1) ^ 2) := by
    rw [c4Const, hstem, hb]
    unfold q at *
    field_simp [h1.ne', h0.ne']
    <;> ring
  have hthree : c3Const R = -(5 * q ^ 3 + 20 * q ^ 2 - 24 * q + 8) /
      (16 * (q - 1) ^ 3) := by
    rw [c3Const, hstem, hb]
    unfold q at *
    field_simp [h1.ne', h0.ne']
    <;> ring
  refine ⟨hstem, hfour, ?_, hthree, ?_, ?_⟩
  · rw [hfour]
    exact div_pos (by nlinarith) (by positivity)
  · rw [hthree]
    exact div_neg_of_neg_of_pos (by nlinarith [pow_pos h0 3]) (by positivity)
  · rw [hstem]
    rcases show Fintype.card α = 2 ∨ Fintype.card α = 3 ∨ 4 ≤ Fintype.card α by omega with h|h|h
    · norm_num [q, h]
    · norm_num [q, h]
    · have h4 : 4 ≤ q := by unfold q; exact_mod_cast h
      have hp : 0 < (q ^ 2 - 4 * q + 2) / (4 * (q - 1) ^ 2) :=
        div_pos (by nlinarith) (by positivity)
      simp [hp, not_lt.mpr hp.le, h, show Fintype.card α ≠ 2 by omega,
        show Fintype.card α ≠ 3 by omega]

end PolymerFolding
