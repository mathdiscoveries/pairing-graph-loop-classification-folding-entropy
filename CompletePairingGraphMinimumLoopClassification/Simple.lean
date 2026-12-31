/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Algebra

/-! # Resolvent and signs for complete simple graphs -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- Part 4.3. Complete simple graph coefficients and their signs. -/
theorem complete_simple_coefficients.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hsimple : ∀ x y, R x y ↔ x ≠ y) :
    let q : ℝ := Fintype.card α
    (adjacency R).rank = Fintype.card α ∧
    pairingD R = Fintype.card α * (Fintype.card α - 1) ∧ pairingB R = 1 / 2 ∧
    pairingS R = q ^ 2 * (2 * q - 3) / (q ^ 2 - q - 1) ∧
    cStemConst R = -(2 * q ^ 3 - 5 * q ^ 2 + 2 * q + 2) / (4 * (q ^ 2 - q - 1)) ∧
    cStemConst R < 0 ∧
    c4Const R = (2 * q ^ 4 - 4 * q ^ 3 + 3 * q ^ 2 - 2 * q - 2) /
      (4 * (q ^ 2 - q - 1)) ∧ 0 < c4Const R ∧
    c3Const R = -(9 * q ^ 5 - 9 * q ^ 4 - q ^ 3 - 20 * q ^ 2 + 8 * q + 8) /
      (16 * (q ^ 2 - q - 1)) ∧ c3Const R < 0 := by
  clear hne
  let q : ℝ := Fintype.card α
  let J := Matrix.of (fun _ _ : α => (1 : ℝ))
  have hq' : 2 ≤ q := by unfold q; exact_mod_cast hq
  have h0 : 0 < q := by linarith
  have h1 : 0 < q - 1 := by linarith
  have h2 : 0 < q ^ 2 - q - 1 := by nlinarith
  have ha : adjacency R = J - 1 := by
    ext i j
    by_cases e : i = j <;> simp [J, adjacency, hsimple, e]
  have hd (x : α) : degree R x = Fintype.card α - 1 := by
    rw [degree, ← Finset.sum_filter]
    have e : Finset.univ.filter (R x) = Finset.univ.erase x := by
      ext y
      simp [hsimple, ne_comm]
    simp [e, Finset.card_erase_of_mem]
  obtain ⟨hD, hb, hg, hr, hA, hJ⟩ := regular_data hsym _ hd
    (Nat.mul_pos (by omega) (by omega))
  have ed : ((Fintype.card α - 1 : ℕ) : ℝ) = q - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [ed] at hb hg hr hA hJ
  have eb : (Fintype.card α : ℝ) - (q - 1) = 1 := by unfold q; ring
  rw [eb] at hb hg hr
  have hA2 : adjacency R * adjacency R = (q - 2) • J + 1 := by
    conv_lhs => rhs; rw [ha]
    rw [Matrix.mul_sub, hA, mul_one, ha]
    change (q - 1) • J - (J - 1) = _
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    congr 1
    rw [show q - 2 = q - 1 - 1 by ring, sub_smul (q - 1), one_smul]
  have hrank : (adjacency R).rank = Fintype.card α := by
    apply full_rank_of_inverse (B := (q - 1)⁻¹ • J - 1)
    unfold J
    rw [Matrix.mul_sub, Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ h1.ne',
      one_smul, mul_one, ha]
    exact (sub_sub_cancel _ _)
  have hS : pairingS R = q ^ 2 * (2 * q - 3) / (q ^ 2 - q - 1) := by
    let a := q * (q - 1) / (q ^ 2 - q - 1)
    let b := q * (q - 2) / (q ^ 2 - q - 1)
    have hN : J - adjacency R = 1 := by rw [ha, sub_sub_cancel]
    have eJ : adjacency R * J * adjacency R = (q - 1) • (q - 1) • J := by
      unfold J
      rw [hA, Matrix.smul_mul, hJ]
    rw [evalS hsym (a • (1 : Matrix α α ℝ) + b • J)]
    · rw [hN, mul_one, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_transpose, Matrix.trace_one, show Matrix.trace J = q by
          simp [Matrix.trace, J, q]]
      change a * q + b * q = _
      unfold a b
      field_simp [h2.ne', h1.ne', h0.ne']
      <;> ring
    · rw [hN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, mul_one,
        Matrix.smul_mul, Matrix.smul_mul, hA2, eJ, hD, Nat.cast_mul, ed]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      unfold a b
      unfold q at *
      field_simp [h2.ne', h1.ne', h0.ne']
      ring_nf at h2 ⊢
      field_simp [h2.ne'] <;> ring
  dsimp only
  refine ⟨hrank, hD, hb, hS, ?_⟩
  have hstem : cStemConst R = -(2 * q ^ 3 - 5 * q ^ 2 + 2 * q + 2) /
      (4 * (q ^ 2 - q - 1)) := by
    rw [cStemConst, kappa, hg, hr, hb, hS]
    field_simp [h2.ne', h1.ne', h0.ne']
    ring_nf at h2 ⊢
    field_simp [h2.ne'] <;> ring
  have hfour : c4Const R = (2 * q ^ 4 - 4 * q ^ 3 + 3 * q ^ 2 - 2 * q - 2) /
      (4 * (q ^ 2 - q - 1)) := by
    rw [c4Const, hstem, hb]
    unfold q at *
    field_simp [h2.ne', h1.ne', h0.ne']
    ring_nf at h2 ⊢
    field_simp [h2.ne'] <;> ring
  have hthree : c3Const R = -(9 * q ^ 5 - 9 * q ^ 4 - q ^ 3 - 20 * q ^ 2 + 8 * q + 8) /
      (16 * (q ^ 2 - q - 1)) := by
    rw [c3Const, hstem, hb]
    unfold q at *
    field_simp [h2.ne', h1.ne', h0.ne']
    ring_nf at h2 ⊢
    field_simp [h2.ne'] <;> ring
  refine ⟨hstem, ?_, hfour, ?_, hthree, ?_⟩
  · rw [hstem]
    apply div_neg_of_neg_of_pos _ (by positivity)
    apply neg_neg_of_pos
    have : 0 ≤ q - 2 := by linarith
    rw [show 2*q^3-5*q^2+2*q+2 = 2*(q-2)^3+7*(q-2)^2+6*(q-2)+2 by ring]
    positivity
  · rw [hfour]
    apply div_pos _ (by positivity)
    have : 0 ≤ q - 2 := by linarith
    rw [show 2*q^4-4*q^3+3*q^2-2*q-2 =
      2*(q-2)^4+12*(q-2)^3+27*(q-2)^2+26*(q-2)+6 by ring]
    positivity
  · rw [hthree]
    apply div_neg_of_neg_of_pos _ (by positivity)
    apply neg_neg_of_pos
    have : 0 ≤ q - 2 := by linarith
    rw [show 9*q^5-9*q^4-q^3-20*q^2+8*q+8 =
      9*(q-2)^5+81*(q-2)^4+287*(q-2)^3+478*(q-2)^2+348*(q-2)+80 by ring]
    positivity

end PolymerFolding
