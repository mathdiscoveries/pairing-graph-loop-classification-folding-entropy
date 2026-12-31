/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Resolvent

/-! # Rational descent of the resolvent and the quadratic coefficients -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- Injectivity descends to the rational system, where finite dimension gives a preimage. -/
theorem rationalS (hs : ∀ x y, R x y → R y x)
    (h : Function.Injective (denominator (adjacency R) (pairingD R : ℝ))) :
    ∃ a : ℚ, pairingS R = a := by
  let A := Matrix.of (fun i j : α => if R i j then (1 : ℚ) else 0)
  let N := Matrix.of (fun _ _ : α => (1 : ℚ)) - A
  let L := denominator A (pairingD R : ℚ)
  let C (X : Matrix α α ℚ) := Matrix.of (fun i j => (X i j : ℝ))
  have hc (X : Matrix α α ℚ) :
      denominator (adjacency R) (pairingD R : ℝ) (C X) = C (L X) := by
    ext i j
    change (C X - (pairingD R : ℝ)⁻¹ • (adjacency R * C X * adjacency R)) i j =
      ((X - (pairingD R : ℚ)⁻¹ • (A * X * A)) i j : ℚ)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      C, A, adjacency, Matrix.of_apply]
    push_cast
    simp [apply_ite (fun z : ℚ => (z : ℝ))]
  have hi : Function.Injective L := by
    intro X Y he
    have eq : C X = C Y := h (by rw [hc, hc, he])
    ext i j
    exact Rat.cast_injective (α := ℝ) (congrArg (fun Z => Z i j) eq)
  obtain ⟨Y,hy⟩ := (LinearMap.injective_iff_surjective.mp hi) N
  have he : C Y - (pairingD R : ℝ)⁻¹ • (adjacency R * C Y * adjacency R) =
      Matrix.of (fun _ _ : α => (1 : ℝ)) - adjacency R := by
    change denominator (adjacency R) (pairingD R : ℝ) (C Y) = _
    rw [hc, hy]
    ext i j
    by_cases h : R i j <;> simp [C, N, A, adjacency,h]
  refine ⟨(Yᵀ * N).trace, ?_⟩
  rw [evalS hs (C Y) he]
  simp only [C, N, A, adjacency, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply]
  push_cast
  simp [apply_ite (fun z : ℚ => (z : ℝ))]

/-- The Class III resolvent is defined by a positive definite bijection.
Its Frobenius pairing is the sum of the trace series and is positive
and rational. All three quadratic coefficients are rational. -/
theorem resolvent_invariants.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    let A := adjacency R
    let N := Matrix.of (fun _ _ : α => (1 : ℝ)) - A
    let L := fun X : Matrix α α ℝ => X - (pairingD R : ℝ)⁻¹ • (A * X * A)
    Function.Bijective L ∧
    (∀ X Y, Matrix.trace (Xᵀ * L Y) = Matrix.trace ((L X)ᵀ * Y)) ∧
    (∀ X, X ≠ 0 → 0 < Matrix.trace (Xᵀ * L X)) ∧
    HasSum (fun d : ℕ => (N * A ^ d * N * A ^ d).trace / (pairingD R : ℝ) ^ d) (pairingS R) ∧
    0 < pairingS R ∧ (∃ a : ℚ, pairingS R = a) ∧
    (∃ a : ℚ, g₂ R = a) ∧ (∃ a : ℚ, r₂ R = a) ∧
    (∃ a : ℚ, kappa R = a) ∧ (∃ a : ℚ, cStemConst R = a) ∧
    (∃ a : ℚ, c3Const R = a) ∧ (∃ a : ℚ, c4Const R = a) := by
  intro A N L
  obtain ⟨E,f,he,ht,hf⟩ := eigenbasis_data hsym hne hrank
  obtain ⟨hbij,hpos,hseries⟩ := positive_series E f he ht hf
  have hN : N ≠ 0 := by
    intro h
    have hfull : ∀ i j, R i j := by
      intro i j
      by_contra hij
      have eq := congrArg (fun Z : Matrix α α ℝ => Z i j) h
      simp [N, A, adjacency, hij] at eq
    have hc := graph_classes hq R hsym hne
    exact hc.2.2.2.2.2.2.1 ⟨hfull,hrank⟩
  have htN : Nᵀ = N := by
    unfold N A
    rw [Matrix.transpose_sub, adj_symm hsym]
    rfl
  let Y := Function.invFun L N
  have hY : L Y = N := Function.invFun_eq (hbij.2 N)
  have hp : 0 < pairingS R := by
    have hn : Y ≠ 0 := by
      intro e
      apply hN
      rw [← hY, e]
      simp [L]
    have p : 0 < (Yᵀ * L Y).trace := hpos Y hn
    rw [hY] at p
    rw [evalS hsym Y hY]
    exact p
  obtain ⟨s,hs⟩ := rationalS hsym hbij.1
  have hg : ∃ a : ℚ, g₂ R = a := by
    refine ⟨(∑ x, (degree R x : ℚ) * (Fintype.card α - (degree R x : ℚ)) ^ 2) /
      pairingD R, ?_⟩
    unfold g₂
    push_cast
    rfl
  have hr : ∃ a : ℚ, r₂ R = a := by
    refine ⟨(∑ v, ((Fintype.card α : ℚ) - degree R v) *
      ∑ x, if R x v then 0 else (degree R x : ℚ)) / pairingD R, ?_⟩
    unfold r₂
    push_cast
    simp [apply_ite (fun z : ℚ => (z : ℝ))]
  have hb : ∃ a : ℚ, pairingB R = a := by
    refine ⟨(∑ x, (degree R x : ℚ) * (Fintype.card α - (degree R x : ℚ))) /
      (2 * pairingD R), ?_⟩
    unfold pairingB
    push_cast
    rfl
  refine ⟨hbij, resolvent_symm hsym, hpos, ?_, hp, ⟨s,hs⟩, hg, hr, ?_⟩
  · have e := hseries N Y hY
    rw [htN] at e
    change HasSum _ (Nᵀ * Y).trace
    rw [htN]
    exact e
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hr
  let k := 2*a + 2*c - 8*b^2 - s
  let p := k / (16*b^2)
  have hk : kappa R = k := by simp [kappa, ha, hc, hb, hs, k]
  have hstem : cStemConst R = p := by simp [cStemConst, hk, hb, p]
  exact ⟨⟨k,hk⟩,⟨p,hstem⟩,⟨p - 9 / 2 * (Fintype.card α / (4*b))^3, by
    simp [c3Const, hb, hstem]⟩,⟨p + 2 * (Fintype.card α / (4*b))^2, by
    simp [c4Const, hb, hstem]⟩⟩

end PolymerFolding
