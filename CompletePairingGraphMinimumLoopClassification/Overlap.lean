/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Resolvent

/-! # Finite triangular sums for the intersection of the shift alignments -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset

/-- A bound, uniform in B, for the error made by replacing each partial sum by
the infinite geometric series. The main term uses B, although there are B+1 rows. -/
theorem triangle_error {r : ℝ} (hr : ‖r‖ < 1) (B : ℕ) :
    |(∑ c ∈ range (B+1), ∑ d ∈ range (c+1), r^d) - B*(1-r)⁻¹| ≤
      4/(1-r)^2 := by
  rw [Real.norm_eq_abs] at hr
  have hp : 0 < 1-r := by linarith [(abs_lt.mp hr).2]
  have he : ((∑ c ∈ range (B+1), ∑ d ∈ range (c+1), r^d) - B*(1-r)⁻¹) * (1-r)^2 =
      1 - 2*r + r^(B+2) := by
    rw [sq,← mul_assoc,sub_mul,mul_assoc (B:ℝ),inv_mul_cancel₀ hp.ne',sum_mul]
    simp_rw [geom_sum_mul_neg, pow_succ r]
    rw [sum_sub_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul]
    push_cast
    have e := geom_sum_mul_neg r (B+1)
    rw [pow_succ] at e
    linear_combination -r * e
  rw [le_div_iff₀ (by positivity),← abs_of_pos (show 0 < (1-r)^2 by positivity),
    ← abs_mul,he]
  have h : |r^(B+2)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hr.le
  rw [abs_le] at h ⊢
  rw [abs_lt] at hr
  constructor <;> linarith

theorem sum_uniform {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (h : ∀ i, ∃ C, ∀ B, |f i B| ≤ C) :
    ∃ C, ∀ B, |∑ i, f i B| ≤ C := by
  choose C hc using h
  exact ⟨∑ i, C i, fun B => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hc i B)⟩

variable {α : Type*} [Fintype α]

/-- Apply the finite geometric estimate on each pair of eigenspaces. -/
theorem triangle_trace {A : Matrix α α ℝ} {D : ℝ}
    (E : Matrix α α ℝ ≃⋆ₐ[ℝ] Matrix α α ℝ) (f : α → ℝ)
    (he : E A = Matrix.diagonal f) (ht : ∀ X, (E X).trace = X.trace)
    (hf : ∀ i j, ‖f i * f j / D‖ < 1) (N Y : Matrix α α ℝ)
    (hY : denominator A D Y = N) :
    ∃ C : ℝ, ∀ B : ℕ, |(∑ c ∈ range (B+1), ∑ d ∈ range (c+1),
      (Nᵀ * A ^ d * N * A ^ d).trace / D ^ d) - B * (Nᵀ * Y).trace| ≤ C := by
  let r (i j : α) := f i * f j / D
  have hy (i j : α) : E Y j i = (1 - r j i)⁻¹ * E N j i := by
    have hp : 0 < 1 - r j i := by
      have g := hf j i
      rw [Real.norm_eq_abs,abs_lt] at g
      exact sub_pos.mpr g.2
    have e : E N j i = (1-r j i) * E Y j i := by
      rw [← hY]
      change E (Y - D⁻¹ • (A * Y * A)) j i = _
      rw [map_sub,map_smul,map_mul,map_mul,he,Matrix.sub_apply,Matrix.smul_apply,
        Matrix.mul_diagonal,Matrix.diagonal_mul,smul_eq_mul]
      unfold r
      ring
    rw [e,inv_mul_cancel_left₀ hp.ne']
  have hpow (d : ℕ) : (Nᵀ * A ^ d * N * A ^ d).trace / D ^ d =
      ∑ i, ∑ j, (E N j i)^2 * r j i ^ d := by
    rw [mul_assoc (Nᵀ * A ^ d), mul_assoc Nᵀ, ← mul_assoc (A ^ d), trace_basis E ht]
    simp only [Finset.sum_div, map_mul, map_pow, he, Matrix.diagonal_pow,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, r, div_pow, mul_pow]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have exchange (g : α → ℕ → ℝ) (B : ℕ) :
      (∑ c ∈ range (B+1), ∑ d ∈ range (c+1), ∑ i, g i d) =
        ∑ i, ∑ c ∈ range (B+1), ∑ d ∈ range (c+1), g i d := by
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    rw [sum_comm]
  simp_rw [hpow,trace_basis E ht N Y,exchange,Finset.mul_sum,← sum_sub_distrib]
  apply sum_uniform
  intro i
  apply sum_uniform
  intro j
  refine ⟨(E N j i)^2 * (4/(1-r j i)^2),fun B => ?_⟩
  rw [hy]
  simp only [← Finset.mul_sum]
  rw [show (B:ℝ) * (E N j i * ((1-r j i)⁻¹ * E N j i)) =
    (E N j i)^2 * (B*(1-r j i)⁻¹) by ring,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (triangle_error (hf j i) B) (sq_nonneg _)

/-- The normalized weighted intersection sum from Lemma 3(2) has a bounded
remainder after subtraction of the resolvent contribution. -/
theorem overlap_error {R : α → α → Prop} [DecidableRel R]
    (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (hrank : 2 ≤ (adjacency R).rank) :
    let A := adjacency R
    let N := Matrix.of (fun _ _ : α => (1 : ℝ)) - A
    ∃ C : ℝ, ∀ B : ℕ, |(∑ c ∈ range (B+1), ∑ d ∈ range (c+1),
      (N * A ^ d * N * A ^ d).trace / (pairingD R : ℝ)^d) - B * pairingS R| ≤ C := by
  intro A N
  obtain ⟨E,f,he,ht,hf⟩ := eigenbasis_data hs hne hrank
  let L := denominator A (pairingD R : ℝ)
  have hb := (positive_series E f he ht hf).1
  have h := triangle_trace E f he ht hf N (Function.invFun L N) (Function.invFun_eq (hb.2 N))
  have hN : Nᵀ = N := by
    unfold N A
    rw [Matrix.transpose_sub,adj_symm hs]
    rfl
  change ∃ C : ℝ, ∀ B : ℕ, |(∑ c ∈ range (B+1), ∑ d ∈ range (c+1),
    (N*A^d*N*A^d).trace / (pairingD R : ℝ)^d) - B*(Nᵀ * Function.invFun L N).trace| ≤ C
  rw [hN] at h ⊢
  exact h

end PolymerFolding
