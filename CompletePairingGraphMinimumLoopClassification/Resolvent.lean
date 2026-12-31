/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Graph
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Positive definite resolvent and trace series in a real eigenbasis -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α]

/-- Linear form of the resolvent denominator, also used over the rationals. -/
def denominator {K : Type*} [Field K] (A : Matrix α α K) (D : K) :
    Matrix α α K →ₗ[K] Matrix α α K where
  toFun X := X - D⁻¹ • (A * X * A)
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [smul_comm D⁻¹ c]

variable {R : α → α → Prop} [DecidableRel R]

theorem eigenbasis_data (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    ∃ (E : Matrix α α ℝ ≃⋆ₐ[ℝ] Matrix α α ℝ) (f : α → ℝ),
      E (adjacency R) = Matrix.diagonal f ∧ (∀ X, (E X).trace = X.trace) ∧
      ∀ i j, ‖f i * f j / (pairingD R : ℝ)‖ < 1 := by
  let h := hermitian_adj hs
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  refine ⟨U.symm, h.eigenvalues, ?_, ?_, ?_⟩
  · apply U.injective
    change U (U.symm (adjacency R)) = U (Matrix.diagonal h.eigenvalues)
    rw [StarAlgEquiv.apply_symm_apply]
    simpa [Function.comp_def, U] using h.spectral_theorem
  · intro X
    generalize hy : U.symm X = Y
    have he : X = U Y := by rw [← hy, StarAlgEquiv.apply_symm_apply]
    rw [he]
    unfold U
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
    simp
  · obtain ⟨_,hle,_,he⟩ := spectral_test hs hne
    have hlt := lt_of_le_of_ne hle (mt he.mpr (by omega))
    have hf (i : α) : h.eigenvalues i ^ 2 < (pairingD R : ℝ) := by
      apply lt_of_le_of_lt _ hlt
      unfold spectralRadiusSq
      rw [h.spectrum_real_eq_range_eigenvalues]
      exact le_csSup (((Set.finite_range _).image _).bddAbove)
        ⟨_, ⟨i,rfl⟩,rfl⟩
    intro i j
    have hD : 0 < (pairingD R : ℝ) := by exact_mod_cast edges_pos hne
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, div_lt_one hD, abs_lt]
    constructor <;> nlinarith [hf i, hf j, sq_nonneg (h.eigenvalues i - h.eigenvalues j),
      sq_nonneg (h.eigenvalues i + h.eigenvalues j)]

theorem trace_basis (E : Matrix α α ℝ ≃⋆ₐ[ℝ] Matrix α α ℝ)
    (ht : ∀ X, (E X).trace = X.trace) (X Y : Matrix α α ℝ) :
    (Xᵀ * Y).trace = ∑ i, ∑ j, E X j i * E Y j i := by
  have h : E Xᵀ = (E X)ᵀ := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using map_star E X
  rw [← ht, map_mul, h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem positive_series {A : Matrix α α ℝ} {D : ℝ}
    (E : Matrix α α ℝ ≃⋆ₐ[ℝ] Matrix α α ℝ) (f : α → ℝ)
    (he : E A = Matrix.diagonal f) (ht : ∀ X, (E X).trace = X.trace)
    (hf : ∀ i j, ‖f i * f j / D‖ < 1) :
    let L := denominator A D
    Function.Bijective L ∧ (∀ X, X ≠ 0 → 0 < (Xᵀ * L X).trace) ∧
    ∀ N Y, L Y = N →
      HasSum (fun d : ℕ => (Nᵀ * A ^ d * N * A ^ d).trace / D ^ d) (Nᵀ * Y).trace := by
  intro L
  let r (i j : α) := f i * f j / D
  have hp (i j : α) : 0 < 1 - r i j := by
    have h := hf i j
    rw [Real.norm_eq_abs, abs_lt] at h
    exact sub_pos.mpr h.2
  have hd (X : Matrix α α ℝ) (i j : α) :
      E (L X) i j = (1 - r i j) * E X i j := by
    change E (X - D⁻¹ • (A * X * A)) i j = _
    rw [map_sub, map_smul, map_mul, map_mul, he, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    unfold r
    ring
  have hpX (X : Matrix α α ℝ) (hx : X ≠ 0) : 0 < (Xᵀ * L X).trace := by
    rw [trace_basis E ht]
    have hn : ∃ i j, E X j i ≠ 0 := by
      by_contra! h
      apply hx
      apply E.injective
      rw [map_zero]
      ext j i
      exact h i j
    obtain ⟨i,j,h⟩ := hn
    have hn' (a b : α) : 0 ≤ E X b a * E (L X) b a := by
      rw [hd, mul_left_comm]
      exact mul_nonneg (hp _ _).le (mul_self_nonneg _)
    apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hn' a b)
    refine ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => hn' i b)
      ⟨j,Finset.mem_univ _,?_⟩⟩
    rw [hd, mul_left_comm]
    exact mul_pos (hp _ _) (mul_self_pos.mpr h)
  have hi : Function.Injective L := by
    intro X Y heq
    by_contra hn
    have hh := hpX _ (sub_ne_zero.mpr hn)
    simp [map_sub, heq] at hh
  refine ⟨⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,hpX,?_⟩
  intro N Y hY
  have hy (i j : α) : E Y j i = (1 - r j i)⁻¹ * E N j i := by
    rw [← hY, hd, inv_mul_cancel_left₀ (hp _ _).ne']
  have hsum (i j : α) : HasSum (fun d : ℕ => E N j i * (r j i ^ d * E N j i))
      (E N j i * E Y j i) := by
    rw [hy]
    exact ((hasSum_geometric_of_norm_lt_one (hf j i)).mul_right _).mul_left _
  have hpow (d : ℕ) : (Nᵀ * A ^ d * N * A ^ d).trace / D ^ d =
      ∑ i, ∑ j, E N j i * (r j i ^ d * E N j i) := by
    rw [mul_assoc (Nᵀ * A ^ d), mul_assoc Nᵀ, ← mul_assoc (A ^ d), trace_basis E ht]
    simp only [Finset.sum_div, map_mul, map_pow, he, Matrix.diagonal_pow,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, r, div_pow, mul_pow]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hpow]
  rw [trace_basis E ht]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => hsum i j

end PolymerFolding
