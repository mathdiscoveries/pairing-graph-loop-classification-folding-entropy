/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Final
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Tests of the folding model and witnesses for the classification hypotheses

The two-letter equality relation has identity adjacency. Its inverse operator
on matrices doubles each entry, so the quadratic coefficients can be tested
without using the classification.
-/

@[expose] public noncomputable section

namespace PolymerFolding.Sanity

open Filter Topology
open scoped Classical Matrix

theorem single_arc : IsFold (@Eq (Fin 2)) 0 (fun _ : Fin 2 => 0) {(0, 1)} := by
  simp [IsFold]

theorem too_short : ¬ IsFold (@Eq (Fin 2)) 1 (fun _ : Fin 2 => 0) {(0, 1)} := by
  simp [IsFold]

theorem crossing : ¬ IsFold (@Eq (Fin 2)) 0 (fun _ : Fin 4 => 0) {(0, 2), (1, 3)} := by
  intro h
  exact (h.2 (0, 2) (by simp) (1, 3) (by simp) (by decide)).2.2.2.2 (by decide)

theorem shared_endpoint : ¬ IsFold (@Eq (Fin 2)) 0 (fun _ : Fin 3 => 0) {(0, 1), (1, 2)} := by
  intro h
  exact (h.2 (0, 1) (by simp) (1, 2) (by simp) (by decide)).2.2.1 rfl

theorem words_exist : 0 < N_fold (@Eq (Fin 2)) 0 1 0 := by
  unfold N_fold
  exact Finite.card_pos_iff.mpr ⟨⟨fun _ => 0, {(0, 1)}, single_arc, by simp⟩⟩

theorem no_short_words : ¬ 0 < N_fold (@Eq (Fin 2)) 1 1 0 := by
  unfold N_fold
  intro h
  obtain ⟨⟨w, M, hf, hc⟩⟩ := Finite.card_pos_iff.mp h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
  have := (hf.1 p hp).1
  omega

theorem singleton_rate : G_fold (@Eq Unit) 0 1 = 0 := by
  have h (m s : ℕ) : Real.log (N_fold (@Eq Unit) 0 m s) = 0 := by
    have hle : N_fold (@Eq Unit) 0 m s ≤ 1 := by
      unfold N_fold
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    rcases show N_fold (@Eq Unit) 0 m s = 0 ∨ N_fold (@Eq Unit) 0 m s = 1 by omega with h|h <;>
      simp [h]
  apply Tendsto.limUnder_eq
  simp only [h, mul_zero]
  exact tendsto_const_nhds

theorem singleton_rate_ne_one : G_fold (@Eq Unit) 0 1 ≠ 1 := by
  rw [singleton_rate]
  exact zero_ne_one

theorem identity_adjacency.{u} {α : Type u} [DecidableEq α] : adjacency (@Eq α) = 1 := by
  ext i j
  simp [adjacency, Matrix.one_apply]

theorem identity_nonzero : adjacency (@Eq (Fin 2)) ≠ 0 := by
  rw [identity_adjacency]
  exact one_ne_zero

theorem identity_degree : degree (@Eq (Fin 2)) 0 = 1 := by simp [degree]

theorem identity_D : pairingD (@Eq (Fin 2)) = 2 := by simp [pairingD, degree]

theorem identity_b : pairingB (@Eq (Fin 2)) = 1 / 2 := by
  norm_num [pairingB, identity_D, degree]

theorem matrix_of_equality.{u} {α : Type u} (R : α → α → Prop) [DecidableRel R]
    (hR : ∀ x y, R x y ↔ x = y) : adjacency R = 1 := by
  ext i j
  simp [adjacency, Matrix.one_apply, hR]

theorem identity_radius_general.{u} {α : Type u} [Fintype α] [Nonempty α]
    (R : α → α → Prop) [DecidableRel R] (hR : ∀ x y, R x y ↔ x = y) :
    spectralRadiusSq R = 1 := by
  simp only [spectralRadiusSq, matrix_of_equality R hR]
  have hs : spectrum ℝ (1 : Matrix α α ℝ) = {1} := spectrum.one_eq
  rw [hs]
  simp

theorem identity_radius : spectralRadiusSq (@Eq (Fin 2)) = 1 :=
  identity_radius_general Eq (fun _ _ => Iff.rfl)

theorem identity_g : g₂ (@Eq (Fin 2)) = 1 := by
  norm_num [g₂, identity_D, degree]

theorem identity_r : r₂ (@Eq (Fin 2)) = 1 := by
  norm_num [r₂, identity_D, degree, Fin.sum_univ_two]

theorem identity_S : pairingS (@Eq (Fin 2)) = 4 := by
  have inverse_half (N : Matrix (Fin 2) (Fin 2) ℝ) :
      Function.invFun (fun X => X - (2 : ℝ)⁻¹ • X) N = (2 : ℝ) • N := by
    let L := fun X : Matrix (Fin 2) (Fin 2) ℝ => X - (2 : ℝ)⁻¹ • X
    have h : Function.LeftInverse (fun X => (2 : ℝ) • X) L := by
      intro X
      ext i j
      simp [L]
      ring
    have hN : L ((2 : ℝ) • N) = N := by
      ext i j
      simp [L]
      ring
    have hinv := Function.leftInverse_invFun h.injective ((2 : ℝ) • N)
    rw [hN] at hinv
    exact hinv

  simp only [pairingS, identity_adjacency, identity_D, Nat.cast_ofNat, Matrix.one_mul,
    Matrix.mul_one, inverse_half]
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem identity_kappa : kappa (@Eq (Fin 2)) = -2 := by
  norm_num [kappa, identity_g, identity_r, identity_b, identity_S]

theorem identity_stem : cStemConst (@Eq (Fin 2)) = -1 / 2 := by
  norm_num [cStemConst, identity_kappa, identity_b]

theorem identity_three : c3Const (@Eq (Fin 2)) = -5 := by
  norm_num [c3Const, identity_stem, identity_b]

theorem identity_four : c4Const (@Eq (Fin 2)) = 3 / 2 := by
  norm_num [c4Const, identity_stem, identity_b]

theorem identity_degree_nonzero : degree (@Eq (Fin 2)) 0 ≠ 0 := by
  norm_num [identity_degree]

theorem identity_D_nonzero : pairingD (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_D]

theorem identity_b_nonzero : pairingB (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_b]

theorem identity_radius_nonzero : spectralRadiusSq (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_radius]

theorem identity_g_nonzero : g₂ (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_g]

theorem identity_r_nonzero : r₂ (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_r]

theorem identity_S_nonzero : pairingS (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_S]

theorem identity_kappa_nonzero : kappa (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_kappa]

theorem identity_stem_nonzero : cStemConst (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_stem]

theorem identity_three_nonzero : c3Const (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_three]

theorem identity_four_nonzero : c4Const (@Eq (Fin 2)) ≠ 0 := by
  norm_num [identity_four]

theorem copies_pair : blowUp (@Eq (Fin 2)) 2 (0, 0) (0, 1) := rfl

theorem copies_fail : ¬ blowUp (@Eq (Fin 2)) 2 (0, 0) (1, 0) := by
  unfold blowUp
  decide

theorem wc_at : R_WC 0 1 := Or.inl ⟨rfl, rfl⟩

theorem wc_no_gt : ¬ R_WC 2 1 := by unfold R_WC; decide

theorem wobble_gt : R_wobble 2 1 := Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem wobble_no_ac : ¬ R_wobble 0 3 := by unfold R_wobble R_WC; decide

/-! ## The three conditional branches and the concrete DNA alphabets -/

theorem complete_branch : pairingB (fun _ _ : Fin 2 => True) = 0 := by
  norm_num [pairingB, degree]

/-- Compute the spectral quantity for the clique on a single letter. -/
theorem singleton_clique_radius.{u} {α : Type u} [Fintype α] (a : α)
    (R : α → α → Prop) [DecidableRel R] (hR : ∀ x y, R x y ↔ x = a ∧ y = a) :
    spectralRadiusSq R = 1 := by
  let d := fun x : α => if x = a then (1 : ℝ) else 0
  have h : adjacency R = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [adjacency, hR, d]
    · have hn : ¬ (i = a ∧ j = a) := fun e => hij (e.1.trans e.2.symm)
      simp [adjacency, hR, hn, hij]
  rw [spectralRadiusSq, h, spectrum_diagonal]
  apply IsGreatest.csSup_eq
  refine ⟨⟨1, ⟨a, by simp [d]⟩, one_pow _⟩, ?_⟩
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  by_cases hx : x = a <;> simp [d, hx]

theorem clique_branch :
    0 < pairingB (fun x y : Fin 2 => x = 0 ∧ y = 0) ∧
    spectralRadiusSq (fun x y : Fin 2 => x = 0 ∧ y = 0) =
      pairingD (fun x y : Fin 2 => x = 0 ∧ y = 0) := by
  rw [singleton_clique_radius 0 (fun x y : Fin 2 => x = 0 ∧ y = 0) (fun _ _ => Iff.rfl)]
  have h0 : degree (fun x y : Fin 2 => x = 0 ∧ y = 0) 0 = 1 := by decide
  have h1 : degree (fun x y : Fin 2 => x = 0 ∧ y = 0) 1 = 0 := by decide
  norm_num [pairingB, pairingD, Fin.sum_univ_two, h0, h1]

theorem gap_branch :
    0 < spectralRadiusSq (@Eq (Fin 2)) ∧
    spectralRadiusSq (@Eq (Fin 2)) < pairingD (@Eq (Fin 2)) := by
  norm_num [identity_radius, identity_D]

theorem wc_admissible : (∀ x y, R_WC x y → R_WC y x) ∧ ∃ x y, R_WC x y := by
  refine ⟨?_, 0, 1, wc_at⟩
  unfold R_WC
  decide

theorem wobble_admissible : (∀ x y, R_wobble x y → R_wobble y x) ∧ ∃ x y, R_wobble x y := by
  refine ⟨?_, 2, 1, wobble_gt⟩
  unfold R_wobble R_WC
  decide

/-! ## Hypothesis witnesses -/

theorem dna_folding_entropy_rate_loop_trichotomy_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (_ : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y, True :=
  ⟨ULift.{u} (Fin 2), inferInstance, by simp, @Eq _, inferInstance,
    fun _ _ h => h.symm, ⟨⟨0⟩, ⟨0⟩, rfl⟩, trivial⟩

theorem rate_properties_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (_ : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y, ∃ _ : ℕ, True :=
  ⟨ULift.{u} (Fin 2), inferInstance, by simp, @Eq _, inferInstance,
    fun _ _ h => h.symm, ⟨⟨0⟩, ⟨0⟩, rfl⟩, 3, trivial⟩

theorem graph_classes_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (_ : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y, True :=
  ⟨ULift.{u} (Fin 2), inferInstance, by simp, @Eq _, inferInstance,
    fun _ _ h => h.symm, ⟨⟨0⟩, ⟨0⟩, rfl⟩, trivial⟩

theorem clique_rate_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (_ : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y,
    ∃ S : Finset α, ∃ _ : S.Nonempty, ∃ _ : S ≠ @Finset.univ α i,
    ∃ _ : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S, True :=
  by
    let a : ULift.{u} (Fin 2) := ⟨0⟩
    let S : Finset (ULift.{u} (Fin 2)) := {a}
    refine ⟨ULift.{u} (Fin 2), inferInstance, by simp, fun x y => x ∈ S ∧ y ∈ S,
      inferInstance, fun _ _ h => h.symm, ⟨a, a, by simp [S]⟩, S,
      Finset.singleton_nonempty _, ?_, fun _ _ => Iff.rfl, trivial⟩
    intro h
    have hm : (⟨1⟩ : ULift.{u} (Fin 2)) ∈ S := h.symm ▸ Finset.mem_univ _
    simp [S, a] at hm

theorem resolvent_invariants_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (d : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y,
    ∃ _ : 2 ≤ (@adjacency α R d).rank, True :=
  ⟨ULift.{u} (Fin 2), inferInstance, by simp, @Eq _, inferInstance,
    fun _ _ h => h.symm, ⟨⟨0⟩, ⟨0⟩, rfl⟩, by simp [identity_adjacency, Matrix.rank_one], trivial⟩

theorem jump_criterion_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (d : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y,
    ∃ _ : 0 < @pairingB α i R d, True :=
  ⟨ULift.{u} (Fin 2), inferInstance, by simp, @Eq _, inferInstance,
    fun _ _ h => h.symm, ⟨⟨0⟩, ⟨0⟩, rfl⟩, by norm_num [pairingB, pairingD, degree], trivial⟩

theorem blowUp_law_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (_ : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y,
    ∃ r : ℕ, ∃ _ : 1 ≤ r, True :=
  ⟨ULift.{u} (Fin 2), inferInstance, by simp, @Eq _, inferInstance,
    fun _ _ h => h.symm, ⟨⟨0⟩, ⟨0⟩, rfl⟩, 2, by decide, trivial⟩

theorem identity_square.{u} {α : Type u} [Fintype α]
    (R : α → α → Prop) [DecidableRel R] (hR : ∀ x y, R x y ↔ x = y) :
    adjacency R ^ 2 = 1 := by
  rw [matrix_of_equality R hR, one_pow]

theorem involutive_coefficients_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (d : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y,
    ∃ _ : (@adjacency α R d) ^ 2 = 1, True :=
  ⟨ULift.{u} (Fin 2), inferInstance, by simp, @Eq _, inferInstance,
    fun _ _ h => h.symm, ⟨⟨0⟩, ⟨0⟩, rfl⟩,
    identity_square (@Eq (ULift.{u} (Fin 2))) (fun _ _ => Iff.rfl), trivial⟩

theorem complete_simple_coefficients_nonvacuous.{u} :
    ∃ (α : Type u) (i : Fintype α), ∃ _ : 2 ≤ @Fintype.card α i,
    ∃ (R : α → α → Prop) (_ : DecidableRel R),
    ∃ _ : ∀ x y, R x y → R y x, ∃ _ : ∃ x y, R x y,
    ∃ _ : ∀ x y, R x y ↔ x ≠ y, True :=
  ⟨ULift.{u} (Fin 2), inferInstance, by simp, @Ne _, inferInstance,
    fun _ _ h => Ne.symm h, ⟨⟨0⟩, ⟨1⟩, by simp⟩, fun _ _ => Iff.rfl, trivial⟩

end PolymerFolding.Sanity
