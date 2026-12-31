/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Involutive
public import Mathlib.Tactic.FinCases

/-! # Exact four-letter calculations in the order A, T, G, C -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

set_option maxHeartbeats 1200000 in
theorem wc_data :
    adjacency R_WC ^ 2 = 1 ∧ pairingD R_WC = 4 ∧ pairingB R_WC = 3 / 2 ∧
    c3Const R_WC = -23 / 18 ∧ c4Const R_WC = 17 / 18 ∧ cStemConst R_WC = 1 / 18 := by
  have hs : ∀ x y, R_WC x y → R_WC y x := by
    unfold R_WC
    grind
  have h : adjacency R_WC ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sq, Matrix.mul_apply, adjacency, R_WC, Fin.sum_univ_succ, Matrix.one_apply]
  have hall : ∀ d : DecidableEq (Fin 4), letI := d; adjacency R_WC ^ 2 = 1 := by
    intro d
    rw [Subsingleton.elim d (instDecidableEqFin 4)]
    exact h
  obtain ⟨_,_,hd,hb,_,hstem,hfour,_,hthree,_⟩ :=
    involutive_coefficients (α := Fin 4) (by decide) R_WC hs ⟨0,1,Or.inl ⟨rfl,rfl⟩⟩
      (hall (fun a b => Classical.propDecidable (a = b)))
  exact ⟨h,hd, by norm_num [hb], by norm_num [hthree], by norm_num [hfour],
    by norm_num [hstem]⟩

theorem wobble_matrix : adjacency R_wobble =
    !![0,1,0,0; 1,0,1,0; 0,1,0,1; 0,0,1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [adjacency, R_wobble, R_WC]

theorem wobble_rank : (adjacency R_wobble).rank = 4 := by
  rw [wobble_matrix]
  apply full_rank_of_inverse (B := !![0,1,0,-1; 1,0,0,0; 0,0,0,1; -1,0,1,0])
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem wobble_degree (i : Fin 4) : degree R_wobble i = ![1,2,2,1] i := by
  unfold degree
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [R_wobble,R_WC]

theorem wobble_edges : pairingD R_wobble = 6 := by
  norm_num [pairingD, Fin.sum_univ_succ, wobble_degree]

set_option maxHeartbeats 1600000 in
/-- Solve the sixteen equations for the path using a common denominator of 133. -/
theorem wobble_resolvent : pairingS R_wobble = 2064 / 133 := by
  have hs : ∀ x y, R_wobble x y → R_wobble y x := by
    unfold R_wobble R_WC
    grind
  let Y : Matrix (Fin 4) (Fin 4) ℝ := (133 : ℝ)⁻¹ •
    !![180,6,216,138; 6,282,30,216; 216,30,282,6; 138,216,6,180]
  rw [evalS hs Y]
  · norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, Y, wobble_matrix, Matrix.vecHead, Matrix.vecTail]
  · rw [wobble_edges, wobble_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Y]

theorem wobble_data :
    (adjacency R_wobble).rank = 4 ∧ pairingD R_wobble = 6 ∧ pairingB R_wobble = 7 / 6 ∧
    c3Const R_wobble = -19388 / 6517 ∧ c4Const R_wobble = 8656 / 6517 ∧
    cStemConst R_wobble = -920 / 6517 := by
  have hb : pairingB R_wobble = 7 / 6 := by
    norm_num [pairingB, wobble_edges, Fin.sum_univ_succ, wobble_degree]
  have hc : cStemConst R_wobble = -920 / 6517 := by
    norm_num [cStemConst, kappa, hb, wobble_resolvent, g₂, r₂, wobble_edges,
      Fin.sum_univ_succ, wobble_degree, R_wobble, R_WC]
  exact ⟨wobble_rank, wobble_edges, hb, by norm_num [c3Const, hc, hb],
    by norm_num [c4Const, hc, hb], hc⟩

end PolymerFolding
