/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Weights
public import CompletePairingGraphMinimumLoopClassification.Sparse

/-! # An upper bound from a two-state calculation -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {l m s : ℕ}

theorem fold_mass {M : Finset (Fin (2*m+s) × Fin (2*m+s))}
    {w : Fin (2*m+s) → α} (h : IsFold R l w M) (hc : M.card = m) (hl : 0 < l)
    (x : ℝ) : mass x 0 (shape M) = ((1-x)^2)^s * x^(2*m) := by
  have hg : (gaps M).card = s := by rw [gap_count h,hc]; omega
  rw [mass_eq x 0 (shape M) (by norm_num) ?_]
  · rw [← Finset.prod_mul_prod_compl (gaps M)]
    have e : ∏ i ∈ gaps M, wt x (shape M i) = ∏ _i ∈ gaps M, (1-x)^2 :=
      Finset.prod_congr rfl fun i hi => if_pos ((shape_gap M i).mpr hi)
    have f : ∏ i ∈ (gaps M)ᶜ, wt x (shape M i) = ∏ _i ∈ (gaps M)ᶜ, x :=
      Finset.prod_congr rfl fun i hi => if_neg (mt (shape_gap M i).mp (Finset.mem_compl.mp hi))
    rw [e,f,Finset.prod_const,Finset.prod_const,Finset.card_compl,Fintype.card_fin,hg]
    simp
  · intro i hi
    have ho := (shape_open _ _).mp hi
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp ho
    have := (h.1 p hp).1
    let j : Fin (2*m+s) := ⟨i.val+1,by omega⟩
    refine ⟨j,rfl,?_⟩
    by_cases hj : j ∈ gaps M
    · rw [(shape_gap _ _).mpr hj]; decide
    · rw [(shape_open _ _).mpr (after_open h hl ho rfl hj)]; decide

variable [Fintype α] [DecidableRel R]

theorem weighted_count (R : α → α → Prop) [DecidableRel R] (hl : 0 < l) (m s : ℕ)
    {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    (N_fold R l m s:ℝ) * (((1-x)^2)^s * x^(2*m)) ≤
      (pairingD R:ℝ)^m * (Fintype.card α:ℝ)^s := by
  let n := 2*m+s
  let U := {M : Finset (Fin n × Fin n) // M.card = m ∧ ∃ w, IsFold R l w M}
  let V (M : U) := {v : Fin n → α // IsFold R l v M.val}
  have hc (M : U) : Fintype.card (V M) ≤ pairingD R^m * Fintype.card α^s := by
    obtain ⟨w,h⟩ := M.property.2
    simpa [V,M.property.1,n] using label_bound w h
  let F (M : U) := shape M.val
  have hi : Function.Injective F := by
    intro M N e
    change shape M.val = shape N.val at e
    apply Subtype.ext
    apply matching_unique M.property.2.choose_spec N.property.2.choose_spec
    · ext i
      rw [← shape_open,← shape_open,e]
    · ext i
      rw [← shape_gap,← shape_gap,e]
  have hu' : (Fintype.card U:ℝ) * (((1-x)^2)^s * x^(2*m)) ≤ 1 := by
    calc
      _ = ∑ M : U, mass x 0 (F M) := by
        rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
        exact Finset.sum_congr rfl fun M _ =>
          (fold_mass M.property.2.choose_spec M.property.1 hl x).symm
      _ ≤ ∑ w : Fin n → Fin 3, mass x 0 w := by
        rw [← Finset.sum_image hi.injOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          mass_nonneg hx _ _
      _ ≤ _ := by simpa using mass_le hx hu 0 n
  let G (w : Accepted R l m n) : Σ M : U, V M :=
    ⟨⟨w.property.choose,w.property.choose_spec.2,w.val,w.property.choose_spec.1⟩,
      w.val,w.property.choose_spec.1⟩
  have hin : Function.Injective G := fun _ _ e => Subtype.ext (congrArg
    (fun x : Σ M : U, V M => x.2.val) e)
  have hb := Nat.card_le_card_of_injective G hin
  rw [Nat.card_eq_fintype_card (α := Σ M : U, V M),Fintype.card_sigma] at hb
  have hb' : N_fold R l m s ≤ Fintype.card U * (pairingD R^m * Fintype.card α^s) :=
    hb.trans ((Finset.sum_le_sum (fun M _ => hc M)).trans_eq (by simp))
  have hb'' := Nat.cast_le (α := ℝ) |>.mpr hb'
  push_cast at hb''
  refine (mul_le_mul_of_nonneg_right hb'' (by positivity :
    0 ≤ ((1-x)^2)^s * x^(2*m))).trans ?_
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) hu'

end PolymerFolding
