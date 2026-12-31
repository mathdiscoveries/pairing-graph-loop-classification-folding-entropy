/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Copies
public import CompletePairingGraphMinimumLoopClassification.Limit
public import CompletePairingGraphMinimumLoopClassification.Resolvent

/-! # Invariance under uniform alphabet replication -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

theorem copied_count {α : Type*} [Fintype α] (R : α → α → Prop) (r l m s : ℕ) :
    N_fold (blowUp R r) l m s = r ^ (2 * m + s) * N_fold R l m s := by
  let n := 2*m+s
  let E : Accepted (blowUp R r) l m n ≃ (Fin n → Fin r) × Accepted R l m n :=
    { toFun w := (fun i => (w.val i).2, ⟨fun i => (w.val i).1, w.property⟩)
      invFun x := ⟨fun i => (x.2.val i, x.1 i), x.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := Nat.card_congr E
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n → Fin r), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

theorem normalized_length {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => ((2*m+⌊t*m⌋₊ : ℕ) : ℝ) / m) atTop (𝓝 (2+t)) := by
  have hf : Tendsto (fun m : ℕ => (⌊t*m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  apply (hf.const_add 2).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  push_cast
  field_simp

/-- Part 4.1. Blow-ups multiply word counts by the number of independent
copy labels, translate the rate, and preserve the Class III coefficients. -/
theorem blowUp_law.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (r : ℕ) (hr : 1 ≤ r) :
    (∀ l m s, N_fold (blowUp R r) l m s = r ^ (2 * m + s) * N_fold R l m s) ∧
    (∀ l, ∀ t : ℝ, 0 < t → G_fold (blowUp R r) l t = G_fold R l t + (2 + t) * Real.log r) ∧
    (2 ≤ (adjacency R).rank →
      2 ≤ (adjacency (blowUp R r)).rank ∧
      (Fintype.card (α × Fin r) : ℝ) / (4 * pairingB (blowUp R r)) =
        (Fintype.card α : ℝ) / (4 * pairingB R) ∧
      cStemConst (blowUp R r) = cStemConst R ∧ c4Const (blowUp R r) = c4Const R ∧
      c3Const (blowUp R r) = c3Const R) := by
  let i : Fin r := ⟨0,hr⟩
  have hne' : ∃ x y, blowUp R r x y := by
    obtain ⟨x,y,h⟩ := hne
    exact ⟨(x,i),(y,i),h⟩
  refine ⟨copied_count R r,?_,?_⟩
  · intro l t ht
    apply tendsto_nhds_unique (limit_sup hne' l ht).1
    apply ((limit_sup hne l ht).1.add ((normalized_length ht).mul_const (Real.log r))).congr'
    filter_upwards [eventually_ge_atTop (max 1 ⌈(l : ℝ)/t⌉₊)] with m hm
    have hN := count_pos (m := m) hne (floor_room ht hm)
    rw [copied_count, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  intro hrank
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hrow : 2 ≤ (adjacency (blowUp R r)).rank := by
    rw [copy_adj]
    exact hrank.trans (Matrix.rank_submatrix_le (copyMatrix r (adjacency R))
      (fun x => (x,i)) (fun x => (x,i)))
  obtain ⟨E,f,he,ht,hf⟩ := eigenbasis_data hsym hne hrank
  obtain ⟨Y,hy⟩ := (positive_series E f he ht hf).1.2
    (Matrix.of (fun _ _ : α => (1 : ℝ)) - adjacency R)
  have hs := copy_resolvent R r hsym hr Y hy
  obtain ⟨hb,hg,hv⟩ := copy_moments R r hr
  have hk : kappa (blowUp R r) = (r : ℝ)^2 * kappa R := by
    rw [kappa,kappa,hg,hv,hb,hs]
    ring
  have hc : cStemConst (blowUp R r) = cStemConst R := by
    rw [cStemConst,cStemConst,hk,hb,mul_pow, mul_left_comm (16 : ℝ),mul_div_mul_left _ _
      (pow_ne_zero _ hr')]
  have hq' : (Fintype.card (α × Fin r) : ℝ) / (4 * pairingB (blowUp R r)) =
        (Fintype.card α : ℝ) / (4 * pairingB R) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,hb,mul_left_comm (4 : ℝ),
      mul_comm _ (r : ℝ),mul_div_mul_left _ _ hr']
  exact ⟨hrow,hq',hc,by rw [c4Const,c4Const,hc,hq'],by rw [c3Const,c3Const,hc,hq']⟩

end PolymerFolding
