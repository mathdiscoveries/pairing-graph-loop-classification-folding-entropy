/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Runs
public import Mathlib.Data.Fintype.Sigma

/-! # Counting words by sparse descriptions and edge labels -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {l n m s : ℕ}

/-- For a fixed matching the arc labels and free letters determine the word. -/
theorem label_bound {M : Finset (Fin n × Fin n)} (w : Fin n → α) (h : IsFold R l w M) :
    Fintype.card {v : Fin n → α // IsFold R l v M} ≤
      pairingD R ^ M.card * Fintype.card α ^ (n-2*M.card) := by
  let P := {p : α × α // R p.1 p.2}
  have hP : Fintype.card P = pairingD R := by
    unfold P pairingD degree
    rw [Fintype.card_subtype]
    simpa using Fintype.sum_prod_type (fun p : α × α => if R p.1 p.2 then (1:ℕ) else 0)
  let F (v : {v : Fin n → α // IsFold R l v M}) : (↥M → P) × (↥(gaps M) → α) :=
    (fun p => ⟨(v.val p.val.1, v.val p.val.2), (v.property.1 p.val p.property).2⟩,
      fun i => v.val i.val)
  have hi : Function.Injective F := by
    intro u v e
    apply Subtype.ext
    funext i
    by_cases hg : i ∈ gaps M
    · exact congrFun (congrArg Prod.snd e) ⟨i,hg⟩
    rcases Finset.mem_union.mp (Finset.notMem_compl.mp hg) with hp|hp
    · obtain ⟨p,hpM,rfl⟩ := Finset.mem_image.mp hp
      exact congrArg (fun a : P => a.val.1) (congrFun (congrArg Prod.fst e) ⟨p,hpM⟩)
    · obtain ⟨p,hpM,rfl⟩ := Finset.mem_image.mp hp
      exact congrArg (fun a : P => a.val.2) (congrFun (congrArg Prod.fst e) ⟨p,hpM⟩)
  simpa only [Fintype.card_prod,Fintype.card_fun,hP,Fintype.card_coe,gap_count h] using
    Fintype.card_le_of_injective F hi

/-- The finite set of all subsets of `Fin n` with at most `s` elements. -/
def choices (n s : ℕ) := Finset.univ.filter fun a : Finset (Fin n) => a.card ≤ s

theorem sparse_bound (R : α → α → Prop) [DecidableRel R] (hl : 0 < l) (m s : ℕ) :
    N_fold R l m s ≤ (choices (2*m+s) s).card^2 *
      (pairingD R^m * Fintype.card α^s) := by
  let n := 2*m+s
  let U := {M : Finset (Fin n × Fin n) // M.card = m ∧ ∃ w, IsFold R l w M}
  let V (M : U) := {v : Fin n → α // IsFold R l v M.val}
  have hc (M : U) : Fintype.card (V M) ≤ pairingD R^m * Fintype.card α^s := by
    obtain ⟨w,h⟩ := M.property.2
    simpa [V,M.property.1,n] using label_bound w h
  have hg (M : U) : (gaps M.val).card = s := by
    obtain ⟨w,h⟩ := M.property.2
    rw [gap_count h,M.property.1]
    unfold n
    omega
  let F (M : U) : ↥(choices n s) × ↥(choices n s) :=
    (⟨starts M.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (start_count M.property.2.choose_spec hl).trans_eq (hg M)⟩⟩,
     ⟨gaps M.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hg M).le⟩⟩)
  have hi : Function.Injective F := fun M N e =>
    Subtype.ext (sparse_unique M.property.2.choose_spec N.property.2.choose_spec hl
      (congrArg (fun x => x.1.val) e) (congrArg (fun x => x.2.val) e))
  have hu : Fintype.card U ≤ (choices n s).card^2 := by
    simpa only [Fintype.card_prod,Fintype.card_coe,sq] using Fintype.card_le_of_injective F hi
  let G (w : Accepted R l m n) : Σ M : U, V M :=
    ⟨⟨w.property.choose,w.property.choose_spec.2,w.val,w.property.choose_spec.1⟩,
      w.val,w.property.choose_spec.1⟩
  have hin : Function.Injective G := fun _ _ e => Subtype.ext (congrArg
    (fun x : Σ M : U, V M => x.2.val) e)
  have hb := Nat.card_le_card_of_injective G hin
  rw [Nat.card_eq_fintype_card (α := Σ M : U, V M),Fintype.card_sigma] at hb
  exact hb.trans ((Finset.sum_le_sum (fun M _ => hc M)).trans (by
    simpa using Nat.mul_le_mul_right (pairingD R^m * Fintype.card α^s) hu))

theorem choices_bound (n s : ℕ) {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    (choices n s).card * x^s ≤ (1+x)^n := by
  have he := Finset.prod_one_add (f := fun _ : Fin n => x) Finset.univ
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  rw [he,← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show choices n s ⊆ Finset.univ.powerset from fun a _ =>
      Finset.mem_powerset.mpr (Finset.subset_univ a)) fun _ _ _ => by positivity)
  exact Finset.sum_le_sum fun a ha => pow_le_pow_of_le_one hx.le hu (Finset.mem_filter.mp ha).2

end PolymerFolding
