/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Guards
public import CompletePairingGraphMinimumLoopClassification.Tail

/-! # Total block weight and the part charged for synchronization -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {B : ℕ} {x : ℝ}

theorem short_sum (hb : 0 < B) (R : α → α → Prop) [DecidableRel R] (x : ℝ)
    (P : Strings α → Prop) :
    pairMass x B ((shortCuts R B).filter P) =
    ∑ j ∈ range 3, (((blocks R B j).filter P).card : ℝ)*x^j := by
  unfold pairMass shortCuts
  rw [filter_biUnion,sum_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => x^j) (fun p hp => by
      rw [((mem_blocks hb).mp (mem_filter.mp hp).1).2]),sum_const,nsmul_eq_mul]
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hp gp
    exact ne (((mem_blocks hb).mp (mem_filter.mp hp).1).2.symm.trans
      ((mem_blocks hb).mp (mem_filter.mp gp).1).2)

theorem total_short (hb : 0 < B) (R : α → α → Prop) [DecidableRel R] (x : ℝ) :
    pairMass x B (shortCuts R B) =
    ∑ j ∈ range 3, ((blocks R B j).card : ℝ)*x^j := by
  simpa using short_sum hb R x (fun _ => True)

theorem charge_bound (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hpos : 0 < pairingB R) (hx : 0 < x) (hb : 0 < B) :
    charge R B x ≤ (pairingD R : ℝ)^B *
      (16*pairingB R*(pairingD R : ℝ)^4*x + (2*B*Fintype.card α*x)^2) := by
  let A (j : ℕ) := (blocks R B j).filter fun p => Needs R B p.1 p.2
  have hz : A 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨u,v⟩ h
    obtain ⟨f,d⟩ := mem_filter.mp h
    have e := ((mem_blocks hb).mp f).2
    change Needs R B u v at d
    unfold Needs defect at d
    unfold defect at e
    omega
  have ho : A 1 ⊆ exposedCuts R B ∪ (exposedCuts R B).image Prod.swap := by
    rintro ⟨u,v⟩ h
    obtain ⟨f,d⟩ := mem_filter.mp h
    obtain ⟨g,e⟩ := (mem_blocks hb).mp f
    change Needs R B u v at d
    rcases d with y|⟨l,r,k⟩|⟨l,r,k⟩
    · omega
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_extras hs).mpr
        ((extra_iff l r hb).mpr g),k⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨(mem_extras hs).mpr
        ((extra_iff l r hb).mpr (g.flip hs)),k⟩,rfl⟩)
  have h₁ : ((A 1).card : ℝ) ≤ 16*pairingB R*(pairingD R : ℝ)^4*(pairingD R : ℝ)^B := by
    have g := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card ho).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)))
    rw [Nat.cast_add] at g
    linarith [exposed_bound hs hne hr hpos B]
  have h₂ : ((A 2).card : ℝ) ≤ (2*B:ℝ)^2*Fintype.card α^2*(pairingD R : ℝ)^B := by
    have g := (card_filter_le (blocks R B 2) (fun p => Needs R B p.1 p.2)).trans
      ((blocks_bound R B 2).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (slots_pow (by omega : 0 < 2*B) 2))))
    exact_mod_cast g
  unfold charge
  rw [short_sum hb,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  change 0 + ((A 0).card : ℝ)*x^0 + (A 1).card*x^1 + (A 2).card*x^2 ≤ _
  rw [hz,card_empty,Nat.cast_zero,pow_one]
  linarith [mul_le_mul_of_nonneg_right h₁ hx.le,mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]

end PolymerFolding
