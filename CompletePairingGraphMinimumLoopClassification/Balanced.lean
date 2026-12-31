/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Doubles

/-! # Reduction of the second coefficient to balanced strings -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {B : ℕ}

theorem double_weight (hne : ∃ a b, R a b) :
    (Fintype.card (doubleMark R) : ℝ) = g₂ R * pairingD R := by
  let e : doubleMark R ≃ Σ x : α, {y // R x y} × {z // ¬ R x z} × {w // ¬ R x w} :=
    { toFun := fun p => ⟨p.val.1,⟨p.val.2.1,p.2.1⟩,⟨p.val.2.2.1,p.2.2.1⟩,
          ⟨p.val.2.2.2,p.2.2.2⟩⟩
      invFun := fun p => ⟨(p.1,p.2.1.1,p.2.2.1.1,p.2.2.2.1),
          p.2.1.2,p.2.2.1.2,p.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hd (x : α) : Fintype.card {y // R x y} = degree R x := by
    rw [Fintype.card_subtype,degree_card]
  have hl (x : α) : degree R x ≤ Fintype.card α := by
    rw [degree_card]
    exact Finset.card_le_univ _
  have hD : 0 < (pairingD R : ℝ) := by exact_mod_cast edges_pos hne
  rw [Fintype.card_congr e,Fintype.card_sigma,g₂,div_mul_cancel₀ _ hD.ne']
  simp only [Fintype.card_prod,Fintype.card_subtype_compl,hd,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_sub (hl _),sq]

theorem doubles_card (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (B : ℕ) :
    ((doubles R B).card : ℝ) =
      (2*pairingB R^2*B*(B-1 : ℝ) + B*g₂ R) * (pairingD R : ℝ)^B := by
  induction B with
  | zero => simp [doubles]
  | succ n ih =>
    rw [doubles_step hs]
    push_cast
    rw [ih,marked_eq R hne,double_weight hne,extras_card hs hne,pow_succ]
    ring

/-- The remaining defect-two case has one skip on each strand. -/
def balanced (R : α → α → Prop) [DecidableRel R] (B : ℕ) :=
  (blocks R B 2).filter fun p => p.1.length = p.2.length

theorem mem_balanced {u v : List α} (hb : 0 < B) :
    (u,v) ∈ balanced R B ↔ MinimalBlock R B u v ∧ u.length = B+1 ∧ v.length = B+1 := by
  rw [balanced,Finset.mem_filter,mem_blocks hb]
  simp only [defect]
  constructor
  · rintro ⟨⟨h,e⟩,f⟩
    exact ⟨h,by omega,by omega⟩
  · rintro ⟨h,l,r⟩
    exact ⟨⟨h,by omega⟩,by omega⟩

theorem partition_two (hs : ∀ x y, R x y → R y x) (hb : 0 < B) :
    blocks R B 2 = doubles R B ∪ ((doubles R B).image Prod.swap ∪ balanced R B) := by
  ext ⟨u,v⟩
  rw [mem_blocks hb,Finset.mem_union,Finset.mem_union,mem_doubles hs,mem_balanced hb]
  constructor
  · rintro ⟨h,d⟩
    have := h.1.1.lengths
    unfold defect at d
    by_cases e : u.length = B+2
    · exact Or.inl ((two_iff (v := v) e (by omega) hb).mpr h)
    right
    by_cases f : v.length = B+2
    · exact Or.inl (Finset.mem_image.mpr ⟨(v,u),(mem_doubles hs).mpr
        ((two_iff (v := u) f (by omega) hb).mpr (h.flip hs)),rfl⟩)
    exact Or.inr ⟨h,by omega,by omega⟩
  · rintro (h|g|⟨h,l,r⟩)
    · exact ⟨(two_iff h.1 h.2.1 hb).mp h,by unfold defect; have := h.1; have := h.2.1; omega⟩
    · obtain ⟨⟨a,c⟩,e,f⟩ := Finset.mem_image.mp g
      change (c,a) = (u,v) at f
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
      have h := (mem_doubles hs).mp e
      exact ⟨((two_iff h.1 h.2.1 hb).mp h).flip hs,
        by unfold defect; have := h.1; have := h.2.1; omega⟩
    · exact ⟨h,by unfold defect; omega⟩

/-- Both orientations of the one-sided contribution in Lemma 3(2). -/
theorem two_defect (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (hb : 0 < B) :
    ((blocks R B 2).card : ℝ) =
      (4*pairingB R^2*B*(B-1 : ℝ) + 2*B*g₂ R) * (pairingD R : ℝ)^B + (balanced R B).card := by
  have hd {u v : List α} (h : (u,v) ∈ (doubles R B).image Prod.swap) :
      u.length = B ∧ v.length = B+2 := by
    obtain ⟨⟨a,c⟩,e,f⟩ := Finset.mem_image.mp h
    change (c,a) = (u,v) at f
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    have h := (mem_doubles hs).mp e
    exact ⟨h.2.1,h.1⟩
  rw [partition_two hs hb,Finset.card_union_of_disjoint,Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (Function.Involutive.injective Prod.swap_swap),
      Nat.cast_add,Nat.cast_add,doubles_card hs hne]
  · ring
  · apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ h g
    have := (hd h).1
    have := ((mem_balanced hb).mp g).2.1
    omega
  · apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ h g
    have := ((mem_doubles hs).mp h).1
    rcases Finset.mem_union.mp g with g|g
    · have := (hd g).1; omega
    · have := ((mem_balanced hb).mp g).2.1; omega

end PolymerFolding
