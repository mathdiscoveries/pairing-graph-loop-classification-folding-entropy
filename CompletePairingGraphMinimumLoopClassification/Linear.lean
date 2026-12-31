/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.OneSide

/-! # The linear coefficient in the minimal-block polynomials -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {B : ℕ}

theorem one_split (hs : ∀ x y, R x y → R y x) (hb : 0 < B) :
    blocks R B 1 = extras R B ∪ (extras R B).image Prod.swap := by
  ext ⟨u,v⟩
  rw [mem_blocks hb,Finset.mem_union,mem_extras hs]
  constructor
  · rintro ⟨h,d⟩
    have := h.1.1.lengths
    unfold defect at d
    by_cases e : u.length = B+1
    · exact Or.inl ((extra_iff (v := v) e (by omega) hb).mpr h)
    · exact Or.inr (Finset.mem_image.mpr ⟨(v,u),(mem_extras hs).mpr
        ((extra_iff (u := v) (v := u) (by omega) (by omega) hb).mpr (h.flip hs)),rfl⟩)
  · rintro (h|g)
    · exact ⟨(extra_iff h.1 h.2.1 hb).mp h,by unfold defect; have := h.1; have := h.2.1; omega⟩
    · obtain ⟨⟨a,c⟩,e,f⟩ := Finset.mem_image.mp g
      change (c,a) = (u,v) at f
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
      have h := (mem_extras hs).mp e
      exact ⟨((extra_iff h.1 h.2.1 hb).mp h).flip hs,
        by unfold defect; have := h.1; have := h.2.1; omega⟩

/-- Lemma 3(1) at defect one, including both orientations of the skip. -/
theorem one_defect (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (hb : 0 < B) :
    ((blocks R B 1).card : ℝ) = 4 * pairingB R * B * (pairingD R : ℝ)^B := by
  have hd : Disjoint (extras R B) ((extras R B).image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ h g
    obtain ⟨⟨a,c⟩,e,f⟩ := Finset.mem_image.mp g
    change (c,a) = (u,v) at f
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    have h₁ := ((mem_extras hs).mp h).1
    have h₂ := ((mem_extras hs).mp e).2.1
    omega
  rw [one_split hs hb,Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (Function.Involutive.injective Prod.swap_swap),
      Nat.cast_add,extras_card hs hne]
  ring

end PolymerFolding
