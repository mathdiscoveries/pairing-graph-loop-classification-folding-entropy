/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Blocks

/-! # Counting pairs of strings at a minimal cut -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {u v : List α} {B j m : ℕ}

/-- Distinct pairs whose maximum alignment uses m pairs and leaves j gaps. -/
def optimal (R : α → α → Prop) [DecidableRel R] (m j : ℕ) :=
  (slack (strands R m) j).filter fun p => Longest R p.1 p.2 m ∧ defect p.1 p.2 m = j

theorem mem_optimal :
    (u,v) ∈ optimal R m j ↔ Longest R u v m ∧ defect u v m = j := by
  refine ⟨fun e => (Finset.mem_filter.mp e).2,?_⟩
  rintro ⟨h,rfl⟩
  exact Finset.mem_filter.mpr ⟨h.1.encoded,h,rfl⟩

theorem optimal_bound (R : α → α → Prop) [DecidableRel R] (m j : ℕ) :
    (optimal R m j).card ≤ slots (2*m+2) j * Fintype.card α ^ j * pairingD R ^ m :=
  (Finset.card_filter_le _ _).trans
    (pad_bound pushL (pad_bound pushR (strands_bound R m)) j)

theorem blocks_sub (R : α → α → Prop) [DecidableRel R] (hb : 0 < B) (j : ℕ) :
    blocks R B j ⊆ optimal R B j := by
  rintro ⟨u,v⟩ h
  obtain ⟨e,g⟩ := (mem_blocks hb).mp h
  exact mem_optimal.mpr ⟨e.1,g⟩

/-- Union bound over the defect of the first block. -/
theorem cut_bound (R : α → α → Prop) [DecidableRel R] (hb : 0 < B) (m j : ℕ) :
    (optimal R (m+B) j).card ≤ ∑ i ∈ Finset.range (j+1),
      (blocks R B i).card * (optimal R m (j-i)).card := by
  let join (p : Strings α × Strings α) : Strings α :=
    (p.2.1 ++ p.1.1,p.2.2 ++ p.1.2)
  let A (i : ℕ) := (blocks R B i ×ˢ optimal R m (j-i)).image join
  have hs : optimal R (m+B) j ⊆ (Finset.range (j+1)).biUnion A := by
    rintro ⟨U,V⟩ h
    obtain ⟨g,hj⟩ := mem_optimal.mp h
    obtain ⟨u,v,a,c,rfl,rfl,h₁,h₂⟩ := minimal_cut g hb
    have e : j = defect a c B + defect u v m := by
      have p := h₁.1.lengths
      have q := h₂.1.1.lengths
      simp only [defect,List.length_append] at hj ⊢
      omega
    refine Finset.mem_biUnion.mpr ⟨defect a c B,Finset.mem_range.mpr (by omega),?_⟩
    exact Finset.mem_image.mpr ⟨((a,c),(u,v)),Finset.mem_product.mpr
      ⟨(mem_blocks hb).mpr ⟨h₂,rfl⟩,mem_optimal.mpr ⟨h₁,by omega⟩⟩,rfl⟩
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.card_product]
  exact Finset.card_image_le

end PolymerFolding
