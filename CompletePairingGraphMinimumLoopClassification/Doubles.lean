/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Double

/-! # Disjoint enumeration of one-sided double skips -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {B : ℕ} {u v : List α}

local instance markedType₂ (R : α → α → Prop) [DecidableRel R] : Fintype (marked R) := by
  unfold marked
  infer_instance

/-- A partner followed by two rejections of the same letter. -/
abbrev doubleMark (R : α → α → Prop) :=
  {p : α × α × α × α // R p.1 p.2.1 ∧ ¬ R p.1 p.2.2.1 ∧ ¬ R p.1 p.2.2.2}

def attachDouble (R : α → α → Prop) : doubleMark R × Strings α → Strings α :=
  fun z => (z.1.val.2.1::z.1.val.2.2.1::z.1.val.2.2.2::z.2.1,z.1.val.1::z.2.2)

/-- Enumeration in the order of the three cases of TwoExtra.split. -/
def doubles (R : α → α → Prop) [DecidableRel R] : ℕ → Finset (Strings α)
  | 0 => ∅
  | B+1 => (Finset.univ ×ˢ doubles R B).image (attachPair R) ∪
      ((Finset.univ ×ˢ extras R B).image (attachMark R) ∪
      (Finset.univ ×ˢ strands R B 0).image (attachDouble R))

theorem mem_doubles (hs : ∀ x y, R x y → R y x) :
    (u,v) ∈ doubles R B ↔ TwoExtra R B u v := by
  induction B generalizing u v with
  | zero =>
    simp only [doubles,Finset.notMem_empty,false_iff]
    rintro ⟨hl,hr,g,f⟩
    rw [List.eq_nil_of_length_eq_zero hr] at f
    apply f
    generalize u.tail = t
    induction t with
    | nil => exact .nil
    | cons x t ih => exact .left x ih
  | succ B ih =>
    rw [doubles,Finset.mem_union,Finset.mem_union]
    constructor
    · rintro (h|h|h)
      · obtain ⟨⟨⟨⟨x,y⟩,e⟩,w,z⟩,hm,he⟩ := Finset.mem_image.mp h
        change (x::w,y::z) = (u,v) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact (ih.mp (Finset.mem_product.mp hm).2).extend e
      · obtain ⟨⟨⟨⟨y,x,a⟩,e,f⟩,w,z⟩,hm,he⟩ := Finset.mem_image.mp h
        change (x::a::w,y::z) = (u,v) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ((mem_extras hs).mp (Finset.mem_product.mp hm).2).add_mark
          (hs _ _ e) (fun h => f (hs _ _ h))
      · obtain ⟨⟨⟨⟨y,x,a,b⟩,e,f,j⟩,w,z⟩,hm,he⟩ := Finset.mem_image.mp h
        change (x::a::b::w,y::z) = (u,v) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        obtain ⟨g,l,r⟩ := strands_full (Finset.mem_product.mp hm).2
        exact add_double l r g (hs _ _ e) (fun h => f (hs _ _ h)) (fun h => j (hs _ _ h))
    · intro h
      obtain ⟨x,y,p,t,rfl,rfl,e,g⟩ := h.split
      rcases g with g | ⟨z,a,rfl,f,g⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨(⟨(x,y),e⟩,(p,t)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,ih.mpr g⟩,rfl⟩)
      right
      rcases g with g | ⟨w,b,rfl,j,l,r,g⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨(⟨(y,x,z),hs _ _ e,fun h => f (hs _ _ h)⟩,(a,t)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,(mem_extras hs).mpr g⟩,rfl⟩)
      · have h₀ : (b,t) ∈ strands R B 0 := by
          have d : defect b t B = 0 := by simp [defect,l,r,two_mul]
          simpa only [d,slack,pad] using g.encoded
        exact Or.inr (Finset.mem_image.mpr ⟨(⟨(y,x,z,w),hs _ _ e,fun h => f (hs _ _ h),
          fun h => j (hs _ _ h)⟩,(b,t)),Finset.mem_product.mpr ⟨Finset.mem_univ _,h₀⟩,rfl⟩)

theorem doubles_step (hs : ∀ x y, R x y → R y x) (B : ℕ) :
    (doubles R (B+1)).card = pairingD R * (doubles R B).card +
      (markedCount R * (extras R B).card + Fintype.card (doubleMark R) * pairingD R ^ B) := by
  have hi : Function.Injective (attachPair R) := by
    rintro ⟨⟨⟨x,y⟩,hx⟩,u,v⟩ ⟨⟨⟨a,b⟩,ha⟩,w,z⟩
    simp [attachPair]
    grind
  have hj : Function.Injective (attachMark R) := by
    rintro ⟨⟨⟨x,y,c⟩,hx⟩,u,v⟩ ⟨⟨⟨a,b,d⟩,ha⟩,w,z⟩
    simp [attachMark]
    grind
  have hk : Function.Injective (attachDouble R) := by
    rintro ⟨⟨⟨x,y,c,i⟩,hx⟩,u,v⟩ ⟨⟨⟨a,b,d,j⟩,ha⟩,w,z⟩
    simp [attachDouble]
    grind
  have h₀ : (strands R B 0).card = pairingD R ^ B := by
    induction B with
    | zero => simp [strands]
    | succ n ih =>
      rw [strands_succ,pow_succ']
      simpa [slack,pad] using congrArg (pairingD R * ·) ih
  have hp : Fintype.card {p : α × α // R p.1 p.2} = pairingD R := by
    unfold pairingD degree
    rw [Fintype.card_subtype]
    simpa using Fintype.sum_prod_type (fun p : α × α => if R p.1 p.2 then (1:ℕ) else 0)
  rw [doubles,Finset.card_union_of_disjoint,Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ hi,Finset.card_image_of_injective _ hj,
    Finset.card_image_of_injective _ hk]
  · simp only [Finset.card_product,Finset.card_univ,h₀,hp,markedCount,Nat.card_eq_fintype_card]
  · apply Finset.disjoint_left.mpr
    intro p h g
    obtain ⟨⟨⟨⟨x,y,c⟩,e⟩,u,v⟩,hm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨⟨⟨b,a,d,i⟩,f⟩,w,z⟩,hn,he⟩ := Finset.mem_image.mp g
    simp only [attachMark,attachDouble,Prod.mk.injEq,List.cons.injEq] at he
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := he
    exact ((mem_extras hs).mp (Finset.mem_product.mp hm).2).2.2.2
      (strands_full (Finset.mem_product.mp hn).2).1
  · apply Finset.disjoint_left.mpr
    intro p h g
    obtain ⟨⟨⟨⟨x,y⟩,e⟩,u,v⟩,hm,rfl⟩ := Finset.mem_image.mp h
    have ha := ((mem_doubles hs).mp (Finset.mem_product.mp hm).2).2.2.2
    rcases Finset.mem_union.mp g with g|g
    · obtain ⟨⟨⟨⟨b,a,d⟩,f⟩,w,z⟩,hn,he⟩ := Finset.mem_image.mp g
      simp only [attachMark,attachPair,Prod.mk.injEq,List.cons.injEq] at he
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
      exact ha ((mem_extras hs).mp (Finset.mem_product.mp hn).2).2.2.1
    · obtain ⟨⟨⟨⟨b,a,d,i⟩,f⟩,w,z⟩,hn,he⟩ := Finset.mem_image.mp g
      simp only [attachDouble,attachPair,Prod.mk.injEq,List.cons.injEq] at he
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
      exact ha (.left i (strands_full (Finset.mem_product.mp hn).2).1)

end PolymerFolding
