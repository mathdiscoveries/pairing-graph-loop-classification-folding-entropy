/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Extra
public import CompletePairingGraphMinimumLoopClassification.Stem

/-! # Enumerating skips on one side -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {B : ℕ} {u v : List α}

local instance markedType (R : α → α → Prop) [DecidableRel R] : Fintype (marked R) := by
  unfold marked
  infer_instance

/-- Choose a partner and a rejected letter for a given right letter. -/
def attachMark (R : α → α → Prop) : marked R × Strings α → Strings α :=
  fun z => (z.1.val.2.1::z.1.val.2.2::z.2.1,z.1.val.1::z.2.2)

/-- A single skip on the left, either inherited or just before the last pair. -/
def extras (R : α → α → Prop) [DecidableRel R] : ℕ → Finset (Strings α)
  | 0 => ∅
  | B+1 => (Finset.univ ×ˢ extras R B).image (attachPair R) ∪
      (Finset.univ ×ˢ strands R B 0).image (attachMark R)

theorem mem_extras (hs : ∀ x y, R x y → R y x) :
    (u,v) ∈ extras R B ↔ Extra R B u v := by
  induction B generalizing u v with
  | zero =>
    simp only [extras,Finset.notMem_empty,false_iff]
    rintro ⟨hl,hr,g,f⟩
    cases u with
    | nil => simp at hl
    | cons x w =>
      have e : w = [] := List.eq_nil_of_length_eq_zero (by simpa only [List.length_cons,Nat.succ.injEq] using hl)
      subst w
      rw [List.eq_nil_of_length_eq_zero hr] at f
      exact f .nil
  | succ B ih =>
    rw [extras,Finset.mem_union]
    constructor
    · rintro (h|h)
      · obtain ⟨⟨⟨⟨x,y⟩,e⟩,w,z⟩,hm,he⟩ := Finset.mem_image.mp h
        change (x::w,y::z) = (u,v) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact (ih.mp (Finset.mem_product.mp hm).2).extend e
      · obtain ⟨⟨⟨⟨y,x,a⟩,e,f⟩,w,z⟩,hm,he⟩ := Finset.mem_image.mp h
        change (x::a::w,y::z) = (u,v) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        obtain ⟨g,l,r⟩ := strands_full (Finset.mem_product.mp hm).2
        exact extra_mark l r g (hs _ _ e) (fun h => f (hs _ _ h))
    · intro h
      obtain ⟨x,y,w,t,rfl,rfl,e,g⟩ := h.split
      rcases g with g | ⟨z,a,rfl,f,l,r,g⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨(⟨(x,y),e⟩,(w,t)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,ih.mpr g⟩,rfl⟩)
      · have h₀ : (a,t) ∈ strands R B 0 := by
          have d : defect a t B = 0 := by simp [defect,l,r,two_mul]
          simpa only [d,slack,pad] using g.encoded
        exact Or.inr (Finset.mem_image.mpr ⟨(⟨(y,x,z),hs _ _ e,fun h => f (hs _ _ h)⟩,(a,t)),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,h₀⟩,rfl⟩)

theorem extras_step (hs : ∀ x y, R x y → R y x) (B : ℕ) :
    (extras R (B+1)).card = pairingD R * (extras R B).card + markedCount R * pairingD R ^ B := by
  have hi : Function.Injective (attachPair R) := by
    rintro ⟨⟨⟨x,y⟩,hx⟩,u,v⟩ ⟨⟨⟨a,b⟩,ha⟩,w,z⟩
    simp [attachPair]
    grind
  have hj : Function.Injective (attachMark R) := by
    rintro ⟨⟨⟨x,y,c⟩,hx⟩,u,v⟩ ⟨⟨⟨a,b,d⟩,ha⟩,w,z⟩
    simp [attachMark]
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
  rw [extras,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ hi,
    Finset.card_image_of_injective _ hj,Finset.card_product,Finset.card_product,
    Finset.card_univ,Finset.card_univ,h₀,hp,markedCount,Nat.card_eq_fintype_card]
  apply Finset.disjoint_left.mpr
  intro p h g
  obtain ⟨⟨⟨⟨x,y⟩,e⟩,u,v⟩,hm,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨⟨⟨⟨b,a,c⟩,f⟩,w,z⟩,hn,he⟩ := Finset.mem_image.mp g
  change (a::c::w,b::z) = (x::u,y::v) at he
  simp only [Prod.mk.injEq,List.cons.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
  exact ((mem_extras hs).mp (Finset.mem_product.mp hm).2).2.2.2
    (strands_full (Finset.mem_product.mp hn).2).1

theorem extras_card (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (B : ℕ) :
    ((extras R B).card : ℝ) = 2 * pairingB R * B * (pairingD R : ℝ)^B := by
  induction B with
  | zero => simp [extras]
  | succ n ih =>
    rw [extras_step hs]
    push_cast
    rw [ih,marked_eq R hne,pow_succ]
    ring

end PolymerFolding
