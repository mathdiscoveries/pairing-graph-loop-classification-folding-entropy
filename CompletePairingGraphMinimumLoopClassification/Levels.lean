/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Shift

/-! # Enumeration by the two terminal letters -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Shift

open Finset

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R] {B : ℕ}

/-- Prepend one position to both strands, stored in reverse order. -/
def add : (α × α) × Strings α → Strings α :=
  fun p => (p.1.1::p.2.1,p.1.2::p.2.2)

theorem injective_add : Function.Injective (add (α := α)) := by
  rintro ⟨⟨x,y⟩,u,v⟩ ⟨⟨a,b⟩,w,z⟩
  simp [add]
  grind

/-- All pairs of equal length B, independently of the pairing rule. -/
def levels (α : Type*) [Fintype α] : ℕ → Finset (Strings α)
  | 0 => {([],[])}
  | B+1 => (univ ×ˢ levels α B).image add

theorem mem_levels {u v : List α} :
    (u,v) ∈ levels α B ↔ u.length = B ∧ v.length = B := by
  induction B generalizing u v with
  | zero => simp [levels]
  | succ B ih =>
    rw [levels]
    constructor
    · intro h
      obtain ⟨⟨⟨x,y⟩,w,z⟩,e,f⟩ := mem_image.mp h
      change (x::w,y::z) = (u,v) at f
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
      obtain ⟨l,r⟩ := ih.mp (mem_product.mp e).2
      simp [l,r]
    · cases u <;> cases v <;> simp only [List.length_nil,List.length_cons,Nat.succ.injEq,
        Nat.zero_ne_add_one,false_and,and_false,false_implies]
      rename_i x w y z
      intro h
      exact mem_image.mpr ⟨((x,y),w,z),mem_product.mpr ⟨mem_univ _,ih.mpr h⟩,rfl⟩

theorem swapped (f : Strings α → ℝ) (B : ℕ) :
    ∑ p ∈ levels α B, f p.swap = ∑ p ∈ levels α B, f p := by
  have e : (levels α B).image Prod.swap = levels α B := by
    ext ⟨u,v⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hh,f⟩ := mem_image.mp h
      change (b,a) = (u,v) at f
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
      exact mem_levels.mpr (mem_levels.mp hh).symm
    · intro h
      exact mem_image.mpr ⟨(v,u),mem_levels.mpr (mem_levels.mp h).symm,rfl⟩
  conv => rhs; rw [← e,sum_image (Function.Involutive.injective Prod.swap_swap).injOn]

theorem expand (f : Strings α → ℝ) (B : ℕ) :
    ∑ p ∈ levels α (B+1), f p =
    ∑ x : α, ∑ y : α, ∑ p ∈ levels α B, f (x::p.1,y::p.2) := by
  rw [levels,sum_image injective_add.injOn,sum_product,Fintype.sum_prod_type]
  rfl

theorem bit_edge (x y : α) : bit (R x y) = adjacency R x y := by
  by_cases h : R x y <;> simp [bit,adjacency,h]

theorem row_bit (R : α → α → Prop) [DecidableRel R] (x : α) :
    ∑ y, bit (R x y) = (degree R x : ℝ) := by
  simp only [degree,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : R x y <;> simp [bit,h]

theorem bits (R : α → α → Prop) [DecidableRel R] :
    ∑ x, ∑ y, bit (R x y) = (pairingD R : ℝ) := by
  simp only [row_bit,pairingD,Nat.cast_sum]

theorem perfect (R : α → α → Prop) [DecidableRel R] (B : ℕ) :
    ∑ p ∈ levels α B, bit (Align R p.1 p.2 B) = (pairingD R : ℝ)^B := by
  induction B with
  | zero => rw [levels,sum_singleton]; simp [bit,Align.nil]
  | succ B ih =>
    rw [expand,pow_succ',← ih,← bits]
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    apply sum_congr rfl
    rintro ⟨u,v⟩ h
    obtain ⟨l,r⟩ := mem_levels.mp h
    change bit (Align R (x::u) (y::v) (B+1)) = _
    rw [full_step l r]
    by_cases e : R x y <;> simp [bit,e]

/-- Terminal-letter counts for the first shift. -/
def S (R : α → α → Prop) (B : ℕ) (x y : α) :=
  ∑ p ∈ levels α B, bit (left R B x y p.1 p.2)

/-- Terminal-letter counts for simultaneous shifts. -/
def J (R : α → α → Prop) (B : ℕ) : Matrix α α ℝ :=
  Matrix.of fun x y => ∑ p ∈ levels α B, joint R B x y p.1 p.2

/-- Signed total after subtraction of both terminal shifts. -/
def F (R : α → α → Prop) (B : ℕ) :=
  ∑ x : α, ∑ y : α, ∑ p ∈ levels α B, net R B x y p.1 p.2

theorem S_zero (R : α → α → Prop) (x y : α) : S R 0 x y = bit (¬ R x y) := by
  have e : Align R [x] [y] 1 ↔ R x y := by
    simpa [Align.nil] using (full_step (R := R) (x := x) (y := y) (u := []) (v := [])
      (B := 0) rfl rfl)
  simp [S,levels,left,e,Align.right y (Align.nil (R := R))]

theorem S_step (R : α → α → Prop) [DecidableRel R] (B : ℕ) (x y : α) :
    S R (B+1) x y = bit (¬ R x y) * (pairingD R : ℝ)^(B+1) +
      ∑ a, bit (R a y) * ∑ b, S R B a b := by
  rw [S,expand,← perfect R (B+1),expand]
  simp only [S,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  apply sum_congr rfl
  rintro ⟨u,v⟩ h
  exact left_bit (mem_levels.mp h).1 (mem_levels.mp h).2

theorem J_symm (R : α → α → Prop) (B : ℕ) (x y : α) : J R B x y = J R B y x := by
  simp only [J,Matrix.of_apply]
  rw [← swapped (fun p => joint R B y x p.1 p.2) B]
  apply sum_congr rfl
  intro p _
  exact mul_comm _ _

/-- The entrywise recurrence for the intersection term. -/
theorem J_step (hs : ∀ i j, R i j → R j i) (B : ℕ) (x y : α) :
    J R (B+1) x y = bit (¬ R x y) * (pairingD R : ℝ)^(B+1) +
      ∑ a, ∑ b, bit (R x b) * bit (R a y) * J R B a b := by
  rw [J,Matrix.of_apply,expand,← perfect R (B+1),expand]
  simp only [J,Matrix.of_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  apply sum_congr rfl
  rintro ⟨u,v⟩ h
  exact joint_bit hs (mem_levels.mp h).1 (mem_levels.mp h).2

end Shift
end PolymerFolding
