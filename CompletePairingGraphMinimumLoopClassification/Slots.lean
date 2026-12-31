/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Alignment
public import Mathlib.Data.Nat.Choose.Basic

/-! # Gap slots and the upper count for arbitrary defect -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {u v : List α} {B j n : ℕ}

/-- A pair of reverse-stored strings. -/
abbrev Strings (α : Type*) := List α × List α

/-- Add a slot for unmatched letters on a specified side. -/
def pad (f : α → Strings α → Strings α) (A : ℕ → Finset (Strings α)) :
    ℕ → Finset (Strings α)
  | 0 => A 0
  | j+1 => A (j+1) ∪ (Finset.univ ×ˢ pad f A j).image (Function.uncurry f)

def pushL (x : α) (p : Strings α) : Strings α := (x::p.1,p.2)
def pushR (x : α) (p : Strings α) : Strings α := (p.1,x::p.2)

/-- Add arbitrary skipped letters on both sides. -/
def slack (A : ℕ → Finset (Strings α)) := pad pushL (pad pushR A)

theorem pad_self (f : α → Strings α → Strings α) (A : ℕ → Finset (Strings α))
    (j : ℕ) : A j ⊆ pad f A j := by
  cases j <;> rw [pad]
  exact Finset.subset_union_left

theorem pad_add {f : α → Strings α → Strings α} {A : ℕ → Finset (Strings α)}
    {p : Strings α} (h : p ∈ pad f A j) (x : α) :
    f x p ∈ pad f A (j+1) := by
  rw [pad]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(x,p),Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)

/-- Commuting the two kinds of skips avoids a binomial overcount. -/
theorem slack_right {A : ℕ → Finset (Strings α)} {p : Strings α}
    (h : p ∈ slack A j) (x : α) : pushR x p ∈ slack A (j+1) := by
  unfold slack at *
  induction j generalizing p with
  | zero => exact pad_self _ _ _ (pad_add (f := pushR) (by simpa [pad] using h) x)
  | succ j ih =>
    rw [pad] at h
    rcases Finset.mem_union.mp h with g|g
    · exact pad_self _ _ _ (pad_add g x)
    · obtain ⟨⟨y,q⟩,hg,rfl⟩ := Finset.mem_image.mp g
      exact pad_add (ih (Finset.mem_product.mp hg).2) y

/-- Weak compositions of j skips into n slots, including the empty case. -/
def slots (n j : ℕ) := (n+j-1).choose j

theorem slots_step (n j : ℕ) : slots (n+1) (j+1) = slots n (j+1) + slots (n+1) j := by
  unfold slots
  rw [show n+1+(j+1)-1 = (n+j)+1 by omega,show n+(j+1)-1 = n+j by omega,
      show n+1+j-1 = n+j by omega,Nat.choose_succ_succ,add_comm]

theorem pad_bound (f : α → Strings α → Strings α) {A : ℕ → Finset (Strings α)}
    {d : ℕ} (h : ∀ j, (A j).card ≤ slots n j * Fintype.card α ^ j * d) (j : ℕ) :
    (pad f A j).card ≤ slots (n+1) j * Fintype.card α ^ j * d := by
  induction j with
  | zero => simpa [pad,slots] using h 0
  | succ j ih =>
    rw [pad]
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add (h _) Finset.card_image_le).trans ?_
    rw [Finset.card_product,Finset.card_univ,slots_step,pow_succ]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _).trans (le_of_eq (by ring))

/-- Ordered allowed pairs followed by a pair of strings. -/
def attachPair (R : α → α → Prop) :
    {p : α × α // R p.1 p.2} × Strings α → Strings α :=
  fun z => (z.1.val.1::z.2.1,z.1.val.2::z.2.2)

/-- Pairs with an alignment of size B ending in a match and exactly j skips.
The empty alignment generates only the empty pair before padding. -/
def strands (R : α → α → Prop) [DecidableRel R] : ℕ → ℕ → Finset (Strings α)
  | 0, j => if j = 0 then {([],[])} else ∅
  | B+1, j => (Finset.univ ×ˢ slack (strands R B) j).image (attachPair R)

theorem strands_succ (R : α → α → Prop) [DecidableRel R] (B j : ℕ) :
    (strands R (B+1) j).card = pairingD R * (slack (strands R B) j).card := by
  have hi : Function.Injective (attachPair R) := by
    rintro ⟨⟨⟨x,y⟩,hx⟩,u,v⟩ ⟨⟨⟨a,b⟩,ha⟩,w,z⟩
    simp [attachPair]
    grind
  rw [strands,Finset.card_image_of_injective _ hi,Finset.card_product,Finset.card_univ]
  congr 1
  unfold pairingD degree
  rw [Fintype.card_subtype]
  simpa using Fintype.sum_prod_type (fun p : α × α => if R p.1 p.2 then (1:ℕ) else 0)

theorem strands_bound (R : α → α → Prop) [DecidableRel R] (B j : ℕ) :
    (strands R B j).card ≤ slots (2*B) j * Fintype.card α ^ j * pairingD R ^ B := by
  induction B generalizing j with
  | zero => cases j <;> simp [strands,slots]
  | succ B ih =>
    rw [strands_succ,show 2*(B+1) = 2*B+1+1 by omega,pow_succ]
    exact (Nat.mul_le_mul_left _ (pad_bound pushL (pad_bound pushR ih) j)).trans
      (le_of_eq (by ring))

end PolymerFolding
