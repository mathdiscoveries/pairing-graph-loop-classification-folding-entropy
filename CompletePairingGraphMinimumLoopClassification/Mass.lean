/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Reveal

/-! # Weighted concatenation of strand pairs with a restriction on the join -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {m B : ℕ} {x : ℝ} {u v : List α}

def chains (R : α → α → Prop) [DecidableRel R] (m : ℕ) :=
  ((range (2*m+1)).biUnion (slack (strands R m))).filter fun p =>
    Align R p.1 p.2 m ∧ defect p.1 p.2 m ≤ 2*m

theorem mem_chains : (u,v) ∈ chains R m ↔ Align R u v m ∧ defect u v m ≤ 2*m := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h.2),h.1.encoded⟩

def pairMass (x : ℝ) (m : ℕ) (A : Finset (Strings α)) :=
  ∑ p ∈ A, x ^ defect p.1 p.2 m

theorem pairMass_nonneg (hx : 0 < x) (m : ℕ) (A : Finset (Strings α)) :
    0 ≤ pairMass x m A := sum_nonneg fun _ _ => by positivity

theorem mass_join (hx : 0 < x) (A C E : Finset (Strings α)) (P Q : Strings α → Prop)
    (h : ∀ p ∈ A, ∀ r ∈ C, (P r → Q p) → joinStrands (p,r) ∈ E)
    (d : ∀ p ∈ A, ∀ r ∈ C, defect (p.1++r.1) (p.2++r.2) (m+B) =
      defect p.1 p.2 m + defect r.1 r.2 B)
    (inj : ∀ p ∈ A, ∀ r ∈ C, (P r → Q p) → ∀ q ∈ A, ∀ s ∈ C, (P s → Q q) →
      joinStrands (p,r) = joinStrands (q,s) → (p,r) = (q,s)) :
    pairMass x m A * (pairMass x B C - pairMass x B (C.filter P)) +
      pairMass x m (A.filter Q) * pairMass x B (C.filter P) ≤ pairMass x (m+B) E := by
  let F (r : Strings α) := if P r then A.filter Q else A
  let U := C.biUnion fun r => (F r).image fun p => joinStrands (p,r)
  have hf (r p) : p ∈ F r ↔ p ∈ A ∧ (P r → Q p) := by
    by_cases hr : P r <;> simp [F,hr]
  have hu : U ⊆ E := by
    intro w hw
    obtain ⟨r,hr,g⟩ := mem_biUnion.mp hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp g
    exact h _ ((hf _ _).mp hp).1 _ hr ((hf _ _).mp hp).2
  apply le_trans _ (show pairMass x (m+B) U ≤ pairMass x (m+B) E from
    sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity))
  have eq : pairMass x (m+B) U = ∑ r ∈ C, pairMass x m (F r) * x^defect r.1 r.2 B := by
    unfold pairMass U
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro r hr
      rw [sum_image,sum_mul]
      · apply sum_congr rfl
        intro p hp
        simp only [joinStrands,d p ((hf _ _).mp hp).1 r hr,pow_add]
      · intro p hp q hq e
        exact (Prod.mk.inj (inj _ ((hf _ _).mp hp).1 _ hr ((hf _ _).mp hp).2
          _ ((hf _ _).mp hq).1 _ hr ((hf _ _).mp hq).2 e)).1
    · intro r hr s hs he
      apply disjoint_left.mpr
      intro w hw gw
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
      obtain ⟨q,hq,g⟩ := mem_image.mp gw
      exact he (Prod.mk.inj (inj _ ((hf _ _).mp hp).1 _ hr ((hf _ _).mp hp).2
        _ ((hf _ _).mp hq).1 _ hs ((hf _ _).mp hq).2 g.symm)).2
  rw [eq]
  unfold pairMass
  rw [sum_filter,mul_sub,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  by_cases hr : P r <;> simp [F,hr]

end PolymerFolding
