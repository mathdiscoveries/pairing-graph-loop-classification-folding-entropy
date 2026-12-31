/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Series

/-! # Upper bounds for finite samples of weighted languages -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α β γ : Type*}

abbrev Language (α : Type*) := Set (α × ℝ)

/-- Every finite set of distinct outputs has at most this much total mass. -/
def Budget (A : Language α) (a : ℝ) :=
  ∀ s : Finset (α × ℝ), (↑s : Set _) ⊆ A → ∑ i ∈ s, |i.2| ≤ a

/-- Apply a binary constructor, multiplying weights. -/
def combine (f : α → β → γ) (A : Language α) (B : Language β) : Language γ :=
  (fun p => (f p.1.1 p.2.1,p.1.2 * p.2.2)) '' (A ×ˢ B)

namespace Budget
variable {A A' : Language α} {B : Language β} {a b : ℝ}

theorem zero (h : 0 ≤ a) : Budget (∅ : Language α) a := by
  intro s hs
  have : s = ∅ := Finset.eq_empty_of_forall_notMem fun _ hi => hs hi
  simpa [this]

theorem nonneg (h : Budget A a) : 0 ≤ a := by
  simpa using h ∅ (by simp)

theorem mono (h : Budget A a) (ha : a ≤ b) : Budget A b :=
  fun s hs => (h s hs).trans ha

theorem sub (h : Budget A a) (hc : A' ⊆ A) : Budget A' a :=
  fun s hs => h s (hs.trans hc)

theorem union (h : Budget A a) (g : Budget A' b) : Budget (A ∪ A') (a+b) := by
  intro s hs
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i ∈ A)]
  exact add_le_add (h _ fun _ hi => (Finset.mem_filter.mp hi).2)
    (g _ fun _ hi => (hs (Finset.mem_filter.mp hi).1).resolve_left (Finset.mem_filter.mp hi).2)

theorem image {ι : Type*} (s : Finset ι) (f : ι → α × ℝ)
    (ha : ∑ i ∈ s, |(f i).2| ≤ a) : Budget (f '' (↑s : Set _)) a := by
  intro t ht
  have h : t ⊆ s.image f := by simpa [← Finset.coe_subset] using ht
  exact (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _)).trans
    ((Finset.sum_image_le_of_nonneg (f := fun p : α × ℝ => |p.2|)
      (g := f) (s := s) (fun _ _ => abs_nonneg _)).trans ha)

theorem product (f : α → β → γ) (h : Budget A a) (g : Budget B b) :
    Budget (combine f A B) (a*b) := by
  intro s hs
  let F : (α × ℝ) × (β × ℝ) → γ × ℝ := fun p => (f p.1.1 p.2.1,p.1.2 * p.2.2)
  have hh (i : ↥s) : ∃ p, p ∈ A ×ˢ B ∧ F p = i.val := hs i.property
  choose r hr he using hh
  let t := s.attach.image fun i => (r i).1
  let u := s.attach.image fun i => (r i).2
  have ht : (↑t : Set _) ⊆ A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hr i).1
  have hu : (↑u : Set _) ⊆ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hr i).2
  refine image (t ×ˢ u) F ?_ s ?_
  · simp only [F,Finset.sum_product,abs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul (h t ht) (g u hu) (Finset.sum_nonneg fun _ _ => abs_nonneg _) h.nonneg
  · intro p hp
    let i : ↥s := ⟨p,hp⟩
    exact ⟨r i, Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩,
       Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩⟩, he i⟩

theorem family {ι : Type*} (U : ι → Language α) (c : ι → ℝ)
    (h : ∀ i, Budget (U i) (c i)) (g : HasSum c a) :
    Budget (⋃ i, U i) a := by
  have aux (t : Finset ι) : Budget (⋃ i ∈ t, U i) (∑ i ∈ t, c i) := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,Finset.sum_empty]
               exact zero le_rfl
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
      exact (h i).union ih
  intro s hs
  choose r hr using fun i : ↥s => Set.mem_iUnion.mp (hs i.property)
  let t := s.attach.image r
  refine (aux t s ?_).trans (sum_le_hasSum t (fun i _ => (h i).nonneg) g)
  intro p hp
  let i : ↥s := ⟨p,hp⟩
  exact Set.mem_iUnion₂.mpr ⟨r i,Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩,hr i⟩

end Budget
end PolymerFolding
