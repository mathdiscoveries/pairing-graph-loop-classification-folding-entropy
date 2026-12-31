/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Stable

/-! # Switching with prescribed partners only along one run -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Finset (ι → α)} {M Q : ι → ι} {s : Finset ι}

/-- An entire set of labels for one matching must lie in the counted family. -/
def Fibre (R : α → α → Prop) [DecidableRel R] (A : Finset (ι → α)) (w : ι → α)
    (F : ι → ι) : Prop :=
  Function.Involutive F ∧ w ∈ compatible R F id ∅ ∧ compatible R F id ∅ ⊆ A

def patch (R : α → α → Prop) [DecidableRel R] (A : Finset (ι → α))
    (M Q : ι → ι) (s : Finset ι) :=
  A.filter fun w => ∃ F, Fibre R A w F ∧ ∀ i ∈ s, F i = M i ∧ F (Q i) = M (Q i)

theorem mem_patch {w : ι → α} : w ∈ patch R A M Q s ↔ w ∈ A ∧
    ∃ F, Fibre R A w F ∧ ∀ i ∈ s, F i = M i ∧ F (Q i) = M (Q i) := by simp [patch]

theorem patch_stable (hs : ∀ x y, R x y → R y x)
    (h : ∀ i ∈ s, i ≠ Q i ∧ M i ≠ Q i) : Stable R (patch R A M Q s) M Q s := by
  intro i hi w hw a b c d hab hcd
  obtain ⟨_,F,⟨hf,g,sub⟩,e⟩ := mem_filter.mp hw
  obtain ⟨p,q⟩ := e i hi
  have eg : rewritePair M i (Q i) a b c d w = rewritePair F i (Q i) a b c d w := by
    funext j
    simp only [rewritePair,p,q]
  rw [eg]
  have u : rewritePair F i (Q i) a b c d w ∈ compatible R F id ∅ := by
    refine mem_compatible.mpr ⟨?_,by simp⟩
    exact rewrite_ok hf (h _ hi).1 (by rw [p];exact (h _ hi).2) hs hab hcd
      (mem_compatible.mp g).1
  exact mem_filter.mpr ⟨sub u,F,⟨hf,u,sub⟩,e⟩

theorem screened_patch (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hq : Function.Involutive Q)
    (h : ∀ i ∈ s, i ≠ Q i ∧ M i ≠ Q i) :
    ((screened R (patch R A M Q s) Q s).card : ℝ) ≤ decay α^s.card * A.card := by
  obtain ⟨hθ,_,f⟩ := stable_contraction (ι := ι) hs hne hr
  have g := f _ M Q hq s (patch_stable (A := A) hs h) h
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hθ.le _)
  rw [Nat.cast_le]
  apply card_le_card
  exact (filter_subset _ _).trans (filter_subset _ _)

end PolymerFolding
