/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Read

/-! # Lifting ordered alignments to arc sets that allow arbitrary compatible labels -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop}
  {a i j b m n : ℕ} {w : ℕ → α} {u v : List α}

theorem Align.tiles (h : Align R u v m) (hu : u = front w a u.length)
    (hv : v = rear w b v.length) (p : a+u.length=i) (q : j+v.length=b) (s : i ≤ j) :
    ∃ E, Span E a i j b ∧ Tiles E a i j b (defect u v m) ∧ Labels R w E ∧
      ∀ z : ℕ → α, Labels R z E → Align R (front z a u.length) (rear z b v.length) m := by
  induction h generalizing a b with
  | nil =>
    simp only [List.length_nil] at p q
    refine ⟨fun _ _ => False,⟨?_,by simp⟩,.done (t := 0)
      ⟨by omega,fun _ _ _ => by omega⟩ p q,by simp [Labels],fun z _ => .nil⟩
    simp [UniqueArcs,Touch]
  | @left u v m x g ih =>
    simp only [List.length_cons,front,List.cons.injEq] at hu
    rw [List.length_cons] at p
    obtain ⟨E,hE,t,l,f⟩ := ih (a := a+1) hu.2 hv (by omega) q
    have := g.lengths
    have e : defect (x::u) v m = defect u v m + 1 := by
      simp only [defect,List.length_cons];omega
    rw [e]
    refine ⟨E,⟨hE.1,fun r k z => ?_⟩,.skip (t := 0) ⟨by omega,fun _ _ _ => by omega⟩
      (.inl ⟨by omega,rfl⟩) t,l,fun z hz => .left _ (f z hz)⟩
    have := hE.2 r k z
    omega
  | @right u v m y g ih =>
    simp only [List.length_cons,rear,List.cons.injEq] at hv
    rw [List.length_cons] at q
    obtain ⟨E,hE,t,l,f⟩ := ih (b := b-1) hu hv.2 p (by omega)
    have := g.lengths
    have e : defect u (y::v) m = defect u v m + 1 := by
      simp only [defect,List.length_cons];omega
    rw [e]
    refine ⟨E,⟨hE.1,fun r k z => ?_⟩,.skip (t := 0) ⟨by omega,fun _ _ _ => by omega⟩
      (.inr ⟨rfl,by omega⟩) t,l,fun z hz => .right _ (f z hz)⟩
    have := hE.2 r k z
    omega
  | @step u v m x y hxy g ih =>
    simp only [List.length_cons,front,List.cons.injEq] at hu
    simp only [List.length_cons,rear,List.cons.injEq] at hv
    rw [List.length_cons] at p q
    obtain ⟨E,hE,t,l,f⟩ := ih (a := a+1) (b := b-1) hu.2 hv.2 (by omega) (by omega)
    have e : defect (x::u) (y::v) (m+1) = defect u v m := by
      simp only [defect,List.length_cons];omega
    rw [e]
    let F := Merge (singletonArc a (b-1)) E
    have ef : ∀ x y, E x y → F x y := fun _ _ => Or.inr
    have z : b-1+1=b := by omega
    refine ⟨F,?_,?_,labels_merge.mpr ⟨labels_single.mpr (hu.1 ▸ hv.1 ▸ hxy),l⟩,?_⟩
    · have d := (singletonSpan (a := a) (b := b-1) (by omega)).join hE
        (by omega) (by omega) s (by omega)
      rwa [z] at d
    · have d := (t.weaken ef).prepend (Or.inl ⟨rfl,rfl⟩)
      rwa [z] at d
    · intro w' e'
      obtain ⟨e₁,e₂⟩ := labels_merge.mp e'
      exact .step (labels_single.mp e₁) (f _ e₂)

end PolymerFolding
