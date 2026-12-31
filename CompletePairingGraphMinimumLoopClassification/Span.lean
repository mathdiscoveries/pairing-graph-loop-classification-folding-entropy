/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Tiles

/-! # Joining disjoint portions of a matching -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {E F G : Arcs} {a b c i j r s t d x y : ℕ}

def Thick (E : Arcs) (a b r : ℕ) :=
  a+3*r ≤ b ∧ ∀ x y, a ≤ x → y ≤ b →
    (x+6*r ≤ y ∨ (a=x ∨ y=b) ∧ x+3*r ≤ y) → Stretch E x y r

theorem Dense.thick (h : Dense E a b d r) (hd : d ≤ 3*r) (hab : a+3*r ≤ b) :
    Thick E a b r := ⟨hab,fun _ _ u v _ => h _ _ u v (by omega)⟩

theorem Stretch.extend (h : Stretch E x y r) (hx : a ≤ x) (hy : y ≤ b)
    (e : ∀ u v, E u v → G u v) : Stretch G a b r := by
  obtain ⟨p,c,l,q,g⟩ := h
  refine ⟨p,c,hx.trans l,q.trans hy,fun i u v => ?_⟩
  obtain ⟨j,z,w⟩ := g i u v
  exact ⟨j,Or.imp (e _ _) (e _ _) z,w⟩

theorem Thick.join (h : Thick E a b r) (g : Thick F b c r)
    (e : ∀ u v, E u v → G u v) (f : ∀ u v, F u v → G u v) :
    Thick G a c r := by
  have := h.1
  have := g.1
  refine ⟨by omega,fun x y p q z => ?_⟩
  by_cases m : y ≤ b
  · exact (h.2 x y p m (by omega)).extend le_rfl le_rfl e
  by_cases n : b ≤ x
  · exact (g.2 x y n q (by omega)).extend le_rfl le_rfl f
  by_cases k : x+3*r ≤ b
  · exact (h.2 x b p le_rfl (by omega)).extend le_rfl (by omega) e
  exact (g.2 b y le_rfl q (by omega)).extend (by omega) le_rfl f

def UniqueArcs (E : Arcs) := ∀ x y z, Touch E x y → Touch E x z → y=z

def Merge (E F : Arcs) : Arcs := fun i j => E i j ∨ F i j

theorem touch_merge : Touch (Merge E F) x y ↔ Touch E x y ∨ Touch F x y := by
  unfold Touch Merge
  tauto

theorem UniqueArcs.join (h : UniqueArcs E) (g : UniqueArcs F)
    (e : ∀ x y z, Touch E x y → Touch F x z → False) : UniqueArcs (Merge E F) := by
  intro x y z u v
  rcases touch_merge.mp u with u|u <;> rcases touch_merge.mp v with v|v
  · exact h _ _ _ u v
  · exact (e _ _ _ u v).elim
  · exact (e _ _ _ v u).elim
  · exact g _ _ _ u v

def Span (E : Arcs) (a i j b : ℕ) :=
  UniqueArcs E ∧ ∀ x y, E x y → a ≤ x ∧ x < i ∧ j ≤ y ∧ y < b

theorem Span.point (h : Span E a i j b) (u : Touch E x y) :
    a ≤ x ∧ x < i ∨ j ≤ x ∧ x < b := by
  rcases u with u|u
  · have := h.2 _ _ u; omega
  · have := h.2 _ _ u; omega

theorem Span.join (h : Span E a x y b) (g : Span F x i j y) (p : x ≤ i)
    (q : j ≤ y) (s : i ≤ j) (l : a ≤ x ∧ y ≤ b) : Span (Merge E F) a i j b := by
  refine ⟨h.1.join g.1 ?_,?_⟩
  · intro u v w e f
    have := h.point e
    have := g.point f
    omega
  · rintro u v (e|e)
    · have := h.2 _ _ e;omega
    · have := g.2 _ _ e;omega

end PolymerFolding
