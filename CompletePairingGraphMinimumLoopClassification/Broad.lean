/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Span

/-! # Straight stretches across junctions and short loops -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {E F G : Arcs} {a b c i j r s t d x y : ℕ}

def Broad (E : Arcs) (a b r : ℕ) :=
  a+3*r ≤ b ∧ ∀ x y, a ≤ x → y ≤ b →
    (x+16*r ≤ y ∨ (a=x ∨ y=b) ∧ x+3*r ≤ y) → Stretch E x y r
theorem Broad.join (h : Broad E a b r) (g : Broad F b c r)
    (e : ∀ u v, E u v → G u v) (f : ∀ u v, F u v → G u v) :
    Broad G a c r := by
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

theorem Thick.broad (h : Thick E a b r) : Broad E a b r :=
  ⟨h.1,fun x y p q z => h.2 x y p q (by omega)⟩

theorem around_loop (h : Thick E a i r) (g : Thick E j b r) (hr : 0 < r)
    (hij : i ≤ j) (l : j ≤ i+4) : Broad E a b r := by
  have := h.1
  have := g.1
  refine ⟨by omega,fun x y p q z => ?_⟩
  by_cases m : y ≤ i
  · exact h.2 x y p m (by omega)
  by_cases n : j ≤ x
  · exact g.2 x y n q (by omega)
  by_cases k : x+3*r ≤ i
  · exact (h.2 x i p le_rfl (by omega)).extend le_rfl (by omega) (fun _ _ => id)
  exact (g.2 j y le_rfl q (by omega)).extend (by omega) le_rfl (fun _ _ => id)

end PolymerFolding
