/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Ribbon

/-! # Straight portions of a chain with few skips -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

abbrev Arcs := ℕ → ℕ → Prop

def Touch (E : Arcs) (x y : ℕ) := E x y ∨ E y x

def Stretch (E : Arcs) (x y r : ℕ) :=
  ∃ a c : ℕ, x ≤ a ∧ a+r ≤ y ∧ ∀ i, a ≤ i → i < a+r → ∃ j, Touch E i j ∧ i+j=c

def Dense (E : Arcs) (a b w r : ℕ) :=
  ∀ x y, a ≤ x → y ≤ b → x+w ≤ y → Stretch E x y r

/-- A stack written in coordinates of the containing word, on [a,b). -/
def Stack (E : Arcs) (a b t : ℕ) :=
  a+2*t ≤ b ∧ ∀ i, a ≤ i → i < a+t → E i (a+b-1-i)

/-- Strip the initial stack, followed by a skip if any remain. -/
inductive Tiles (E : Arcs) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | done {a i j b t} : Stack E a b t → a+t=i → j+t=b → Tiles E a i j b 0
  | skip {a i j b t d x y} : Stack E a b t →
    (x = a+t+1 ∧ y+t = b ∨ x = a+t ∧ y+t+1 = b) →
    Tiles E x i j y d → Tiles E a i j b (d+1)

variable {E F : Arcs} {a b i j r s t d x y : ℕ}

theorem Stack.weaken (h : Stack E a b t) (e : ∀ u v, E u v → F u v) : Stack F a b t :=
  ⟨h.1,fun _ p q => e _ _ (h.2 _ p q)⟩

theorem Stack.left (h : Stack E a b t) (p : a ≤ x) (q : x+r ≤ a+t)
    (e : x+r ≤ y) : Stretch E x y r := by
  refine ⟨x,a+b-1,le_rfl,e,fun i hi g => ⟨_,Or.inl (h.2 i (by omega) (by omega)),?_⟩⟩
  have := h.1
  omega

theorem Stack.right (h : Stack E a b t) (p : b ≤ x+t) (q : x+r ≤ b)
    (e : x+r ≤ y) : Stretch E x y r := by
  have := h.1
  refine ⟨x,a+b-1,le_rfl,e,fun i hi g => ⟨a+b-1-i,Or.inr ?_,by omega⟩⟩
  have z := h.2 (a+b-1-i) (by omega) (by omega)
  rwa [show a+b-1-(a+b-1-i)=i by omega] at z

theorem Stack.prepend (h : Stack E (a+1) b t) (e : E a b) :
    Stack E a (b+1) (t+1) := by
  have := h.1
  refine ⟨by omega,fun u p q => ?_⟩
  by_cases z : u = a
  · rwa [z,show a+(b+1)-1-a=b by omega]
  rw [show a+(b+1)=a+1+b by omega]
  exact h.2 _ (by omega) (by omega)

theorem Tiles.weaken (h : Tiles E a i j b d) (e : ∀ u v, E u v → F u v) : Tiles F a i j b d := by
  induction h with
  | done g p q => exact .done (g.weaken e) p q
  | skip g p _ ih => exact .skip (g.weaken e) p ih

theorem Tiles.prepend (h : Tiles E (a+1) i j b d) (e : E a b) :
    Tiles E a i j (b+1) d := by
  cases h with
  | done g => exact .done (g.prepend e) (by omega) (by omega)
  | skip g _ f => exact .skip (g.prepend e) (by omega) f

theorem Tiles.windows (h : Tiles E a i j b d) (hr : 0 < r) :
    Dense E a i ((d+1)*r) r ∧ Dense E j b ((d+1)*r) r := by
  induction h with
  | done g p q =>
    constructor <;> intro x y h₁ h₂ h₃ <;> simp only [zero_add,one_mul] at h₃
    · exact g.left h₁ (by omega) h₃
    · exact g.right (by omega) (by omega) h₃
  | @skip a i j b t d u v g e f ih =>
    constructor <;> intro x y h₁ h₂ h₃ <;> rw [Nat.succ_mul] at h₃
    · by_cases z : x+r ≤ a+t
      · exact g.left h₁ z (by omega)
      obtain ⟨p,c,hp,hq,k⟩ := ih.1 (max x u) y (le_max_right _ _) h₂ (by omega)
      exact ⟨p,c,by omega,hq,k⟩
    · by_cases z : b+r ≤ y+t
      · obtain ⟨p,c,hp,hq,k⟩ := g.right (x := y-r) (y := y)
          (r := r) (by omega) (by omega) (by omega)
        exact ⟨p,c,by omega,hq,k⟩
      obtain ⟨p,c,hp,hq,k⟩ := ih.2 x (min y v) h₁ (min_le_right _ _) (by omega)
      exact ⟨p,c,hp,by omega,k⟩

end PolymerFolding
