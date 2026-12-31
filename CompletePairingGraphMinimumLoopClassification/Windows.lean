/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Lift

/-! # Windows and relabeling on both strands of a ribbon -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop}
  {a i j b m n B : ℕ} {w : ℕ → α} {u v : List α} {E : Arcs}

def Both (E : Arcs) (a i j b B : ℕ) :=
  ∀ r : ℕ, 0 < r → 3*r ≤ B → Thick E a i r ∧ Thick E j b r

theorem Tiles.both {d : ℕ} (g : Tiles E a i j b d) (hd : d ≤ 2)
    (p : a+B ≤ i) (q : j+B ≤ b) : Both E a i j b B := by
  intro r hr h
  have z : (d+1)*r ≤ 3*r := Nat.mul_le_mul_right _ (by omega)
  exact ⟨(g.windows hr).1.thick z (by omega),(g.windows hr).2.thick z (by omega)⟩

theorem Ribbon.tiles (h : Ribbon R B u v m) (hu : u = front w a u.length)
    (hv : v = rear w b v.length) (p : a+u.length=i) (q : j+v.length=b) (s : i ≤ j) :
    ∃ E, Span E a i j b ∧ Both E a i j b B ∧ Labels R w E ∧
      ∀ z : ℕ → α, Labels R z E → Ribbon R B (front z a u.length) (rear z b v.length) m := by
  induction h generalizing i j with
  | single g hb hd =>
    obtain ⟨E,hE,t,l,f⟩ := g.tiles hu hv p q s
    have := g.lengths
    exact ⟨E,hE,t.both (by unfold defect; omega) (by omega) (by omega),l,
      fun z hz => .single (f z hz) hb (by simpa)⟩
  | @more u v a' b' m n h g hb hd ih =>
    obtain ⟨u₁,u₂⟩ := front_split hu
    obtain ⟨v₁,v₂⟩ := rear_split hv
    simp only [List.length_append] at p q
    obtain ⟨E,hE,t,l,f⟩ := ih u₁ v₁ rfl (show b-v.length+v.length=b by omega) (by omega)
    obtain ⟨F,hF,r,y,k⟩ := g.tiles u₂ v₂ (show a+u.length+a'.length=i by omega)
      (show j+b'.length=b-v.length by omega) s
    have := g.lengths
    have hh := r.both (B := B) (by unfold defect;omega) (by omega) (by omega)
    refine ⟨Merge E F,hE.join hF (by omega) (by omega) s (by omega),?_,
      labels_merge.mpr ⟨l,y⟩,?_⟩
    · intro d e w
      obtain ⟨p₁,p₂⟩ := t d e w
      obtain ⟨q₁,q₂⟩ := hh d e w
      exact ⟨p₁.join q₁ (fun _ _ => Or.inl) (fun _ _ => Or.inr),
        q₂.join p₂ (fun _ _ => Or.inr) (fun _ _ => Or.inl)⟩
    · intro z hz
      rw [List.length_append,List.length_append,front_add,rear_add]
      obtain ⟨e₁,e₂⟩ := labels_merge.mp hz
      exact .more (f z e₁) (k z e₂) hb (by simpa)

end PolymerFolding
