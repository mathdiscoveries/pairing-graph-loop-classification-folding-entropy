/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Protect
public import CompletePairingGraphMinimumLoopClassification.Broad

/-! # Matchings for binary frames with protected edges -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {a i j b k m B l h : ℕ} {w : ℕ → α} {E F G : Arcs}

/-- A frame with one protected alignment per edge and a fixed total pair count. -/
def Built (R : α → α → Prop) [DecidableRel R] (B : ℕ) (w : ℕ → α) :
    {a b : ℕ} → Frame l k a b → ℕ → Prop
  | a,b,.tip i j _ _ _,m => ∃ p, (front w a (i-a),rear w b (b-j)) ∈ sleeves R B p ∧ m=3*B+p
  | a,b,.fork i _ j _ _ L H,m => ∃ p u v, (front w a (i-a),rear w b (b-j)) ∈ sleeves R B p ∧
      Built R B w L u ∧ Built R B w H v ∧ m=3*B+p+(u+v)

def Within (E : Arcs) (a b : ℕ) :=
  UniqueArcs E ∧ ∀ x y, E x y → a ≤ x ∧ x < y ∧ y < b

theorem Within.point (g : Within E a b) {x y : ℕ} (e : Touch E x y) : a ≤ x ∧ x < b := by
  rcases e with e|e <;> have := g.2 _ _ e <;> omega

theorem Within.merge (f : Within F i h) (g : Within G h j) (p : i ≤ h) (q : h ≤ j) :
    Within (Merge F G) i j := by
  refine ⟨f.1.join g.1 ?_,?_⟩
  · intro x y z u v
    have := f.point u
    have := g.point v
    omega
  · rintro x y (e|e)
    · have := f.2 _ _ e;omega
    · have := g.2 _ _ e;omega

theorem Span.within (e : Span E a i j b) (s : i ≤ j) : Within E a b :=
  ⟨e.1,fun _ _ u => by have := e.2 _ _ u;omega⟩

theorem Span.around (e : Span E a i j b) (f : Within F i j) (p : a ≤ i)
    (s : i ≤ j) (q : j ≤ b) : Within (Merge E F) a b := by
  refine ⟨e.1.join f.1 ?_,?_⟩
  · intro x y z u v
    have := e.point u
    have := f.point v
    omega
  · rintro x y (u|u)
    · exact (e.within s).2 _ _ u
    · have := f.2 _ _ u;omega

theorem sleeve_width (hb : 0 < B) (hu : a ≤ i) (hv : j ≤ b)
    (e : (front w a (i-a),rear w b (b-j)) ∈ sleeves R B m) :
    a+3*B+m ≤ i ∧ j+3*B+m ≤ b := by
  have := (sleeve_info hb e).1.lengths
  simp only [front_len,rear_len] at this
  omega

theorem Built.shape {T : Frame l k a b} (g : Built R B w T m)
    (hb : 0 < B) (hk : 2*k ≤ B) (hl : l ≤ 4) :
    ∃ E, Within E a b ∧ (∀ r, 0 < r → 3*r ≤ B → Broad E a b r) ∧
      (∀ x y, E x y → T.arc x (y+1)) ∧ Labels R w E ∧
      ∀ z : ℕ → α, Labels R z E → Built R B z T m := by
  induction T generalizing m with
  | tip i j hi hj he =>
    rw [Built] at g
    obtain ⟨p,h,rfl⟩ := g
    have := sleeve_width hb (by omega) (by omega) h
    obtain ⟨E,f,e,u⟩ := sleeve_shape hb (by omega) (by omega) (by omega) h
    refine ⟨E,f.1.within (by omega),?_,fun x y d => ?_,e,fun z hz => ?_⟩
    · intro r hr hr'
      obtain ⟨s,t⟩ := f.2.1 _ hr hr'
      exact around_loop s t hr (by omega) (by omega)
    · rw [Frame.arc]
      exact f.arc hk (by omega) (by omega) d
    · rw [Built]
      exact ⟨p,u z hz,rfl⟩
  | fork i h j hi hj L H il ir =>
    rw [Built] at g
    obtain ⟨p,u,v,hp,hu,hv,rfl⟩ := g
    have := L.width
    have := H.width
    have := sleeve_width hb (by omega) (by omega) hp
    obtain ⟨E,f,e,y⟩ := sleeve_shape hb (by omega) (by omega) (by omega) hp
    obtain ⟨F,f₁,t₁,a₁,e₁,y₁⟩ := il hu
    obtain ⟨G,f₂,t₂,a₂,e₂,y₂⟩ := ir hv
    refine ⟨Merge E (Merge F G),f.1.around (f₁.merge f₂ (by omega) (by omega))
      (by omega) (by omega) (by omega),?_,?_,
      labels_merge.mpr ⟨e,labels_merge.mpr ⟨e₁,e₂⟩⟩,?_⟩
    · intro r hr hr'
      obtain ⟨s,t⟩ := f.2.1 _ hr hr'
      have q : Broad (Merge F G) i j r :=
        (t₁ r hr hr').join (t₂ r hr hr') (fun _ _ => Or.inl) (fun _ _ => Or.inr)
      have z := s.broad.join (G := Merge E (Merge F G)) q (fun _ _ => Or.inl) (fun _ _ => Or.inr)
      exact z.join t.broad (fun _ _ => id) (fun _ _ => Or.inl)
    · intro x y d
      rw [Frame.arc]
      rcases d with d|d|d
      · exact Or.inl (f.arc hk (by omega) (by omega) d)
      · exact Or.inr (Or.inl (a₁ _ _ d))
      · exact Or.inr (Or.inr (a₂ _ _ d))
    · intro z hz
      obtain ⟨d,k⟩ := labels_merge.mp hz
      obtain ⟨d₁,d₂⟩ := labels_merge.mp k
      rw [Built]
      exact ⟨p,u,v,y z d,y₁ z d₁,y₂ z d₂,rfl⟩

end PolymerFolding
