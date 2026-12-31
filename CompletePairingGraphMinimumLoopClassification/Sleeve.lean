/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Windows
public import CompletePairingGraphMinimumLoopClassification.Frame

/-! # Edge labels with straight stacks protecting the two ends -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {a i j b k m B : ℕ} {w : ℕ → α} {u v : List α} {E F : Arcs}

theorem Both.join {x y : ℕ} (h : Both E a x y b B) (g : Both F x i j y B) :
    Both (Merge E F) a i j b B := by
  intro d e w
  obtain ⟨p₁,p₂⟩ := h d e w
  obtain ⟨q₁,q₂⟩ := g d e w
  exact ⟨p₁.join q₁ (fun _ _ => Or.inl) (fun _ _ => Or.inr),
    q₂.join p₂ (fun _ _ => Or.inr) (fun _ _ => Or.inl)⟩

theorem straight_tiles (g : (u,v) ∈ strands R B 0) (hu : u = front w a u.length)
    (hv : v = rear w b v.length) (p : a+B=i) (q : j+B=b) (s : i ≤ j) :
    ∃ E, Span E a i j b ∧ Both E a i j b B ∧ Stack E a b B ∧ Labels R w E ∧
      ∀ z : ℕ → α, Labels R z E → (front z a B,rear z b B) ∈ strands R B 0 := by
  obtain ⟨e,l,r⟩ := strands_full g
  change u.length = B at l
  change v.length = B at r
  obtain ⟨E,hE,t,h,f⟩ := e.tiles hu hv (by omega : a+u.length=i)
    (by omega : j+v.length=b) s
  rw [show defect u v B = 0 by unfold defect;omega] at t
  refine ⟨E,hE,t.both (by omega) p.le q.le,?_,h,fun z hz => straight_mem ?_ (by simp) (by simp)⟩
  · cases t with
    | @done _ _ _ _ n z _ _ =>
      rwa [show B=n by omega]
  · simpa [l,r] using f z hz

theorem Stack.sums (h : Stack E a b B) (f : UniqueArcs E)
    {x y : ℕ} (e : E x y) (p : a ≤ x) (q : y < b) (z : x < a+B ∨ b ≤ y+B) :
    x+y+1=a+b := by
  have := h.1
  rcases z with z|z
  · have := f x y _ (Or.inl e) (Or.inl (h.2 x p z))
    omega
  · have g := h.2 (a+b-1-y) (by omega) (by omega)
    rw [show a+b-1-(a+b-1-y)=y by omega] at g
    have := f y x _ (Or.inr e) (Or.inr g)
    omega

def EdgeShape (E : Arcs) (B a i j b : ℕ) :=
  Span E a i j b ∧ Both E a i j b B ∧ Stack E a b B ∧ Stack E (i-B) (j+B) B

theorem EdgeShape.arc (h : EdgeShape E B a i j b) (hk : 2*k ≤ B)
    (hi : a+B ≤ i) (hj : j+B ≤ b) {x y : ℕ} (e : E x y) :
    InChain k a b i j x (y+1) := by
  obtain ⟨p,q,s,t⟩ := h.1.2 _ _ e
  refine ⟨p,q,by omega,by omega,fun _ => ?_,fun z => ?_⟩
  · have := h.2.2.1.sums h.1.1 e p t (by omega)
    omega
  · have g := h.2.2.2
    have := g.1
    rcases z with z|z
    · have l := g.2 x (by omega) (by omega)
      have := h.1.1 x y _ (Or.inl e) (Or.inl l)
      omega
    · have l := g.2 (i+j-1-y) (by omega) (by omega)
      rw [show i-B+(j+B)-1-(i+j-1-y)=y by omega] at l
      have := h.1.1 y x _ (Or.inr e) (Or.inr l)
      omega

def dress (p : Strings α × Strings α × Strings α) : Strings α :=
  (p.1.1 ++ p.2.1.1 ++ p.2.2.1,p.1.2 ++ p.2.1.2 ++ p.2.2.2)

def sleeves (R : α → α → Prop) [DecidableRel R] (B m : ℕ) :=
  (strands R B 0 ×ˢ (ribbons R B m ×ˢ strands R B 0)).image dress

end PolymerFolding
