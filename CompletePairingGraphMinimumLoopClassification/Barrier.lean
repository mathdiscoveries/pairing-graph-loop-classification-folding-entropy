/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Cuts

/-! # Excluding a competing cut by four consecutive pairs -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {B n : ℕ} {u v a c s t : List α}

/-- Sufficient evidence that no opposite shift can consume the shorter prefix. -/
def Barrier (R : α → α → Prop) (u v : List α) :=
  ∃ (s t w z : List α) (a b c d : α), s.length = t.length ∧ ¬ R a c ∧
    u = s ++ d::d::d::a::w ∧ v = t ++ c::c::c::b::z

theorem Barrier.extend (h : Barrier R u v) (e : s.length = t.length) :
    Barrier R (s++u) (t++v) := by
  obtain ⟨p,q,w,z,a,b,c,d,hpq,f,rfl,rfl⟩ := h
  exact ⟨s++p,t++q,w,z,a,b,c,d,by simp [e,hpq],f,by simp,by simp⟩

theorem Barrier.safe (h : Barrier R u v) (hl : u.length = B+1) (hr : v.length = B) :
    ¬ Risk R B u v := by
  obtain ⟨s,t,w,z,a,b,c,d,e,f,rfl,rfl⟩ := h
  rintro ⟨p,hp,g⟩
  simp only [List.length_append,List.length_cons] at hl hr
  have el : (s ++ d::d::d::a::w).tail.length = B := by
    simp only [List.length_tail,List.length_append,List.length_cons]; omega
  obtain ⟨j,hj,hj',le,r⟩ := g.locate el (s.length+2) (by omega)
  simp only [List.get_eq_getElem,List.getElem_tail,List.getElem_append_right
    (show s.length ≤ s.length+2+1 by omega)] at r
  simp only [List.length_append,List.length_cons] at hj' le
  simp only [List.getElem_append_right (show p.length ≤ j by omega),
    List.getElem_append_right (show t.length ≤ j-p.length by omega),
    show s.length+2+1-s.length = 3 by omega] at r
  have : j-p.length-t.length = 0 ∨ j-p.length-t.length = 1 ∨ j-p.length-t.length = 2 := by omega
  rcases this with h|h|h <;> simp only [h] at r <;> exact f r

variable [Fintype α] [DecidableRel R]

/-- The part of the one-sided family needing additional disambiguation. -/
def exposedCuts (R : α → α → Prop) [DecidableRel R] (B : ℕ) :=
  (extras R B).filter fun p => ¬ Barrier R p.1 p.2

def joinStrands (p : Strings α × Strings α) : Strings α :=
  (p.1.1 ++ p.2.1,p.1.2 ++ p.2.2)

theorem join_inj {A : Finset (Strings α)} (h : ∀ p ∈ A, p.1.length = n ∧ p.2.length = B)
    (C : Finset (Strings α)) : Set.InjOn (joinStrands (α := α)) {p | p ∈ A ×ˢ C} := by
  rintro ⟨⟨u,v⟩,w,z⟩ hx ⟨⟨a,c⟩,s,t⟩ hy e
  obtain ⟨l,r⟩ := h (u,v) (Finset.mem_product.mp hx).1
  obtain ⟨l',r'⟩ := h (a,c) (Finset.mem_product.mp hy).1
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (u++w,v++z) = (a++s,c++t) from e)
  have eq {p q i j : List α} (he : p++i = q++j) (hl : p.length = q.length) : p = q ∧ i = j := by
    have hh := congrArg (List.take p.length) he
    rw [List.take_left,hl,List.take_left] at hh
    subst q
    exact ⟨rfl,List.append_cancel_left he⟩
  obtain ⟨rfl,rfl⟩ := eq e₁ (l.trans l'.symm)
  obtain ⟨rfl,rfl⟩ := eq e₂ (r.trans r'.symm)
  rfl

theorem extend_extra (h : (u,v) ∈ strands R n 0) (e : Extra R B a c) :
    Extra R (B+n) (u++a) (v++c) := by
  induction n generalizing u v with
  | zero =>
    simp [strands] at h
    obtain ⟨rfl,rfl⟩ := h
    simpa using e
  | succ n ih =>
    rw [strands] at h
    obtain ⟨⟨⟨⟨x,y⟩,p⟩,s,t⟩,hh,hj⟩ := Finset.mem_image.mp h
    change (x::s,y::t) = (u,v) at hj
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
    exact (ih (by simpa [slack,pad] using (Finset.mem_product.mp hh).2 :
      (s,t) ∈ strands R n 0)).extend p

end PolymerFolding
