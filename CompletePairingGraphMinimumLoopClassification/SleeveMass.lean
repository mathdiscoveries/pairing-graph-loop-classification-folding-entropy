/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Sleeve
public import CompletePairingGraphMinimumLoopClassification.Uniform

/-! # Weighted count for one protected edge -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {u v w a b c : List α} {B m : ℕ}

theorem triple_split (h : u++v++w = a++b++c) (p : u.length = a.length)
    (q : w.length = c.length) : u=a ∧ v=b ∧ w=c := by
  have l := congrArg List.length h
  simp only [List.length_append] at l
  have e := congrArg (List.take (u++v).length) h
  rw [List.take_left,show (u++v).length=(a++b).length by simp only [List.length_append];omega,
    List.take_left] at e
  rw [e] at h
  have f := congrArg (List.take u.length) e
  rw [List.take_left,p,List.take_left] at f
  rw [f] at e
  exact ⟨f,List.append_cancel_left e,List.append_cancel_left h⟩

theorem dress_inj : Set.InjOn (dress (α := α))
    ↑(strands R B 0 ×ˢ (ribbons R B m ×ˢ strands R B 0)) := by
  rintro ⟨⟨u,v⟩,⟨p,q⟩,⟨x,y⟩⟩ h ⟨⟨a,b⟩,⟨c,d⟩,⟨s,t⟩⟩ g e
  simp only [mem_coe,mem_product] at h g
  obtain ⟨_,l,r⟩ := strands_full h.1
  obtain ⟨_,l',r'⟩ := strands_full g.1
  obtain ⟨_,i,j⟩ := strands_full h.2.2
  obtain ⟨_,i',j'⟩ := strands_full g.2.2
  simp only [dress,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := triple_split e.1 (l.trans l'.symm) (i.trans i'.symm)
  obtain ⟨rfl,rfl,rfl⟩ := triple_split e.2 (r.trans r'.symm) (j.trans j'.symm)
  rfl

theorem sleeve_mass (R : α → α → Prop) [DecidableRel R] (B m : ℕ) (x : ℝ) :
    pairMass x (3*B+m) (sleeves R B m) =
      (pairingD R : ℝ)^(2*B)*pairMass x (B+m) (ribbons R B m) := by
  unfold pairMass sleeves
  rw [sum_image dress_inj]
  calc
    _ = ∑ p ∈ strands R B 0 ×ˢ (ribbons R B m ×ˢ strands R B 0),
        x^defect p.2.1.1 p.2.1.2 (B+m) := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨_,l,r⟩ := strands_full (mem_product.mp hp).1
      obtain ⟨_,i,j⟩ := strands_full (mem_product.mp (mem_product.mp hp).2).2
      congr 1
      simp only [defect,dress,List.length_append,l,r,i,j]
      omega
    _ = _ := by
      rw [sum_product]
      simp only [sum_product,sum_const,nsmul_eq_mul,straight_card,Nat.cast_pow,← mul_sum]
      rw [two_mul,pow_add];ring

end PolymerFolding
