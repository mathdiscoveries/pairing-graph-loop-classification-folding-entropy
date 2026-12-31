/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Sleeve

/-! # Labeled binary trees and their weights -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
/-- An edge at each node and a word of unpaired letters at each leaf. -/
inductive Shrub (α : Type*) where
  | tip (p : Strings α) (w : List α)
  | fork (p : Strings α) (L H : Shrub α)

def edgeWeight {α : Type*} (f : Strings α → ℕ) (z x : ℝ) (p : Strings α) :=
  z^(f p)*x^(defect p.1 p.2 (f p))

namespace Shrub
variable {α : Type*} {A : Finset (Strings α)} {l : ℕ} {p : Strings α} {w : List α}
  {L H : Shrub α}

def forks : Shrub α → ℕ
  | tip _ _ => 0
  | fork _ L H => forks L + forks H + 1

def good (A : Finset (Strings α)) (l : ℕ) : Shrub α → Prop
  | tip p w => p ∈ A ∧ w.length = l
  | fork p L H => p ∈ A ∧ good A l L ∧ good A l H

def word : Shrub α → List α
  | tip p w => p.1 ++ w ++ p.2.reverse
  | fork p L H => p.1 ++ (word L ++ word H) ++ p.2.reverse

def pairs (f : Strings α → ℕ) : Shrub α → ℕ
  | tip p _ => f p
  | fork p L H => f p + (pairs f L + pairs f H)

def mass (f : Strings α → ℕ) (z x : ℝ) : Shrub α → ℝ
  | tip p w => edgeWeight f z x p * x^w.length
  | fork p L H => edgeWeight f z x p * (mass f z x L * mass f z x H)

theorem size_bound {N : ℕ} (h : L.good A l)
    (g : ∀ p ∈ A, p.1.length+p.2.length ≤ N) :
    L.word.length ≤ (2*L.forks+1)*N+(L.forks+1)*l := by
  induction L with
  | tip p w =>
    rw [good] at h
    have := g p h.1
    simp only [word,List.length_append,List.length_reverse,forks,Nat.mul_zero,Nat.zero_add,
      Nat.one_mul]
    omega
  | fork p L H il ir =>
    rw [good] at h
    have := g p h.1
    specialize il h.2.1
    specialize ir h.2.2
    simp only [word,List.length_append,List.length_reverse,forks,Nat.mul_add,Nat.add_mul,
      Nat.one_mul,Nat.mul_one] at *
    omega

theorem mass_eq {f : Strings α → ℕ} (z x : ℝ) (h : L.good A l)
    (g : ∀ p ∈ A, 0 < f p ∧ 2*f p ≤ p.1.length+p.2.length) :
    0 < L.pairs f ∧ 2*L.pairs f+l ≤ L.word.length ∧
      L.mass f z x = z^(L.pairs f)*x^(L.word.length-2*L.pairs f) := by
  induction L with
  | tip p w =>
    rw [good] at h
    have := g p h.1
    simp only [word,pairs,mass,edgeWeight,defect,List.length_append,List.length_reverse]
    rw [mul_assoc,← pow_add,show p.1.length+p.2.length-2*f p+w.length=
      p.1.length+w.length+p.2.length-2*f p by omega]
    exact ⟨by omega,by omega,rfl⟩
  | fork p L H il ir =>
    rw [good] at h
    have := g p h.1
    obtain ⟨_,b,u⟩ := il h.2.1
    obtain ⟨_,c,v⟩ := ir h.2.2
    simp only [word,pairs,mass,edgeWeight,defect,List.length_append,List.length_reverse,u,v]
    refine ⟨by omega,by omega,?_⟩
    rw [show p.1.length+(L.word.length+H.word.length)+p.2.length-
      2*(f p+(L.pairs f+H.pairs f)) = p.1.length+p.2.length-2*f p+
      (L.word.length-2*L.pairs f+(H.word.length-2*H.pairs f)) by omega]
    simp only [pow_add];ring

end Shrub
end PolymerFolding
