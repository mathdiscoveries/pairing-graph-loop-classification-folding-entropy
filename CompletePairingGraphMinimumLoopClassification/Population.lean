/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Shrub
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! # Finite populations of trees with a prescribed number of forks -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
namespace Shrub
variable {α : Type*} [Fintype α] {A : Finset (Strings α)} {l i j : ℕ}
  {f : Strings α → ℕ} {x z : ℝ}

def population (A : Finset (Strings α)) (l i : ℕ) (S : Finset (Shrub α)) :=
  ∀ T ∈ S, T.good A l ∧ T.forks=i

theorem combineTrees {S H : Finset (Shrub α)}
    (s : population A l i S) (h : population A l j H) (f : Strings α → ℕ) (x z : ℝ) :
    ∃ U, population A l (i+j+1) U ∧
      (∀ T ∈ U, ∃ p L H, T=fork p L H ∧ L.forks=i) ∧
      ∑ T ∈ U, T.mass f z x = (∑ p ∈ A, edgeWeight f z x p) *
        ((∑ T ∈ S, T.mass f z x)*(∑ T ∈ H, T.mass f z x)) := by
  let g (p : Strings α × Shrub α × Shrub α) := fork p.1 p.2.1 p.2.2
  have hinj : Function.Injective g := by
    rintro ⟨p,u,v⟩ ⟨q,a,b⟩ e
    simpa [g] using e
  refine ⟨(A ×ˢ (S ×ˢ H)).image g,?_,?_,?_⟩
  · intro T ht
    obtain ⟨⟨p,u,v⟩,e,rfl⟩ := mem_image.mp ht
    simp only [mem_product] at e
    obtain ⟨u₁,u₂⟩ := s u e.2.1
    obtain ⟨v₁,v₂⟩ := h v e.2.2
    exact ⟨by rw [show g (p,u,v)=fork p u v from rfl,good];exact ⟨e.1,u₁,v₁⟩,
      by simp [g,forks,u₂,v₂]⟩
  · intro T ht
    obtain ⟨⟨p,u,v⟩,e,rfl⟩ := mem_image.mp ht
    exact ⟨p,u,v,rfl,(s u (mem_product.mp (mem_product.mp e).2).1).2⟩
  · rw [sum_image hinj.injOn]
    simp only [sum_product,g,mass,← mul_sum,← sum_mul]

theorem leafTrees (A : Finset (Strings α)) (l : ℕ) (f : Strings α → ℕ) (x z : ℝ) :
    ∃ S, population A l 0 S ∧ ∑ T ∈ S, T.mass f z x =
      (∑ p ∈ A, edgeWeight f z x p)*(Fintype.card α*x)^l := by
  let g (p : Strings α × (Fin l → α)) := tip p.1 (List.ofFn p.2)
  have hinj : Function.Injective g := by
    rintro ⟨p,u⟩ ⟨q,v⟩ e
    simpa [g,List.ofFn_injective.eq_iff] using e
  refine ⟨(A ×ˢ univ).image g,?_,?_⟩
  · intro T ht
    obtain ⟨⟨p,u⟩,e,rfl⟩ := mem_image.mp ht
    simp [g,good,forks,(mem_product.mp e).1]
  · rw [sum_image hinj.injOn]
    simp only [sum_product,g,mass,List.length_ofFn,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,← mul_sum,← sum_mul,mul_pow]
    ring

theorem forest_sum (A : Finset (Strings α)) (l j : ℕ) (f : Strings α → ℕ) (x z : ℝ) :
    ∃ S, population A l j S ∧ ∑ T ∈ S, T.mass f z x =
      catalan j*(∑ p ∈ A, edgeWeight f z x p)^(2*j+1)*((Fintype.card α*x)^l)^(j+1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa using leafTrees A l f x z
    | succ j =>
      let W := ∑ p ∈ A, edgeWeight f z x p
      let Y := (Fintype.card α*x)^l
      have step (i : Fin (j+1)) : ∃ U, population A l (j+1) U ∧
          (∀ T ∈ U, ∃ p L H, T=fork p L H ∧ L.forks=i.val) ∧
          ∑ T ∈ U, T.mass f z x =
            ((catalan i : ℝ)*catalan (j-i.val))*W^(2*(j+1)+1)*Y^(j+1+1) := by
        obtain ⟨S,s,e⟩ := ih i.val i.isLt
        obtain ⟨H,h,d⟩ := ih (j-i.val) (by omega)
        obtain ⟨U,u,v,y⟩ := combineTrees s h f x z
        rw [show i.val+(j-i.val)+1=j+1 by omega] at u
        refine ⟨U,u,v,?_⟩
        rw [y,e,d,show 2*(j+1)+1=1+(2*i.val+1)+(2*(j-i.val)+1) by omega,
          show j+1+1=i.val+1+(j-i.val+1) by omega]
        rw [pow_add W,pow_add W,pow_add Y]
        unfold W Y;ring
      choose U hu du su using step
      have dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin (j+1)))) U := by
        intro i _ k _ ne
        apply disjoint_left.mpr
        intro T ti tk
        obtain ⟨p,L,H,rfl,e⟩ := du i T ti
        obtain ⟨q,M,N,h,d⟩ := du k _ tk
        cases h
        exact ne (Fin.ext (e.symm.trans d))
      refine ⟨univ.biUnion U,?_,?_⟩
      · intro T ht
        obtain ⟨i,_,t⟩ := mem_biUnion.mp ht
        exact hu i T t
      · rw [sum_biUnion dis,catalan_succ]
        simp only [su,Nat.cast_sum,Nat.cast_mul,sum_mul,W,Y]

end Shrub
end PolymerFolding
