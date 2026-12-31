/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Spurious

/-! # A polynomial prefactor for frame recovery -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {n l r : ℕ} {A : Finset (Fin n → α)} {T : Frame l (256*r) 0 n}

theorem frame_loss (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hp : 0 < r) (h : Regular R A T) :
    ((A.filter fun w => ¬ T.covers (links R w)).card : ℝ) ≤
      (2*(n:ℝ)+1)^4 * decay α^r * A.card := by
  let I := Fin (2*n+1)
  let f (p : I × I × I × I) := subrun R A r p.1 p.2.1 p.2.2.1 p.2.2.2
  have sub : (A.filter fun w => ¬ T.covers (links R w)) ⊆ univ.biUnion f := by
    intro w hw
    obtain ⟨p,q⟩ := mem_filter.mp hw
    obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := bad_subrun hp h p q
    exact mem_biUnion.mpr ⟨(⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,⟨d,by omega⟩),mem_univ _,e⟩
  have g := (card_le_card sub).trans card_biUnion_le
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr g)
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (g := fun _ => decay α^r * A.card)
    fun p _ => subrun_bound hs hne hr _ _ _ _ _ _)
  rw [sum_const,nsmul_eq_mul,card_univ]
  simp only [I,Fintype.card_prod,Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

theorem frame_bound (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hp : 0 < r)
    (hn : (2*(n:ℝ)+1)^4 * decay α^r ≤ 1/2)
    (S : Finset (Frame l (256*r) 0 n)) (f : Frame l (256*r) 0 n → Finset (Fin n → α))
    (h : ∀ T ∈ S, Regular R (f T) T) (hf : ∀ T ∈ S, ∀ w ∈ f T, Frame.fits (links R w) T)
    (U : Finset (Fin n → α)) (hu : ∀ T ∈ S, f T ⊆ U) :
    ∑ T ∈ S, ((f T).card : ℝ) ≤ 2*U.card := by
  let g (T : Frame l (256*r) 0 n) := (f T).filter fun w => T.covers (links R w)
  have sub : S.biUnion g ⊆ U := by
    intro w hw
    obtain ⟨T,ht,e⟩ := mem_biUnion.mp hw
    exact hu T ht (mem_filter.mp e).1
  have dis : Set.PairwiseDisjoint (↑S) g := by
    intro T ht V hv ne
    apply disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨a,b⟩ := mem_filter.mp h₁
    obtain ⟨c,d⟩ := mem_filter.mp h₂
    exact ne (Frame.recover (by omega) (hf T ht w a) (hf V hv w c) b d)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)) (by norm_num))
  rw [card_biUnion dis,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro T ht
  have v := (frame_loss hs hne hr hp (h T ht)).trans
    (mul_le_mul_of_nonneg_right hn (by positivity))
  have e := card_filter_add_card_filter_not (s := f T) (fun w => T.covers (links R w))
  have e' := congrArg (Nat.cast : ℕ → ℝ) e
  rw [Nat.cast_add] at e'
  unfold g
  linarith

end PolymerFolding
