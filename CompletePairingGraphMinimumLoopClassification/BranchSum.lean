/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Catalan

/-! # Finite branching bound using a common cutoff -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  {x z a D d : ℝ} {l r B K : ℕ}

theorem edge_sum (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hp : 0 < r) (hl : l ≤ 4)
    (hb : 2*(256*r) ≤ B) (hb' : B ≤ K)
    (hn : (2*((10000*K^2:ℕ):ℝ)+1)^4 * decay α^r ≤ 1/2)
    (hx : 0 < x) (hx1 : x ≤ 1/100) (hz : 0 < z)
    (h : x^2 ≤ a) (ha : a^2=(Fintype.card α*x)^l) (hk : 1 ≤ (K:ℝ)*x^4)
    (cap : ∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ)*x^s*z^m ≤ 1) :
    2*a*(∑ p ∈ pool R B K, edgeWeight (best R B K) z x p) ≤ 1+x := by
  letI : Inhabited α := ⟨hne.choose⟩
  obtain ⟨S,g,e⟩ := Shrub.forest_sum (pool R B K) l (16*K) (best R B K) x z
  have hB : 0 < B := by omega
  have e₁ (p) (t : p ∈ pool R B K) : ∃ u, p ∈ sleeves R B u ∧ best R B K p=3*B+u := by
    obtain ⟨u,s,b,_⟩ := best_mem t
    exact ⟨u,s,b⟩
  have e₂ (p) (t : p ∈ pool R B K) : p.1.length+p.2.length ≤ 12*K := by
    obtain ⟨u,s,_,b⟩ := best_mem t
    have := (sleeve_info hB s).2
    omega
  have sz (L) (u : L ∈ S) : L.good (pool R B K) l ∧ L.word.length ≤ 10000*K^2 := by
    obtain ⟨f,y⟩ := g L u
    refine ⟨f,(Shrub.size_bound f e₂).trans ?_⟩
    rw [y]
    have : 1 ≤ K := by omega
    calc
      _ ≤ (33*K)*(12*K)+(17*K)*(4*K) := by gcongr <;> omega
      _ ≤ _ := by nlinarith
  have c := Shrub.mass_bound hs hne hr hp hl hb hn e₁ hx hz cap S sz
  rw [e,← ha] at c
  have w : 0 ≤ ∑ p ∈ pool R B K, edgeWeight (best R B K) z x p :=
    sum_nonneg fun p _ => by unfold edgeWeight;positivity
  apply polynomial_cut hx hx1 h hk (by omega)
  exact (catalan_weight _ _ (lt_of_lt_of_le (by positivity) h) w _).trans
    (mul_le_mul_of_nonneg_left c (by positivity))

theorem branch_sum (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hp : 0 < r) (hl : l ≤ 4)
    (hb : 2*(256*r) ≤ B) (hb' : B ≤ K)
    (hn : (2*((10000*K^2:ℕ):ℝ)+1)^4 * decay α^r ≤ 1/2)
    (hx : 0 < x) (hx1 : x ≤ 1/100) (hz : x^2 ≤ z)
    (h : x^2 ≤ a) (ha : a^2=(Fintype.card α*x)^l) (hk : 1 ≤ (K:ℝ)*x^4)
    (cap : ∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ)*x^s*z^m ≤ 1)
    (hD : (pairingD R : ℝ) = D) (hd : D ≤ d)
    (hv : (1-1/D^9)^(B/9) ≤ x)
    (e : d^B ≤ pairMass x B (shortCuts R B) - charge R B x * (d^9-D^9+x)) :
    2*a*((1-x^2/z)*((D/d)^(2*B)*(z*D)^(3*B)*∑ i ∈ range (K+1), (z*d)^i)) ≤ 1+x := by
  letI : Inhabited α := ⟨hne.choose⟩
  have hB : 0 < B := by omega
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  refine le_trans ?_ (edge_sum hs hne hr hp hl hb hb' hn hx hx1 hz' h ha hk cap)
  apply mul_le_mul_of_nonneg_left _ (by nlinarith)
  refine le_trans ?_ (best_sum hB hx hz' hz K)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((div_le_one hz').mpr hz))
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [sleeve_mass,hD]
  have hd0 : 0 ≤ D := by rw [← hD];positivity
  have y := uniform_bound hs hne hr hx hB hD hd hv e m
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ D^(2*B)))
    (by positivity : 0 ≤ z^(3*B+m)))
  exact le_of_eq (by rw [mul_pow,mul_pow,pow_add,show 3*B=2*B+B by omega];ring)

end PolymerFolding
