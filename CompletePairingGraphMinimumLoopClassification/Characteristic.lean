/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Realize
public import CompletePairingGraphMinimumLoopClassification.Growth

/-! # A finite count bound and the characteristic inequality for the chain growth rate -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Real Finset

variable {α : Type*} [Fintype α] [Inhabited α] {R : α → α → Prop} [DecidableRel R]
  {x d L : ℝ} {l B : ℕ}

theorem chain_mass_upper (hx : 0 < x)
    (h : ∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ) * x^s ≤ exp (m*L))
    {m : ℕ} (hm : 0 < m) :
    pairMass x m (chains R m) * x^l ≤ 15 * (m:ℝ)^2 * (exp L)^m := by
  let A (j : ℕ) := (chains R m).filter fun p => defect p.1 p.2 m = j
  have eq : pairMass x m (chains R m) =
      ∑ j ∈ range (2*m+1), ((A j).card : ℝ) * x^j := by
    unfold pairMass
    rw [← sum_fiberwise_of_maps_to (t := range (2*m+1))
      (g := fun p => defect p.1 p.2 m) (fun p hp =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_chains.mp hp).2))]
    apply sum_congr rfl
    intro j _
    rw [sum_congr rfl (g := fun _ => x^j) (fun _ hp => by rw [(mem_filter.mp hp).2]),
      sum_const,nsmul_eq_mul]
  rw [eq,sum_mul]
  apply le_trans (b := ∑ _j ∈ range (2*m+1), (4*(m:ℝ)+1) * exp (m*L))
  · apply sum_le_sum
    intro j _
    have g := Nat.cast_le (α := ℝ) |>.mpr (chain_card l m j R)
    push_cast at g
    rw [mul_assoc,← pow_add]
    apply le_trans (mul_le_mul_of_nonneg_right g (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ _ hm (by omega)) (by positivity)
  · rw [sum_const,nsmul_eq_mul,card_range,exp_nat_mul]
    push_cast
    rw [← mul_assoc]
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem chain_rate (hx : 0 < x)
    (h : ∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ) * x^s ≤ exp (m*L))
    (a : ∃ c : ℝ, 0 < c ∧ ∀ m, c*d^m ≤ pairMass x m (chains R m)) :
    d ≤ exp L := by
  obtain ⟨c,hc,hc'⟩ := a
  by_contra! e
  have hd := (exp_pos _).trans e
  have f := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity : 0 ≤ exp L/d)
    ((div_lt_one hd).mpr e)).const_mul 15
  rw [mul_zero] at f
  have bad : c*x^l ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds f
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [(mul_le_mul_of_nonneg_right (hc' m) (pow_nonneg hx.le l)).trans
      (chain_mass_upper hx h hm)]
  exact (by positivity : 0 < c*x^l).not_ge bad

theorem chain_characteristic (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hx : 0 < x) (hb : 0 < B)
    (h : ∀ m s : ℕ, 0 < m → l ≤ s → (N_fold R l m s : ℝ) * x^s ≤ exp (m*L)) :
    (pairingD R : ℝ) ≤ exp L ∧
    pairMass x B (shortCuts R B) - charge R B x * ((exp L)^9-(pairingD R : ℝ)^9) ≤
      (exp L)^B := by
  have hD : (pairingD R : ℝ) ≤ exp L := by
    apply chain_rate hx h
    refine ⟨1,one_pos,fun m => ?_⟩
    have sub : strands R m 0 ⊆ chains R m := by
      rintro ⟨u,v⟩ hv
      obtain ⟨p,l,r⟩ := strands_full hv
      exact mem_chains.mpr ⟨p,by simp [defect,l,r,two_mul]⟩
    rw [one_mul,← Nat.cast_pow,← straight_card,← straight_mass hx (Finset.Subset.refl _)]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  refine ⟨hD,?_⟩
  have f : Continuous (fun d : ℝ =>
      pairMass x B (shortCuts R B) - charge R B x * (d^9-(pairingD R : ℝ)^9)) :=
    by fun_prop
  have g : Continuous (fun d : ℝ => d^B) := by fun_prop
  apply le_of_tendsto_of_tendsto (f.continuousWithinAt (s := Set.Ioi (exp L)) (x := exp L))
    (g.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact le_of_not_ge fun e => (show exp L < d from hd).not_ge
    (chain_rate hx h (growth_bound hs hne hr hx hb (hD.trans (le_of_lt hd)) e))

end PolymerFolding
