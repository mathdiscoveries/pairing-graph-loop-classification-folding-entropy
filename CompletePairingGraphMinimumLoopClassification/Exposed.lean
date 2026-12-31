/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Barrier
public import CompletePairingGraphMinimumLoopClassification.Switch

/-! # Uniform bound on the mass of ambiguous one-defect cuts -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem straight_card (R : α → α → Prop) [DecidableRel R] (n : ℕ) :
    (strands R n 0).card = pairingD R ^ n := by
  induction n with
  | zero => simp [strands]
  | succ n ih =>
    rw [strands_succ,pow_succ']
    simpa [slack,pad] using congrArg (pairingD R * ·) ih

theorem straight_mem {u v : List α} {n : ℕ} (g : Align R u v n)
    (l : u.length = n) (r : v.length = n) : (u,v) ∈ strands R n 0 := by
  have d : defect u v n = 0 := by simp [defect,l,r,two_mul]
  simpa only [d,slack,pad] using g.encoded

theorem exposed_step (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (B : ℕ) :
    (exposedCuts R (B+4)).card + pairingD R ^ 4 * (extras R B).card ≤
      (extras R (B+4)).card + (pairingD R ^ 4 - 1) * (exposedCuts R B).card := by
  obtain ⟨a,b,c,d,hab,hcd,hac⟩ := forbidden_pair hs hne hr
  let p : Strings α := ([d,d,d,a],[c,c,c,b])
  have hp : p ∈ strands R 4 0 := by
    have h := hs _ _ hcd
    exact straight_mem (.step h (.step h (.step h (.step hab .nil)))) rfl rfl
  let A := strands R 4 0 ×ˢ extras R B
  let W := (strands R 4 0).erase p ×ˢ exposedCuts R B
  let U := (A \ W).image joinStrands
  have hc : U.card = (A \ W).card := by
    apply Finset.card_image_of_injOn
    apply Set.InjOn.mono _ (show Set.InjOn (joinStrands (α := α)) {p | p ∈ A} from
      join_inj (fun _ h => (strands_full h).2) _)
    exact Finset.sdiff_subset
  have he : U ⊆ extras R (B+4) \ exposedCuts R (B+4) := by
    intro q hq
    obtain ⟨⟨⟨u,v⟩,s,t⟩,hh,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨h,g⟩ := Finset.mem_sdiff.mp hh
    obtain ⟨hu,ht⟩ := Finset.mem_product.mp h
    refine Finset.mem_sdiff.mpr ⟨(mem_extras hs).mpr (extend_extra hu ((mem_extras hs).mp ht)),?_⟩
    intro hh
    have hn := (Finset.mem_filter.mp hh).2
    apply g
    refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_,hu⟩,
      Finset.mem_filter.mpr ⟨ht,fun e => hn (e.extend ((strands_full hu).2.1.trans
        (strands_full hu).2.2.symm))⟩⟩
    intro eq
    change (u,v) = ([d,d,d,a],[c,c,c,b]) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hn ⟨[],[],s,t,a,b,c,d,rfl,hac,rfl,rfl⟩
  have hs' : W ⊆ A := Finset.product_subset_product (Finset.erase_subset _ _)
    (Finset.filter_subset _ _)
  have hh : (exposedCuts R (B+4)) ⊆ extras R (B+4) := Finset.filter_subset _ _
  have hi := Finset.card_le_card he
  rw [hc,Finset.card_sdiff_of_subset hs',Finset.card_sdiff_of_subset hh] at hi
  have le := Finset.card_le_card hs'
  have le' := Finset.card_le_card hh
  have hd : (exposedCuts R (B+4)).card + A.card ≤ (extras R (B+4)).card + W.card := by omega
  simpa only [A,W,Finset.card_product,Finset.card_erase_of_mem hp,straight_card] using hd

/-- A geometric loss every four steps keeps the normalized count bounded,
independently of the length of a block. -/
theorem exposed_bound (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hb : 0 < pairingB R) (B : ℕ) :
    ((exposedCuts R B).card : ℝ) ≤ 8 * pairingB R * (pairingD R : ℝ)^4 * (pairingD R : ℝ)^B := by
  have hd : (1:ℝ) ≤ pairingD R := by exact_mod_cast (show 1 ≤ pairingD R from edges_pos hne)
  have hd' : (1:ℝ) ≤ (pairingD R : ℝ)^4 := one_le_pow₀ hd
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases he : B < 4
    · have h := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card
        (show exposedCuts R B ⊆ extras R B from Finset.filter_subset _ _))
      rw [extras_card hs hne] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : (B:ℝ) < 4 := by exact_mod_cast he
      nlinarith
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt he)
    have g := Nat.cast_le (α := ℝ) |>.mpr (exposed_step hs hne hr n)
    have ht : 1 ≤ pairingD R ^ 4 := by exact_mod_cast hd'
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_one,
      Nat.cast_pow,extras_card hs hne,extras_card hs hne,Nat.cast_add,Nat.cast_ofNat,pow_add] at g
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left (ih n (by omega)) (sub_nonneg.mpr hd')]

end PolymerFolding
