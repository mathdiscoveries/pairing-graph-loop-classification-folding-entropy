/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Ribbon

/-! # A uniform finite-length estimate for chains of bounded-defect pieces -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {D d Y W x θ : ℝ} {B : ℕ}

theorem ribbon_growth {A H : ℕ → ℝ} (hb : 0 < B) (hD : 1 ≤ D) (hd : D ≤ d)
    (hw : 0 ≤ W) (hy : W ≤ Y)
    (a : ∀ m, D^(B+m) ≤ A m) (h : ∀ m, 0 ≤ H m)
    (u : ∀ m, A m * (Y-W) + H m * W ≤ A (m+B))
    (v : ∀ m, A m + H m * (D^9-1) ≤ H (m+9))
    (hp : 0 ≤ θ) (ht : θ ≤ 1) (hf : D^9-1 ≤ θ * D^9) (hz : θ^(B/9) ≤ x)
    (e : d^B ≤ Y - W * (d^9-D^9+x)) (m : ℕ) :
    (D/d)^(2*B)*D^B*d^m ≤ A m := by
  have hD0 : 0 < D := by linarith
  have hd0 : 0 < d := by linarith
  let c := (D/d)^(2*B)*D^B
  let g := 1-(d^9-D^9)
  have hc : 0 < c := by unfold c; positivity
  have h9 := sub_nonneg.mpr (one_le_pow₀ (n := 9) hD)
  have ht9 := pow_le_pow_left₀ hD0.le hd 9
  have s (m : ℕ) (hm : m ≤ 2*B) : c*d^m ≤ A m := by
    apply le_trans _ (a m)
    have e := pow_le_pow_of_le_one (div_nonneg hD0.le hd0.le)
      ((div_le_one hd0).mpr hd) hm
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right e (pow_nonneg hD0.le B)) (pow_nonneg hd0.le m))
    rw [div_pow,pow_add]
    exact le_of_eq (by field_simp)
  refine And.left (b := c*d^m*(g-θ^(m/9)) ≤ H m) ?_
  induction m using Nat.strong_induction_on with
  | h m ih =>
    constructor
    · by_cases z : m ≤ 2*B
      · exact s _ z
      have i := ih (m-B) (by omega)
      have p := add_le_add (mul_le_mul_of_nonneg_right i.1 (sub_nonneg.mpr hy))
        (mul_le_mul_of_nonneg_right i.2 hw)
      have t := p.trans (u (m-B))
      rw [Nat.sub_add_cancel (by omega : B ≤ m)] at t
      apply le_trans _ t
      have f := (pow_le_pow_of_le_one hp ht (show B/9 ≤ (m-B)/9 by omega)).trans hz
      have r := mul_le_mul_of_nonneg_left
        (e.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
          (add_le_add_right f (d^9-D^9)) hw) Y)) (show 0 ≤ c*d^(m-B) by positivity)
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : B ≤ m)] at r
      unfold g
      linarith
    · by_cases z : m < 9
      · rw [show m/9 = 0 by omega,pow_zero]
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (show g-1 ≤ 0 by unfold g; linarith)).trans (h _)
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt z)
      rw [Nat.add_comm 9 n]
      have i := ih n (by omega)
      apply le_trans _ ((add_le_add i.1 (mul_le_mul_of_nonneg_right i.2 h9)).trans (v n))
      rw [show (n+9)/9 = n/9+1 by omega,pow_add,pow_succ θ,← mul_assoc]
      have p := mul_le_mul_of_nonneg_left
        (hf.trans (mul_le_mul_of_nonneg_left ht9 hp)) (pow_nonneg hp (n/9))
      apply le_trans (b := c*d^n * (1+(g-θ^(n/9))*(D^9-1)))
      · rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold g
        linarith [sq_nonneg (d^9-D^9)]
      · exact le_of_eq (by ring)

variable {α : Type*} [Fintype α] [Inhabited α] {R : α → α → Prop} [DecidableRel R]

theorem uniform_bound (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hr : 2 ≤ (adjacency R).rank) (hx : 0 < x) (hb : 0 < B)
    (hD : (pairingD R : ℝ) = D) (hd : D ≤ d)
    (hz : (1-1/D^9)^(B/9) ≤ x)
    (e : d^B ≤ pairMass x B (shortCuts R B) - charge R B x * (d^9-D^9+x))
    (m : ℕ) :
    (D/d)^(2*B)*D^B*d^m ≤ pairMass x (B+m) (ribbons R B m) := by
  have h1 : 1 ≤ D := by rw [← hD];exact_mod_cast (show 1 ≤ pairingD R from edges_pos hne)
  have h9 : 1 ≤ D^9 := one_le_pow₀ h1
  have hd0 : 0 < D := by linarith
  apply ribbon_growth (A := fun n => pairMass x (B+n) (ribbons R B n))
    (H := fun n => pairMass x (B+n) (ready R B n)) hb h1 hd
    (pairMass_nonneg hx _ _) _ _ (fun _ => pairMass_nonneg hx _ _)
    (ribbon_step hs hx hb) _ _ _ _ hz e
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  · intro n
    have sub : strands R (B+n) 0 ⊆ ribbons R B n := by
      rintro ⟨u,v⟩ hv
      obtain ⟨p,l,r⟩ := strands_full hv
      exact (mem_ribbons hb).mpr (.single p (by omega) (by omega))
    apply le_trans _ (show pairMass x (B+n) (strands R (B+n) 0) ≤ pairMass x (B+n) (ribbons R B n) from
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    rw [straight_mass hx (Finset.Subset.refl _),straight_card,Nat.cast_pow,hD]
  · intro n
    simpa only [Nat.add_assoc,hD] using ready_step hs hne hr hx hb n
  · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h9)
  · exact sub_le_self _ (by positivity)
  · rw [sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]

end PolymerFolding
