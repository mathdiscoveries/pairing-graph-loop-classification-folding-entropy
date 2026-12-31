/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Budget
public import Mathlib.Data.List.OfFn

/-! # Gap words and chain weights -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] (R : α → α → Prop) [DecidableRel R]
  {x z d : ℝ} {B : ℕ}

/-- Gap words with at least l letters. -/
def gapWords (α : Type*) (x : ℝ) (l : ℕ) : Language (List α) :=
  {p | l ≤ p.1.length ∧ p.2 = x^p.1.length}

theorem gap_budget (l : ℕ) (hx : 0 < x) (hq : Fintype.card α*x < 1) :
    Budget (gapWords α x l) ((Fintype.card α*x)^l * (1-Fintype.card α*x)⁻¹) := by
  let f := fun (n : ℕ) (w : Fin n → α) => (List.ofFn w,x^n)
  let U := fun j => f (l+j) '' (↑(Finset.univ : Finset (Fin (l+j) → α)) : Set _)
  have g := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ (Fintype.card α : ℝ)*x)
    hq).mul_left ((Fintype.card α * x)^l)
  refine (Budget.family U _ (fun j => Budget.image _ _ ?_) g).sub ?_
  · simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
    rw [abs_of_nonneg (by positivity),Nat.cast_pow,← mul_pow,pow_add]
  · rintro ⟨w,c⟩ hwc
    change l ≤ w.length ∧ c = x^w.length at hwc
    obtain ⟨hw,rfl⟩ := hwc
    refine Set.mem_iUnion.mpr ⟨w.length-l,?_⟩
    dsimp [U]
    rw [Nat.add_sub_of_le hw]
    exact ⟨w.get,Finset.mem_univ _,by simp [f]⟩

/-- Weighted pairs of strings, allowing also the zero-match term for an upper bound. -/
def chainWords (R : α → α → Prop) [DecidableRel R] (z x : ℝ) : Language (Strings α) :=
  ⋃ m : ℕ, ⋃ j : ℕ, (fun p => (p,z^m*x^j)) '' (↑(optimal R m j) : Set _)

theorem chain_budget (hb : 0 < B) (hx : 0 < x) (hq : Fintype.card α*x < 1)
    (hz : 0 < z) (hd : (pairingD R : ℝ) ≤ d)
    (hy : series (blocks R B) x ≤ d^B) (hzd : z*d < 1) :
    Budget (chainWords R z x) ((1-Fintype.card α*x)⁻¹^(2*B) * (1-z*d)⁻¹) := by
  have hd0 : 0 ≤ d := (Nat.cast_nonneg _).trans hd
  let o := (1-Fintype.card α*x)⁻¹
  have ho : 1 ≤ o := (one_le_inv₀ (sub_pos.mpr hq)).mpr (by linarith [show 0 ≤ (Fintype.card α:ℝ)*x by positivity])
  have g := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ z*d) hzd).mul_left (o^(2*B))
  refine Budget.family _ _ (fun m => ?_) g
  have h := ((remainder_bound R m hx hq).1.hasSum).mul_left (z^m)
  refine (Budget.family _ _ (fun j => Budget.image _ _ ?_) h).mono ?_
  · simp only [abs_of_nonneg (show 0 ≤ z^m*x^j by positivity),Finset.sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · let r := m % B
    let k := m / B
    have hr : r < B := Nat.mod_lt _ hb
    have hm : k*B+r = m := Nat.div_add_mod' m B
    change z^m * series (optimal R m) x ≤ o^(2*B)*(z*d)^m
    rw [mul_pow, mul_left_comm, mul_comm (o^_)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hm]
    refine (minimal_cut_series R k r hr hx hq).trans ?_
    rw [div_eq_mul_inv,← inv_pow,pow_add d, mul_assoc (d^_)]
    rw [mul_comm k B,pow_mul d]
    have hq0 := sub_pos.mpr hq
    exact mul_le_mul (pow_le_pow_left₀ (tsum_nonneg fun _ => by positivity) hy k)
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hd r)
        (pow_le_pow_right₀ ho (by omega)) (by positivity) (by positivity))
      (by positivity) (by positivity)

end PolymerFolding
