/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Limit

/-! # Concavity, continuity and the finite right limit of the rate -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

theorem rate_mono (hne : ∃ x y, R x y) (l : ℕ) :
    MonotoneOn (G_fold R l) (Set.Ioi 0) := by
  haveI : Nonempty α := ⟨hne.choose⟩
  intro x hx y hy h
  apply le_of_tendsto_of_tendsto (limit_sup hne l hx).1 (limit_sup hne l hy).1
  filter_upwards [eventually_ge_atTop (max 1 ⌈(l : ℝ)/x⌉₊)] with n hn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := count_pos (m := n) hne (floor_room hx hn)
  apply Real.log_le_log (by positivity)
  exact_mod_cast count_mono R l n (Nat.floor_mono (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg n)))

/-- Round down the length allocated to the higher gap density. The complementary
block then fits into the remaining gap budget without a rounding correction. -/
theorem mix_rate (hne : ∃ x y, R x y) (l : ℕ) {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (hxy : y ≤ x) :
    a * G_fold R l x + b * G_fold R l y ≤ G_fold R l (a*x + b*y) := by
  let p (n : ℕ) := ⌊a*n⌋₊
  let r (n : ℕ) := n - p n
  have hpn (n : ℕ) : p n ≤ n := by
    have e : a*n ≤ (n : ℝ) := mul_le_of_le_one_left (by positivity) (by linarith)
    simpa using Nat.floor_mono e
  have hrn (n : ℕ) : (r n : ℝ) = n - (p n : ℝ) := Nat.cast_sub (hpn n)
  have hp := tendsto_nat_floor_mul_atTop a ha
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => ⌊b*n⌋₊) ?_ (tendsto_nat_floor_mul_atTop b hb)
    intro n
    have hh : (⌊b*n⌋₊ : ℝ) ≤ (r n : ℝ) := by
      rw [hrn]
      have he : (p n : ℝ) ≤ a*n := Nat.floor_le (by positivity)
      nlinarith [Nat.floor_le (show 0 ≤ b*n by positivity), congrArg (· * (n : ℝ)) hab]
    exact_mod_cast hh
  have hp' : Tendsto (fun n : ℕ => (p n : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 b) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hp'
    rw [show 1-a = b by linarith] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hrn, sub_div, div_self (by positivity)]
  have H := (hp'.mul ((limit_sup hne l hx).1.comp hp)).add
    (hr'.mul ((limit_sup hne l hy).1.comp hr))
  apply le_of_tendsto_of_tendsto H (limit_sup hne l (show 0 < a*x+b*y by positivity)).1
  filter_upwards [hp.eventually (eventually_ge_atTop (max 1 ⌈(l : ℝ)/x⌉₊)),
    hr.eventually (eventually_ge_atTop (max 1 ⌈(l : ℝ)/y⌉₊))] with n h₁ h₂
  change max 1 ⌈(l : ℝ)/x⌉₊ ≤ p n at h₁
  change max 1 ⌈(l : ℝ)/y⌉₊ ≤ r n at h₂
  have hv : ⌊x*p n⌋₊ + ⌊y*r n⌋₊ ≤ ⌊(a*x+b*y)*n⌋₊ := by
    apply Nat.le_floor
    push_cast
    apply le_trans (add_le_add (Nat.floor_le (show 0 ≤ x * p n by positivity))
      (Nat.floor_le (show 0 ≤ y * r n by positivity)))
    rw [hrn, show b = 1-a by linarith]
    have hpp : (p n : ℝ) ≤ a*n := Nat.floor_le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hpp)]
  have hv' := log_append (i := p n) (j := r n) hne (floor_room hx h₁) (floor_room hy h₂) hv
  rw [show p n + r n = n from Nat.add_sub_of_le (hpn n)] at hv'
  have he (i : ℕ) (hi : 1 ≤ i) (z : ℝ) : (i : ℝ) / n * ((i : ℝ)⁻¹ * z) = (n : ℝ)⁻¹ * z := by
    have h0 : 0 < (i : ℝ) := by exact_mod_cast hi
    rw [div_eq_mul_inv, mul_comm (i : ℝ), mul_assoc, mul_inv_cancel_left₀ h0.ne']
  change (p n : ℝ) / n * ((p n : ℝ)⁻¹ * Real.log (N_fold R l (p n) ⌊x*p n⌋₊)) +
    (r n : ℝ) / n * ((r n : ℝ)⁻¹ * Real.log (N_fold R l (r n) ⌊y*r n⌋₊)) ≤ _
  rw [he _ (le_trans (le_max_left _ _) h₁), he _ (le_trans (le_max_left _ _) h₂), ← mul_add]
  exact mul_le_mul_of_nonneg_left hv' (by positivity)

/-- Part 1. The real limit equals the supremum over the specified tail.
The rate satisfies pointwise bounds and is monotone, concave and continuous on the positive ray,
with a finite right limit at zero. -/
theorem rate_properties.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (l : ℕ) :
    (∀ m s : ℕ, ∀ w : Fin (2 * m + s) → α,
      (∃ M, IsFold R l w M ∧ 2 * m + s - 2 * M.card ≤ s) ↔
        ∃ M, IsFold R l w M ∧ M.card = m) ∧
    (∀ t : ℝ, 0 < t → Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊))
        atTop (𝓝 (G_fold R l t)) ∧
      G_fold R l t = sSup ((fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊)) ''
        Set.Ici (max 1 ⌈(l : ℝ) / t⌉₊)) ∧
      G_fold R l t ∈ Set.Icc (Real.log (pairingD R)) ((2 + t) * Real.log (Fintype.card α))) ∧
    MonotoneOn (G_fold R l) (Set.Ioi 0) ∧
    ConcaveOn ℝ (Set.Ioi 0) (G_fold R l) ∧ ContinuousOn (G_fold R l) (Set.Ioi 0) ∧
    ∃ g ∈ Set.Icc (Real.log (pairingD R)) (2 * Real.log (Fintype.card α)),
      Tendsto (G_fold R l) (𝓝[>] 0) (𝓝 g) := by
  clear hq hsym
  have hm := rate_mono hne l
  have hc : ConcaveOn ℝ (Set.Ioi 0) (G_fold R l) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    rcases ha.eq_or_lt with ha|ha
    · subst a
      simp_all only [zero_add, zero_mul, one_mul,le_refl]
    rcases hb.eq_or_lt with hb|hb
    · subst b
      simp_all only [add_zero, zero_mul, one_mul,le_refl]
    rcases le_total y x with h|h
    · exact mix_rate hne l hx hy ha hb hab h
    rw [add_comm, add_comm (a*x)]
    exact mix_rate hne l hy hx hb ha (by linarith) h
  refine ⟨fun _ _ w => delete_surplus w, fun _ ht => limit_sup hne l ht, hm, hc,
    hc.continuousOn isOpen_Ioi, ?_⟩
  let S := G_fold R l '' Set.Ioi 0
  have hb : BddBelow S := ⟨Real.log (pairingD R), by
    rintro _ ⟨t,ht,rfl⟩
    exact (limit_sup hne l ht).2.2.1⟩
  have hs : S.Nonempty := ⟨_,1,zero_lt_one,rfl⟩
  have H : Tendsto (G_fold R l) (𝓝[>] 0) (𝓝 (sInf S)) := by
    refine tendsto_order.mpr ⟨fun b h => ?_,fun b h => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact h.trans_le (csInf_le hb ⟨t,ht,rfl⟩)
    obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := (csInf_lt_iff hb hs).mp h
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (show (0 : ℝ) < x from hx))] with t ht htx
    exact (hm ht hx (le_of_lt htx)).trans_lt hx'
  have hu : Tendsto (fun t : ℝ => (2+t)*Real.log (Fintype.card α))
      (𝓝[>] 0) (𝓝 (2*Real.log (Fintype.card α))) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).mul_const (Real.log (Fintype.card α))
  exact ⟨_,⟨le_csInf hs (by rintro _ ⟨t,ht,rfl⟩; exact (limit_sup hne l ht).2.2.1),
    le_of_tendsto_of_tendsto H hu (eventually_mem_nhdsWithin.mono fun _ ht =>
      (limit_sup hne l ht).2.2.2)⟩,H⟩

end PolymerFolding
