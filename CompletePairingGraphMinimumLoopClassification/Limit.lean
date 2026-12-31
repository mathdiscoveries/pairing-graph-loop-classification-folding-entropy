/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Counting
public import CompletePairingGraphMinimumLoopClassification.Graph
public import Mathlib.Analysis.Convex.Continuous

/-! # Tail superadditivity and the entropy limit -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- Fekete's argument with an initial interval omitted. A leftover block has
length at least M and strictly less than M+p. -/
theorem tail_limit (a : ℕ → ℝ) (M : ℕ) (hm : 1 ≤ M)
    (hn : ∀ n, M ≤ n → 0 ≤ a n) (u : ℝ)
    (hu : ∀ n, M ≤ n → (n : ℝ)⁻¹ * a n ≤ u)
    (ha : ∀ i j, M ≤ i → M ≤ j → a i + a j ≤ a (i+j)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * a n) atTop
      (𝓝 (sSup ((fun n : ℕ => (n : ℝ)⁻¹ * a n) '' Set.Ici M))) := by
  let f (n : ℕ) := (n : ℝ)⁻¹ * a n
  have hbd : BddAbove (f '' Set.Ici M) := ⟨u, by
    rintro _ ⟨n,h,rfl⟩
    exact hu n h⟩
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨_,⟨p,hp,rfl⟩,hb⟩ := (lt_csSup_iff hbd (Set.nonempty_Ici.image f)).mp hb
    have hp0 : 0 < p := hm.trans hp
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp0
    have hfp : 0 ≤ f p := mul_nonneg (by positivity) (hn p hp)
    have he : (p : ℝ) * f p = a p := mul_inv_cancel_left₀ hp'.ne' _
    have hlow (n : ℕ) (h : M ≤ n) : ((n : ℝ) - (M + (p : ℝ))) * f p ≤ a n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases h' : M + p ≤ n
        · have hd : M ≤ n - p := by omega
          have e : a (n-p) + a p ≤ a n := by
            simpa only [Nat.sub_add_cancel (show p ≤ n by omega)] using ha _ _ hd hp
          have v := ih (n-p) (by omega) hd
          rw [Nat.cast_sub (by omega)] at v
          linarith
        · have hl : (n : ℝ) ≤ M + (p : ℝ) := by exact_mod_cast (lt_of_not_ge h').le
          exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hfp).trans (hn _ h)
    have ht : Tendsto (fun n : ℕ => f p - ((M : ℝ) + p) * f p / n) atTop (𝓝 (f p)) := by
      simpa using (tendsto_const_nhds (x := f p)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (((M : ℝ) + p) * f p))
    filter_upwards [ht.eventually (lt_mem_nhds hb), eventually_ge_atTop M] with n e hn'
    apply lt_of_lt_of_le e
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    change f p - ((M : ℝ) + p) * f p / n ≤ (n : ℝ)⁻¹ * a n
    field_simp
    linarith [hlow n hn']
  · intro b hb
    filter_upwards [eventually_ge_atTop M] with n hn'
    exact lt_of_le_of_lt (le_csSup hbd ⟨n,hn',rfl⟩) hb

variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]

/-- A block size at or above the cutoff leaves enough room for the innermost loop. -/
theorem floor_room {t : ℝ} (ht : 0 < t) {n l : ℕ}
    (h : max 1 ⌈(l : ℝ) / t⌉₊ ≤ n) : l ≤ ⌊t * n⌋₊ := by
  apply Nat.le_floor
  rw [mul_comm]
  exact (div_le_iff₀ ht).mp (Nat.ceil_le.mp (le_trans (le_max_right _ _) h))

theorem count_pos (hne : ∃ x y, R x y) {l m s : ℕ} (h : l ≤ s) :
    0 < N_fold R l m s := by
  have hp := edges_pos hne
  have hc : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  exact lt_of_lt_of_le (by positivity) (nested_count h m)

theorem log_append (hne : ∃ x y, R x y) {l i j s t v : ℕ} (hs : l ≤ s) (ht : l ≤ t)
    (hv : s+t ≤ v) :
    Real.log (N_fold R l i s) + Real.log (N_fold R l j t) ≤ Real.log (N_fold R l (i+j) v) := by
  haveI : Nonempty α := ⟨hne.choose⟩
  have h1 : 0 < (N_fold R l i s : ℝ) := by exact_mod_cast count_pos hne hs
  have h2 : 0 < (N_fold R l j t : ℝ) := by exact_mod_cast count_pos hne ht
  rw [← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (mul_pos h1 h2) (by
    exact_mod_cast (append_count R l i s j t).trans (count_mono R l _ hv))

theorem rate_bounds (hne : ∃ x y, R x y) (l : ℕ) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (h : max 1 ⌈(l : ℝ) / t⌉₊ ≤ n) :
    (n : ℝ)⁻¹ * Real.log (N_fold R l n ⌊t*n⌋₊) ∈
      Set.Icc (Real.log (pairingD R)) ((2+t) * Real.log (Fintype.card α)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hD := edges_pos hne
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have hq' : 0 ≤ Real.log (Fintype.card α) := Real.log_nonneg (by exact_mod_cast hq)
  have hN := count_pos (m := n) hne (floor_room ht h)
  constructor
  · rw [le_inv_mul_iff₀ hn, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.le_mul_of_pos_right _ (pow_pos hq _)).trans
      (nested_count (R := R) (floor_room ht h) n)
  · rw [inv_mul_le_iff₀ hn]
    calc
      _ ≤ Real.log ((Fintype.card α : ℝ) ^ (2*n+⌊t*n⌋₊)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast count_top R l n ⌊t*n⌋₊)
      _ ≤ _ := by
        rw [Real.log_pow, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hq'
        push_cast
        linarith [Nat.floor_le (show 0 ≤ t*n by positivity)]

theorem limit_sup (hne : ∃ x y, R x y) (l : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊))
        atTop (𝓝 (G_fold R l t)) ∧
    G_fold R l t = sSup ((fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊)) ''
      Set.Ici (max 1 ⌈(l : ℝ) / t⌉₊)) ∧
    G_fold R l t ∈ Set.Icc (Real.log (pairingD R)) ((2 + t) * Real.log (Fintype.card α)) := by
  let M := max 1 ⌈(l : ℝ) / t⌉₊
  have H := tail_limit (fun n => Real.log (N_fold R l n ⌊t*n⌋₊)) M (le_max_left _ _)
    (fun n h => Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ N_fold R l n ⌊t*n⌋₊ from count_pos hne (floor_room ht h))))
    _ (fun n h => (rate_bounds hne l ht n h).2) (by
      intro i j hi hj
      apply log_append hne (floor_room ht hi) (floor_room ht hj)
      apply Nat.le_floor
      push_cast
      rw [mul_add]
      exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)))
  have he := H.limUnder_eq
  unfold G_fold
  rw [he]
  exact ⟨H,rfl,isClosed_Icc.mem_of_tendsto H
    ((eventually_ge_atTop M).mono fun n h => rate_bounds hne l ht n h)⟩

end PolymerFolding
