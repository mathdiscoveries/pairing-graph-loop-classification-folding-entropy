/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Cooldown
public import CompletePairingGraphMinimumLoopClassification.Positive

/-! # Loop-dependent upper bound for the distinct word count -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {l m s : ℕ}

theorem shape_clear {n : ℕ} {M : Finset (Fin n × Fin n)} {w : Fin n → α}
    (h : IsFold R l w M) (i : Fin n) (hi : shape M i = 1) :
    i.val + l < n ∧ ∀ j, i < j → j.val ≤ i.val + l → shape M j ≠ 2 := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ((shape_open M i).mp hi)
  have hp' := (h.1 p hp).1
  refine ⟨by omega,?_⟩
  intro j hij hj e
  have hn : j ∉ gaps M := fun g => by rw [(shape_gap _ _).mpr g] at e; contradiction
  rcases Finset.mem_union.mp (Finset.notMem_compl.mp hn) with hj'|hj'
  · rw [(shape_open _ _).mpr hj'] at e
    contradiction
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj'
  have hq' := (h.1 q hq).1
  have hn' : q ≠ p := by intro he; subst q; omega
  exact (h.2 q hq p hp hn').2.2.2.2 ⟨by omega,by omega,by omega⟩

theorem fold_massL {M : Finset (Fin (2*m+s) × Fin (2*m+s))}
    {w : Fin (2*m+s) → α} (h : IsFold R l w M) (hc : M.card = m)
    (x y : ℝ) : massL l x y 0 (shape M) = y^s * x^(2*m) := by
  have hg : (gaps M).card = s := by rw [gap_count h,hc]; omega
  rw [massL_eq l x y 0 (shape M) (Nat.zero_le _) (by simp) (shape_clear h)]
  · rw [← Finset.prod_mul_prod_compl (gaps M)]
    have e : ∏ i ∈ gaps M, (if shape M i = 0 then y else x) = ∏ _i ∈ gaps M, y :=
      Finset.prod_congr rfl fun i hi => if_pos ((shape_gap M i).mpr hi)
    have f : ∏ i ∈ (gaps M)ᶜ, (if shape M i = 0 then y else x) = ∏ _i ∈ (gaps M)ᶜ, x :=
      Finset.prod_congr rfl fun i hi => if_neg (mt (shape_gap M i).mp (Finset.mem_compl.mp hi))
    rw [e,f,Finset.prod_const,Finset.prod_const,Finset.card_compl,Fintype.card_fin,hg]
    simp
variable [Fintype α] [DecidableRel R]

theorem loop_count (R : α → α → Prop) [DecidableRel R] (m s : ℕ)
    {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (he : a^2 = y^l) (hr : x*(1+a) = 1-y) :
    (N_fold R l m s:ℝ) * (y^s * x^(2*m)) ≤
      (pairingD R:ℝ)^m * (Fintype.card α:ℝ)^s := by
  let n := 2*m+s
  let U := {M : Finset (Fin n × Fin n) // M.card = m ∧ ∃ w, IsFold R l w M}
  let V (M : U) := {v : Fin n → α // IsFold R l v M.val}
  have hc (M : U) : Fintype.card (V M) ≤ pairingD R^m * Fintype.card α^s := by
    obtain ⟨w,h⟩ := M.property.2
    simpa [V,M.property.1,n] using label_bound w h
  let F (M : U) := shape M.val
  have hi : Function.Injective F := by
    intro M N e
    change shape M.val = shape N.val at e
    apply Subtype.ext
    apply matching_unique M.property.2.choose_spec N.property.2.choose_spec
    · ext i
      rw [← shape_open,← shape_open,e]
    · ext i
      rw [← shape_gap,← shape_gap,e]
  have hu' : (Fintype.card U:ℝ) * (y^s * x^(2*m)) ≤ 1 := by
    calc
      _ = ∑ M : U, massL l x y 0 (F M) := by
        rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
        exact Finset.sum_congr rfl fun M _ =>
          (fold_massL M.property.2.choose_spec M.property.1 x y).symm
      _ ≤ ∑ w : Fin n → Fin 3, massL l x y 0 w := by
        rw [← Finset.sum_image hi.injOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          massL_pos hx hy _ _
      _ ≤ _ := by simpa [budget,ne_of_gt (show 0 < 1+a by positivity)] using massL_bound hy ha hx he hr 0 n
  let G (w : Accepted R l m n) : Σ M : U, V M :=
    ⟨⟨w.property.choose,w.property.choose_spec.2,w.val,w.property.choose_spec.1⟩,
      w.val,w.property.choose_spec.1⟩
  have hin : Function.Injective G := fun _ _ e => Subtype.ext (congrArg
    (fun x : Σ M : U, V M => x.2.val) e)
  have hb := Nat.card_le_card_of_injective G hin
  rw [Nat.card_eq_fintype_card (α := Σ M : U, V M),Fintype.card_sigma] at hb
  have hb' : N_fold R l m s ≤ Fintype.card U * (pairingD R^m * Fintype.card α^s) :=
    hb.trans ((Finset.sum_le_sum (fun M _ => hc M)).trans_eq (by simp))
  have hb'' := Nat.cast_le (α := ℝ) |>.mpr hb'
  push_cast at hb''
  refine (mul_le_mul_of_nonneg_right hb'' (by positivity :
    0 ≤ y^s * x^(2*m))).trans ?_
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) hu'

open Real

theorem loop_log (hne : ∃ x y, R x y)  (m s : ℕ) (hs : l ≤ s)
    {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (he : a^2 = y^l) (hr : x*(1+a) = 1-y) :
    log (N_fold R l m s) ≤ m * (log (pairingD R) - 2*log x) +
      s * (log (Fintype.card α) - log y) := by
  have hn := count_pos (m := m) hne hs
  have hd := edges_pos hne
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  have h := log_le_log (by positivity) (loop_count R m s hx hy ha he hr)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  linarith

theorem loop_rate (hne : ∃ x y, R x y)
    {x y a t : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (he : a^2 = y^l) (hr : x*(1+a) = 1-y) (ht : 0 < t) :
    G_fold R l t ≤ log (pairingD R) - 2*log x +
      t * (log (Fintype.card α) - log y) := by
  have hf : Tendsto (fun m : ℕ => (⌊t*m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (limit_sup hne l ht).1 ((hf.mul_const _).const_add _)
  filter_upwards [eventually_ge_atTop (max 1 ⌈(l:ℝ)/t⌉₊)] with m hm
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine (mul_le_mul_of_nonneg_left (loop_log hne m _ (floor_room ht hm) hx hy ha he hr)
    (inv_nonneg.mpr hm0.le)).trans_eq ?_
  field_simp
  <;> ring

end PolymerFolding
