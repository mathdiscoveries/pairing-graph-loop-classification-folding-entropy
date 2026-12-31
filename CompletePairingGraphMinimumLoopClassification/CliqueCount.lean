/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Counting
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sigma

/-! # Necessary and sufficient position bounds for clique words -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {S : Finset α} {n m l s : ℕ}

theorem clique_necessary (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S)
    (w : Accepted R l m n) :
    2*m ≤ (Finset.univ.filter fun i => w.val i ∈ S).card := by
  obtain ⟨M,h,hM⟩ := w.property
  have L : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) :=
    fun a ha b hb e => Classical.byContradiction fun ne => (h.2 a ha b hb ne).1 e
  have H : Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) :=
    fun a ha b hb e => Classical.byContradiction fun ne => (h.2 a ha b hb ne).2.2.2.1 e
  have d : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hj
    by_cases hn : x = y
    · subst y
      have := (h.1 x hx).1
      omega
    exact (h.2 x hx y hy hn).2.1 e.symm
  rw [show 2*m =
      (M.image Prod.fst ∪ M.image Prod.snd).card by
        rw [Finset.card_union_of_disjoint d, Finset.card_image_of_injOn L,
          Finset.card_image_of_injOn H,hM,two_mul]]
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_union.mp hi with h'|h'
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h'
    exact ((hR _ _).mp (h.1 p hp).2).1
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h'
  exact ((hR _ _).mp (h.1 p hp).2).2

theorem clique_sufficient (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S)
    (w : Fin n → α) (P : Finset (Fin n)) (hc : P.card = 2*m+l)
    (hw : ∀ i ∈ P, w i ∈ S) : ∃ M, IsFold R l w M ∧ M.card = m := by
  let f := P.orderEmbOfFin hc
  let a (i : Fin m) : Fin (2*m+l) := ⟨i.val,by omega⟩
  let b (i : Fin m) : Fin (2*m+l) := ⟨2*m+l-1-i.val,by omega⟩
  refine nested_fold w (fun i => f (a i)) (fun i => f (b i))
    (fun _ _ h => f.strictMono h) ?_ ?_ ?_
  · intro i j h
    apply f.strictMono
    simp only [Fin.lt_def,b]
    omega
  · intro i j
    have h (k : ℕ) (hk : k ≤ l) :
        (f (a i)).val + k ≤ (f ⟨i.val+k,by omega⟩).val := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have he : f ⟨i.val+k,by omega⟩ < f ⟨i.val+(k+1),by omega⟩ :=
          f.strictMono (by simp [Fin.lt_def])
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) he)
    exact lt_of_le_of_lt (h l le_rfl)
      (show f _ < f (b j) from f.strictMono (by simp only [Fin.lt_def,b]; omega))
  · intro i
    exact (hR _ _).mpr ⟨hw _ (P.orderEmbOfFin_mem hc _),hw _ (P.orderEmbOfFin_mem hc _)⟩

variable [Fintype α]

theorem clique_lower (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S) (h : l ≤ s) :
    (2*m+s).choose (2*m+l) * (S.card^(2*m+l) * (Fintype.card α-S.card)^(s-l)) ≤
      N_fold R l m s := by
  let n := 2*m+s
  let U := (Finset.univ : Finset (Fin n)).powersetCard (2*m+l)
  let W (P : ↥U) := (↥P.val → ↥S) × (↥(P.valᶜ) → ↥(Sᶜ))
  let w (P : ↥U) (u : W P) (i : Fin n) : α :=
    if hi : i ∈ P.val then (u.1 ⟨i,hi⟩).val else (u.2 ⟨i,Finset.mem_compl.mpr hi⟩).val
  have wm (P : ↥U) (u : W P) (i : Fin n) : w P u i ∈ S ↔ i ∈ P.val := by
    unfold w
    split
    · exact iff_of_true (Subtype.property _) (by assumption)
    · exact iff_of_false (Finset.mem_compl.mp (Subtype.property _)) (by assumption)
  have pc (P : ↥U) : P.val.card = 2*m+l := (Finset.mem_powersetCard.mp P.property).2
  let F (a : Σ P, W P) : Accepted R l m n :=
    ⟨w a.1 a.2,clique_sufficient hR _ _ (pc a.1) (fun i hi => (wm _ _ i).mpr hi)⟩
  have hi : Function.Injective F := by
    rintro ⟨P,u⟩ ⟨Q,v⟩ e
    have he : w P u = w Q v := congrArg Subtype.val e
    have hp : P = Q := Subtype.ext (Finset.ext fun i => by rw [← wm P u, ← wm Q v, he])
    subst Q
    have hu : u = v := by
      refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
      · simpa [w,i.property] using congrFun he i.val
      · simpa [w,Finset.mem_compl.mp i.property] using congrFun he i.val
    rw [hu]
  have hh := Nat.card_le_card_of_injective F hi
  rw [Nat.card_eq_fintype_card (α := Σ P, W P), Fintype.card_sigma] at hh
  have hw (P : ↥U) : Fintype.card (W P) =
      S.card^(2*m+l) * (Fintype.card α-S.card)^(s-l) := by
    simp [W, Fintype.card_fun, Finset.card_compl, pc, n, show 2*m+s-(2*m+l)=s-l by omega]
  simp_rw [hw] at hh
  simpa [U,n,N_fold,Accepted,Finset.card_powersetCard] using hh

theorem clique_upper (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S)
    (l m s : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    N_fold R l m s * z^(2*m) ≤ ((S.card : ℝ)*z + (Fintype.card α - (S.card : ℝ)))^(2*m+s) := by
  let n := 2*m+s
  let f (x : α) : ℝ := if x ∈ S then z else 1
  let W := Finset.univ.filter fun w : Fin n → α => ∃ M, IsFold R l w M ∧ M.card = m
  have hn : N_fold R l m s = W.card := by
    unfold N_fold
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : (∑ x, f x) = S.card*z + (Fintype.card α - (S.card : ℝ)) := by
    have hle := S.card_le_univ
    rw [← Finset.sum_add_sum_compl S]
    have a : ∑ x ∈ S, f x = ∑ _x ∈ S, z := Finset.sum_congr rfl fun x hx => by simp [f,hx]
    have b : ∑ x ∈ Sᶜ, f x = ∑ _x ∈ Sᶜ, (1 : ℝ) := Finset.sum_congr rfl fun x hx =>
      by simp [f,Finset.mem_compl.mp hx]
    rw [a,b]
    simp [Finset.card_compl, Nat.cast_sub hle]
  rw [← he, Fintype.sum_pow, hn, ← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) ?_)
  · apply Finset.sum_le_sum
    intro w hw
    have c := clique_necessary hR (⟨w,(Finset.mem_filter.mp hw).2⟩ : Accepted R l m n)
    simp only [f, ← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ hz c
  · intro w _ _
    exact Finset.prod_nonneg fun i _ => by unfold f; split <;> linarith

end PolymerFolding
