/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Endpoints

/-! # Sparse descriptions of positive-loop folds -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {l n : ℕ} {w v : Fin n → α}
    {M N : Finset (Fin n × Fin n)}

/-- Mark the first opening in each interval between gaps that has an opening. -/
def starts (M : Finset (Fin n × Fin n)) :=
  (M.image Prod.fst).filter fun i =>
    ∀ a ∈ M.image Prod.fst, a < i → ∃ j ∈ gaps M, a < j ∧ j ≤ i

theorem not_gap {i : Fin n} (hi : i ∈ M.image Prod.fst) : i ∉ gaps M :=
  fun e => Finset.mem_compl.mp e (Finset.mem_union_left _ hi)

/-- Every run of openings consumes a gap. -/
theorem next_gap (h : IsFold R l w M) (hl : 0 < l)
    {i : Fin n} (hi : i ∈ M.image Prod.fst) :
    ∃ j ∈ gaps M, i < j ∧ ∀ a : Fin n, i ≤ a → a < j → a ∈ M.image Prod.fst := by
  let S := Finset.univ.filter fun a => i < a ∧ a ∉ M.image Prod.fst
  have hs : S.Nonempty := by
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp hi
    have := (h.1 p hp).1
    exact ⟨p.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
      Finset.disjoint_right.mp (endpoint_disjoint h) (Finset.mem_image_of_mem _ hp)⟩⟩
  let j := S.min' hs
  obtain ⟨hj,hj'⟩ := (Finset.mem_filter.mp (S.min'_mem hs)).2
  change i < j at hj
  change j ∉ M.image Prod.fst at hj'
  have ha : ∀ a : Fin n, i ≤ a → a < j → a ∈ M.image Prod.fst := by
    intro a ha hb
    rcases ha.eq_or_lt with rfl|lt
    · exact hi
    by_contra hn
    exact hb.not_ge (S.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,hn⟩))
  refine ⟨j,?_,hj,ha⟩
  by_contra hn
  let a : Fin n := ⟨j.val-1,by omega⟩
  exact hj' (after_open h hl (ha a (by simp only [a, Fin.le_def, Fin.lt_def]; omega) (by simp only [a, Fin.le_def, Fin.lt_def]; omega))
    (by simp only [a, Fin.le_def, Fin.lt_def]; omega) hn)

theorem start_count (h : IsFold R l w M) (hl : 0 < l) :
    (starts M).card ≤ (gaps M).card := by
  have hf (i : ↥(starts M)) := next_gap h hl (Finset.mem_filter.mp i.property).1
  choose f hf' using hf
  let F : ↥(starts M) → ↥(gaps M) := fun i => ⟨f i,(hf' i).1⟩
  have ha (i j : ↥(starts M)) (lt : i.val < j.val) : f i ≠ f j := by
    obtain ⟨a,hg,hi,hj⟩ := (Finset.mem_filter.mp j.property).2 _
      (Finset.mem_filter.mp i.property).1 lt
    intro he
    exact not_gap ((hf' i).2.2 a hi.le (hj.trans_lt (he.symm ▸ (hf' j).2.1))) hg
  have inj : Function.Injective F := by
    intro i j e
    have eq : f i = f j := congrArg Subtype.val e
    rcases lt_trichotomy i.val j.val with lt|eq'|gt
    · exact (ha i j lt eq).elim
    · exact Subtype.ext eq'
    · exact (ha j i gt eq.symm).elim
  simpa using Fintype.card_le_of_injective F inj

theorem opens_of_starts (h : IsFold R l w M) (hl : 0 < l) (i : Fin n) :
    i ∈ M.image Prod.fst ↔ ∃ a ∈ starts M, a ≤ i ∧
      ∀ j ∈ gaps M, a < j → i < j := by
  constructor
  · intro hi
    let S := (M.image Prod.fst).filter fun a => a ≤ i ∧ ∀ j ∈ gaps M, a < j → i < j
    have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,le_rfl,fun _ _ e => e⟩⟩
    let a := S.min' hs
    have ha : a ∈ S := S.min'_mem hs
    obtain ⟨ho,hb,hc⟩ := Finset.mem_filter.mp ha
    refine ⟨a,Finset.mem_filter.mpr ⟨ho,?_⟩,hb,hc⟩
    intro b he lt
    by_contra! hn
    exact lt.not_ge (S.min'_le b (Finset.mem_filter.mpr
      ⟨he,lt.le.trans hb,fun j hj hbj => hc j hj (hn j hj hbj)⟩))
  · rintro ⟨a,ha,hb,hc⟩
    obtain ⟨j,hj,lt,all⟩ := next_gap h hl (Finset.mem_filter.mp ha).1
    exact all i hb (hc j hj lt)

theorem sparse_unique (h : IsFold R l w M) (g : IsFold R l v N) (hl : 0 < l)
    (e : starts M = starts N) (f : gaps M = gaps N) : M = N := by
  apply matching_unique h g _ f
  ext i
  rw [opens_of_starts h hl, opens_of_starts g hl,e,f]

end PolymerFolding
