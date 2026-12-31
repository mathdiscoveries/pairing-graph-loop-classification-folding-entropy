/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Counting

/-! # Encoding noncrossing matchings by their endpoints -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {l n : ℕ} {w v : Fin n → α}
    {M N : Finset (Fin n × Fin n)}

/-- Positions left free by a matching. -/
def gaps (M : Finset (Fin n × Fin n)) :=
  (M.image Prod.fst ∪ M.image Prod.snd)ᶜ

theorem endpoint_disjoint (h : IsFold R l w M) :
    Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hj
  by_cases hn : x = y
  · subst y
    have := (h.1 x hx).1
    omega
  exact (h.2 x hx y hy hn).2.1 e.symm

theorem gap_count (h : IsFold R l w M) : (gaps M).card = n - 2*M.card := by
  have L : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) :=
    fun a ha b hb e => Classical.byContradiction fun ne => (h.2 a ha b hb ne).1 e
  have H : Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) :=
    fun a ha b hb e => Classical.byContradiction fun ne => (h.2 a ha b hb ne).2.2.2.1 e
  rw [gaps,Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint
    (endpoint_disjoint h), Finset.card_image_of_injOn L, Finset.card_image_of_injOn H,two_mul]

/-- At the first disputed closing position, any later opening in the
other matching would already have been closed in this one. -/
theorem partner_order (h : IsFold R l w M) (g : IsFold R l v N)
    (ho : M.image Prod.fst = N.image Prod.fst)
    {p q : Fin n × Fin n} (hp : p ∈ M) (hq : q ∈ N) (e : p.2 = q.2)
    (prev : ∀ r ∈ M, r.2 < p.2 → r ∈ N) : q.1 ≤ p.1 := by
  by_contra! ht
  have hi : q.1 ∈ M.image Prod.fst := ho.symm ▸ Finset.mem_image_of_mem Prod.fst hq
  obtain ⟨r,hr,er⟩ := Finset.mem_image.mp hi
  have hs := (g.1 q hq).1
  have hc := h.2 p hp r hr (by intro he; rw [he,er] at ht; exact lt_irrefl _ ht)
  have hu : r.2 < p.2 := by
    by_contra! hn
    exact hc.2.2.2.2 ⟨by omega,by omega,lt_of_le_of_ne hn hc.2.2.2.1⟩
  exact (g.2 r (prev r hr hu) q hq (by intro he; rw [he,e] at hu; exact lt_irrefl _ hu)).1 er

theorem matching_unique (h : IsFold R l w M) (g : IsFold R l v N)
    (ho : M.image Prod.fst = N.image Prod.fst) (he : gaps M = gaps N) : M = N := by
  have hu : M.image Prod.fst ∪ M.image Prod.snd = N.image Prod.fst ∪ N.image Prod.snd :=
    compl_injective he
  have hc : M.image Prod.snd = N.image Prod.snd := by
    ext i
    by_cases hi : i ∈ M.image Prod.fst
    · simp [Finset.disjoint_left.mp (endpoint_disjoint h) hi,
        Finset.disjoint_left.mp (endpoint_disjoint g) (ho ▸ hi)]
    · have hj : i ∉ N.image Prod.fst := ho ▸ hi
      simpa [hi,hj] using (show i ∈ M.image Prod.fst ∪ M.image Prod.snd ↔
        i ∈ N.image Prod.fst ∪ N.image Prod.snd by rw [hu])
  suffices ∀ k : ℕ, ∀ p : Fin n × Fin n, p.2.val = k → (p ∈ M ↔ p ∈ N) by
    exact Finset.ext fun p => this _ p rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p ep
    constructor
    · intro hp
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp
        (show p.2 ∈ N.image Prod.snd by rw [← hc]; exact Finset.mem_image_of_mem _ hp)
      have ha := partner_order h g ho hp hq e.symm fun r hr lt => (ih _ (by omega) r rfl).mp hr
      have hb := partner_order g h ho.symm hq hp e fun r hr lt => (ih _ (by omega) r rfl).mpr hr
      rwa [show p = q from Prod.ext (le_antisymm hb ha) e.symm]
    · intro hp
      obtain ⟨q,hq,e⟩ := Finset.mem_image.mp
        (show p.2 ∈ M.image Prod.snd by rw [hc]; exact Finset.mem_image_of_mem _ hp)
      have ha := partner_order g h ho.symm hp hq e.symm fun r hr lt => (ih _ (by omega) r rfl).mpr hr
      have hb := partner_order h g ho hq hp e fun r hr lt => (ih _ (by omega) r rfl).mp hr
      rwa [show p = q from Prod.ext (le_antisymm hb ha) e.symm]

theorem after_open (h : IsFold R l w M) (hl : 0 < l)
    {i j : Fin n} (hi : i ∈ M.image Prod.fst) (e : j.val = i.val+1)
    (hj : j ∉ gaps M) : j ∈ M.image Prod.fst := by
  have hm := Finset.mem_union.mp (Finset.notMem_compl.mp hj)
  rcases hm with hm|hm
  · exact hm
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hm
  have hp' := (h.1 p hp).1
  have hq' := (h.1 q hq).1
  have hn : q ≠ p := by intro he; subst q; omega
  exact ((h.2 q hq p hp hn).2.2.2.2 ⟨by omega,by omega,by omega⟩).elim

end PolymerFolding
