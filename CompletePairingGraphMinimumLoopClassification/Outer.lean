/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Counting

/-! # A disjoint recurrence for adding an outer arc -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {l m n k : ℕ}

/-- Put one pair around the old word, leaving any suffix beyond it free. -/
theorem surround (w : Accepted R l m n) (hl : l ≤ n) (hk : n + 1 < k)
    (v : Fin k → α)
    (hv : ∀ i : Fin n, v ⟨1+i.val,by omega⟩ = w.val i)
    (hr : R (v ⟨0,by omega⟩) (v ⟨n+1,hk⟩)) :
    ∃ M, IsFold R l v M ∧ M.card = m+1 := by
  let f (i : Fin n) : Fin k := ⟨1+i.val,by omega⟩
  let p : Fin k × Fin k := (⟨0,by omega⟩,⟨n+1,hk⟩)
  obtain ⟨M,hM,hc⟩ := w.property
  obtain ⟨h,g⟩ := translate_fold (w' := v) hM 1 f (fun _ => rfl) hv
  let N := M.image (Prod.map f f)
  have hi (a : Fin k × Fin k) (ha : a ∈ N) :
      p.1 < a.1 ∧ a.1 < p.2 ∧ p.1 < a.2 ∧ a.2 < p.2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    simp only [p,f,Prod.map_fst,Prod.map_snd,Fin.lt_def]
    omega
  have hout : p ∉ N := fun hp => (lt_irrefl _) (hi p hp).1
  refine ⟨insert p N,⟨?_,?_⟩,by rw [Finset.card_insert_of_notMem hout,g,hc]⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨by simp only [p]; omega,hr⟩
    · exact h.1 _ ha
  · intro a ha b hb e
    rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
    · contradiction
    · have := hi b hb
      omega
    · have := hi a ha
      omega
    · exact h.2 a ha b hb e

/-- Pair choices with a trailing letter that fails the outer pairing test. -/
def marked (R : α → α → Prop) :=
  {p : α × α × α // R p.1 p.2.1 ∧ ¬ R p.1 p.2.2}

variable [Fintype α] [DecidableRel R]

/-- Number of possible marked pairs. -/
def markedCount (R : α → α → Prop) [DecidableRel R] := Nat.card (marked R)

theorem outer_sum (hl : l ≤ n) :
    pairingD R * Nat.card (Accepted R l m (n+1)) +
      markedCount R * Nat.card (Accepted R l m n) ≤
      Nat.card (Accepted R l (m+1) (n+3)) := by
  let P := {p : α × α // R p.1 p.2}
  have hP : Nat.card P = pairingD R := by
    unfold P pairingD degree
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simpa using Fintype.sum_prod_type (fun p : α × α => if R p.1 p.2 then (1:ℕ) else 0)
  let A := P × Accepted R l m (n+1)
  let B := marked R × Accepted R l m n
  let x : Fin (n+3) := ⟨0,by omega⟩
  let y : Fin (n+3) := ⟨n+1,by omega⟩
  let z : Fin (n+3) := ⟨n+2,by omega⟩
  let a (p : A) (i : Fin (n+3)) :=
    if h : i.val = 0 then p.1.val.1 else if e : i.val ≤ n+1 then
      p.2.val ⟨i.val-1, by omega⟩ else p.1.val.2
  let b (p : B) (i : Fin (n+3)) :=
    if h : i.val = 0 then p.1.val.1 else if e : i.val ≤ n then
      p.2.val ⟨i.val-1, by omega⟩ else if i.val = n+1 then p.1.val.2.1 else p.1.val.2.2
  have ax (p : A) : a p x = p.1.val.1 := by simp [a,x]
  have az (p : A) : a p z = p.1.val.2 := by simp [a,z]
  have bx (p : B) : b p x = p.1.val.1 := by simp [b,x]
  have by' (p : B) : b p y = p.1.val.2.1 := by simp [b,y]
  have bz (p : B) : b p z = p.1.val.2.2 := by simp [b,z]
  have ai (p : A) (i : Fin (n+1)) : a p ⟨1+i.val,by omega⟩ = p.2.val i := by
    simp [a,show i.val ≤ n by omega,Nat.add_comm 1]
  have bi (p : B) (i : Fin n) : b p ⟨1+i.val,by omega⟩ = p.2.val i := by
    simp [b,show i.val+1 ≤ n by omega,Nat.add_comm 1]
  let f : A ⊕ B → Accepted R l (m+1) (n+3)
    | .inl p => ⟨a p,surround p.2 (by omega) (by omega) _ (ai p)
        (show R (a p x) (a p z) by rw [ax,az]; exact p.1.property)⟩
    | .inr p => ⟨b p,surround p.2 hl (by omega) _ (bi p)
        (show R (b p x) (b p y) by rw [bx,by']; exact p.1.property.1)⟩
  have ab (p : A) (q : B) (e : a p = b q) : False := by
    have h : R (a p x) (a p z) := by rw [ax,az]; exact p.1.property
    rw [e,bx,bz] at h
    exact q.1.property.2 h
  have inj : Function.Injective f := by
    rintro (p|p) (q|q) e <;> have h := congrArg Subtype.val e
    · change a p = a q at h
      congr 1
      refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (funext fun i => ?_))
      · rw [← ax,← ax,h]
      · rw [← az,← az,h]
      · rw [← ai,← ai,h]
    · exact (ab p q h).elim
    · exact (ab q p h.symm).elim
    · change b p = b q at h
      congr 1
      refine Prod.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))) (Subtype.ext (funext fun i => ?_))
      · rw [← bx,← bx,h]
      · rw [← by',← by',h]
      · rw [← bz,← bz,h]
      · rw [← bi,← bi,h]
  haveI : Finite (marked R) := by unfold marked; infer_instance
  have h := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_sum,show Nat.card A = _ from Nat.card_prod P (Accepted R l m (n+1)),
    show Nat.card B = _ from Nat.card_prod (marked R) (Accepted R l m n),hP] at h

end PolymerFolding
