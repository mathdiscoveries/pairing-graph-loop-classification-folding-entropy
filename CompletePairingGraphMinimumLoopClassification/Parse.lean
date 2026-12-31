/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Counting
public import Mathlib.Data.List.OfFn

/-! # Parsing a planar matching by its first opening -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {n a b c l m : ℕ}

/-- An unpaired word or a gap, a single enclosing arc and a remaining forest. -/
inductive Forest (R : α → α → Prop) (l : ℕ) : List α → ℕ → Prop
  | empty (w) : Forest R l w 0
  | next {u v : List α} {x y : α} {i j : ℕ} (g : List α) :
      R x y → l ≤ u.length → Forest R l u i → Forest R l v j →
      Forest R l (g ++ x :: (u ++ y :: v)) (i+j+1)

theorem Forest.length {w : List α} (h : Forest R l w m) : 2*m ≤ w.length := by
  induction h <;> simp [List.length_append,List.length_cons] <;> omega

def piece (w : Fin n → α) (a b : ℕ) := ((List.ofFn w).drop a).take (b-a)

theorem piece_length (w : Fin n → α) (a : ℕ) (h : b ≤ n) :
    (piece w a b).length = b-a := by
  simp [piece,Nat.sub_le_sub_right h a]

theorem piece_add (w : Fin n → α) (ab : a ≤ b) (bc : b ≤ c) (hc : c ≤ n) :
    piece w a c = piece w a b ++ piece w b c := by
  apply List.ext_getElem
  · rw [List.length_append,piece_length w _ hc,piece_length w _ (bc.trans hc),piece_length w _ hc]
    omega
  intro i hi hj
  have hl := piece_length w a (bc.trans hc)
  rw [List.getElem_append]
  split <;> (try simp only [piece_length w a (bc.trans hc)]) <;> simp only [piece,List.getElem_take,List.getElem_drop,List.getElem_ofFn] <;>
    congr 1 <;> apply Fin.ext <;> dsimp <;> omega

theorem piece_cons (w : Fin n → α) (p : Fin n) (h : p.val < b) :
    piece w p.val b = w p :: piece w (p.val+1) b := by
  unfold piece
  rw [List.drop_eq_getElem_cons (show p.val < (List.ofFn w).length by simpa using p.isLt),
    show b-p.val = b-(p.val+1)+1 by omega]
  simp

theorem parse_piece {w : Fin n → α} {M : Finset (Fin n × Fin n)}
    (H : IsFold R l w M) (hb : b ≤ n)
    (hr : ∀ p ∈ M, a ≤ p.1.val ∧ p.2.val < b) :
    Forest R l (piece w a b) M.card := by
  induction M using Finset.strongInductionOn generalizing a b with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with he|hne
    · subst M
      exact .empty _
    obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image M (fun p => p.1) hne
    let S := M.erase p
    let U := S.filter fun r => r.1 < p.2
    let V := S.filter fun r => ¬r.1 < p.2
    have subU : U ⊂ M := (Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hp)
    have subV : V ⊂ M := (Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hp)
    have sub (A : Finset (Fin n × Fin n)) (hs : A ⊂ M) : IsFold R l w A :=
      ⟨fun i hi => H.1 i (hs.1 hi),fun i hi j hj => H.2 i (hs.1 hi) j (hs.1 hj)⟩
    have hu := ih U subU (a := p.1.val+1) (b := p.2.val) (sub _ subU) p.2.isLt.le
      (by
        intro r h
        obtain ⟨hs,lt⟩ := Finset.mem_filter.mp h
        obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hs
        obtain ⟨h1,_,_,h2,h3⟩ := H.2 p hp r hm (Ne.symm ne)
        have le := hmin r hm
        omega)
    have hv := ih V subV (a := p.2.val+1) (b := b) (sub _ subV) hb
      (by
        intro r h
        obtain ⟨hs,lt⟩ := Finset.mem_filter.mp h
        obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hs
        have ne' := (H.2 p hp r hm (Ne.symm ne)).2.2.1
        exact ⟨by omega,(hr r hm).2⟩)
    have eq : M.card = U.card + V.card + 1 := by
      dsimp [U,V,S]
      rw [Finset.card_filter_add_card_filter_not,Finset.card_erase_add_one hp]
    obtain ⟨ha,hb'⟩ := hr p hp
    obtain ⟨hl,hxy⟩ := H.1 p hp
    rw [eq,piece_add w ha (by omega) hb,piece_cons w _ (by omega),
      piece_add w (show p.1.val+1 ≤ p.2.val by omega) hb'.le hb,piece_cons w _ hb']
    exact .next _ hxy (by rw [piece_length w _ p.2.isLt.le];omega) hu hv

theorem parse_fold {w : Fin n → α} {M : Finset (Fin n × Fin n)} (H : IsFold R l w M) :
    Forest R l (List.ofFn w) M.card := by
  have h := parse_piece (a := 0) H le_rfl (fun p _ => ⟨Nat.zero_le _,p.2.isLt⟩)
  simpa [piece,List.take_of_length_le (show (List.ofFn w).length ≤ n by simp)] using h

end PolymerFolding
