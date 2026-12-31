/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Decode

/-! # Distinct word bound for labeled trees at fixed size -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

open Finset
namespace Shrub
variable {α : Type*} [Fintype α] {R : α → α → Prop} [DecidableRel R]
  [Inhabited α] {A : Finset (Strings α)} {l k B m n r s : ℕ} {L : Shrub α}

theorem word_read (h : L.word.length = n) :
    ∃ w : Fin n → α, L.word = front (extendWord w) 0 (n-0) := by
  subst n
  refine ⟨L.word.get,?_⟩
  apply List.ext_get
  · simp
  · intro i hi hj
    rw [get_front,Nat.zero_add,extendWord,dif_pos hi]

theorem fixed_size {f : Strings α → ℕ}
    (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (hr : 2 ≤ (adjacency R).rank)
    (hp : 0 < r) (hl : l ≤ 4) (hk : 2*(256*r) ≤ B)
    (hn : (2*((2*m+s:ℕ):ℝ)+1)^4 * decay α^r ≤ 1/2)
    (e : ∀ p ∈ A, ∃ u, p ∈ sleeves R B u ∧ f p=3*B+u)
    (S : Finset (Shrub α)) (g : ∀ L ∈ S, L.good A l ∧ L.pairs f=m ∧ L.word.length=2*m+s) :
    (S.card : ℝ) ≤ 2*(N_fold R l m s : ℝ) := by
  let I := Frame l (256*r) 0 (2*m+s)
  let W (T : I) := frameWords R B m T
  let D (T : I) := (W T).image (fun w => decode (extendWord w) T)
  have cov (L : Shrub α) (h : L ∈ S) : ∃ T : I, L ∈ D T := by
    obtain ⟨p,t,u⟩ := g L h
    obtain ⟨w,y⟩ := word_read u
    obtain ⟨T,q,d⟩ := encode (by omega) hk e p y (by omega)
    rw [t] at q
    exact ⟨T,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,q⟩,d⟩⟩
  choose T ht using cov
  let C := S.attach.image (fun L => T L.val L.property)
  have sub : S ⊆ C.biUnion D := fun L h => mem_biUnion.mpr
    ⟨T L h,mem_image.mpr ⟨⟨L,h⟩,mem_attach _ _,rfl⟩,ht _ h⟩
  have b : S.card ≤ ∑ i ∈ C, (W i).card :=
    (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum fun i _ => card_image_le))
  let U := univ.filter fun w : Fin (2*m+s) → α => ∃ M, IsFold R l w M ∧ M.card=m
  have co : N_fold R l m s = U.card := by
    rw [N_fold,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [co]
  refine le_trans (by exact_mod_cast b : (S.card : ℝ) ≤ ∑ i ∈ C, ((W i).card : ℝ)) ?_
  exact frame_bound hs hne hr hp hn C W (fun T _ => regular_frame hs hp hl hk T)
    (fun T _ w h => (mem_filter.mp h).2.fits (by omega) hk le_rfl) U
    (fun T _ w h => mem_filter.mpr ⟨mem_univ _,frame_accepts h (by omega)⟩)

end Shrub
end PolymerFolding
