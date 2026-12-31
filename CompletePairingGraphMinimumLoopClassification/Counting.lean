/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Definitions
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Prod

/-! # Deletion, nested stems and concatenation of distinct words -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

variable {α : Type*} {R : α → α → Prop} {l m n s : ℕ}

/-- Words with a prescribed number of pairs on an independently specified interval. -/
abbrev Accepted (R : α → α → Prop) (l m n : ℕ) :=
  {w : Fin n → α // ∃ M, IsFold R l w M ∧ M.card = m}

theorem delete_surplus (w : Fin (2 * m + s) → α) :
    (∃ M, IsFold R l w M ∧ 2 * m + s - 2 * M.card ≤ s) ↔
      ∃ M, IsFold R l w M ∧ M.card = m := by
  constructor
  · rintro ⟨M,⟨h,g⟩,hc⟩
    obtain ⟨S,hs,e⟩ := Finset.exists_subset_card_eq (s := M) (n := m) (by omega)
    exact ⟨S, ⟨fun p hp => h p (hs hp), fun p hp a ha => g p (hs hp) a (hs ha)⟩, e⟩
  · rintro ⟨M,h,hc⟩
    exact ⟨M,h,by omega⟩

theorem nested_fold (w : Fin n → α) (u v : Fin m → Fin n)
    (hu : StrictMono u) (hv : StrictAnti v) (hsep : ∀ i j, (u i).val + l < (v j).val)
    (hp : ∀ i, R (w (u i)) (w (v i))) : ∃ M, IsFold R l w M ∧ M.card = m := by
  let f := fun i => (u i, v i)
  have hi : Function.Injective f := fun i j e => hu.injective (congrArg Prod.fst e)
  refine ⟨Finset.univ.image f, ⟨?_,?_⟩, by rw [Finset.card_image_of_injective _ hi]; simp⟩
  · intro p h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hsep i i,hp i⟩
  · intro p h a g hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp g
    have hij : i ≠ j := fun e => hne (congrArg f e)
    have sep (a b : Fin m) : u a < v b := by have := hsep a b; omega
    refine ⟨hu.injective.ne hij, (sep i j).ne, (sep j i).ne', hv.injective.ne hij, ?_⟩
    exact fun h => (hv (hu.lt_iff_lt.mp h.1)).not_ge h.2.2.le

theorem nested_count [Fintype α] [DecidableRel R] (hl : l ≤ s) (m : ℕ) :
    pairingD R ^ m * Fintype.card α ^ s ≤ N_fold R l m s := by
  let P := {p : α × α // R p.1 p.2}
  have hP : Fintype.card P = pairingD R := by
    unfold P pairingD degree
    rw [Fintype.card_subtype]
    simpa using Fintype.sum_prod_type (fun p : α × α => if R p.1 p.2 then (1:ℕ) else 0)
  let u (i : Fin m) : Fin (2*m+s) := ⟨i.val, by omega⟩
  let v (i : Fin m) : Fin (2*m+s) := ⟨2*m+s-1-i.val, by omega⟩
  let z (i : Fin s) : Fin (2*m+s) := ⟨m+i.val, by omega⟩
  let W := (Fin m → P) × (Fin s → α)
  let w (a : W) (i : Fin (2*m+s)) : α :=
    if hi : i.val < m then (a.1 ⟨i.val,hi⟩).val.1
    else if hj : i.val < m+s then a.2 ⟨i.val-m, by omega⟩
    else (a.1 ⟨2*m+s-1-i.val, by omega⟩).val.2
  have wu (a : W) (i : Fin m) : w a (u i) = (a.1 i).val.1 := by simp [w,u]
  have wv (a : W) (i : Fin m) : w a (v i) = (a.1 i).val.2 := by
    unfold w
    rw [dite_eq_right (show ¬ (v i).val < m by dsimp [v]; omega),
      dite_eq_right (show ¬ (v i).val < m+s by dsimp [v]; omega)]
    have e : (⟨2*m+s-1-(v i).val, by dsimp [v]; omega⟩ : Fin m) = i :=
      Fin.ext (by dsimp [v]; omega)
    rw [e]
  have wz (a : W) (i : Fin s) : w a (z i) = a.2 i := by simp [w,z]
  have hw (a : W) : ∃ M, IsFold R l (w a) M ∧ M.card = m := by
    apply nested_fold _ u v
    · exact fun _ _ h => h
    · intro i j h
      simp only [Fin.lt_def, v]
      omega
    · intro i j
      dsimp [u,v]
      omega
    · intro i
      rw [wu,wv]
      exact (a.1 i).property
  let F (a : W) : Accepted R l m (2*m+s) := ⟨w a,hw a⟩
  have hi : Function.Injective F := by
    intro a b h
    have h' : w a = w b := congrArg Subtype.val h
    refine Prod.ext (funext fun i => Subtype.ext (Prod.ext ?_ ?_)) (funext fun j => ?_)
    · rw [← wu, ← wu, h']
    · rw [← wv, ← wv, h']
    · rw [← wz, ← wz, h']
  have hc := Nat.card_le_card_of_injective F hi
  rw [Nat.card_eq_fintype_card (α := W)] at hc
  simpa only [N_fold, Accepted, W, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hP] using hc

/-- Move a matching to a consecutive block in a longer word. -/
theorem translate_fold {k : ℕ} {w : Fin n → α} {w' : Fin k → α}
    {M : Finset (Fin n × Fin n)} (h : IsFold R l w M)
    (d : ℕ) (f : Fin n → Fin k) (hf : ∀ i, (f i).val = d + i.val)
    (hw : ∀ i, w' (f i) = w i) :
    IsFold R l w' (M.image (Prod.map f f)) ∧ (M.image (Prod.map f f)).card = M.card := by
  have fi : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have := congrArg Fin.val he
    rw [hf,hf] at this
    omega
  refine ⟨⟨?_,?_⟩, Finset.card_image_of_injective _ (by rintro ⟨x,y⟩ ⟨u,v⟩ h; exact Prod.ext (fi (congrArg Prod.fst h)) (fi (congrArg Prod.snd h)))⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have a := h.1 i hi
    simp only [Prod.map_fst, Prod.map_snd, hw, hf]
    exact ⟨by omega, a.2⟩
  · intro p hp q hq hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have a := h.2 i hi j hj (fun e => hn (congrArg _ e))
    simpa only [Prod.map_fst, Prod.map_snd, ne_eq, fi.eq_iff, Fin.lt_def, hf,
      Nat.add_lt_add_iff_left] using a

theorem append_count [Fintype α] (R : α → α → Prop) (l m s p t : ℕ) :
    N_fold R l m s * N_fold R l p t ≤ N_fold R l (m+p) (s+t) := by
  let a := 2*m+s
  let b := 2*p+t
  have hw (u : Accepted R l m a) (v : Accepted R l p b) :
      ∃ M, IsFold R l (Fin.append u.val v.val) M ∧ M.card = m+p := by
    obtain ⟨P,hP,hp⟩ := u.property
    obtain ⟨Q,hQ,hq⟩ := v.property
    let f : Fin a → Fin (a+b) := Fin.castAdd b
    let g : Fin b → Fin (a+b) := Fin.natAdd a
    let U := P.image (Prod.map f f)
    let V := Q.image (Prod.map g g)
    obtain ⟨hu,hcu⟩ := translate_fold (w' := Fin.append u.val v.val)
      hP 0 f (by simp [f]) (Fin.append_left _ _)
    obtain ⟨hv,hcv⟩ := translate_fold (w' := Fin.append u.val v.val)
      hQ a g (by simp [g]) (Fin.append_right _ _)
    have sep (x) (hx : x ∈ U) (y) (hy : y ∈ V) :
        x.1 < y.1 ∧ x.1 < y.2 ∧ x.2 < y.1 ∧ x.2 < y.2 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      simp only [Prod.map_fst, Prod.map_snd, Fin.lt_def, f,g,Fin.val_castAdd,Fin.val_natAdd]
      omega
    have hd : Disjoint U V := Finset.disjoint_left.mpr fun x hx hy =>
      lt_irrefl _ (sep x hx x hy).1
    refine ⟨U ∪ V, ⟨?_,?_⟩, by rw [Finset.card_union_of_disjoint hd, hcu,hcv,hp,hq]⟩
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (hu.1 x) (hv.1 x)
    · intro x hx y hy hn
      rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
      · exact hu.2 x hx y hy hn
      · obtain ⟨h1,h2,h3,h4⟩ := sep x hx y hy
        exact ⟨h1.ne,h2.ne,h3.ne,h4.ne,fun e => h3.not_ge e.2.1.le⟩
      · obtain ⟨h1,h2,h3,h4⟩ := sep y hy x hx
        exact ⟨h1.ne',h3.ne',h2.ne',h4.ne',fun e => h1.not_ge e.1.le⟩
      exact hv.2 x hx y hy hn
  let F (x : Accepted R l m a × Accepted R l p b) : Accepted R l (m+p) (a+b) :=
    ⟨Fin.append x.1.val x.2.val,hw _ _⟩
  have hi : Function.Injective F := by
    intro x y e
    have he : Fin.append x.1.val x.2.val = Fin.append y.1.val y.2.val := congrArg Subtype.val e
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun j => ?_))
    · simpa using congrFun he (i.castAdd b)
    · simpa using congrFun he (Fin.natAdd a j)
  change _ ≤ Nat.card (Accepted R l (m+p) (2*(m+p)+(s+t)))
  rw [show 2*(m+p)+(s+t) = a+b by unfold a b; omega]
  have hh := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod] at hh
  exact hh

theorem count_top [Fintype α] (R : α → α → Prop) (l m s : ℕ) :
    N_fold R l m s ≤ Fintype.card α ^ (2*m+s) := by
  have h := Nat.card_le_card_of_injective
    (@Subtype.val _ (fun w : Fin (2*m+s) → α => ∃ M, IsFold R l w M ∧ M.card = m))
    Subtype.val_injective
  simpa only [N_fold, Nat.card_eq_fintype_card (α := Fin (2*m+s) → α), Fintype.card_fun,
    Fintype.card_fin] using h

theorem count_mono [Fintype α] [Nonempty α] (R : α → α → Prop) (l m : ℕ) :
    Monotone (N_fold R l m) := by
  intro s t h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : 0 < N_fold R l 0 d := Nat.card_pos_iff.mpr
    ⟨⟨⟨fun _ => Classical.arbitrary α, ∅, by simp [IsFold]⟩⟩, inferInstance⟩
  simpa only [Nat.add_zero] using
    (Nat.le_mul_of_pos_right (N_fold R l m s) hd).trans (append_count R l m s 0 d)

end PolymerFolding
