/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Junction

/-! # Recovery of all loop and junction sites -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Frame
variable {l k a b i h j u v : ℕ} {P : ℕ → ℕ → Prop}

/-- Every k-run touches some possible arc of the frame. -/
def covers (F : Frame l k a b) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ x y, Runs P k x y → ∃ r < k, F.arc (x+r) (y-r)

theorem outer {F : Frame l k a b} (H : fits P F) : Runs P k a b := by
  cases F <;> rw [fits] at H <;> exact H.1

theorem detect {F : Frame l k a b} (G : F.covers P)
    {T : Frame l k u v} (H : fits P T) (s : T.site i h j) : F.site i h j := by
  induction T with
  | tip p q hp hq e =>
    rw [fits] at H
    rw [site] at s
    obtain ⟨r,hr,A⟩ := G _ _ H.2
    obtain ⟨rfl,rfl,rfl⟩ := s
    exact loop_hit A (by omega) (by omega) e (by omega) (by omega)
  | fork p m q hp hq L R il ir =>
    rw [fits] at H
    rw [site] at s
    rcases s with s|s|s
    · obtain ⟨r,hr,A⟩ := G _ _ H.2.1
      obtain ⟨f,hf,B⟩ := G _ _ (outer H.2.2.1)
      obtain ⟨g,hg,C⟩ := G _ _ (outer H.2.2.2)
      have := L.width
      have := R.width
      apply fork_hit A B C <;> omega
    · exact il H.2.2.1 s
    · exact ir H.2.2.2 s

/-- For equal outside cuts, the incidence data also determine the tree order. -/
theorem site_ext (hk : 0 < k) {F T : Frame l k a b}
    (e : ∀ i h j, F.site i h j ↔ T.site i h j) : F = T := by
  induction F with
  | tip i j hi hj hl =>
    cases T with
    | tip p q hp hq hpq =>
      have s := (e i i j).mp (by simp [site])
      rw [site] at s
      obtain ⟨rfl,_,rfl⟩ := s
      rfl
    | fork p m q hp hq L R =>
      have s := (e p m q).mpr (by simp [site])
      rw [site] at s
      have := L.width
      omega
  | fork i h j hi hj L R il ir =>
    have el := L.width
    have er := R.width
    have s := (e i h j).mp (by simp [site])
    cases T with
    | tip =>
      rw [site] at s
      omega
    | fork p m q hp hq U V =>
      have ep := U.width
      have eq := V.width
      have t := (e p m q).mpr (by simp [site])
      rw [site] at s t
      have z : i = p ∧ h = m ∧ j = q := by
        rcases s with s|s|s
        · exact s
        all_goals
          have := site_bounds s
          rcases t with t|t|t
          · omega
          all_goals have := site_bounds t; omega
      obtain ⟨rfl,rfl,rfl⟩ := z
      have eu : L = U := by
        apply il
        intro x y z
        specialize e x y z
        rw [site,site] at e
        constructor
        · intro s
          have := site_bounds s
          rcases e.mp (.inr (.inl s)) with a|a|a
          · omega
          · exact a
          · have := site_bounds a
            omega
        · intro s
          have := site_bounds s
          rcases e.mpr (.inr (.inl s)) with a|a|a
          · omega
          · exact a
          · have := site_bounds a
            omega
      have ev : R = V := by
        apply ir
        intro x y z
        specialize e x y z
        rw [site,site] at e
        constructor
        · intro s
          have := site_bounds s
          rcases e.mp (.inr (.inr s)) with a|a|a
          · omega
          · have := site_bounds a
            omega
          · exact a
        · intro s
          have := site_bounds s
          rcases e.mpr (.inr (.inr s)) with a|a|a
          · omega
          · have := site_bounds a
            omega
          · exact a
      cases eu
      cases ev
      rfl

theorem recover (hk : 0 < k) {F T : Frame l k a b}
    (hf : fits P F) (ht : fits P T) (cf : F.covers P) (ct : T.covers P) : F = T :=
  site_ext hk fun _ _ _ => ⟨detect ct hf,detect cf ht⟩

end Frame
end PolymerFolding
