/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CompletePairingGraphMinimumLoopClassification.Frame

/-! # Detecting binary junctions from three incident runs -/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

namespace Frame
variable {l k a b i h j x y u v w z : ℕ}

/-- The witnesses on the two children are separated. They cannot both
come from a single stem. Descent stops at their first separating fork. -/
theorem fork_hit {F : Frame l k a b} (A : F.arc x y) (B : F.arc u v) (C : F.arc w z)
    (hi : x < i) (hj : j < y) (hu : i ≤ u) (hv : v ≤ h) (hw : h ≤ w) (hz : z ≤ j)
    (di : i ≤ x+k) (du : u < i+k) (dz : j < z+k)
    (ea : x+y = i+j) (eb : u+v = i+h) (ec : w+z = h+j) : F.site i h j := by
  have bb := (arc_bounds B).2.1
  have cc := (arc_bounds C).2.1
  induction F with
  | tip =>
    simp only [arc,InChain] at B C
    omega
  | fork p q r hp hr L R il ir =>
    have hl := L.width
    have hr' := R.width
    rw [site]
    rw [arc] at A B C
    have bd : L.arc u v ∨ R.arc u v := by
      rcases B with B|B
      · unfold InChain at B
        rcases C with C|C|C
        · unfold InChain at C
          omega
        · have := arc_bounds C
          omega
        · have := arc_bounds C
          omega
      · exact B
    have cd : L.arc w z ∨ R.arc w z := by
      rcases C with C|C
      · unfold InChain at C
        rcases bd with b|b <;> have := arc_bounds b <;> omega
      · exact C
    clear B C
    rcases A with A|A|A
    · unfold InChain at A
      rcases bd with bl|br
      · have e := arc_bounds bl
        rcases cd with cl|cr
        · have := arc_bounds cl
          omega
        · have f := arc_bounds cr
          left
          omega
      · have := arc_bounds br
        omega
    · have := arc_bounds A
      rcases cd with cl|cr
      · rcases bd with bl|br
        · exact .inr (.inl (il A bl cl))
        · have := arc_bounds br
          omega
      · have := arc_bounds cr
        omega
    · have := arc_bounds A
      rcases bd with bl|br
      · have := arc_bounds bl
        omega
      · rcases cd with cl|cr
        · have := arc_bounds cl
          omega
        · exact .inr (.inr (ir A br cr))

end Frame
end PolymerFolding
