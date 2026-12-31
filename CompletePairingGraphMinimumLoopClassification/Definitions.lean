/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Folding words and pairing graphs

Positions are indexed from zero. Each word contributes once if a compatible
planar matching of the prescribed size exists. Graph invariants use ordered
edges, including allowed diagonal entries. All logarithms are natural.
-/

@[expose] public noncomputable section

namespace PolymerFolding

open Filter Topology Asymptotics
open scoped Classical Matrix

/-- A matching compatible with the word. The span test enforces both orientation
and the minimum loop. Distinct arcs share no endpoint and cannot cross. -/
def IsFold.{u} {α : Type u} (R : α → α → Prop) (l : ℕ) {n : ℕ}
    (w : Fin n → α) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ M, p.1.val + l < p.2.val ∧ R (w p.1) (w p.2)) ∧
  (∀ p ∈ M, ∀ a ∈ M, p ≠ a →
    p.1 ≠ a.1 ∧ p.1 ≠ a.2 ∧ p.2 ≠ a.1 ∧ p.2 ≠ a.2 ∧
    ¬ (p.1 < a.1 ∧ a.1 < p.2 ∧ p.2 < a.2))

/-- Number of distinct words admitting a fold of exactly m pairs.
Deleting surplus pairs gives the equivalent unpaired-position budget. -/
def N_fold.{u} {α : Type u} (R : α → α → Prop) (l m s : ℕ) : ℕ :=
  Nat.card {w : Fin (2 * m + s) → α // ∃ M, IsFold R l w M ∧ M.card = m}

/-- Entropy per pair, taken along integer sizes with gap budget floor(t m).
For positive t the cutoff max(1, ceil(l/t)) removes only a finite prefix. -/
def G_fold.{u} {α : Type u} (R : α → α → Prop) (l : ℕ) (t : ℝ) : ℝ :=
  limUnder atTop (fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊))

/-- Real zero-one adjacency matrix, with the given diagonal. -/
def adjacency.{u} {α : Type u} (R : α → α → Prop) [DecidableRel R] : Matrix α α ℝ :=
  Matrix.of fun x y => if R x y then 1 else 0

/-- Row sum of the adjacency matrix. A permitted self-pair contributes one. -/
def degree.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] (x : α) : ℕ :=
  ∑ y, if R x y then 1 else 0

/-- Total number of ordered pairs allowed by the pairing graph. -/
def pairingD.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℕ :=
  ∑ x, degree R x

/-- The single-bulge parameter b, normalized by twice the ordered edge count. -/
def pairingB.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℝ :=
  (∑ x, (degree R x : ℝ) * (Fintype.card α - (degree R x : ℝ))) / (2 * pairingD R)

/-- Supremum of the squared real spectral values. For a symmetric matrix
these account for the entire spectrum. -/
def spectralRadiusSq.{u} {α : Type u} [Fintype α] (R : α → α → Prop)
    [DecidableRel R] : ℝ :=
  sSup ((fun z : ℝ => z ^ 2) '' spectrum ℝ (adjacency R))

/-- Degree-weighted second moment of the number of forbidden partners. -/
def g₂.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℝ :=
  (∑ x, (degree R x : ℝ) * (Fintype.card α - (degree R x : ℝ)) ^ 2) / pairingD R

/-- The two-sided contribution from coincident first mismatch and last skip. -/
def r₂.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℝ :=
  (∑ v, ((Fintype.card α : ℝ) - degree R v) *
    ∑ x, if R x v then 0 else (degree R x : ℝ)) / pairingD R

/-- Frobenius pairing of the nonedge matrix with its image under the inverse
of X ↦ X − A X A / D. Used in the rank-at-least-two case, where this map is bijective. -/
def pairingS.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℝ :=
  let A := adjacency R
  let N := Matrix.of (fun _ _ : α => (1 : ℝ)) - A
  let L := fun X : Matrix α α ℝ => X - (pairingD R : ℝ)⁻¹ • (A * X * A)
  Matrix.trace (Nᵀ * Function.invFun L N)

/-- Linear coefficient in the quadratic defect count after normalization by D^B. -/
def kappa.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℝ :=
  2 * g₂ R + 2 * r₂ R - 8 * pairingB R ^ 2 - pairingS R

/-- Stem contribution to the quadratic coefficient for minimum loops at least three. -/
def cStemConst.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℝ :=
  kappa R / (16 * pairingB R ^ 2)

/-- Quadratic coefficient including depletion at minimum loop three. -/
def c3Const.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℝ :=
  cStemConst R - 9 / 2 * (Fintype.card α / (4 * pairingB R)) ^ 3

/-- Quadratic coefficient including branching at minimum loop four. -/
def c4Const.{u} {α : Type u} [Fintype α] (R : α → α → Prop) [DecidableRel R] : ℝ :=
  cStemConst R + 2 * (Fintype.card α / (4 * pairingB R)) ^ 2

/-- Each letter has r labelled copies. Compatibility ignores the copy index. -/
def blowUp.{u} {α : Type u} (R : α → α → Prop) (r : ℕ) (x y : α × Fin r) : Prop :=
  R x.1 y.1

/-- Watson–Crick pairing in the order A, T, G, C. -/
def R_WC (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

/-- Wobble pairing adds the two orientations of GT to Watson–Crick pairing. -/
def R_wobble (x y : Fin 4) : Prop :=
  R_WC x y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)

end PolymerFolding
