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

/-!
# Classification of the folding entropy rate

All right-hand asymptotics fix the alphabet, pairing graph and minimum loop
before taking the limit. The positive gap density is real, and all sizes,
indices and loop lengths are natural numbers.
-/

/-- Existence and the three spectral alternatives, with the six minimum-loop
regimes and the two DNA stem coefficients. -/
theorem dna_folding_entropy_rate_loop_trichotomy.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) :
    (∀ l : ℕ, ∀ t : ℝ, 0 < t → ∃ g : ℝ,
      Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊)) atTop (𝓝 g)) ∧
    (pairingB R = 0 → ∀ l, ∀ t : ℝ, 0 < t → G_fold R l t = (2 + t) * Real.log (Fintype.card α)) ∧
    (0 < pairingB R ∧ spectralRadiusSq R = pairingD R →
      (∀ l₁ l₂, ∀ t : ℝ, 0 < t → G_fold R l₁ t = G_fold R l₂ t) ∧
      ∃ k : ℕ, 1 ≤ k ∧ k < Fintype.card α ∧ ∀ t : ℝ, 0 < t → G_fold R 0 t =
        if t < 2 * (((Fintype.card α : ℝ) - k) / k) then
          2 * Real.log k + t * Real.log ((Fintype.card α : ℝ) - k) +
            (2 + t) * Real.log (2 + t) - 2 * Real.log 2 - t * Real.log t
        else (2 + t) * Real.log (Fintype.card α)) ∧
    (0 < spectralRadiusSq R ∧ spectralRadiusSq R < pairingD R →
      (liminf (G_fold R 0) (𝓝[>] (0 : ℝ)) ≥
        1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace) ∧
        1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace) >
          Real.log (pairingD R)) ∧
      (fun t => G_fold R 1 t - (Real.log (pairingD R) +
        2 * t * Real.log (Real.sqrt (Fintype.card α) * Real.exp 1 / t)))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
      (fun t => G_fold R 2 t - (Real.log (pairingD R) +
        t * Real.log ((4 * pairingB R + 2 * Fintype.card α) * Real.exp 1 / t)))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
      (fun t => G_fold R 3 t - (Real.log (pairingD R) +
        t * Real.log (4 * pairingB R * Real.exp 1 / t) +
        2 * (Fintype.card α / (4 * pairingB R)) ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) +
        c3Const R * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (9 / 4 : ℝ) * Real.log (1 / t) ^ 3) ∧
      (fun t => G_fold R 4 t - (Real.log (pairingD R) +
        t * Real.log (4 * pairingB R * Real.exp 1 / t) + c4Const R * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (9 / 4 : ℝ) * Real.log (1 / t) ^ 3) ∧
      (∀ l ≥ 5, (fun t => G_fold R l t - (Real.log (pairingD R) +
        t * Real.log (4 * pairingB R * Real.exp 1 / t) + cStemConst R * t ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (9 / 4 : ℝ) * Real.log (1 / t) ^ 3)) ∧
      cStemConst R_WC = 1 / 18 ∧ cStemConst R_wobble = -920 / 6517) := by
  sorry

/-- Part 1. The real limit equals the supremum over the specified tail.
The rate satisfies pointwise bounds and is monotone, concave and continuous on the positive ray,
with a finite right limit at zero. -/
theorem rate_properties.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (l : ℕ) :
    (∀ m s : ℕ, ∀ w : Fin (2 * m + s) → α,
      (∃ M, IsFold R l w M ∧ 2 * m + s - 2 * M.card ≤ s) ↔
        ∃ M, IsFold R l w M ∧ M.card = m) ∧
    (∀ t : ℝ, 0 < t → Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊))
        atTop (𝓝 (G_fold R l t)) ∧
      G_fold R l t = sSup ((fun m : ℕ => (m : ℝ)⁻¹ * Real.log (N_fold R l m ⌊t * m⌋₊)) ''
        Set.Ici (max 1 ⌈(l : ℝ) / t⌉₊)) ∧
      G_fold R l t ∈ Set.Icc (Real.log (pairingD R)) ((2 + t) * Real.log (Fintype.card α))) ∧
    MonotoneOn (G_fold R l) (Set.Ioi 0) ∧
    ConcaveOn ℝ (Set.Ioi 0) (G_fold R l) ∧ ContinuousOn (G_fold R l) (Set.Ioi 0) ∧
    ∃ g ∈ Set.Icc (Real.log (pairingD R)) (2 * Real.log (Fintype.card α)),
      Tendsto (G_fold R l) (𝓝[>] 0) (𝓝 g) := by
  sorry

/-- Part 2. Exhaustion and pairwise exclusion of the graph classes, with
their degree, rank and spectral characterizations and the irreflexive case. -/
theorem graph_classes.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) :
    let full := ∀ x y, R x y
    let clique := ∃ S : Finset α, S.Nonempty ∧ S ≠ Finset.univ ∧
      ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S
    let gap := 2 ≤ (adjacency R).rank
    1 ≤ pairingD R ∧ 0 ≤ pairingB R ∧ 0 < spectralRadiusSq R ∧
    ((adjacency R).rank = 1 ↔ spectralRadiusSq R = pairingD R) ∧
    (full ∨ clique ∨ gap) ∧ ¬ (full ∧ clique) ∧ ¬ (full ∧ gap) ∧ ¬ (clique ∧ gap) ∧
    (full ↔ pairingB R = 0) ∧
    (clique ↔ 0 < pairingB R ∧ spectralRadiusSq R = pairingD R) ∧
    ((adjacency R).rank = 1 ↔ full ∨ clique) ∧
    (gap ↔ 0 < spectralRadiusSq R ∧ spectralRadiusSq R < pairingD R) ∧
    (gap → 0 < pairingB R) ∧ ((∀ x, ¬ R x x) → gap) := by
  sorry

/-- Part 2, Class II. The proper clique size fixes D and b, the exact rate
on both sides of the threshold, the right limit and the cubic expansion. -/
theorem clique_rate.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (S : Finset α) (hS : S.Nonempty) (hproper : S ≠ Finset.univ)
    (hR : ∀ x y, R x y ↔ x ∈ S ∧ y ∈ S) :
    let k : ℝ := S.card
    let q : ℝ := Fintype.card α
    1 ≤ S.card ∧ S.card < Fintype.card α ∧ pairingD R = S.card ^ 2 ∧
    Real.sqrt (pairingD R) = k ∧ 2 * pairingB R = q - k ∧
    ∀ l, (∀ t : ℝ, 0 < t → G_fold R l t =
      if t < 2 * (q - k) / k then
        2 * Real.log k + t * Real.log (q - k) + (2 + t) * Real.log (2 + t) -
          2 * Real.log 2 - t * Real.log t
      else (2 + t) * Real.log q) ∧
      Tendsto (G_fold R l) (𝓝[>] 0) (𝓝 (Real.log (pairingD R))) ∧
      (fun t => G_fold R l t - (Real.log (pairingD R) +
        t * Real.log (4 * pairingB R * Real.exp 1 / t) + t ^ 2 / 4 - t ^ 3 / 24))
        =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 4) := by
  sorry

/-- The Class III resolvent is defined by a positive definite bijection.
Its Frobenius pairing is the sum of the trace series and is positive
and rational. All three quadratic coefficients are rational. -/
theorem resolvent_invariants.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hrank : 2 ≤ (adjacency R).rank) :
    let A := adjacency R
    let N := Matrix.of (fun _ _ : α => (1 : ℝ)) - A
    let L := fun X : Matrix α α ℝ => X - (pairingD R : ℝ)⁻¹ • (A * X * A)
    Function.Bijective L ∧
    (∀ X Y, Matrix.trace (Xᵀ * L Y) = Matrix.trace ((L X)ᵀ * Y)) ∧
    (∀ X, X ≠ 0 → 0 < Matrix.trace (Xᵀ * L X)) ∧
    HasSum (fun d : ℕ => (N * A ^ d * N * A ^ d).trace / (pairingD R : ℝ) ^ d) (pairingS R) ∧
    0 < pairingS R ∧ (∃ a : ℚ, pairingS R = a) ∧
    (∃ a : ℚ, g₂ R = a) ∧ (∃ a : ℚ, r₂ R = a) ∧
    (∃ a : ℚ, kappa R = a) ∧ (∃ a : ℚ, cStemConst R = a) ∧
    (∃ a : ℚ, c3Const R = a) ∧ (∃ a : ℚ, c4Const R = a) := by
  sorry

/-- Part 3.1. The zero-loop jump criterion for b positive and the explicit
trace bound on the actual right limit in Class III. -/
theorem jump_criterion.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (hb : 0 < pairingB R) :
    ∃ g : ℝ, Tendsto (G_fold R 0) (𝓝[>] 0) (𝓝 g) ∧
      (Real.log (pairingD R) < g ↔ 2 ≤ (adjacency R).rank) ∧
      (2 ≤ (adjacency R).rank →
        1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace) ≤ g ∧
        Real.log (pairingD R) <
          1 / 2 * Real.log (2 * (pairingD R : ℝ) ^ 2 - (adjacency R ^ 4).trace)) := by
  sorry

/-- Part 4.1. Blow-ups multiply word counts by the number of independent
copy labels, translate the rate, and preserve the Class III coefficients. -/
theorem blowUp_law.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y) (r : ℕ) (hr : 1 ≤ r) :
    (∀ l m s, N_fold (blowUp R r) l m s = r ^ (2 * m + s) * N_fold R l m s) ∧
    (∀ l, ∀ t : ℝ, 0 < t → G_fold (blowUp R r) l t = G_fold R l t + (2 + t) * Real.log r) ∧
    (2 ≤ (adjacency R).rank →
      2 ≤ (adjacency (blowUp R r)).rank ∧
      (Fintype.card (α × Fin r) : ℝ) / (4 * pairingB (blowUp R r)) =
        (Fintype.card α : ℝ) / (4 * pairingB R) ∧
      cStemConst (blowUp R r) = cStemConst R ∧ c4Const (blowUp R r) = c4Const R ∧
      c3Const (blowUp R r) = c3Const R) := by
  sorry

/-- Part 4.2. Involutive pairings, including fixed points, with the exact
threshold for a positive stem coefficient. -/
theorem involutive_coefficients.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hinv : adjacency R ^ 2 = 1) :
    let q : ℝ := Fintype.card α
    (adjacency R).rank = Fintype.card α ∧ (∀ x, degree R x = 1) ∧
    pairingD R = Fintype.card α ∧ pairingB R = (q - 1) / 2 ∧ pairingS R = q ^ 2 ∧
    cStemConst R = (q ^ 2 - 4 * q + 2) / (4 * (q - 1) ^ 2) ∧
    c4Const R = (3 * q ^ 2 - 4 * q + 2) / (4 * (q - 1) ^ 2) ∧ 0 < c4Const R ∧
    c3Const R = -(5 * q ^ 3 + 20 * q ^ 2 - 24 * q + 8) / (16 * (q - 1) ^ 3) ∧
    c3Const R < 0 ∧ (cStemConst R < 0 ↔ Fintype.card α = 2 ∨ Fintype.card α = 3) ∧
    (0 < cStemConst R ↔ 4 ≤ Fintype.card α) := by
  sorry

/-- Part 4.3. Complete simple graph coefficients and their signs. -/
theorem complete_simple_coefficients.{u} {α : Type u} [Fintype α]
    (hq : 2 ≤ Fintype.card α) (R : α → α → Prop) [DecidableRel R]
    (hsym : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y)
    (hsimple : ∀ x y, R x y ↔ x ≠ y) :
    let q : ℝ := Fintype.card α
    (adjacency R).rank = Fintype.card α ∧
    pairingD R = Fintype.card α * (Fintype.card α - 1) ∧ pairingB R = 1 / 2 ∧
    pairingS R = q ^ 2 * (2 * q - 3) / (q ^ 2 - q - 1) ∧
    cStemConst R = -(2 * q ^ 3 - 5 * q ^ 2 + 2 * q + 2) / (4 * (q ^ 2 - q - 1)) ∧
    cStemConst R < 0 ∧
    c4Const R = (2 * q ^ 4 - 4 * q ^ 3 + 3 * q ^ 2 - 2 * q - 2) /
      (4 * (q ^ 2 - q - 1)) ∧ 0 < c4Const R ∧
    c3Const R = -(9 * q ^ 5 - 9 * q ^ 4 - q ^ 3 - 20 * q ^ 2 + 8 * q + 8) /
      (16 * (q ^ 2 - q - 1)) ∧ c3Const R < 0 := by
  sorry

/-- Part 4.4. Counts, bulge parameters, coefficients, loop-three endpoints
and the small-gap expansions for loops one and two in both DNA models. -/
theorem dna_specializations :
    adjacency R_WC ^ 2 = 1 ∧ pairingD R_WC = 4 ∧ pairingB R_WC = 3 / 2 ∧
    c3Const R_WC = -23 / 18 ∧ c4Const R_WC = 17 / 18 ∧ cStemConst R_WC = 1 / 18 ∧
    Tendsto (G_fold R_WC 3) (𝓝[>] 0) (𝓝 (Real.log 4)) ∧
    (fun t => G_fold R_WC 1 t - (Real.log 4 + 2 * t * Real.log (2 * Real.exp 1 / t)))
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
    (fun t => G_fold R_WC 2 t - (Real.log 4 + t * Real.log (14 * Real.exp 1 / t)))
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
    (adjacency R_wobble).rank = 4 ∧ pairingD R_wobble = 6 ∧ pairingB R_wobble = 7 / 6 ∧
    c3Const R_wobble = -19388 / 6517 ∧ c4Const R_wobble = 8656 / 6517 ∧
    cStemConst R_wobble = -920 / 6517 ∧
    Tendsto (G_fold R_wobble 3) (𝓝[>] 0) (𝓝 (Real.log 6)) ∧
    (fun t => G_fold R_wobble 1 t - (Real.log 6 + 2 * t * Real.log (2 * Real.exp 1 / t)))
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) ∧
    (fun t => G_fold R_wobble 2 t - (Real.log 6 + t * Real.log (38 / 3 * Real.exp 1 / t)))
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2 * Real.log (1 / t)) := by
  sorry

end PolymerFolding
