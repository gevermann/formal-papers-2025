module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Kharitonov, Argam Ohanyan,
   "Topological cones and positively polarizable hyperbolic norms", arXiv:2508.17052,
   https://arxiv.org/abs/2508.17052v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Papers.arxiv_2508_17052.LinearCones

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Positively Polarizable Hyperbolic Norms and Induced Inner Products

This module formalizes positively polarizable hyperbolic norms on real linear cones, their concrete
model examples, the induced symmetric bilinear form on the Grothendieck span, its reverse
Cauchy–Schwarz inequality and non-degeneracy theorem, and the algebraic core of a cone from Ethan
Kharitonov and Argam Ohanyan, *Topological cones and positively polarizable hyperbolic norms*
(`arXiv:2508.17052v2`).

Given an additive commutative monoid `F` equipped with a `Module (Nonneg ℝ) F` action, a
`LinearCone.HyperbolicNorm F` is an extended nonnegative functional `N : F → ℝ≥0∞` satisfying the
reverse triangle inequality `N v + N w ≤ N (v + w)` and `Nonneg ℝ`-homogeneity
`N (c • v) = ENNReal.ofReal (c : ℝ) * N v` (with `0 * ⊤ = 0` built into `ℝ≥0∞`). When `N` is
finite-valued (`N.IsFinite`), it is positively polarizable (`N.IsPositivelyPolarizable`) if and
only if its polarization pairing `N.conePairing` is symmetric and `Nonneg ℝ`-bilinear on `F`, in
which case double universal lifting along `LinearCone.spanLift` produces the unique symmetric
`ℝ`-bilinear extension `N.inducedBilin` on `Algebra.GrothendieckAddGroup F`. Under finiteness,
positive polarizability, non-triviality, and strict hyperbolicity, `N.inducedBilin` is
non-degenerate.

## Main declarations

* Hyperbolic norms on real linear cones:
  `LinearCone.HyperbolicNorm`, `LinearCone.HyperbolicNorm.map_zero`,
  `LinearCone.HyperbolicNorm.map_smul`, `LinearCone.HyperbolicNorm.add_le_map_add`,
  `LinearCone.HyperbolicNorm.IsFinite`, `LinearCone.HyperbolicNorm.realVal`,
  `LinearCone.HyperbolicNorm.add_realVal_le`, `LinearCone.HyperbolicNorm.IsNontrivial`,
  `LinearCone.HyperbolicNorm.exists_unit`, `LinearCone.HyperbolicNorm.IsStrictlyHyperbolic`,
  `LinearCone.HyperbolicNorm.isStrictlyHyperbolic_iff_or_eq_zero`.
* Concrete examples of hyperbolic norms:
  `LinearCone.minkowskiPCone`, `LinearCone.isZeroSumFree_minkowskiPCone`,
  `LinearCone.minkowskiPCone_sub_eq_univ`, `LinearCone.minkowskiPConeSpanLinearEquiv`,
  `LinearCone.minkowskiPHyperbolicNorm`,
  `LinearCone.aeNonnegCone`, `LinearCone.isZeroSumFree_aeNonnegCone`,
  `LinearCone.aeNonnegCone_sub_eq_univ`, `LinearCone.aeNonnegConeSpanLinearEquiv`,
  `LinearCone.lqHyperbolicNorm`, `LinearCone.lqPosHyperbolicNorm`.
* Positive polarizability and induced inner product:
  `LinearCone.HyperbolicNorm.IsPositivelyPolarizable`,
  `LinearCone.HyperbolicNorm.conePairing`,
  `LinearCone.HyperbolicNorm.isPositivelyPolarizable_iff_conePairing_bilin`,
  `LinearCone.HyperbolicNorm.inducedBilin`,
  `LinearCone.HyperbolicNorm.inducedBilin_toSpan`,
  `LinearCone.HyperbolicNorm.isSymm_inducedBilin`,
  `LinearCone.HyperbolicNorm.eq_inducedBilin_of_toSpan`.
* Elementary properties and non-degeneracy:
  `LinearCone.HyperbolicNorm.inducedBilin_toSpan_self`,
  `LinearCone.HyperbolicNorm.realVal_mul_le_inducedBilin_toSpan`,
  `LinearCone.HyperbolicNorm.inducedBilin_toSpan_eq_mul_iff`,
  `LinearCone.HyperbolicNorm.inducedBilin_nondegenerate`.
* Algebraic core of a cone and Minkowski space verification:
  `LinearCone.coneCore`, `LinearCone.mem_coneCore`,
  `LinearCone.add_mem_coneCore_left`, `LinearCone.smul_mem_coneCore`,
  `LinearCone.zero_notMem_coneCore`, `LinearCone.mem_coneCore_pointedCone_iff`,
  `LinearCone.isPositivelyPolarizable_minkowskiPHyperbolicNorm_two`,
  `LinearCone.isStrictlyHyperbolic_minkowskiPHyperbolicNorm_two`,
  `LinearCone.nondegenerate_inducedBilin_minkowskiPHyperbolicNorm_two`,
  `LinearCone.nonempty_coneCore_minkowskiPCone`.

## Source correspondence

* `Hypnorm.tex` (lines 612-702, Section 3.1):
  * Definition 3.1 (hyperbolic norms):
    `LinearCone.HyperbolicNorm`, `LinearCone.HyperbolicNorm.map_zero`,
    `LinearCone.HyperbolicNorm.map_smul`, `LinearCone.HyperbolicNorm.add_le_map_add`.
  * Example 3.2(i) (`p`-hyperbolic norm on `ℝ × ℝⁿ` for `1 ≤ p`):
    `LinearCone.minkowskiPCone`, `LinearCone.isZeroSumFree_minkowskiPCone`,
    `LinearCone.minkowskiPCone_sub_eq_univ`, `LinearCone.minkowskiPConeSpanLinearEquiv`,
    `LinearCone.minkowskiPHyperbolicNorm`.
  * Example 3.2(ii) (hyperbolic `L^q`-norm on `L⁰₊(μ)` for `0 ≠ q < 1`):
    `LinearCone.aeNonnegCone`, `LinearCone.isZeroSumFree_aeNonnegCone`,
    `LinearCone.aeNonnegCone_sub_eq_univ`, `LinearCone.aeNonnegConeSpanLinearEquiv`,
    `LinearCone.lqHyperbolicNorm`, `LinearCone.lqPosHyperbolicNorm`.
  * Definition 3.3 and Proposition 3.4:
    `LinearCone.HyperbolicNorm.IsPositivelyPolarizable`,
    `LinearCone.HyperbolicNorm.conePairing`,
    `LinearCone.HyperbolicNorm.isPositivelyPolarizable_iff_conePairing_bilin`,
    `LinearCone.HyperbolicNorm.inducedBilin`,
    `LinearCone.HyperbolicNorm.inducedBilin_toSpan`,
    `LinearCone.HyperbolicNorm.isSymm_inducedBilin`,
    `LinearCone.HyperbolicNorm.eq_inducedBilin_of_toSpan`.
  * Lemma 3.5:
    `LinearCone.HyperbolicNorm.inducedBilin_toSpan_self`,
    `LinearCone.HyperbolicNorm.realVal_mul_le_inducedBilin_toSpan`,
    `LinearCone.HyperbolicNorm.inducedBilin_toSpan_eq_mul_iff`.
  * Theorem 3.6:
    `LinearCone.HyperbolicNorm.IsFinite`, `LinearCone.HyperbolicNorm.IsNontrivial`,
    `LinearCone.HyperbolicNorm.exists_unit`,
    `LinearCone.HyperbolicNorm.IsStrictlyHyperbolic`,
    `LinearCone.HyperbolicNorm.isStrictlyHyperbolic_iff_or_eq_zero`,
    `LinearCone.HyperbolicNorm.inducedBilin_nondegenerate`.
* `Hypnorm.tex` (lines 869-872, Section 3.2, Definition 3.21):
  * Definition 3.21 (algebraic core of a cone):
    `LinearCone.coneCore`, `LinearCone.mem_coneCore`,
    `LinearCone.mem_coneCore_pointedCone_iff`.

## Formalization Notes

None.
-/

public section

open scoped NNReal ENNReal Pointwise

namespace Papers.arxiv_2508_17052

open scoped Papers.arxiv_2508_17052

namespace LinearCone
/-! ### Hyperbolic Norms on Real Linear Cones -/

/-- A hyperbolic norm on a `Nonneg ℝ`-module `F` is a functional `F → ℝ≥0∞` satisfying the reverse
triangle inequality `N v + N w ≤ N (v + w)` and nonnegative scalar homogeneity
`N (c • v) = ENNReal.ofReal (c : ℝ) * N v` (with `0 * ⊤ = 0` in `ℝ≥0∞`). -/
structure HyperbolicNorm (F : Type*) [AddCommMonoid F] [Module (Nonneg ℝ) F] where
  /-- Underlying `ℝ≥0∞`-valued functional of the hyperbolic norm. -/
  toFun : F → ℝ≥0∞
  /-- Superadditivity (reverse triangle inequality) on `F`. -/
  le_add' : ∀ v w : F, toFun v + toFun w ≤ toFun (v + w)
  /-- Nonnegative scalar homogeneity with `0 * ⊤ = 0` in `ℝ≥0∞`. -/
  map_smul' : ∀ (c : Nonneg ℝ) (v : F), toFun (c • v) = ENNReal.ofReal (c : ℝ) * toFun v

namespace HyperbolicNorm
section Basic
variable {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]

/-- Coercion of a `HyperbolicNorm F` to a function `F → ℝ≥0∞`. -/
instance instFunLike : FunLike (HyperbolicNorm F) F ℝ≥0∞ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {N₁ N₂ : HyperbolicNorm F} (h : ∀ v : F, N₁ v = N₂ v) : N₁ = N₂ :=
  DFunLike.ext N₁ N₂ h

@[simp]
theorem coe_mk (f : F → ℝ≥0∞) (h₁ : ∀ v w : F, f v + f w ≤ f (v + w))
    (h₂ : ∀ (c : Nonneg ℝ) (v : F), f (c • v) = ENNReal.ofReal (c : ℝ) * f v) :
    ⇑(mk f h₁ h₂) = f := by rfl

@[grind =]
theorem mk_apply (f : F → ℝ≥0∞) (h₁ : ∀ v w : F, f v + f w ≤ f (v + w))
    (h₂ : ∀ (c : Nonneg ℝ) (v : F), f (c • v) = ENNReal.ofReal (c : ℝ) * f v) (v : F) :
    mk f h₁ h₂ v = f v := by rfl

/-- A hyperbolic norm is positively homogeneous under `Nonneg ℝ`-scaling. -/
@[simp, grind =]
theorem map_smul (N : HyperbolicNorm F) (c : Nonneg ℝ) (v : F) :
    N (c • v) = ENNReal.ofReal (c : ℝ) * N v :=
  N.map_smul' c v

/-- Every hyperbolic norm maps `0` to `0`, using `0 • 0 = 0` and `0 * ⊤ = 0` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem map_zero (N : HyperbolicNorm F) : N 0 = 0 := by
  calc
    N 0 = N ((0 : Nonneg ℝ) • (0 : F)) := by rw [zero_smul (Nonneg ℝ)]
    _ = 0 := by rw [map_smul, Nonneg.coe_zero, ENNReal.ofReal_zero, zero_mul]

/-- Reverse triangle inequality (superadditivity) for a hyperbolic norm. -/
theorem add_le_map_add (N : HyperbolicNorm F) (v w : F) : N v + N w ≤ N (v + w) :=
  N.le_add' v w

/-- A hyperbolic norm is `ℕ`-homogeneous. -/
@[simp]
theorem map_nsmul (N : HyperbolicNorm F) (n : ℕ) (v : F) : N (n • v) = (n : ℝ≥0∞) * N v := by
  rw [← Nat.cast_smul_eq_nsmul (Nonneg ℝ) n v, map_smul, Nonneg.coe_natCast,
    ENNReal.ofReal_natCast]

/-- Adding a cone element on the right cannot decrease a hyperbolic norm. -/
theorem le_map_add_right (N : HyperbolicNorm F) (v w : F) : N v ≤ N (v + w) :=
  le_self_add.trans (N.add_le_map_add v w)

/-- Adding a cone element on the left cannot decrease a hyperbolic norm. -/
theorem le_map_add_left (N : HyperbolicNorm F) (v w : F) : N w ≤ N (v + w) :=
  le_add_self.trans (N.add_le_map_add v w)

/-- A hyperbolic norm `N` is finite-valued if `N v ≠ ⊤` for every `v : F`. -/
def IsFinite (N : HyperbolicNorm F) : Prop := ∀ v : F, N v ≠ ⊤

theorem isFinite_def (N : HyperbolicNorm F) : N.IsFinite = ∀ v : F, N v ≠ ⊤ := by rfl

@[simp, grind =]
theorem isFinite_iff {N : HyperbolicNorm F} : N.IsFinite ↔ ∀ v : F, N v ≠ ⊤ := by rfl

/-- Under `IsFinite`, `N v < ⊤` for every `v : F`. -/
theorem IsFinite.lt_top {N : HyperbolicNorm F} (hFin : N.IsFinite) (v : F) : N v < ⊤ :=
  (hFin v).lt_top

/-- Real-valued evaluation `(N v).toReal` of a hyperbolic norm at `v : F`. -/
noncomputable def realVal (N : HyperbolicNorm F) (v : F) : ℝ := (N v).toReal

theorem realVal_def (N : HyperbolicNorm F) (v : F) : N.realVal v = (N v).toReal := by rfl

/-- `N.realVal v` is always nonnegative. -/
theorem realVal_nonneg (N : HyperbolicNorm F) (v : F) : 0 ≤ N.realVal v := ENNReal.toReal_nonneg

/-- Whenever `N v ≠ ⊤`, `ENNReal.ofReal (N.realVal v)` recovers `N v`. -/
@[simp]
theorem ofReal_realVal (N : HyperbolicNorm F) {v : F} (hv : N v ≠ ⊤) :
    ENNReal.ofReal (N.realVal v) = N v :=
  ENNReal.ofReal_toReal hv

@[simp, grind =]
theorem realVal_zero (N : HyperbolicNorm F) : N.realVal 0 = 0 := by simp [realVal]

/-- `N.realVal` is positively homogeneous under `Nonneg ℝ`-scaling. -/
@[simp, grind =]
theorem realVal_smul (N : HyperbolicNorm F) (c : Nonneg ℝ) (v : F) :
    N.realVal (c • v) = (c : ℝ) * N.realVal v := by
  rw [realVal, map_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal c.2, realVal]

@[simp]
theorem realVal_nsmul (N : HyperbolicNorm F) (n : ℕ) (v : F) :
    N.realVal (n • v) = (n : ℝ) * N.realVal v := by
  rw [← Nat.cast_smul_eq_nsmul (Nonneg ℝ) n v, realVal_smul, Nonneg.coe_natCast]

/-- Real-valued reverse triangle inequality for a finite-valued hyperbolic norm. -/
theorem add_realVal_le {N : HyperbolicNorm F} (hFin : N.IsFinite) (v w : F) :
    N.realVal v + N.realVal w ≤ N.realVal (v + w) := by
  rw [realVal, realVal, ← ENNReal.toReal_add (hFin v) (hFin w)]
  exact ENNReal.toReal_mono (hFin (v + w)) (N.add_le_map_add v w)

/-- For a finite-valued hyperbolic norm, `0 < N.realVal v` if and only if `0 < N v`. -/
theorem realVal_pos_iff {N : HyperbolicNorm F} (hFin : N.IsFinite) {v : F} :
    0 < N.realVal v ↔ 0 < N v := by
  rw [realVal, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hFin.lt_top v⟩⟩

/-- For a finite-valued hyperbolic norm, `N.realVal v = 0` if and only if `N v = 0`. -/
theorem realVal_eq_zero_iff {N : HyperbolicNorm F} (hFin : N.IsFinite) {v : F} :
    N.realVal v = 0 ↔ N v = 0 := by
  rw [realVal, ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (hFin v), Or.inl⟩

/-- For a finite-valued hyperbolic norm, additivity in `ℝ` is equivalent to additivity in
`ℝ≥0∞`. -/
theorem realVal_add_eq_iff {N : HyperbolicNorm F} (hFin : N.IsFinite) {u v : F} :
    N.realVal (u + v) = N.realVal u + N.realVal v ↔ N (u + v) = N u + N v := by
  rw [realVal, realVal, realVal, ← ENNReal.toReal_add (hFin u) (hFin v)]
  exact ENNReal.toReal_eq_toReal_iff' (hFin (u + v)) (ENNReal.add_ne_top.mpr ⟨hFin u, hFin v⟩)

/-- A hyperbolic norm `N` is non-trivial if there exists `t : F` with `0 < N t`. -/
def IsNontrivial (N : HyperbolicNorm F) : Prop := ∃ t : F, 0 < N t

theorem isNontrivial_def (N : HyperbolicNorm F) : N.IsNontrivial = ∃ t : F, 0 < N t := by rfl

@[simp, grind =]
theorem isNontrivial_iff {N : HyperbolicNorm F} : N.IsNontrivial ↔ ∃ t : F, 0 < N t := by rfl

/-- Every finite-valued non-trivial hyperbolic norm admits a unit vector `t : F` satisfying both
`N t = 1` and `N.realVal t = 1`. -/
theorem exists_unit {N : HyperbolicNorm F} (hFin : N.IsFinite) (hNontriv : N.IsNontrivial) :
    ∃ t : F, N t = 1 ∧ N.realVal t = 1 := by
  obtain ⟨s, hs⟩ := hNontriv
  have hs_pos : 0 < N.realVal s := (N.realVal_pos_iff hFin).mpr hs
  let c : Nonneg ℝ := ⟨(N.realVal s)⁻¹, inv_nonneg.mpr hs_pos.le⟩
  have hval : N.realVal (c • s) = 1 := by
    rw [realVal_smul]
    exact inv_mul_cancel₀ hs_pos.ne'
  refine ⟨c • s, ?_, hval⟩
  rw [← N.ofReal_realVal (hFin (c • s)), hval, ENNReal.ofReal_one]

/-- A hyperbolic norm `N` is strictly hyperbolic if equality `N (u + v) = N u + N v` in the reverse
triangle inequality forces `u` and `v` to be positively collinear in `F`. -/
def IsStrictlyHyperbolic (N : HyperbolicNorm F) : Prop :=
  ∀ u v : F, N (u + v) = N u + N v →
    (∃ c : Nonneg ℝ, u = c • v) ∨ (∃ c : Nonneg ℝ, v = c • u)

theorem isStrictlyHyperbolic_def (N : HyperbolicNorm F) :
    N.IsStrictlyHyperbolic = ∀ u v : F, N (u + v) = N u + N v →
      (∃ c : Nonneg ℝ, u = c • v) ∨ (∃ c : Nonneg ℝ, v = c • u) := by rfl

@[simp, grind =]
theorem isStrictlyHyperbolic_iff {N : HyperbolicNorm F} :
    N.IsStrictlyHyperbolic ↔ ∀ u v : F, N (u + v) = N u + N v →
      (∃ c : Nonneg ℝ, u = c • v) ∨ (∃ c : Nonneg ℝ, v = c • u) := by rfl

/-- Strict hyperbolicity is equivalent to requiring that `N (u + v) = N u + N v` implies either
`v = 0` or `u = c • v` for some `c : Nonneg ℝ`. -/
theorem isStrictlyHyperbolic_iff_or_eq_zero {N : HyperbolicNorm F} :
    N.IsStrictlyHyperbolic ↔
      ∀ u v : F, N (u + v) = N u + N v → v = 0 ∨ ∃ c : Nonneg ℝ, u = c • v := by
  constructor
  · intro hStrict u v huv
    rcases hStrict u v huv with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inr ⟨c, hc⟩
    · by_cases hc0 : c = 0
      · exact Or.inl (by rw [hc, hc0, zero_smul (Nonneg ℝ)])
      · exact Or.inr ⟨c⁻¹, by rw [hc, inv_smul_smul₀ hc0]⟩
  · intro h u v huv
    rcases h u v huv with rfl | ⟨c, hc⟩
    · exact Or.inr ⟨0, (zero_smul (Nonneg ℝ) u).symm⟩
    · exact Or.inl ⟨c, hc⟩
end Basic

/-! ### Positive Polarizability and Induced Symmetric Bilinear Form -/

section Polarization
variable {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]

/-- A hyperbolic norm `N` on `F` is positively polarizable if it satisfies the cone parallelogram
identity `N (v + 2 • w) ^ 2 + N v ^ 2 = 2 * N (v + w) ^ 2 + 2 * N w ^ 2` for all `v, w : F`. -/
def IsPositivelyPolarizable (N : HyperbolicNorm F) : Prop :=
  ∀ v w : F, N (v + (2 : Nonneg ℝ) • w) ^ 2 + N v ^ 2 = 2 * N (v + w) ^ 2 + 2 * N w ^ 2

theorem isPositivelyPolarizable_def (N : HyperbolicNorm F) :
    N.IsPositivelyPolarizable =
      ∀ v w : F, N (v + (2 : Nonneg ℝ) • w) ^ 2 + N v ^ 2 = 2 * N (v + w) ^ 2 + 2 * N w ^ 2 := by
  rfl

@[simp, grind =]
theorem isPositivelyPolarizable_iff {N : HyperbolicNorm F} :
    N.IsPositivelyPolarizable ↔
      ∀ v w : F, N (v + (2 : Nonneg ℝ) • w) ^ 2 + N v ^ 2 = 2 * N (v + w) ^ 2 + 2 * N w ^ 2 := by
  rfl

/-- For a finite-valued hyperbolic norm, positive polarizability in `ℝ≥0∞` is equivalent to the
same parallelogram identity for `N.realVal` in `ℝ`. -/
theorem isPositivelyPolarizable_iff_realVal {N : HyperbolicNorm F} (hFin : N.IsFinite) :
    N.IsPositivelyPolarizable ↔
      ∀ v w : F, N.realVal (v + (2 : Nonneg ℝ) • w) ^ 2 + N.realVal v ^ 2 =
        2 * N.realVal (v + w) ^ 2 + 2 * N.realVal w ^ 2 := by
  refine forall₂_congr fun v w ↦ ?_
  have h1 : N (v + (2 : Nonneg ℝ) • w) = ENNReal.ofReal (N.realVal (v + (2 : Nonneg ℝ) • w)) :=
    (N.ofReal_realVal (hFin _)).symm
  have h2 : N v = ENNReal.ofReal (N.realVal v) := (N.ofReal_realVal (hFin v)).symm
  have h3 : N (v + w) = ENNReal.ofReal (N.realVal (v + w)) :=
    (N.ofReal_realVal (hFin (v + w))).symm
  have h4 : N w = ENNReal.ofReal (N.realVal w) := (N.ofReal_realVal (hFin w)).symm
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h1, h2, h3, h4, htwo, ← ENNReal.ofReal_pow (N.realVal_nonneg _),
    ← ENNReal.ofReal_pow (N.realVal_nonneg _), ← ENNReal.ofReal_pow (N.realVal_nonneg _),
    ← ENNReal.ofReal_pow (N.realVal_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]

/-- Polarization pairing `⟨v, w⟩ = (N(v + w)² - N(v)² - N(w)²) / 2` on the cone `F`. -/
noncomputable def conePairing (N : HyperbolicNorm F) (v w : F) : ℝ :=
  (N.realVal (v + w) ^ 2 - N.realVal v ^ 2 - N.realVal w ^ 2) / 2

theorem conePairing_def (N : HyperbolicNorm F) (v w : F) :
    N.conePairing v w = (N.realVal (v + w) ^ 2 - N.realVal v ^ 2 - N.realVal w ^ 2) / 2 := by
  rfl

/-- The polarization pairing `N.conePairing` is symmetric. -/
theorem conePairing_comm (N : HyperbolicNorm F) (v w : F) :
    N.conePairing v w = N.conePairing w v := by
  simp only [conePairing, add_comm v w]
  ring

@[simp]
theorem conePairing_zero_left (N : HyperbolicNorm F) (w : F) : N.conePairing 0 w = 0 := by
  simp [conePairing]

@[simp]
theorem conePairing_zero_right (N : HyperbolicNorm F) (v : F) : N.conePairing v 0 = 0 := by
  simp [conePairing]

@[simp, grind =]
theorem conePairing_self (N : HyperbolicNorm F) (v : F) :
    N.conePairing v v = N.realVal v ^ 2 := by
  have h2 : v + v = (2 : Nonneg ℝ) • v := (two_smul (Nonneg ℝ) v).symm
  rw [conePairing, h2, realVal_smul]
  change ((2 * N.realVal v) ^ 2 - N.realVal v ^ 2 - N.realVal v ^ 2) / 2 = N.realVal v ^ 2
  ring

/-- Reverse Cauchy–Schwarz inequality on `F` in terms of `N.conePairing`. -/
theorem realVal_mul_le_conePairing {N : HyperbolicNorm F} (hFin : N.IsFinite) (v w : F) :
    N.realVal v * N.realVal w ≤ N.conePairing v w := by
  have hadd : N.realVal v + N.realVal w ≤ N.realVal (v + w) := N.add_realVal_le hFin v w
  have hnn : 0 ≤ N.realVal v + N.realVal w := add_nonneg (N.realVal_nonneg v) (N.realVal_nonneg w)
  have hsq : (N.realVal v + N.realVal w) ^ 2 ≤ N.realVal (v + w) ^ 2 :=
    pow_le_pow_left₀ hnn hadd 2
  rw [conePairing]
  linarith

/-- For a finite-valued hyperbolic norm, `N.conePairing v w` is nonnegative on `F × F`. -/
theorem conePairing_nonneg {N : HyperbolicNorm F} (hFin : N.IsFinite) (v w : F) :
    0 ≤ N.conePairing v w :=
  (mul_nonneg (N.realVal_nonneg v) (N.realVal_nonneg w)).trans
    (N.realVal_mul_le_conePairing hFin v w)

/-- Equality in `N.realVal v * N.realVal w ≤ N.conePairing v w` holds if and only if
`N (v + w) = N v + N w`. -/
theorem conePairing_eq_mul_iff {N : HyperbolicNorm F} (hFin : N.IsFinite) (v w : F) :
    N.conePairing v w = N.realVal v * N.realVal w ↔ N (v + w) = N v + N w := by
  rw [← N.realVal_add_eq_iff hFin, conePairing]
  have h1 : 0 ≤ N.realVal (v + w) := N.realVal_nonneg (v + w)
  have h2 : 0 ≤ N.realVal v + N.realVal w := add_nonneg (N.realVal_nonneg v) (N.realVal_nonneg w)
  constructor
  · intro h
    exact (sq_eq_sq₀ h1 h2).mp (by linarith)
  · intro h
    rw [h]
    ring

private lemma conePairing_add_left_of_pp {N : HyperbolicNorm F} (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (b c a : F) :
    N.conePairing (b + c) a = N.conePairing b a + N.conePairing c a := by
  have hQ := (N.isPositivelyPolarizable_iff_realVal hFin).mp hPP
  let Q : F → ℝ := fun x ↦ N.realVal x ^ 2
  have h_way1 : Q (a + (2 : Nonneg ℝ) • (b + c)) + Q a =
      2 * Q (a + (b + c)) + 2 * Q (b + c) := hQ a (b + c)
  have h_split : a + (2 : Nonneg ℝ) • (b + c) = a + (2 : Nonneg ℝ) • b + (2 : Nonneg ℝ) • c := by
    rw [smul_add, add_assoc]
  have h_way2a : Q (a + (2 : Nonneg ℝ) • b + (2 : Nonneg ℝ) • c) + Q (a + (2 : Nonneg ℝ) • b) =
      2 * Q (a + (2 : Nonneg ℝ) • b + c) + 2 * Q c := hQ (a + (2 : Nonneg ℝ) • b) c
  have h_comm_mid : a + (2 : Nonneg ℝ) • b + c = a + c + (2 : Nonneg ℝ) • b := by abel
  have h_way2b : Q (a + c + (2 : Nonneg ℝ) • b) + Q (a + c) =
      2 * Q (a + c + b) + 2 * Q b := hQ (a + c) b
  have h_way2c : Q (a + (2 : Nonneg ℝ) • b) + Q a = 2 * Q (a + b) + 2 * Q b := hQ a b
  have h_acb : a + c + b = a + (b + c) := by abel
  rw [h_split] at h_way1
  rw [h_comm_mid] at h_way2a
  rw [h_acb] at h_way2b
  have h_cube : Q (a + (b + c)) + Q a + Q b + Q c = Q (a + b) + Q (a + c) + Q (b + c) := by
    linarith
  simp only [conePairing, add_comm b a, add_comm c a, add_comm (b + c) a]
  change (Q (a + (b + c)) - Q (b + c) - Q a) / 2 =
    (Q (a + b) - Q b - Q a) / 2 + (Q (a + c) - Q c - Q a) / 2
  linarith

private lemma conePairing_natCast_smul_of_pp {N : HyperbolicNorm F} (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (n : ℕ) (v u : F) :
    N.conePairing ((n : Nonneg ℝ) • v) u = (n : ℝ) * N.conePairing v u := by
  induction n with
  | zero => simp [zero_smul (Nonneg ℝ)]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, conePairing_add_left_of_pp hFin hPP, ih, Nat.cast_succ]
    ring

private lemma conePairing_rat_smul_of_pp {N : HyperbolicNorm F} (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) {q : ℚ} (hq : 0 ≤ q) (v u : F) :
    N.conePairing ((⟨(q : ℝ), Rat.cast_nonneg.mpr hq⟩ : Nonneg ℝ) • v) u =
      (q : ℝ) * N.conePairing v u := by
  let r : Nonneg ℝ := ⟨(q : ℝ), Rat.cast_nonneg.mpr hq⟩
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  lift q.num to ℕ using hnum_nn with m hm
  have hq_cast : (q : ℝ) = (m : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← hm, Int.cast_natCast]
  have hmul : (q.den : Nonneg ℝ) * r = (m : Nonneg ℝ) := by
    ext
    simp only [Nonneg.coe_mul, Nonneg.coe_natCast, r, hq_cast]
    exact mul_div_cancel₀ (m : ℝ) hden_ne
  have hstep : N.conePairing ((q.den : Nonneg ℝ) • (r • v)) u =
      N.conePairing ((m : Nonneg ℝ) • v) u := by
    rw [← mul_smul, hmul]
  rw [conePairing_natCast_smul_of_pp hFin hPP, conePairing_natCast_smul_of_pp hFin hPP] at hstep
  apply mul_left_cancel₀ hden_ne
  rw [hstep, ← mul_assoc, hq_cast, mul_div_cancel₀ (m : ℝ) hden_ne]

private lemma conePairing_mono_smul_of_pp {N : HyperbolicNorm F} (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) {c₁ c₂ : Nonneg ℝ} (hc : c₁ ≤ c₂) (v u : F) :
    N.conePairing (c₁ • v) u ≤ N.conePairing (c₂ • v) u := by
  let d : Nonneg ℝ := ⟨(c₂ : ℝ) - (c₁ : ℝ), sub_nonneg.mpr hc⟩
  have hcd : c₂ = c₁ + d := Subtype.ext (add_sub_cancel (c₁ : ℝ) (c₂ : ℝ)).symm
  rw [hcd, add_smul, conePairing_add_left_of_pp hFin hPP]
  linarith [N.conePairing_nonneg hFin (d • v) u]

private lemma conePairing_smul_left_of_pp {N : HyperbolicNorm F} (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (c : Nonneg ℝ) (v u : F) :
    N.conePairing (c • v) u = (c : ℝ) * N.conePairing v u := by
  have hA_nn : 0 ≤ N.conePairing v u := N.conePairing_nonneg hFin v u
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · obtain ⟨n, hn⟩ := exists_nat_ge (c : ℝ)
    have hcn : c ≤ (n : Nonneg ℝ) := hn
    have hle := conePairing_mono_smul_of_pp hFin hPP hcn v u
    rw [conePairing_natCast_smul_of_pp hFin hPP, ← hA0, mul_zero] at hle
    rw [← hA0, mul_zero]
    exact le_antisymm hle (N.conePairing_nonneg hFin (c • v) u)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv_lt : N.conePairing (c • v) u / N.conePairing v u < (c : ℝ) :=
        (div_lt_iff₀ hA_pos).mpr hlt
      obtain ⟨q, hq_low, hq_high⟩ := exists_rat_btwn hdiv_lt
      have hdiv_nn : 0 ≤ N.conePairing (c • v) u / N.conePairing v u :=
        div_nonneg (N.conePairing_nonneg hFin (c • v) u) hA_pos.le
      have hq_nn : 0 ≤ q := Rat.cast_nonneg.mp (hdiv_nn.trans hq_low.le)
      let rq : Nonneg ℝ := ⟨(q : ℝ), Rat.cast_nonneg.mpr hq_nn⟩
      have hmono := conePairing_mono_smul_of_pp hFin hPP (show rq ≤ c from hq_high.le) v u
      rw [conePairing_rat_smul_of_pp hFin hPP hq_nn] at hmono
      linarith [(div_lt_iff₀ hA_pos).mp hq_low]
    · have hdiv_gt : (c : ℝ) < N.conePairing (c • v) u / N.conePairing v u :=
        (lt_div_iff₀ hA_pos).mpr hgt
      obtain ⟨q, hq_low, hq_high⟩ := exists_rat_btwn hdiv_gt
      have hq_nn : 0 ≤ q := Rat.cast_nonneg.mp (c.2.trans hq_low.le)
      let rq : Nonneg ℝ := ⟨(q : ℝ), Rat.cast_nonneg.mpr hq_nn⟩
      have hmono := conePairing_mono_smul_of_pp hFin hPP (show c ≤ rq from hq_low.le) v u
      rw [conePairing_rat_smul_of_pp hFin hPP hq_nn] at hmono
      linarith [(lt_div_iff₀ hA_pos).mp hq_high]

/-- Characterization of positive polarizability: a finite-valued hyperbolic norm `N` is positively
polarizable if and only if `N.conePairing` is symmetric and `Nonneg ℝ`-bilinear. -/
theorem isPositivelyPolarizable_iff_conePairing_bilin {N : HyperbolicNorm F}
    (hFin : N.IsFinite) :
    N.IsPositivelyPolarizable ↔
      (∀ v w : F, N.conePairing v w = N.conePairing w v) ∧
        ∀ (a b : Nonneg ℝ) (v w u : F),
          N.conePairing (a • v + b • w) u =
            (a : ℝ) * N.conePairing v u + (b : ℝ) * N.conePairing w u := by
  constructor
  · intro hPP
    refine ⟨N.conePairing_comm, fun a b v w u ↦ ?_⟩
    rw [conePairing_add_left_of_pp hFin hPP, conePairing_smul_left_of_pp hFin hPP,
      conePairing_smul_left_of_pp hFin hPP]
  · rintro ⟨hsymm, hlin⟩
    rw [N.isPositivelyPolarizable_iff_realVal hFin]
    intro v w
    have hexp : ∀ x y : F,
        N.realVal (x + y) ^ 2 = N.realVal x ^ 2 + N.realVal y ^ 2 + 2 * N.conePairing x y := by
      intro x y; simp only [conePairing]; ring
    have h2w : N.conePairing v ((2 : Nonneg ℝ) • w) = 2 * N.conePairing v w := by
      calc
        N.conePairing v ((2 : Nonneg ℝ) • w) = N.conePairing ((2 : Nonneg ℝ) • w) v := hsymm v _
        _ = N.conePairing ((2 : Nonneg ℝ) • w + (0 : Nonneg ℝ) • w) v := by
          rw [zero_smul (Nonneg ℝ), add_zero]
        _ = ((2 : Nonneg ℝ) : ℝ) * N.conePairing w v + ((0 : Nonneg ℝ) : ℝ) * N.conePairing w v :=
          hlin 2 0 w w v
        _ = 2 * N.conePairing v w := by
          rw [hsymm w v]
          change 2 * N.conePairing v w + 0 * N.conePairing v w = 2 * N.conePairing v w
          ring
    have hQ2w : N.realVal ((2 : Nonneg ℝ) • w) ^ 2 = 4 * N.realVal w ^ 2 := by
      rw [realVal_smul]; change (2 * N.realVal w) ^ 2 = 4 * N.realVal w ^ 2; ring
    rw [hexp v ((2 : Nonneg ℝ) • w), hexp v w, h2w, hQ2w]
    ring

private noncomputable def conePairingRightLinearMap (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v : F) : F →ₗ[Nonneg ℝ] ℝ :=
  mkLinearMap (fun w ↦ N.conePairing v w) fun a b w₁ w₂ ↦ by
    have hlin := ((N.isPositivelyPolarizable_iff_conePairing_bilin hFin).mp hPP).2
    rw [N.conePairing_comm v _, hlin a b w₁ w₂ v, N.conePairing_comm w₁ v,
      N.conePairing_comm w₂ v, ← smul_eq_mul, ← smul_eq_mul, Nonneg.coe_smul, Nonneg.coe_smul]

private noncomputable def conePairingOuterLinearMap (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) :
    F →ₗ[Nonneg ℝ] (Algebra.GrothendieckAddGroup F →ₗ[ℝ] ℝ) :=
  mkLinearMap (fun v ↦ spanLift (conePairingRightLinearMap N hFin hPP v)) fun a b v₁ v₂ ↦ by
    have hlin := ((N.isPositivelyPolarizable_iff_conePairing_bilin hFin).mp hPP).2
    refine hom_ext_toSpan fun u ↦ ?_
    simp only [spanLift_toSpan, conePairingRightLinearMap, mkLinearMap_apply, LinearMap.add_apply,
      LinearMap.smul_apply, ← Nonneg.coe_smul, smul_eq_mul]
    exact hlin a b v₁ v₂ u

/-- The unique symmetric `ℝ`-bilinear form on `Algebra.GrothendieckAddGroup F` extending
`N.conePairing` along `toSpan ℝ`, constructed via double `LinearCone.spanLift`. -/
noncomputable def inducedBilin (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) :
    LinearMap.BilinForm ℝ (Algebra.GrothendieckAddGroup F) :=
  spanLift (conePairingOuterLinearMap N hFin hPP)

@[simp, grind =]
theorem inducedBilin_toSpan (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v w : F) :
    N.inducedBilin hFin hPP (toSpan ℝ v) (toSpan ℝ w) = N.conePairing v w := by
  simp [inducedBilin, conePairingOuterLinearMap, conePairingRightLinearMap]

/-- Uniqueness of the induced bilinear form: any `ℝ`-bilinear form on
`Algebra.GrothendieckAddGroup F` agreeing with `N.conePairing` on `Set.range (toSpan ℝ)` equals
`N.inducedBilin hFin hPP`. -/
theorem eq_inducedBilin_of_toSpan {N : HyperbolicNorm F} (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable)
    {B : LinearMap.BilinForm ℝ (Algebra.GrothendieckAddGroup F)}
    (hB : ∀ v w : F, B (toSpan ℝ v) (toSpan ℝ w) = N.conePairing v w) :
    B = N.inducedBilin hFin hPP := by
  refine hom_ext_toSpan fun v ↦ hom_ext_toSpan fun w ↦ ?_
  rw [hB v w, inducedBilin_toSpan]

/-- The induced bilinear form `N.inducedBilin hFin hPP` is symmetric. -/
theorem isSymm_inducedBilin (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) :
    (N.inducedBilin hFin hPP).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_iff_flip]
  refine N.eq_inducedBilin_of_toSpan hFin hPP fun v w ↦ ?_
  rw [LinearMap.BilinForm.flip_apply, inducedBilin_toSpan, conePairing_comm]

/-- Symmetry of `N.inducedBilin hFin hPP` evaluated at arbitrary vectors in the Grothendieck
span. -/
theorem inducedBilin_symm_apply (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (z₁ z₂ : Algebra.GrothendieckAddGroup F) :
    N.inducedBilin hFin hPP z₁ z₂ = N.inducedBilin hFin hPP z₂ z₁ :=
  (N.isSymm_inducedBilin hFin hPP).eq z₁ z₂

/-! ### Elementary Properties and Non-Degeneracy of the Induced Inner Product -/

/-- On cone elements `toSpan ℝ v`, the induced bilinear form recovers the squared hyperbolic norm
`N.realVal v ^ 2`. -/
theorem inducedBilin_toSpan_self (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v : F) :
    N.inducedBilin hFin hPP (toSpan ℝ v) (toSpan ℝ v) = N.realVal v ^ 2 := by
  rw [inducedBilin_toSpan, conePairing_self]

/-- Reverse Cauchy–Schwarz inequality for `N.inducedBilin` on cone elements:
`N.realVal v * N.realVal w ≤ N.inducedBilin hFin hPP (toSpan ℝ v) (toSpan ℝ w)`. -/
theorem realVal_mul_le_inducedBilin_toSpan (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v w : F) :
    N.realVal v * N.realVal w ≤ N.inducedBilin hFin hPP (toSpan ℝ v) (toSpan ℝ w) := by
  rw [inducedBilin_toSpan]
  exact N.realVal_mul_le_conePairing hFin v w

/-- Equality in the reverse Cauchy–Schwarz inequality on `F` holds if and only if
`N (v + w) = N v + N w`. -/
theorem inducedBilin_toSpan_eq_mul_iff (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v w : F) :
    N.inducedBilin hFin hPP (toSpan ℝ v) (toSpan ℝ w) = N.realVal v * N.realVal w ↔
      N (v + w) = N v + N w := by
  rw [inducedBilin_toSpan, conePairing_eq_mul_iff hFin]

/-- Non-degeneracy theorem for the induced inner product: if `N` is a finite, positively
polarizable, non-trivial, strictly hyperbolic norm on `F`, then `N.inducedBilin hFin hPP` is
non-degenerate on `Algebra.GrothendieckAddGroup F`. -/
theorem inducedBilin_nondegenerate (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hNontriv : N.IsNontrivial)
    (hStrict : N.IsStrictlyHyperbolic) :
    (N.inducedBilin hFin hPP).Nondegenerate := by
  have hleft : (N.inducedBilin hFin hPP).SeparatingLeft := by
    intro z hz
    obtain ⟨x₀, y₀, rfl⟩ := exists_toSpan_sub ℝ z
    obtain ⟨t, ht⟩ := hNontriv
    have ht_pos : 0 < N.realVal t := (N.realVal_pos_iff hFin).mpr ht
    let x : F := x₀ + t
    let y : F := y₀ + t
    have hdiff : toSpan ℝ x₀ - toSpan ℝ y₀ = toSpan ℝ x - toSpan ℝ y := by
      simp only [x, y, map_add]; abel
    have hx_pos : 0 < N.realVal x := by linarith [N.add_realVal_le hFin x₀ t, N.realVal_nonneg x₀]
    have hy_pos : 0 < N.realVal y := by linarith [N.add_realVal_le hFin y₀ t, N.realVal_nonneg y₀]
    have heq_u : ∀ u : Algebra.GrothendieckAddGroup F,
        N.inducedBilin hFin hPP (toSpan ℝ x) u = N.inducedBilin hFin hPP (toSpan ℝ y) u := by
      intro u
      have hzu := hz u
      rw [hdiff, LinearMap.BilinForm.sub_left, sub_eq_zero] at hzu
      exact hzu
    have hxx : N.realVal x ^ 2 = N.inducedBilin hFin hPP (toSpan ℝ x) (toSpan ℝ y) := by
      calc
        N.realVal x ^ 2 = N.inducedBilin hFin hPP (toSpan ℝ x) (toSpan ℝ x) :=
          (N.inducedBilin_toSpan_self hFin hPP x).symm
        _ = N.inducedBilin hFin hPP (toSpan ℝ y) (toSpan ℝ x) := heq_u (toSpan ℝ x)
        _ = N.inducedBilin hFin hPP (toSpan ℝ x) (toSpan ℝ y) :=
          N.inducedBilin_symm_apply hFin hPP _ _
    have hyy : N.inducedBilin hFin hPP (toSpan ℝ x) (toSpan ℝ y) = N.realVal y ^ 2 := by
      rw [heq_u (toSpan ℝ y), N.inducedBilin_toSpan_self hFin hPP y]
    have hnorm_eq : N.realVal x = N.realVal y :=
      (sq_eq_sq₀ hx_pos.le hy_pos.le).mp (hxx.trans hyy)
    have hcs_eq : N.inducedBilin hFin hPP (toSpan ℝ x) (toSpan ℝ y) =
        N.realVal x * N.realVal y := by rw [← hxx, hnorm_eq]; ring
    have hadd_eq : N (x + y) = N x + N y :=
      (N.inducedBilin_toSpan_eq_mul_iff hFin hPP x y).mp hcs_eq
    have hxy : x = y := by
      rcases hStrict x y hadd_eq with ⟨c, hcx⟩ | ⟨c, hcy⟩
      · have hval : N.realVal x = (c : ℝ) * N.realVal y := by rw [hcx, realVal_smul]
        have hc1 : (c : ℝ) = 1 := mul_right_cancel₀ hy_pos.ne' (by linarith)
        have hc_eq : c = 1 := Subtype.ext hc1
        rw [hcx, hc_eq, one_smul]
      · have hval : N.realVal y = (c : ℝ) * N.realVal x := by rw [hcy, realVal_smul]
        have hc1 : (c : ℝ) = 1 := mul_right_cancel₀ hx_pos.ne' (by linarith)
        have hc_eq : c = 1 := Subtype.ext hc1
        rw [hcy, hc_eq, one_smul]
    rw [hdiff, hxy, sub_self]
  refine ⟨hleft, fun z hz ↦ hleft z fun u ↦ ?_⟩
  rw [N.inducedBilin_symm_apply hFin hPP z u]
  exact hz u
end Polarization
end HyperbolicNorm

/-! ### Algebraic Core of a Linear Cone -/

section ConeCore
/-- The algebraic core of a real linear cone `F`, consisting of all `x : F` such that for every
direction `v : Algebra.GrothendieckAddGroup F` there exists `ε > 0` with
`toSpan ℝ x + ε • v ∈ Set.range (toSpan ℝ)`. -/
def coneCore (F : Type*) [AddCommMonoid F] [Module (Nonneg ℝ) F] : Set F :=
  {x : F | ∀ v : Algebra.GrothendieckAddGroup F,
    ∃ ε : ℝ, 0 < ε ∧ toSpan ℝ x + ε • v ∈ Set.range (toSpan ℝ)}

theorem coneCore_def (F : Type*) [AddCommMonoid F] [Module (Nonneg ℝ) F] :
    coneCore F = {x : F | ∀ v : Algebra.GrothendieckAddGroup F,
      ∃ ε : ℝ, 0 < ε ∧ toSpan ℝ x + ε • v ∈ Set.range (toSpan ℝ)} := by rfl

@[simp, grind =]
theorem mem_coneCore {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F] {x : F} :
    x ∈ coneCore F ↔ ∀ v : Algebra.GrothendieckAddGroup F,
      ∃ ε : ℝ, 0 < ε ∧ toSpan ℝ x + ε • v ∈ Set.range (toSpan ℝ) := by rfl

/-- Adding any cone element `y : F` to a core element `x ∈ coneCore F` stays in `coneCore F`. -/
theorem add_mem_coneCore_left {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    {x : F} (hx : x ∈ coneCore F) (y : F) :
    x + y ∈ coneCore F := by
  intro v
  obtain ⟨ε, hε, z, hz⟩ := hx v
  refine ⟨ε, hε, z + y, ?_⟩
  rw [map_add, hz, map_add]
  abel

/-- Scaling a core element `x ∈ coneCore F` by a strictly positive `c : Nonneg ℝ` stays in
`coneCore F`. -/
theorem smul_mem_coneCore {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    {x : F} (hx : x ∈ coneCore F) {c : Nonneg ℝ} (hc : 0 < (c : ℝ)) :
    c • x ∈ coneCore F := by
  intro v
  obtain ⟨ε, hε, z, hz⟩ := hx ((c : ℝ)⁻¹ • v)
  refine ⟨ε, hε, c • z, ?_⟩
  rw [← coe_smul_toSpan c z, hz, smul_add, coe_smul_toSpan c x, smul_comm (c : ℝ) ε,
    smul_inv_smul₀ hc.ne']

/-- In a non-trivial proper cancellative linear cone `F`, `0` does not belong to `coneCore F`. -/
theorem zero_notMem_coneCore {F : Type*} [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F]
    [Module (Nonneg ℝ) F] [Nontrivial F] :
    (0 : F) ∉ coneCore F := by
  intro h0
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  obtain ⟨ε, hε, z, hz⟩ := h0 (-toSpan ℝ u)
  rw [map_zero, zero_add, smul_neg, smul_toSpan_of_nonneg hε.le] at hz
  let c : Nonneg ℝ := ⟨ε, hε.le⟩
  have hzero : toSpan ℝ (c • u) = 0 :=
    eq_zero_of_mem_range_toSpan_of_neg_mem ⟨c • u, rfl⟩ ⟨z, hz⟩
  have hcu : c • u = 0 := toSpan_eq_zero_iff.mp hzero
  have hc_ne : c ≠ 0 := fun h ↦ hε.ne' (congrArg Subtype.val h)
  exact hu (by rw [← inv_smul_smul₀ hc_ne u, hcu, smul_zero])

/-- For a generating pointed cone `C : PointedCone ℝ V` (`(C : Set V) - (C : Set V) = Set.univ`),
membership in `coneCore C` coincides with absorbing every ambient vector `w : V` into `C`. -/
theorem mem_coneCore_pointedCone_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) (hgen : (C : Set V) - (C : Set V) = Set.univ) (x : C) :
    x ∈ coneCore C ↔ ∀ w : V, ∃ ε : ℝ, 0 < ε ∧ (x : V) + ε • w ∈ C := by
  let e := subconeSpanLinearEquiv C hgen
  constructor
  · intro hx w
    obtain ⟨ε, hε, z, hz⟩ := hx (e.symm w)
    have heq : (z : V) = (x : V) + ε • w := by simpa [e, map_add, map_smul] using congrArg e hz
    exact ⟨ε, hε, heq ▸ z.2⟩
  · intro hx v
    obtain ⟨ε, hε, hmem⟩ := hx (e v)
    refine ⟨ε, hε, ⟨(x : V) + ε • e v, hmem⟩, e.injective ?_⟩
    simp [e, map_add, map_smul]
end ConeCore

/-! ### Example 3.2(i): The `p`-Hyperbolic Norm on `ℝ × ℝⁿ` -/

section MinkowskiPCone
/-- The forward `p`-cone `{(x₀, x) ∈ ℝ × ℝⁿ : ‖x‖_p ≤ x₀}` in `ℝ × PiLp p (Fin n → ℝ)` for
`1 ≤ p`. -/
noncomputable def minkowskiPCone (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    PointedCone ℝ (ℝ × PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) where
  carrier := {x | ‖x.2‖ ≤ x.1}
  zero_mem' := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    simp
  add_mem' {x y} hx hy := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    exact (norm_add_le x.2 y.2).trans (add_le_add hx hy)
  smul_mem' c {x} hx := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    change ‖(c : ℝ) • x.2‖ ≤ (c : ℝ) * x.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left hx c.2

theorem minkowskiPCone_def (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    (minkowskiPCone p hp n : Set (ℝ × PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ))) =
      {x | ‖x.2‖ ≤ x.1} := by rfl

@[simp, grind =]
theorem mem_minkowskiPCone {p : ℝ} {hp : 1 ≤ p} {n : ℕ}
    {x : ℝ × PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)} :
    x ∈ minkowskiPCone p hp n ↔ ‖x.2‖ ≤ x.1 := by rfl

/-- Every element `(x₀, x)` of `minkowskiPCone p hp n` has `0 ≤ x₀`. -/
theorem fst_nonneg_of_mem_minkowskiPCone {p : ℝ} {hp : 1 ≤ p} {n : ℕ}
    {x : ℝ × PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)} (hx : x ∈ minkowskiPCone p hp n) :
    0 ≤ x.1 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  exact (norm_nonneg x.2).trans hx

/-- `minkowskiPCone p hp n` is proper (`IsZeroSumFree`). -/
theorem isZeroSumFree_minkowskiPCone (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    IsZeroSumFree (minkowskiPCone p hp n) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [PointedCone.isZeroSumFree_iff]
  intro x hx hnx
  have hx1_nn : 0 ≤ x.1 := (norm_nonneg x.2).trans hx
  have hnx' : 0 ≤ -x.1 := (norm_nonneg (-x.2)).trans hnx
  have hx1_np : x.1 ≤ 0 := by linarith
  have hx1 : x.1 = 0 := le_antisymm hx1_np hx1_nn
  exact Prod.ext hx1 (norm_le_zero_iff.mp (hx.trans_eq hx1))

/-- `minkowskiPCone p hp n` is generating (`C - C = Set.univ`). -/
theorem minkowskiPCone_sub_eq_univ (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    (minkowskiPCone p hp n : Set (ℝ × PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ))) -
      (minkowskiPCone p hp n : Set (ℝ × PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ))) =
        Set.univ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  ext z
  simp only [Set.mem_sub, SetLike.mem_coe, mem_minkowskiPCone, Set.mem_univ, iff_true]
  let M : ℝ := |z.1| + ‖z.2‖
  refine ⟨(z.1 + M, z.2), ?_, (M, 0), ?_, ?_⟩
  · dsimp [M]; linarith [neg_abs_le z.1]
  · simp only [norm_zero]; exact add_nonneg (abs_nonneg z.1) (norm_nonneg z.2)
  · ext <;> simp [M]

/-- Canonical `ℝ`-linear equivalence identifying the Grothendieck span of `minkowskiPCone p hp n`
with `ℝ × PiLp (ENNReal.ofReal p) (Fin n → ℝ)`. -/
noncomputable def minkowskiPConeSpanLinearEquiv (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    Algebra.GrothendieckAddGroup (minkowskiPCone p hp n) ≃ₗ[ℝ]
      ℝ × PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) :=
  subconeSpanLinearEquiv (minkowskiPCone p hp n) (minkowskiPCone_sub_eq_univ p hp n)

@[simp]
theorem minkowskiPConeSpanLinearEquiv_toSpan {p : ℝ} {hp : 1 ≤ p} {n : ℕ}
    (x : minkowskiPCone p hp n) :
    minkowskiPConeSpanLinearEquiv p hp n (toSpan ℝ x) = x.1 :=
  subconeSpanLinearEquiv_toSpan _ _ x

private lemma sum_abs_rpow_eq_norm_rpow {p : ℝ} (hp : 1 ≤ p) {ι : Type*} [Fintype ι]
    (v : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ)) :
    ∑ j : ι, |v j| ^ p = ‖v‖ ^ p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hp_toReal_pos : 0 < (ENNReal.ofReal p).toReal := by rw [htoReal]; exact hp_pos
  have hnorm := PiLp.norm_eq_sum hp_toReal_pos v
  rw [htoReal] at hnorm
  have hsum_nn : 0 ≤ ∑ j : ι, ‖v j‖ ^ p :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [hnorm, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]

private lemma sub_sum_abs_rpow_nonneg {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (x : minkowskiPCone p hp n) :
    0 ≤ |x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hx1_nn : 0 ≤ x.1.1 := fst_nonneg_of_mem_minkowskiPCone x.2
  rw [sum_abs_rpow_eq_norm_rpow hp, abs_of_nonneg hx1_nn, sub_nonneg]
  exact Real.rpow_le_rpow (norm_nonneg _) x.2 hp_pos.le

private lemma option_vec_norm_eq {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x : minkowskiPCone p hp n) :
    let a₀ := (|x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p) ^ (1 / p)
    ‖(WithLp.toLp (ENNReal.ofReal p) fun o : Option (Fin n) ↦ Option.elim o a₀ x.1.2 :
        PiLp (ENNReal.ofReal p) (fun _ : Option (Fin n) ↦ ℝ))‖ = x.1.1 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hx1_nn : 0 ≤ x.1.1 := fst_nonneg_of_mem_minkowskiPCone x.2
  let Dx : ℝ := |x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p
  have hDx : 0 ≤ Dx := sub_sum_abs_rpow_nonneg hp x
  let a₀ : ℝ := Dx ^ (1 / p)
  have ha₀ : 0 ≤ a₀ := Real.rpow_nonneg hDx _
  have ha₀_p : a₀ ^ p = Dx := by
    rw [← Real.rpow_mul hDx, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  let u : PiLp (ENNReal.ofReal p) (fun _ : Option (Fin n) ↦ ℝ) :=
    WithLp.toLp _ fun o ↦ Option.elim o a₀ x.1.2
  have hu_p : ‖u‖ ^ p = x.1.1 ^ p := by
    rw [← sum_abs_rpow_eq_norm_rpow hp u, Fintype.sum_option]
    simp only [u, Option.elim_none, Option.elim_some, abs_of_nonneg ha₀, ha₀_p, Dx,
      abs_of_nonneg hx1_nn, sub_add_cancel]
  calc
    ‖u‖ = (‖u‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = x.1.1 := by
      rw [hu_p, ← Real.rpow_mul hx1_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- The `p`-hyperbolic norm `((|x₀|^p - ∑ j, |xⱼ|^p) ^ (1 / p))` on `minkowskiPCone p hp n` for
`1 ≤ p`. -/
noncomputable def minkowskiPHyperbolicNorm (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    HyperbolicNorm (minkowskiPCone p hp n) where
  toFun x := ENNReal.ofReal ((|x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p) ^ (1 / p))
  le_add' x y := by
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have h1p_nn : 0 ≤ 1 / p := (one_div_pos.mpr hp_pos).le
    let a₀ : ℝ := (|x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p) ^ (1 / p)
    let b₀ : ℝ := (|y.1.1| ^ p - ∑ j : Fin n, |y.1.2 j| ^ p) ^ (1 / p)
    have ha₀ : 0 ≤ a₀ := Real.rpow_nonneg (sub_sum_abs_rpow_nonneg hp x) _
    have hb₀ : 0 ≤ b₀ := Real.rpow_nonneg (sub_sum_abs_rpow_nonneg hp y) _
    let u : PiLp (ENNReal.ofReal p) (fun _ : Option (Fin n) ↦ ℝ) :=
      WithLp.toLp _ fun o ↦ Option.elim o a₀ x.1.2
    let v : PiLp (ENNReal.ofReal p) (fun _ : Option (Fin n) ↦ ℝ) :=
      WithLp.toLp _ fun o ↦ Option.elim o b₀ y.1.2
    have huv_le : ‖u + v‖ ≤ x.1.1 + y.1.1 :=
      (norm_add_le u v).trans_eq (congrArg₂ (· + ·) (option_vec_norm_eq hp x)
        (option_vec_norm_eq hp y))
    have huv_p : (a₀ + b₀) ^ p + ∑ j : Fin n, |x.1.2 j + y.1.2 j| ^ p ≤ |x.1.1 + y.1.1| ^ p := by
      have hxy1_nn : 0 ≤ x.1.1 + y.1.1 :=
        add_nonneg (fst_nonneg_of_mem_minkowskiPCone x.2) (fst_nonneg_of_mem_minkowskiPCone y.2)
      calc
        (a₀ + b₀) ^ p + ∑ j : Fin n, |x.1.2 j + y.1.2 j| ^ p
          = ∑ o : Option (Fin n), |(u + v) o| ^ p := by
            rw [Fintype.sum_option]; simp [u, v, abs_of_nonneg (add_nonneg ha₀ hb₀)]
        _ = ‖u + v‖ ^ p := sum_abs_rpow_eq_norm_rpow hp (u + v)
        _ ≤ (x.1.1 + y.1.1) ^ p := Real.rpow_le_rpow (norm_nonneg _) huv_le hp_pos.le
        _ = |x.1.1 + y.1.1| ^ p := by rw [abs_of_nonneg hxy1_nn]
    have hsub_le : (a₀ + b₀) ^ p ≤
        |(x + y).1.1| ^ p - ∑ j : Fin n, |(x + y).1.2 j| ^ p := by
      change (a₀ + b₀) ^ p ≤ |x.1.1 + y.1.1| ^ p - ∑ j : Fin n, |x.1.2 j + y.1.2 j| ^ p
      linarith
    have hab_le : a₀ + b₀ ≤ (|(x + y).1.1| ^ p - ∑ j : Fin n, |(x + y).1.2 j| ^ p) ^ (1 / p) := by
      calc
        a₀ + b₀ = ((a₀ + b₀) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (add_nonneg ha₀ hb₀), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg ha₀ hb₀) p) hsub_le h1p_nn
    rw [← ENNReal.ofReal_add ha₀ hb₀]
    exact ENNReal.ofReal_le_ofReal hab_le
  map_smul' c x := by
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hDx : 0 ≤ |x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p := sub_sum_abs_rpow_nonneg hp x
    have hscale : |(c • x).1.1| ^ p - ∑ j : Fin n, |(c • x).1.2 j| ^ p =
        (c : ℝ) ^ p * (|x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p) := by
      change |(c : ℝ) * x.1.1| ^ p - ∑ j : Fin n, |(c : ℝ) * x.1.2 j| ^ p = _
      have hterm1 : |(c : ℝ) * x.1.1| ^ p = (c : ℝ) ^ p * |x.1.1| ^ p := by
        rw [abs_mul, abs_of_nonneg c.2, Real.mul_rpow c.2 (abs_nonneg _)]
      have hterm2 : ∑ j : Fin n, |(c : ℝ) * x.1.2 j| ^ p =
          (c : ℝ) ^ p * ∑ j : Fin n, |x.1.2 j| ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg c.2, Real.mul_rpow c.2 (abs_nonneg _)]
      rw [hterm1, hterm2, mul_sub]
    rw [hscale, Real.mul_rpow (Real.rpow_nonneg c.2 p) hDx,
      ← Real.rpow_mul c.2, mul_one_div_cancel hp_pos.ne', Real.rpow_one, ENNReal.ofReal_mul c.2]

@[simp, grind =]
theorem minkowskiPHyperbolicNorm_apply (p : ℝ) (hp : 1 ≤ p) (n : ℕ)
    (x : minkowskiPCone p hp n) :
    minkowskiPHyperbolicNorm p hp n x =
      ENNReal.ofReal ((|x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p) ^ (1 / p)) := by rfl

/-- `minkowskiPHyperbolicNorm p hp n` is finite-valued on the entire cone
`minkowskiPCone p hp n`. -/
theorem isFinite_minkowskiPHyperbolicNorm (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    (minkowskiPHyperbolicNorm p hp n).IsFinite := by
  intro x; rw [minkowskiPHyperbolicNorm_apply]; exact ENNReal.ofReal_ne_top

@[simp]
theorem realVal_minkowskiPHyperbolicNorm (p : ℝ) (hp : 1 ≤ p) (n : ℕ)
    (x : minkowskiPCone p hp n) :
    (minkowskiPHyperbolicNorm p hp n).realVal x =
      (|x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p) ^ (1 / p) := by
  have hnn : 0 ≤ (|x.1.1| ^ p - ∑ j : Fin n, |x.1.2 j| ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (sub_sum_abs_rpow_nonneg hp x) (1 / p)
  rw [HyperbolicNorm.realVal_def, minkowskiPHyperbolicNorm_apply, ENNReal.toReal_ofReal hnn]

/-- `minkowskiPHyperbolicNorm p hp n` is non-trivial (`0 < N (1, 0) = 1`). -/
theorem isNontrivial_minkowskiPHyperbolicNorm (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    (minkowskiPHyperbolicNorm p hp n).IsNontrivial := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let e₀ : minkowskiPCone p hp n := ⟨(1, 0), by simp⟩
  refine ⟨e₀, ?_⟩
  rw [minkowskiPHyperbolicNorm_apply]
  simp [e₀, Real.zero_rpow hp_pos.ne']
end MinkowskiPCone

/-! ### Example 3.2(ii): The Hyperbolic `L^q`-Norm on `L⁰₊(μ)` (`0 ≠ q < 1`) -/

section LqHyperbolicNorm
/-- The pointed cone `L⁰₊(μ) = {f ∈ X →ₘ[μ] ℝ : 0 ≤ᵐ[μ] f}` of `μ`-almost everywhere nonnegative
measurable real functions. -/
noncomputable def aeNonnegCone {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) : PointedCone ℝ (X →ₘ[μ] ℝ) where
  carrier := {f : X →ₘ[μ] ℝ | (0 : X → ℝ) ≤ᵐ[μ] f}
  zero_mem' := by
    filter_upwards [MeasureTheory.AEEqFun.coeFn_zero (α := X) (β := ℝ) (μ := μ)] with x hx
    simp [hx]
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, MeasureTheory.AEEqFun.coeFn_add f g] with x hfx hgx hadd
    rw [hadd]
    exact add_nonneg hfx hgx
  smul_mem' c {f} hf := by
    filter_upwards [hf, MeasureTheory.AEEqFun.coeFn_smul (c : ℝ) f] with x hfx hsmul
    change 0 ≤ ((c : ℝ) • f) x
    rw [hsmul]
    exact mul_nonneg c.2 hfx

theorem aeNonnegCone_def {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X) :
    (aeNonnegCone μ : Set (X →ₘ[μ] ℝ)) = {f : X →ₘ[μ] ℝ | (0 : X → ℝ) ≤ᵐ[μ] f} := by rfl

@[simp, grind =]
theorem mem_aeNonnegCone {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {f : X →ₘ[μ] ℝ} :
    f ∈ aeNonnegCone μ ↔ (0 : X → ℝ) ≤ᵐ[μ] f := by rfl

/-- `aeNonnegCone μ` is proper (`IsZeroSumFree`). -/
theorem isZeroSumFree_aeNonnegCone {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) :
    IsZeroSumFree (aeNonnegCone μ) := by
  rw [PointedCone.isZeroSumFree_iff]
  intro f hf hnf
  apply MeasureTheory.AEEqFun.ext
  filter_upwards [hf, hnf, MeasureTheory.AEEqFun.coeFn_neg f,
    MeasureTheory.AEEqFun.coeFn_zero (α := X) (β := ℝ) (μ := μ)] with x hfx hnfx hneg hzero
  simp only [Pi.zero_apply] at hfx hnfx
  rw [hneg, Pi.neg_apply] at hnfx
  rw [hzero, Pi.zero_apply]
  linarith

/-- `aeNonnegCone μ` generates the full space `X →ₘ[μ] ℝ` (`L⁰₊(μ) - L⁰₊(μ) = L⁰(μ)`). -/
theorem aeNonnegCone_sub_eq_univ {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) :
    (aeNonnegCone μ : Set (X →ₘ[μ] ℝ)) - (aeNonnegCone μ : Set (X →ₘ[μ] ℝ)) = Set.univ := by
  ext f
  simp only [Set.mem_sub, SetLike.mem_coe, mem_aeNonnegCone, Set.mem_univ, iff_true]
  refine ⟨MeasureTheory.AEEqFun.posPart f, ?_, MeasureTheory.AEEqFun.posPart (-f), ?_, ?_⟩
  · filter_upwards [MeasureTheory.AEEqFun.coeFn_posPart f] with x hx
    rw [hx]; exact le_max_right _ _
  · filter_upwards [MeasureTheory.AEEqFun.coeFn_posPart (-f)] with x hx
    rw [hx]; exact le_max_right _ _
  · apply MeasureTheory.AEEqFun.ext
    filter_upwards [MeasureTheory.AEEqFun.coeFn_sub (MeasureTheory.AEEqFun.posPart f)
      (MeasureTheory.AEEqFun.posPart (-f)),
      MeasureTheory.AEEqFun.coeFn_posPart f, MeasureTheory.AEEqFun.coeFn_posPart (-f),
      MeasureTheory.AEEqFun.coeFn_neg f] with x hsub hp hn hneg
    rw [hsub, Pi.sub_apply, hp, hn, hneg, Pi.neg_apply]
    rcases le_total 0 (f x) with hfx | hfx
    · rw [max_eq_left hfx, max_eq_right (neg_nonpos.mpr hfx), sub_zero]
    · rw [max_eq_right hfx, max_eq_left (neg_nonneg.mpr hfx), zero_sub, neg_neg]

/-- Canonical `ℝ`-linear equivalence identifying the Grothendieck span of `aeNonnegCone μ` with
`X →ₘ[μ] ℝ`. -/
noncomputable def aeNonnegConeSpanLinearEquiv {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) :
    Algebra.GrothendieckAddGroup (aeNonnegCone μ) ≃ₗ[ℝ] (X →ₘ[μ] ℝ) :=
  subconeSpanLinearEquiv (aeNonnegCone μ) (aeNonnegCone_sub_eq_univ μ)

@[simp]
theorem aeNonnegConeSpanLinearEquiv_toSpan {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} (f : aeNonnegCone μ) :
    aeNonnegConeSpanLinearEquiv μ (toSpan ℝ f) = f.1 :=
  subconeSpanLinearEquiv_toSpan _ _ f

private lemma ennreal_mul_rpow_of_pos_ne_top {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (y : ℝ≥0∞) (q : ℝ) : (c * y) ^ q = c ^ q * y ^ q := by
  simp [ENNReal.mul_rpow_eq_ite, hc0, hctop]
private lemma ennreal_rpow_antitone {x y : ℝ≥0∞} (hxy : x ≤ y) {q : ℝ} (hq : q ≤ 0) :
    y ^ q ≤ x ^ q := by
  have h1 : x ^ (-q) ≤ y ^ (-q) := ENNReal.rpow_le_rpow hxy (neg_nonneg.mpr hq)
  simpa [← ENNReal.rpow_neg] using ENNReal.inv_le_inv.mpr h1
private lemma ennreal_lintegral_rpow_mono {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {q : ℝ} (hq0 : q ≠ 0) {F G : X → ℝ≥0∞}
    (hFG : ∀ x, F x ≤ G x) :
    (∫⁻ x, F x ^ q ∂μ) ^ (1 / q) ≤ (∫⁻ x, G x ^ q ∂μ) ^ (1 / q) := by
  rcases hq0.lt_or_gt with hq_neg | hq_pos
  · exact ennreal_rpow_antitone
      (MeasureTheory.lintegral_mono fun x ↦ ennreal_rpow_antitone (hFG x) hq_neg.le)
      (one_div_neg.mpr hq_neg).le
  · exact ENNReal.rpow_le_rpow
      (MeasureTheory.lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hFG x) hq_pos.le)
      (one_div_pos.mpr hq_pos).le
private lemma ennreal_concave_rpow_of_pos_lt_one {t s : ℝ≥0∞} (hts : t + s = 1)
    {q : ℝ} (hq_pos : 0 < q) (hq1 : q < 1) (u v : ℝ≥0∞) :
    t * u ^ q + s * v ^ q ≤ (t * u + s * v) ^ q := by
  have hp1 : 1 ≤ 1 / q := (one_le_div hq_pos).mpr hq1.le
  have hconv := ENNReal.rpow_arith_mean_le_arith_mean2_rpow t s (u ^ q) (v ^ q) hts hp1
  have hu : (u ^ q) ^ (1 / q) = u := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  have hv : (v ^ q) ^ (1 / q) = v := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  rw [hu, hv] at hconv
  calc
    t * u ^ q + s * v ^ q = ((t * u ^ q + s * v ^ q) ^ (1 / q)) ^ q := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    _ ≤ (t * u + s * v) ^ q := ENNReal.rpow_le_rpow hconv hq_pos.le

private lemma ennreal_convex_rpow_of_neg {t s : ℝ≥0} (ht0 : t ≠ 0) (hs0 : s ≠ 0)
    (hts : t + s = 1) {q : ℝ} (hq_neg : q < 0) (u v : ℝ≥0∞) :
    ((t : ℝ≥0∞) * u + (s : ℝ≥0∞) * v) ^ q ≤ (t : ℝ≥0∞) * u ^ q + (s : ℝ≥0∞) * v ^ q := by
  have ht_coe0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ht0
  have hs_coe0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hs0
  by_cases hu0 : u = 0
  · rw [hu0, ENNReal.zero_rpow_of_neg hq_neg, ENNReal.mul_top ht_coe0, top_add]; exact le_top
  by_cases hv0 : v = 0
  · rw [hv0, ENNReal.zero_rpow_of_neg hq_neg, ENNReal.mul_top hs_coe0, add_top]; exact le_top
  by_cases hutop : u = ⊤
  · rw [hutop, ENNReal.mul_top ht_coe0, top_add, ENNReal.top_rpow_of_neg hq_neg]; exact zero_le
  by_cases hvtop : v = ⊤
  · rw [hvtop, ENNReal.mul_top hs_coe0, add_top, ENNReal.top_rpow_of_neg hq_neg]; exact zero_le
  have hamgm1 := ENNReal.geom_mean_le_arith_mean2_weighted t s u v hts
  have hamgm2 := ENNReal.geom_mean_le_arith_mean2_weighted t s (u ^ q) (v ^ q) hts
  have hut_ne_top : u ^ (t : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hu0 hutop
  have hvs_ne_top : v ^ (s : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hv0 hvtop
  calc
    ((t : ℝ≥0∞) * u + (s : ℝ≥0∞) * v) ^ q ≤ (u ^ (t : ℝ) * v ^ (s : ℝ)) ^ q :=
      ennreal_rpow_antitone hamgm1 hq_neg.le
    _ = (u ^ (t : ℝ)) ^ q * (v ^ (s : ℝ)) ^ q := ENNReal.mul_rpow_of_ne_top hut_ne_top hvs_ne_top q
    _ = (u ^ q) ^ (t : ℝ) * (v ^ q) ^ (s : ℝ) := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (t : ℝ) q, mul_comm (s : ℝ) q,
        ENNReal.rpow_mul, ENNReal.rpow_mul]
    _ ≤ (t : ℝ≥0∞) * u ^ q + (s : ℝ≥0∞) * v ^ q := hamgm2

private lemma ennreal_weight_algebra {A B : ℝ≥0∞} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hAtop : A ≠ ⊤) (hBtop : B ≠ ⊤) (q : ℝ) :
    (A / (A + B)) * (A / (A + B))⁻¹ ^ q * A ^ q +
      (B / (A + B)) * (B / (A + B))⁻¹ ^ q * B ^ q = (A + B) ^ q := by
  have hAB0 : A + B ≠ 0 := by simp [hA0]
  have hABtop : A + B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hAtop, hBtop⟩
  have ht0 : A / (A + B) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hA0, hABtop⟩
  have httop : A / (A + B) ≠ ⊤ := ENNReal.div_ne_top hAtop hAB0
  have hs0 : B / (A + B) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hB0, hABtop⟩
  have hstop : B / (A + B) ≠ ⊤ := ENNReal.div_ne_top hBtop hAB0
  have hterm : ∀ {X : ℝ≥0∞}, X ≠ 0 → X ≠ ⊤ → X / (A + B) ≠ 0 → X / (A + B) ≠ ⊤ →
      (X / (A + B)) * (X / (A + B))⁻¹ ^ q * X ^ q = X * (A + B) ^ (q - 1) := by
    intro X hX0 hXtop hw0 hwtop
    calc
      (X / (A + B)) * (X / (A + B))⁻¹ ^ q * X ^ q
        = (X / (A + B)) ^ (1 : ℝ) * (X / (A + B)) ^ (-q) * X ^ q := by
          rw [ENNReal.rpow_one, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
      _ = (X / (A + B)) ^ (1 - q) * X ^ q := by
          rw [← ENNReal.rpow_add 1 (-q) hw0 hwtop, sub_eq_add_neg]
      _ = X ^ (1 - q) * ((A + B)⁻¹) ^ (1 - q) * X ^ q := by
          change (X * (A + B)⁻¹) ^ (1 - q) * X ^ q = _
          rw [ennreal_mul_rpow_of_pos_ne_top hX0 hXtop]
      _ = (X ^ (1 - q) * X ^ q) * ((A + B)⁻¹) ^ (1 - q) := by ring
      _ = X ^ ((1 - q) + q) * (A + B) ^ (q - 1) := by
          rw [← ENNReal.rpow_add (1 - q) q hX0 hXtop, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub]
      _ = X * (A + B) ^ (q - 1) := by simp
  rw [hterm hA0 hAtop ht0 httop, hterm hB0 hBtop hs0 hstop, ← add_mul]
  nth_rw 1 [← ENNReal.rpow_one (A + B)]
  rw [← ENNReal.rpow_add 1 (q - 1) hAB0 hABtop, add_sub_cancel]

private lemma ennreal_lintegral_rpow_add_ge {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q < 1)
    {F G : X → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x, F x ^ q ∂μ) ^ (1 / q) + (∫⁻ x, G x ^ q ∂μ) ^ (1 / q) ≤
      (∫⁻ x, (F x + G x) ^ q ∂μ) ^ (1 / q) := by
  set A : ℝ≥0∞ := (∫⁻ x, F x ^ q ∂μ) ^ (1 / q) with hA_def
  set B : ℝ≥0∞ := (∫⁻ x, G x ^ q ∂μ) ^ (1 / q) with hB_def
  have hA_le : A ≤ (∫⁻ x, (F x + G x) ^ q ∂μ) ^ (1 / q) :=
    ennreal_lintegral_rpow_mono μ hq0 fun x ↦ le_self_add
  have hB_le : B ≤ (∫⁻ x, (F x + G x) ^ q ∂μ) ^ (1 / q) :=
    ennreal_lintegral_rpow_mono μ hq0 fun x ↦ le_add_self
  by_cases hA0 : A = 0
  · rw [hA0, zero_add]; exact hB_le
  by_cases hB0 : B = 0
  · rw [hB0, add_zero]; exact hA_le
  by_cases hAtop : A = ⊤
  · rw [hAtop] at hA_le; rw [top_unique hA_le]; exact le_top
  by_cases hBtop : B = ⊤
  · rw [hBtop] at hB_le; rw [top_unique hB_le]; exact le_top
  have hAB0 : A + B ≠ 0 := by simp [hA0]
  have hABtop : A + B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hAtop, hBtop⟩
  have hAq : ∫⁻ x, F x ^ q ∂μ = A ^ q := by
    rw [hA_def, ← ENNReal.rpow_mul, one_div_mul_cancel hq0, ENNReal.rpow_one]
  have hBq : ∫⁻ x, G x ^ q ∂μ = B ^ q := by
    rw [hB_def, ← ENNReal.rpow_mul, one_div_mul_cancel hq0, ENNReal.rpow_one]
  let t : ℝ≥0∞ := A / (A + B)
  let s : ℝ≥0∞ := B / (A + B)
  have ht0 : t ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hA0, hABtop⟩
  have httop : t ≠ ⊤ := ENNReal.div_ne_top hAtop hAB0
  have hs0 : s ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hB0, hABtop⟩
  have hstop : s ≠ ⊤ := ENNReal.div_ne_top hBtop hAB0
  have hts : t + s = 1 := by
    dsimp [t, s]; rw [← ENNReal.add_div, ENNReal.div_self hAB0 hABtop]
  have hsplit : ∀ x, F x + G x = t * (t⁻¹ * F x) + s * (s⁻¹ * G x) := fun x ↦ by
    rw [← mul_assoc, ENNReal.mul_inv_cancel ht0 httop, one_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel hs0 hstop, one_mul]
  have htin0 : t⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr httop
  have htintop : t⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ht0
  have hsin0 : s⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hstop
  have hsintop : s⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hs0
  rcases hq0.lt_or_gt with hq_neg | hq_pos
  · let t_nn : ℝ≥0 := t.toNNReal
    let s_nn : ℝ≥0 := s.toNNReal
    have ht_coe : (t_nn : ℝ≥0∞) = t := ENNReal.coe_toNNReal httop
    have hs_coe : (s_nn : ℝ≥0∞) = s := ENNReal.coe_toNNReal hstop
    have htnn0 : t_nn ≠ 0 := fun h ↦ ht0 (by rw [← ht_coe, h, ENNReal.coe_zero])
    have hsnn0 : s_nn ≠ 0 := fun h ↦ hs0 (by rw [← hs_coe, h, ENNReal.coe_zero])
    have hts_nn : t_nn + s_nn = 1 :=
      ENNReal.coe_inj.mp (by rw [ENNReal.coe_add, ht_coe, hs_coe, hts, ENNReal.coe_one])
    have hpt : ∀ x, (F x + G x) ^ q ≤ t * t⁻¹ ^ q * F x ^ q + s * s⁻¹ ^ q * G x ^ q := fun x ↦ by
      rw [hsplit x, ← ht_coe, ← hs_coe]
      refine (ennreal_convex_rpow_of_neg htnn0 hsnn0 hts_nn hq_neg _ _).trans_eq ?_
      rw [ht_coe, hs_coe, ennreal_mul_rpow_of_pos_ne_top htin0 htintop,
        ennreal_mul_rpow_of_pos_ne_top hsin0 hsintop, mul_assoc, mul_assoc]
    have hint : ∫⁻ x, (F x + G x) ^ q ∂μ ≤ (A + B) ^ q := by
      calc
        ∫⁻ x, (F x + G x) ^ q ∂μ
          ≤ ∫⁻ x, t * t⁻¹ ^ q * F x ^ q + s * s⁻¹ ^ q * G x ^ q ∂μ :=
            MeasureTheory.lintegral_mono hpt
        _ = t * t⁻¹ ^ q * (∫⁻ x, F x ^ q ∂μ) + s * s⁻¹ ^ q * (∫⁻ x, G x ^ q ∂μ) := by
            rw [MeasureTheory.lintegral_add_left (by fun_prop),
              MeasureTheory.lintegral_const_mul _ (by fun_prop),
              MeasureTheory.lintegral_const_mul _ (by fun_prop)]
        _ = (A + B) ^ q := by rw [hAq, hBq]; exact ennreal_weight_algebra hA0 hB0 hAtop hBtop q
    calc
      A + B = ((A + B) ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0, ENNReal.rpow_one]
      _ ≤ (∫⁻ x, (F x + G x) ^ q ∂μ) ^ (1 / q) :=
        ennreal_rpow_antitone hint (one_div_neg.mpr hq_neg).le
  · have hpt : ∀ x, t * t⁻¹ ^ q * F x ^ q + s * s⁻¹ ^ q * G x ^ q ≤ (F x + G x) ^ q := fun x ↦ by
      rw [hsplit x]
      calc
        t * t⁻¹ ^ q * F x ^ q + s * s⁻¹ ^ q * G x ^ q
          = t * (t⁻¹ * F x) ^ q + s * (s⁻¹ * G x) ^ q := by
            rw [ennreal_mul_rpow_of_pos_ne_top htin0 htintop,
              ennreal_mul_rpow_of_pos_ne_top hsin0 hsintop, mul_assoc, mul_assoc]
        _ ≤ (t * (t⁻¹ * F x) + s * (s⁻¹ * G x)) ^ q :=
            ennreal_concave_rpow_of_pos_lt_one hts hq_pos hq1 _ _
    have hint : (A + B) ^ q ≤ ∫⁻ x, (F x + G x) ^ q ∂μ := by
      calc
        (A + B) ^ q = t * t⁻¹ ^ q * (∫⁻ x, F x ^ q ∂μ) + s * s⁻¹ ^ q * (∫⁻ x, G x ^ q ∂μ) := by
            rw [hAq, hBq, ennreal_weight_algebra hA0 hB0 hAtop hBtop q]
        _ = ∫⁻ x, t * t⁻¹ ^ q * F x ^ q + s * s⁻¹ ^ q * G x ^ q ∂μ := by
            rw [MeasureTheory.lintegral_add_left (by fun_prop),
              MeasureTheory.lintegral_const_mul _ (by fun_prop),
              MeasureTheory.lintegral_const_mul _ (by fun_prop)]
        _ ≤ ∫⁻ x, (F x + G x) ^ q ∂μ := MeasureTheory.lintegral_mono hpt
    calc
      A + B = ((A + B) ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0, ENNReal.rpow_one]
      _ ≤ (∫⁻ x, (F x + G x) ^ q ∂μ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (one_div_pos.mpr hq_pos).le

private lemma lqHyperbolicNorm_le_add_aux {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q < 1)
    (f g : aeNonnegCone μ) :
    (∫⁻ x, ENNReal.ofReal |f.1 x| ^ q ∂μ) ^ (1 / q) +
      (∫⁻ x, ENNReal.ofReal |g.1 x| ^ q ∂μ) ^ (1 / q) ≤
        (∫⁻ x, ENNReal.ofReal |(f + g).1 x| ^ q ∂μ) ^ (1 / q) := by
  let F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f.1 x|
  let G : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |g.1 x|
  have hF : Measurable F := by fun_prop
  have hG : Measurable G := by fun_prop
  have hae : (fun x ↦ ENNReal.ofReal |(f + g).1 x| ^ q) =ᵐ[μ] fun x ↦ (F x + G x) ^ q := by
    filter_upwards [f.2, g.2, MeasureTheory.AEEqFun.coeFn_add f.1 g.1] with x hfx hgx hadd
    dsimp [F, G]
    change ENNReal.ofReal |(f.1 + g.1) x| ^ q = _
    simp only [Pi.zero_apply] at hfx hgx
    rw [hadd, Pi.add_apply, abs_of_nonneg (add_nonneg hfx hgx), abs_of_nonneg hfx,
      abs_of_nonneg hgx, ENNReal.ofReal_add hfx hgx]
  rw [MeasureTheory.lintegral_congr_ae hae]
  exact ennreal_lintegral_rpow_add_ge μ hq0 hq1 hF hG

private lemma lqHyperbolicNorm_smul_pos_aux {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {q : ℝ} (hq0 : q ≠ 0) {c : Nonneg ℝ} (hc0 : (c : ℝ) ≠ 0)
    (f : aeNonnegCone μ) :
    (∫⁻ x, ENNReal.ofReal |(c • f).1 x| ^ q ∂μ) ^ (1 / q) =
      ENNReal.ofReal (c : ℝ) * (∫⁻ x, ENNReal.ofReal |f.1 x| ^ q ∂μ) ^ (1 / q) := by
  have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.2 hc0.symm
  have hc_enn0 : ENNReal.ofReal (c : ℝ) ≠ 0 := by simp [hc_pos]
  have hc_enntop : ENNReal.ofReal (c : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_q0 : ENNReal.ofReal (c : ℝ) ^ q ≠ 0 := fun h ↦ by
    rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hc_enn0 h1
    · exact hc_enntop h1
  have hc_qtop : ENNReal.ofReal (c : ℝ) ^ q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hc_enn0 hc_enntop
  have hae : (fun x ↦ ENNReal.ofReal |(c • f).1 x| ^ q) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (c : ℝ) ^ q * ENNReal.ofReal |f.1 x| ^ q := by
    filter_upwards [MeasureTheory.AEEqFun.coeFn_smul (c : ℝ) f.1] with x hsmul
    change ENNReal.ofReal |((c : ℝ) • f.1) x| ^ q = _
    rw [hsmul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg c.2, ENNReal.ofReal_mul c.2,
      ennreal_mul_rpow_of_pos_ne_top hc_enn0 hc_enntop]
  rw [MeasureTheory.lintegral_congr_ae hae, MeasureTheory.lintegral_const_mul _ (by fun_prop),
    ennreal_mul_rpow_of_pos_ne_top hc_q0 hc_qtop,
    ← ENNReal.rpow_mul, mul_one_div_cancel hq0, ENNReal.rpow_one]

/-- The hyperbolic `L^q`-norm `(∫⁻ x, |f x|^q ∂μ) ^ (1 / q)` on `aeNonnegCone μ` for `0 ≠ q < 1`
on any non-zero measure space `[NeZero μ]`. -/
noncomputable def lqHyperbolicNorm {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [NeZero μ] (q : ℝ) (hq0 : q ≠ 0) (hq1 : q < 1) :
    HyperbolicNorm (aeNonnegCone μ) where
  toFun f := (∫⁻ x, ENNReal.ofReal |f.1 x| ^ q ∂μ) ^ (1 / q)
  le_add' := lqHyperbolicNorm_le_add_aux μ hq0 hq1
  map_smul' c f := by
    by_cases hc0 : (c : ℝ) = 0
    · have hc_eq : c = 0 := Subtype.ext hc0
      rw [hc_eq, zero_smul (Nonneg ℝ), Nonneg.coe_zero, ENNReal.ofReal_zero, zero_mul]
      have hae0 : (fun x ↦ ENNReal.ofReal |(0 : aeNonnegCone μ).1 x| ^ q) =ᵐ[μ]
          fun _ ↦ (0 : ℝ≥0∞) ^ q := by
        filter_upwards [MeasureTheory.AEEqFun.coeFn_zero (α := X) (β := ℝ) (μ := μ)] with x hx
        change ENNReal.ofReal |(0 : X →ₘ[μ] ℝ) x| ^ q = (0 : ℝ≥0∞) ^ q
        rw [hx, Pi.zero_apply, abs_zero, ENNReal.ofReal_zero]
      rw [MeasureTheory.lintegral_congr_ae hae0, MeasureTheory.lintegral_const]
      rcases hq0.lt_or_gt with hq_neg | hq_pos
      · have huniv : μ Set.univ ≠ 0 := MeasureTheory.Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)
        rw [ENNReal.zero_rpow_of_neg hq_neg, ENNReal.top_mul huniv,
          ENNReal.top_rpow_of_neg (one_div_neg.mpr hq_neg)]
      · rw [ENNReal.zero_rpow_of_pos hq_pos, zero_mul,
          ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)]
    · exact lqHyperbolicNorm_smul_pos_aux μ hq0 hc0 f

@[simp, grind =]
theorem lqHyperbolicNorm_apply {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [NeZero μ] (q : ℝ) (hq0 : q ≠ 0) (hq1 : q < 1)
    (f : aeNonnegCone μ) :
    lqHyperbolicNorm μ q hq0 hq1 f =
      (∫⁻ x, ENNReal.ofReal |f.1 x| ^ q ∂μ) ^ (1 / q) := by rfl

/-- The hyperbolic `L^q`-norm `(∫⁻ x, |f x|^q ∂μ) ^ (1 / q)` on `aeNonnegCone μ` for `0 < q < 1`,
valid on any measure space without requiring `[NeZero μ]`. -/
noncomputable def lqPosHyperbolicNorm {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HyperbolicNorm (aeNonnegCone μ) where
  toFun f := (∫⁻ x, ENNReal.ofReal |f.1 x| ^ q ∂μ) ^ (1 / q)
  le_add' := lqHyperbolicNorm_le_add_aux μ hq0.ne' hq1
  map_smul' c f := by
    by_cases hc0 : (c : ℝ) = 0
    · have hc_eq : c = 0 := Subtype.ext hc0
      rw [hc_eq, zero_smul (Nonneg ℝ), Nonneg.coe_zero, ENNReal.ofReal_zero, zero_mul]
      have hae0 : (fun x ↦ ENNReal.ofReal |(0 : aeNonnegCone μ).1 x| ^ q) =ᵐ[μ]
          fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [MeasureTheory.AEEqFun.coeFn_zero (α := X) (β := ℝ) (μ := μ)] with x hx
        change ENNReal.ofReal |(0 : X →ₘ[μ] ℝ) x| ^ q = 0
        rw [hx, Pi.zero_apply, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq0]
      rw [MeasureTheory.lintegral_congr_ae hae0, MeasureTheory.lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]
    · exact lqHyperbolicNorm_smul_pos_aux μ hq0.ne' hc0 f

@[simp, grind =]
theorem lqPosHyperbolicNorm_apply {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (f : aeNonnegCone μ) :
    lqPosHyperbolicNorm μ q hq0 hq1 f =
      (∫⁻ x, ENNReal.ofReal |f.1 x| ^ q ∂μ) ^ (1 / q) := by rfl

/-- On any non-zero measure space `[NeZero μ]`, `lqPosHyperbolicNorm` agrees with
`lqHyperbolicNorm`. -/
theorem lqPosHyperbolicNorm_eq_lqHyperbolicNorm {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) [NeZero μ] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    lqPosHyperbolicNorm μ q hq0 hq1 = lqHyperbolicNorm μ q hq0.ne' hq1 := by
  ext f; rfl
end LqHyperbolicNorm

/-! ### Minkowski Spacetime Verification (`p = 2` Benchmark) -/

section MinkowskiBenchmark
private lemma realVal_sq_minkowskiPHyperbolicNorm_two (n : ℕ)
    (x : minkowskiPCone 2 one_le_two n) :
    (minkowskiPHyperbolicNorm 2 one_le_two n).realVal x ^ 2 =
      x.1.1 ^ 2 - ∑ j : Fin n, (x.1.2 j) ^ 2 := by
  rw [realVal_minkowskiPHyperbolicNorm]
  have hnn : 0 ≤ |x.1.1| ^ (2 : ℝ) - ∑ j : Fin n, |x.1.2 j| ^ (2 : ℝ) :=
    sub_sum_abs_rpow_nonneg one_le_two x
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num

/-- For `p = 2`, the Minkowski hyperbolic norm `minkowskiPHyperbolicNorm 2 one_le_two n` is
positively polarizable on `ℝ × ℝⁿ` for every spatial dimension `n`. -/
theorem isPositivelyPolarizable_minkowskiPHyperbolicNorm_two (n : ℕ) :
    (minkowskiPHyperbolicNorm 2 one_le_two n).IsPositivelyPolarizable := by
  rw [(minkowskiPHyperbolicNorm 2 one_le_two n).isPositivelyPolarizable_iff_realVal
    (isFinite_minkowskiPHyperbolicNorm 2 one_le_two n)]
  intro v w
  rw [realVal_sq_minkowskiPHyperbolicNorm_two, realVal_sq_minkowskiPHyperbolicNorm_two,
    realVal_sq_minkowskiPHyperbolicNorm_two, realVal_sq_minkowskiPHyperbolicNorm_two]
  have h1 : (v + (2 : Nonneg ℝ) • w).1.1 = v.1.1 + 2 * w.1.1 := rfl
  have h2 : (v + w).1.1 = v.1.1 + w.1.1 := rfl
  have hsum : ∑ j : Fin n, ((v + (2 : Nonneg ℝ) • w).1.2 j) ^ 2 + ∑ j : Fin n, (v.1.2 j) ^ 2 =
      2 * ∑ j : Fin n, ((v + w).1.2 j) ^ 2 + 2 * ∑ j : Fin n, (w.1.2 j) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (v.1.2 j + 2 * w.1.2 j) ^ 2 + (v.1.2 j) ^ 2 =
      2 * (v.1.2 j + w.1.2 j) ^ 2 + 2 * (w.1.2 j) ^ 2
    ring
  rw [h1, h2]
  linarith

/-- For `p = 2`, the Minkowski hyperbolic norm `minkowskiPHyperbolicNorm 2 one_le_two n` is
strictly hyperbolic on `ℝ × ℝⁿ` for every spatial dimension `n`. -/
theorem isStrictlyHyperbolic_minkowskiPHyperbolicNorm_two (n : ℕ) :
    (minkowskiPHyperbolicNorm 2 one_le_two n).IsStrictlyHyperbolic := by
  let N := minkowskiPHyperbolicNorm 2 one_le_two n
  have hFin := isFinite_minkowskiPHyperbolicNorm 2 one_le_two n
  rw [HyperbolicNorm.isStrictlyHyperbolic_iff_or_eq_zero]
  intro u v huv
  by_cases hv0 : v = 0
  · exact Or.inl hv0
  right
  have hv1_pos : 0 < v.1.1 := by
    have hv1_nn : 0 ≤ v.1.1 := fst_nonneg_of_mem_minkowskiPCone v.2
    refine lt_of_le_of_ne hv1_nn fun h0 ↦ hv0 (Subtype.ext ?_)
    have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr one_le_two⟩
    exact Prod.ext h0.symm (norm_le_zero_iff.mp (v.2.trans_eq h0.symm))
  have hu1_nn : 0 ≤ u.1.1 := fst_nonneg_of_mem_minkowskiPCone u.2
  have hreal_eq : N.realVal (u + v) = N.realVal u + N.realVal v :=
    (N.realVal_add_eq_iff hFin).mpr huv
  have hpair_eq : 2 * N.conePairing u v = 2 * (N.realVal u * N.realVal v) := by
    simp only [HyperbolicNorm.conePairing, hreal_eq]; ring
  have hpair_val : 2 * N.conePairing u v =
      2 * (u.1.1 * v.1.1 - ∑ j : Fin n, u.1.2 j * v.1.2 j) := by
    simp only [HyperbolicNorm.conePairing, N]
    rw [realVal_sq_minkowskiPHyperbolicNorm_two, realVal_sq_minkowskiPHyperbolicNorm_two,
      realVal_sq_minkowskiPHyperbolicNorm_two]
    have h1 : (u + v).1.1 = u.1.1 + v.1.1 := rfl
    have h2 : ∑ j : Fin n, ((u + v).1.2 j) ^ 2 =
        ∑ j : Fin n, (u.1.2 j) ^ 2 + ∑ j : Fin n, (v.1.2 j) ^ 2 +
          2 * ∑ j : Fin n, u.1.2 j * v.1.2 j := by
      calc
        ∑ j : Fin n, (u.1.2 j + v.1.2 j) ^ 2
          = ∑ j : Fin n, ((u.1.2 j) ^ 2 + (v.1.2 j) ^ 2 + 2 * (u.1.2 j * v.1.2 j)) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]
    ring
  let lam : ℝ := u.1.1 / v.1.1
  have hlam_nn : 0 ≤ lam := div_nonneg hu1_nn hv1_pos.le
  have hu1_eq : u.1.1 = lam * v.1.1 := (div_mul_cancel₀ _ hv1_pos.ne').symm
  have hgram : (v.1.1 * N.realVal u - u.1.1 * N.realVal v) ^ 2 +
      ∑ j : Fin n, (v.1.1 * u.1.2 j - u.1.1 * v.1.2 j) ^ 2 = 0 := by
    have hQu := realVal_sq_minkowskiPHyperbolicNorm_two n u
    have hQv := realVal_sq_minkowskiPHyperbolicNorm_two n v
    change N.realVal u ^ 2 = _ at hQu
    change N.realVal v ^ 2 = _ at hQv
    have hsum_exp : ∑ j : Fin n, (v.1.1 * u.1.2 j - u.1.1 * v.1.2 j) ^ 2 =
        v.1.1 ^ 2 * ∑ j : Fin n, (u.1.2 j) ^ 2 + u.1.1 ^ 2 * ∑ j : Fin n, (v.1.2 j) ^ 2 -
          2 * u.1.1 * v.1.1 * ∑ j : Fin n, u.1.2 j * v.1.2 j := by
      calc
        ∑ j : Fin n, (v.1.1 * u.1.2 j - u.1.1 * v.1.2 j) ^ 2
          = ∑ j : Fin n, (v.1.1 ^ 2 * (u.1.2 j) ^ 2 + u.1.1 ^ 2 * (v.1.2 j) ^ 2 -
              2 * u.1.1 * v.1.1 * (u.1.2 j * v.1.2 j)) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ← Finset.mul_sum]
    have hdot : ∑ j : Fin n, u.1.2 j * v.1.2 j = u.1.1 * v.1.1 - N.realVal u * N.realVal v := by
      linarith
    have hsu : ∑ j : Fin n, (u.1.2 j) ^ 2 = u.1.1 ^ 2 - N.realVal u ^ 2 := by linarith
    have hsv : ∑ j : Fin n, (v.1.2 j) ^ 2 = v.1.1 ^ 2 - N.realVal v ^ 2 := by linarith
    rw [hsum_exp, hsu, hsv, hdot]
    ring
  have hsum_zero : ∑ j : Fin n, (v.1.1 * u.1.2 j - u.1.1 * v.1.2 j) ^ 2 = 0 := by
    linarith [sq_nonneg (v.1.1 * N.realVal u - u.1.1 * N.realVal v),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (v.1.1 * u.1.2 j - u.1.1 * v.1.2 j)]
  refine ⟨⟨lam, hlam_nn⟩, Subtype.ext (Prod.ext hu1_eq (PiLp.ext fun j ↦ ?_))⟩
  change u.1.2 j = lam * v.1.2 j
  have hj0 : (v.1.1 * u.1.2 j - u.1.1 * v.1.2 j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum_zero j (Finset.mem_univ j)
  have hlin : v.1.1 * u.1.2 j = u.1.1 * v.1.2 j := sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
  rw [hu1_eq] at hlin
  exact mul_left_cancel₀ hv1_pos.ne' (by linarith)

/-- The induced Minkowski bilinear form on
`Algebra.GrothendieckAddGroup (minkowskiPCone 2 one_le_two n)` is non-degenerate for every spatial
dimension `n`. -/
theorem nondegenerate_inducedBilin_minkowskiPHyperbolicNorm_two (n : ℕ) :
    ((minkowskiPHyperbolicNorm 2 one_le_two n).inducedBilin
      (isFinite_minkowskiPHyperbolicNorm 2 one_le_two n)
      (isPositivelyPolarizable_minkowskiPHyperbolicNorm_two n)).Nondegenerate :=
  (minkowskiPHyperbolicNorm 2 one_le_two n).inducedBilin_nondegenerate
    (isFinite_minkowskiPHyperbolicNorm 2 one_le_two n)
    (isPositivelyPolarizable_minkowskiPHyperbolicNorm_two n)
    (isNontrivial_minkowskiPHyperbolicNorm 2 one_le_two n)
    (isStrictlyHyperbolic_minkowskiPHyperbolicNorm_two n)

/-- The algebraic core `coneCore (minkowskiPCone p hp n)` is non-empty for all `1 ≤ p` and `n : ℕ`
(witnessed by `(1, 0)`). -/
theorem nonempty_coneCore_minkowskiPCone (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    (coneCore (minkowskiPCone p hp n)).Nonempty := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let e₀ : minkowskiPCone p hp n := ⟨(1, 0), by simp⟩
  refine ⟨e₀, (mem_coneCore_pointedCone_iff (minkowskiPCone p hp n)
    (minkowskiPCone_sub_eq_univ p hp n) e₀).mpr fun w ↦ ?_⟩
  let D : ℝ := 1 + |w.1| + ‖w.2‖
  have hD_pos : 0 < D := by dsimp [D]; linarith [abs_nonneg w.1, norm_nonneg w.2]
  refine ⟨D⁻¹, inv_pos.mpr hD_pos, ?_⟩
  rw [mem_minkowskiPCone]
  change ‖(0 : PiLp _ _) + D⁻¹ • w.2‖ ≤ 1 + D⁻¹ * w.1
  rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD_pos)]
  have hle : ‖w.2‖ - w.1 ≤ D := by dsimp [D]; linarith [neg_abs_le w.1]
  have hmul : D⁻¹ * (‖w.2‖ - w.1) ≤ D⁻¹ * D :=
    mul_le_mul_of_nonneg_left hle (inv_pos.mpr hD_pos).le
  rw [inv_mul_cancel₀ hD_pos.ne'] at hmul
  linarith
end MinkowskiBenchmark
end LinearCone

end Papers.arxiv_2508_17052
