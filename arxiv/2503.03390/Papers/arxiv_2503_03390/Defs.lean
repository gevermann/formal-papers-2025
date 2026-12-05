module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Bornology.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.MvPolynomial.Homogenization

/-!
# Core Definitions for Infinity Branches and Asymptotes of Algebraic Space Curves

This module defines the fundamental mathematical objects of Sonia Pérez-Díaz, Li-Yong Shen,
Xin-Yu Wang, and R. Magdalena-Benedicto (*Infinity Branches and Asymptotic Analysis of Algebraic
Space Curves: New Techniques and Applications*, `arXiv:2503.03390`) on canonical `Mathlib` and
`TauCeti` carriers:

* Compatible fractional roots at infinity `invRoot` and convergent Puiseux series
  `IsConvergentAtZero` on `TauCeti.puiseuxField ℂ` via `PowerSeries.radius` and
  `PowerSeries.evalAt`.
* Minimal ramification index `ramificationIndex` and non-negative-exponent truncation
  `truncNonneg` of Puiseux series.
* Affine algebraic space curves (`spaceCurveLocus`, `spaceCurveEuclidean`,
  `IsAlgebraicSpaceCurve`), projective closure (`projectiveClosure`,
  `HasAllInfinityPointsStandard`), plane curves (`planeCurveLocus`), and valid `x₃`-projections
  with birational lift (`IsValidX3Projection`).
* Infinity branches of plane and space curves (`PlaneInfinityBranch`, `SpaceInfinityBranch`,
  `IsPlaneInfinityBranchOf`, `IsSpaceInfinityBranchOf`), branch convergence (`BranchesConverge`),
  approaching curves (`ApproachesAt`, `CurvesApproach`) with respect to the unitary metric on
  `EuclideanSpace ℂ (Fin 3)` and `Metric.infDist`.
* Geometric hyperplane curve degree (`curveDegree`), branch ramification index
  (`branchRamificationIndex`), branch degree (`branchDegree`), perfect curves (`IsPerfectCurve`),
  and generalized asymptotes (`IsGAsymptote`).

## Main declarations

* `invRoot`, `puiseuxCoeff`, `IsConvergentAtZero`, `evalAtInv`, `branchEval`,
  `ramificationIndex`, `truncNonneg`.
* `PlaneInfinityBranch`, `SpaceInfinityBranch`, `spaceInfinityPoint`, `planeInfinityPoint`.
* `spaceCurveLocus`, `spaceCurveEuclidean`, `planeCurveLocus`, `projectiveClosure`,
  `IsAlgebraicSpaceCurve`, `HasAllInfinityPointsStandard`, `IsValidX3Projection`.
* `IsSpaceInfinityBranchOf`, `IsPlaneInfinityBranchOf`, `BranchesConverge`, `ApproachesAt`,
  `CurvesApproach`, `IsAffineHyperplane`, `curveDegree`, `branchRamificationIndex`,
  `branchDegree`, `IsPerfectCurve`, `IsGAsymptote`.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* `\label{D-infinitybranch}`: `SpaceInfinityBranch`, `IsSpaceInfinityBranchOf`.
* `\label{D-distance0}`: `BranchesConverge`.
* `\label{D-distance1}`: `ApproachesAt`, `CurvesApproach`.
* `\label{Sub-computationinfinitybranches}`: `IsValidX3Projection`.
* `\label{D-perfect-curve}`: `IsPerfectCurve`.
* `\label{D-asymptote}`: `IsGAsymptote`.
* `\label{D-degreebranch}`: `branchDegree`.
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries LinearAlgebra.Projectivization

namespace Papers.arxiv_2503_03390

/-! ### Compatible Fractional Roots at Infinity -/

/-- Canonical compatible `N`-th root of `z⁻¹`: `exp (log z⁻¹ / N)`.
Satisfies `(invRoot N z) ^ (N : ℕ) = z⁻¹` and `(invRoot (N * d) z) ^ (d : ℕ) = invRoot N z`
for all `z ≠ 0` and all `N, d : ℕ+`. -/
noncomputable def invRoot (N : ℕ+) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z⁻¹ / (N : ℂ))

theorem invRoot_def (N : ℕ+) (z : ℂ) :
    invRoot N z = Complex.exp (Complex.log z⁻¹ / (N : ℂ)) := by
  rw [invRoot]

/-- `invRoot N z` is never zero. -/
@[simp]
theorem invRoot_ne_zero (N : ℕ+) (z : ℂ) : invRoot N z ≠ 0 := by
  rw [invRoot_def]
  exact Complex.exp_ne_zero _

/-- Raising `invRoot N z` to the `N`-th power recovers `z⁻¹` for every `z ≠ 0`. -/
theorem invRoot_pow (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    invRoot N z ^ (N : ℕ) = z⁻¹ := by
  rw [invRoot_def, ← Complex.exp_nat_mul]
  have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  rw [mul_div_cancel₀ _ hN, Complex.exp_log (inv_ne_zero hz)]

/-- Compatibility across ramification towers: `(invRoot (N * d) z) ^ d = invRoot N z`. -/
theorem invRoot_mul_pow (N d : ℕ+) (z : ℂ) :
    invRoot (N * d) z ^ (d : ℕ) = invRoot N z := by
  rw [invRoot_def, invRoot_def, ← Complex.exp_nat_mul]
  congr 1
  have hd : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
  simp only [PNat.mul_coe, Nat.cast_mul]
  field_simp [hd]

/-- At level `1`, `invRoot 1 z = z⁻¹` for `z ≠ 0`. -/
theorem invRoot_one {z : ℂ} (hz : z ≠ 0) : invRoot 1 z = z⁻¹ := by
  simpa using invRoot_pow 1 hz

/-- The modulus of `invRoot N z` satisfies `‖invRoot N z‖ ^ N = ‖z‖⁻¹` for `z ≠ 0`. -/
theorem norm_invRoot_pow (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    ‖invRoot N z‖ ^ (N : ℕ) = ‖z‖⁻¹ := by
  rw [← norm_pow, invRoot_pow N hz, norm_inv]

/-- Explicit real-power formula for the modulus of `invRoot N z`. -/
theorem norm_invRoot (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    ‖invRoot N z‖ = ‖z‖⁻¹ ^ ((N : ℝ)⁻¹) := by
  have hpos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  have h1 : ‖invRoot N z‖ = Real.exp ((Complex.log z⁻¹ / (N : ℂ)).re) := by
    rw [invRoot_def, Complex.norm_exp]
  rw [h1]
  have hre : (Complex.log z⁻¹ / (N : ℂ)).re = Real.log ‖z‖⁻¹ / (N : ℝ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re,
      Complex.log_re, norm_inv]
  rw [hre, div_eq_mul_inv, Real.rpow_def_of_pos hpos]

/-- On positive real numbers `x > 0`, `invRoot N x` is the positive real root `(x⁻¹) ^ (1 / N)`. -/
theorem invRoot_ofReal_pos (N : ℕ+) {x : ℝ} (hx : 0 < x) :
    invRoot N (x : ℂ) = (((x⁻¹) ^ ((N : ℝ)⁻¹) : ℝ) : ℂ) := by
  rw [invRoot_def, ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_pos.mpr hx).le]
  have hN : ((N : ℕ) : ℂ) = ((N : ℝ) : ℂ) := by norm_cast
  rw [hN, ← Complex.ofReal_div, ← Complex.ofReal_exp, div_eq_mul_inv,
    ← Real.rpow_def_of_pos (inv_pos.mpr hx)]

/-! ### Puiseux Series Coefficients, Ramification Index, Convergence, and Truncation -/

/-- The `q`-th coefficient of a formal Puiseux series `φ ∈ TauCeti.puiseuxField ℂ`. -/
noncomputable def puiseuxCoeff (φ : TauCeti.puiseuxField ℂ) (q : ℚ) : ℂ :=
  (φ : HahnSeries ℚ ℂ).coeff q

theorem puiseuxCoeff_def (φ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff φ q = (φ : HahnSeries ℚ ℂ).coeff q := by
  rw [puiseuxCoeff]

/-- Two Puiseux series are equal iff all their rational coefficients agree. -/
theorem puiseuxField_ext {φ ψ : TauCeti.puiseuxField ℂ}
    (h : ∀ q : ℚ, puiseuxCoeff φ q = puiseuxCoeff ψ q) : φ = ψ := by
  apply Subtype.ext
  ext q
  exact h q

@[simp]
theorem puiseuxCoeff_zero (q : ℚ) : puiseuxCoeff 0 q = 0 := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_add (φ ψ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (φ + ψ) q = puiseuxCoeff φ q + puiseuxCoeff ψ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_sub (φ ψ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (φ - ψ) q = puiseuxCoeff φ q - puiseuxCoeff ψ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_neg (φ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (-φ) q = -puiseuxCoeff φ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_single (q r : ℚ) (a : ℂ) :
    puiseuxCoeff (TauCeti.puiseuxField.single ℂ q a) r = if r = q then a else 0 := by
  simp [puiseuxCoeff_def, HahnSeries.coeff_single, eq_comm]

@[simp]
theorem puiseuxCoeff_algebraMap (c : ℂ) (q : ℚ) :
    puiseuxCoeff (algebraMap ℂ (TauCeti.puiseuxField ℂ) c) q = if q = 0 then c else 0 := by
  have h1 : TauCeti.puiseuxField.single ℂ 0 1 = 1 := by
    apply Subtype.ext
    simp [TauCeti.puiseuxField.coe_single, HahnSeries.single_zero_one]
  have h2 : algebraMap ℂ (TauCeti.puiseuxField ℂ) c = TauCeti.puiseuxField.single ℂ 0 c := by
    simpa [h1] using TauCeti.puiseuxField.algebraMap_mul_single c 0 1
  rw [h2, puiseuxCoeff_single]

theorem puiseuxCoeff_levelEmbedding_intCast_div (N : ℕ+) (f : LaurentSeries ℂ) (k : ℤ) :
    puiseuxCoeff (TauCeti.puiseuxField.levelEmbedding ℂ N f) ((k : ℚ) / N) = f.coeff k := by
  rw [puiseuxCoeff_def, TauCeti.puiseuxField.coe_levelEmbedding,
    LaurentSeries.coeff_ramifiedEmbedding_intCast_div]

theorem puiseuxCoeff_levelEmbedding_of_not_dvd (N : ℕ+) (f : LaurentSeries ℂ) {q : ℚ}
    (hq : ¬ q.den ∣ N) :
    puiseuxCoeff (TauCeti.puiseuxField.levelEmbedding ℂ N f) q = 0 := by
  rw [puiseuxCoeff_def, TauCeti.puiseuxField.coe_levelEmbedding,
    LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd _ _ hq]

private lemma exists_level_nat (φ : TauCeti.puiseuxField ℂ) :
    ∃ n : ℕ, ∃ h : 0 < n,
      φ ∈ (TauCeti.puiseuxField.levelEmbedding ℂ ⟨n, h⟩).range := by
  obtain ⟨N, hN⟩ := TauCeti.puiseuxField.exists_mem_range_levelEmbedding φ
  exact ⟨N.1, N.2, hN⟩

/-- Minimal ramification index `ν(φ) : ℕ+` of a Puiseux series `φ`: the least positive integer `N`
such that `φ` lies in the level-`N` embedding of `ℂ⸨X⸩`. -/
noncomputable def ramificationIndex (φ : TauCeti.puiseuxField ℂ) : ℕ+ := by
  classical
  exact ⟨Nat.find (exists_level_nat φ), (Nat.find_spec (exists_level_nat φ)).1⟩

/-- Every Puiseux series lies in the level given by its `ramificationIndex`. -/
theorem mem_range_levelEmbedding_ramificationIndex (φ : TauCeti.puiseuxField ℂ) :
    φ ∈ (TauCeti.puiseuxField.levelEmbedding ℂ (ramificationIndex φ)).range := by
  classical
  have hspec := Nat.find_spec (exists_level_nat φ)
  simpa only [ramificationIndex] using hspec.2

/-- `φ` lies in level `N` if and only if `ramificationIndex φ ∣ N`. -/
theorem mem_range_levelEmbedding_iff_ramificationIndex_dvd {φ : TauCeti.puiseuxField ℂ}
    {N : ℕ+} :
    φ ∈ (TauCeti.puiseuxField.levelEmbedding ℂ N).range ↔ ramificationIndex φ ∣ N := by
  constructor
  · intro hN
    have hR := mem_range_levelEmbedding_ramificationIndex φ
    have hinf : (φ : HahnSeries ℚ ℂ) ∈
        (LaurentSeries.ramifiedEmbedding ℂ ((ramificationIndex φ).gcd N)).range := by
      rw [← LaurentSeries.range_ramifiedEmbedding_inf]
      exact ⟨TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mp hR,
        TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mp hN⟩
    have hg : φ ∈ (TauCeti.puiseuxField.levelEmbedding ℂ ((ramificationIndex φ).gcd N)).range :=
      TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mpr hinf
    have hle : (ramificationIndex φ : ℕ) ≤ ((ramificationIndex φ).gcd N : ℕ) := by
      classical
      change Nat.find (exists_level_nat φ) ≤ ((ramificationIndex φ).gcd N : ℕ)
      exact Nat.find_min' (exists_level_nat φ) ⟨((ramificationIndex φ).gcd N).2, hg⟩
    have hdvd_left : ((ramificationIndex φ).gcd N : ℕ) ∣ (ramificationIndex φ : ℕ) :=
      Nat.gcd_dvd_left _ _
    have heq : ((ramificationIndex φ).gcd N : ℕ) = (ramificationIndex φ : ℕ) :=
      le_antisymm (Nat.le_of_dvd (ramificationIndex φ).2 hdvd_left) hle
    exact PNat.dvd_iff.mpr (heq ▸ Nat.gcd_dvd_right _ _)
  · intro hdvd
    exact TauCeti.puiseuxField.range_levelEmbedding_le_of_dvd hdvd
      (mem_range_levelEmbedding_ramificationIndex φ)

/-- If `q` has nonzero coefficient in `φ`, then `q.den ∣ ramificationIndex φ`. -/
theorem den_dvd_ramificationIndex {φ : TauCeti.puiseuxField ℂ} {q : ℚ}
    (hq : puiseuxCoeff φ q ≠ 0) : q.den ∣ (ramificationIndex φ : ℕ) := by
  have hmem := TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mp
    (mem_range_levelEmbedding_ramificationIndex φ)
  exact (LaurentSeries.mem_range_ramifiedEmbedding_iff _).mp hmem q hq

/-- Truncation of a Puiseux series `φ(t)` to exponents `q ≤ 1`, corresponding to keeping only the
non-negative-exponent terms of `r(z) = z * φ(z⁻¹)`. -/
noncomputable def truncNonneg (φ : TauCeti.puiseuxField ℂ) : TauCeti.puiseuxField ℂ := by
  classical
  refine ⟨⟨fun q ↦ if q ≤ 1 then (φ : HahnSeries ℚ ℂ).coeff q else 0, ?_⟩, ?_⟩
  · refine (φ : HahnSeries ℚ ℂ).isPWO_support.mono fun q hq ↦ ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq
    exact hq.2
  · rw [TauCeti.mem_puiseuxField_iff_exists_den_dvd]
    obtain ⟨N, hN⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp φ.2
    refine ⟨N, fun q hq ↦ hN q ?_⟩
    change (if q ≤ 1 then (φ : HahnSeries ℚ ℂ).coeff q else 0) ≠ 0 at hq
    by_cases hle : q ≤ 1
    · simpa [hle] using hq
    · simp [hle] at hq

@[simp]
theorem puiseuxCoeff_truncNonneg (φ : TauCeti.puiseuxField ℂ) (q : ℚ) :
    puiseuxCoeff (truncNonneg φ) q = if q ≤ 1 then puiseuxCoeff φ q else 0 := by
  rw [puiseuxCoeff_def, puiseuxCoeff_def, truncNonneg]

theorem ramificationIndex_truncNonneg_dvd (φ : TauCeti.puiseuxField ℂ) :
    ramificationIndex (truncNonneg φ) ∣ ramificationIndex φ := by
  rw [← mem_range_levelEmbedding_iff_ramificationIndex_dvd,
    TauCeti.puiseuxField.mem_range_levelEmbedding_iff,
    LaurentSeries.mem_range_ramifiedEmbedding_iff]
  intro q hq
  have hq' : puiseuxCoeff (truncNonneg φ) q ≠ 0 := hq
  rw [puiseuxCoeff_truncNonneg] at hq'
  split_ifs at hq' with hle
  · exact den_dvd_ramificationIndex hq'
  · exact absurd rfl hq'

/-- A formal Puiseux series `φ ∈ TauCeti.puiseuxField ℂ` is **convergent at `0`** (with no
negative exponents) if it is the level-`N` embedding of a power series `g ∈ ℂ⟦X⟧` with strictly
positive radius of convergence `0 < g.radius`. -/
def IsConvergentAtZero (φ : TauCeti.puiseuxField ℂ) : Prop :=
  ∃ (N : ℕ+) (g : PowerSeries ℂ), 0 < PowerSeries.radius g ∧
    TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ

theorem isConvergentAtZero_iff (φ : TauCeti.puiseuxField ℂ) :
    IsConvergentAtZero φ ↔
      ∃ (N : ℕ+) (g : PowerSeries ℂ), 0 < PowerSeries.radius g ∧
        TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ := by
  rw [IsConvergentAtZero]

/-- Every negative-exponent coefficient of a series satisfying `IsConvergentAtZero` vanishes. -/
theorem puiseuxCoeff_eq_zero_of_lt_zero {φ : TauCeti.puiseuxField ℂ}
    (hφ : IsConvergentAtZero φ) {q : ℚ} (hq : q < 0) :
    puiseuxCoeff φ q = 0 := by
  rcases hφ with ⟨N, g, -, rfl⟩
  by_cases hd : q.den ∣ (N : ℕ)
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℚ) / (N : ℕ) = q := by
      obtain ⟨m, hm⟩ := hd
      refine ⟨q.num * (m : ℤ), ?_⟩
      have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hmul : (q.num : ℚ) = q * (q.den : ℚ) := by
        rw [eq_comm, ← eq_div_iff hden]
        exact (Rat.num_div_den q).symm
      rw [div_eq_iff hN, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul, hmul]
      ring
    rw [← hk, puiseuxCoeff_levelEmbedding_intCast_div]
    have hkneg : k < 0 := by
      have hNpos : (0 : ℚ) < (N : ℕ) := Nat.cast_pos.mpr N.2
      rw [← hk, div_lt_iff₀ hNpos, zero_mul] at hq
      exact_mod_cast hq
    exact TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨g, rfl⟩ k hkneg
  · exact puiseuxCoeff_levelEmbedding_of_not_dvd N _ hd

private lemma evalAt_expand_eq (d : ℕ+) (g : PowerSeries ℂ) (w : ℂ) :
    PowerSeries.evalAt (PowerSeries.expand (d : ℕ) d.ne_zero g) w =
      PowerSeries.evalAt g (w ^ (d : ℕ)) := by
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def]
  have hinj : Function.Injective (fun k : ℕ ↦ (d : ℕ) * k) :=
    mul_right_injective₀ d.ne_zero
  have htsum := hinj.tsum_eq
    (f := fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.expand (d : ℕ) d.ne_zero g) • w ^ m) ?_
  · rw [← htsum]
    refine tsum_congr fun k ↦ ?_
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  · intro m hm
    by_contra hnot
    have hndvd : ¬ (d : ℕ) ∣ m := fun ⟨k, hk⟩ ↦ hnot ⟨k, hk.symm⟩
    have hcoeff : PowerSeries.coeff m (PowerSeries.expand (d : ℕ) d.ne_zero g) = 0 := by
      rw [PowerSeries.coeff_expand]
      simp [hndvd]
    exact hm (by simp [hcoeff])

/-- Evaluation of a convergent Puiseux series `φ` at `z⁻¹`, using the compatible root
`invRoot N z` and `PowerSeries.evalAt`. Returns `0` if `φ` is not `IsConvergentAtZero`. -/
noncomputable def evalAtInv (φ : TauCeti.puiseuxField ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : IsConvergentAtZero φ then
    PowerSeries.evalAt h.choose_spec.choose (invRoot h.choose z)
  else 0

/-- `evalAtInv` is independent of the choice of ramification level `N` and representing power
series `g`: for any `N` and `g` representing a convergent `φ`,
`evalAtInv φ z = PowerSeries.evalAt g (invRoot N z)`. -/
theorem evalAtInv_eq_evalAt {φ : TauCeti.puiseuxField ℂ} (hφ : IsConvergentAtZero φ)
    {N : ℕ+} {g : PowerSeries ℂ}
    (hg : TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ) (z : ℂ) :
    evalAtInv φ z = PowerSeries.evalAt g (invRoot N z) := by
  classical
  have heval : evalAtInv φ z = PowerSeries.evalAt hφ.choose_spec.choose (invRoot hφ.choose z) := by
    simp [evalAtInv, hφ]
  rw [heval]
  set N₁ : ℕ+ := hφ.choose
  set g₁ : PowerSeries ℂ := hφ.choose_spec.choose
  have hg₁ : TauCeti.puiseuxField.levelEmbedding ℂ N₁ (HahnSeries.ofPowerSeries ℤ ℂ g₁) = φ :=
    hφ.choose_spec.choose_spec.2
  have hexp_eq : PowerSeries.expand (N : ℕ) N.ne_zero g₁ =
      PowerSeries.expand (N₁ : ℕ) N₁.ne_zero g := by
    have h1 : TauCeti.puiseuxField.levelEmbedding ℂ (N₁ * N)
        (LaurentSeries.expand ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₁)) =
        TauCeti.puiseuxField.levelEmbedding ℂ (N₁ * N)
        (LaurentSeries.expand ℂ N₁ (HahnSeries.ofPowerSeries ℤ ℂ g)) := by
      rw [TauCeti.puiseuxField.levelEmbedding_expand, hg₁, mul_comm N₁ N,
        TauCeti.puiseuxField.levelEmbedding_expand, hg]
    have h2 : LaurentSeries.expand ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₁) =
        LaurentSeries.expand ℂ N₁ (HahnSeries.ofPowerSeries ℤ ℂ g) := by
      have hinj := LaurentSeries.ramifiedEmbedding_injective (R := ℂ) (N₁ * N)
      exact hinj
        (by simpa only [← TauCeti.puiseuxField.coe_levelEmbedding] using congrArg Subtype.val h1)
    rw [LaurentSeries.expand_coe, LaurentSeries.expand_coe] at h2
    exact HahnSeries.ofPowerSeries_injective h2
  calc PowerSeries.evalAt g₁ (invRoot N₁ z)
      = PowerSeries.evalAt g₁ (invRoot (N₁ * N) z ^ (N : ℕ)) := by
        rw [invRoot_mul_pow]
    _ = PowerSeries.evalAt (PowerSeries.expand (N : ℕ) N.ne_zero g₁) (invRoot (N₁ * N) z) :=
        (evalAt_expand_eq N g₁ _).symm
    _ = PowerSeries.evalAt (PowerSeries.expand (N₁ : ℕ) N₁.ne_zero g) (invRoot (N₁ * N) z) := by
        rw [hexp_eq]
    _ = PowerSeries.evalAt g (invRoot (N₁ * N) z ^ (N₁ : ℕ)) :=
        evalAt_expand_eq N₁ g _
    _ = PowerSeries.evalAt g (invRoot N z) := by
        rw [mul_comm N₁ N, invRoot_mul_pow]

theorem evalAtInv_of_not_convergent {φ : TauCeti.puiseuxField ℂ} (h : ¬ IsConvergentAtZero φ)
    (z : ℂ) : evalAtInv φ z = 0 := by
  classical
  simp [evalAtInv, h]

/-- The Puiseux branch coordinate function `r(z) = z * φ(z⁻¹)` of equation `(Eq-conjugates)`. -/
noncomputable def branchEval (φ : TauCeti.puiseuxField ℂ) (z : ℂ) : ℂ :=
  z * evalAtInv φ z

theorem branchEval_def (φ : TauCeti.puiseuxField ℂ) (z : ℂ) :
    branchEval φ z = z * evalAtInv φ z := by
  rw [branchEval]

/-! ### Plane and Space Infinity Branches -/

/-- A planar Puiseux branch `r₂(z) = z * φ₂(z⁻¹)` with `φ₂` convergent at `0`. -/
@[ext]
structure PlaneInfinityBranch where
  /-- The convergent Puiseux series `φ₂(t) = m₂ + ∑ a_{i,2} t^{N_{i,2}/N₂}`. -/
  φ₂ : TauCeti.puiseuxField ℂ
  /-- Analytic convergence of `φ₂` in a neighborhood of `0`. -/
  hconv₂ : IsConvergentAtZero φ₂

/-- A spatial Puiseux infinity branch `(z, r₂(z), r₃(z))` with `r_k(z) = z * φ_k(z⁻¹)` and
`φ₂, φ₃` convergent at `0` (Definition `\ref{D-infinitybranch}`). -/
@[ext]
structure SpaceInfinityBranch where
  /-- The convergent Puiseux series `φ₂(t)` for the `x₂`-coordinate. -/
  φ₂ : TauCeti.puiseuxField ℂ
  /-- The convergent Puiseux series `φ₃(t)` for the `x₃`-coordinate. -/
  φ₃ : TauCeti.puiseuxField ℂ
  /-- Analytic convergence of `φ₂` in a neighborhood of `0`. -/
  hconv₂ : IsConvergentAtZero φ₂
  /-- Analytic convergence of `φ₃` in a neighborhood of `0`. -/
  hconv₃ : IsConvergentAtZero φ₃

/-- Project a spatial infinity branch `(φ₂, φ₃)` to the `x₁x₂`-plane branch `φ₂`. -/
def SpaceInfinityBranch.toPlane (B : SpaceInfinityBranch) : PlaneInfinityBranch :=
  ⟨B.φ₂, B.hconv₂⟩

@[simp]
theorem SpaceInfinityBranch.toPlane_φ₂ (B : SpaceInfinityBranch) : B.toPlane.φ₂ = B.φ₂ := by
  rw [SpaceInfinityBranch.toPlane]

/-- Coordinate tuple `(z, r₂(z)) ∈ ℂ²` of a plane infinity branch at parameter `z`. -/
noncomputable def planeBranchCoords (Bp : PlaneInfinityBranch) (z : ℂ) : Fin 2 → ℂ :=
  ![z, branchEval Bp.φ₂ z]

theorem planeBranchCoords_def (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z = ![z, branchEval Bp.φ₂ z] := by
  rw [planeBranchCoords]

@[simp]
theorem planeBranchCoords_zero (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z 0 = z := by
  rw [planeBranchCoords_def]; rfl

@[simp]
theorem planeBranchCoords_one (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z 1 = branchEval Bp.φ₂ z := by
  rw [planeBranchCoords_def]; rfl

/-- Coordinate tuple `(z, r₂(z), r₃(z)) ∈ ℂ³` of a space infinity branch at parameter `z`. -/
noncomputable def spaceBranchCoords (B : SpaceInfinityBranch) (z : ℂ) : Fin 3 → ℂ :=
  ![z, branchEval B.φ₂ z, branchEval B.φ₃ z]

theorem spaceBranchCoords_def (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z = ![z, branchEval B.φ₂ z, branchEval B.φ₃ z] := by
  rw [spaceBranchCoords]

@[simp]
theorem spaceBranchCoords_zero (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 0 = z := by
  rw [spaceBranchCoords_def]; rfl

@[simp]
theorem spaceBranchCoords_one (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 1 = branchEval B.φ₂ z := by
  rw [spaceBranchCoords_def]; rfl

@[simp]
theorem spaceBranchCoords_two (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 2 = branchEval B.φ₃ z := by
  rw [spaceBranchCoords_def]; rfl

/-- Point `(z, r₂(z), r₃(z))` in unitary `EuclideanSpace ℂ (Fin 3)` along `B`. -/
noncomputable def branchPoint (B : SpaceInfinityBranch) (z : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (spaceBranchCoords B z)

theorem branchPoint_def (B : SpaceInfinityBranch) (z : ℂ) :
    branchPoint B z = WithLp.toLp 2 (spaceBranchCoords B z) := by
  rw [branchPoint]

@[simp]
theorem branchPoint_apply (B : SpaceInfinityBranch) (z : ℂ) (i : Fin 3) :
    branchPoint B z i = spaceBranchCoords B z i := by
  rw [branchPoint_def]

/-- Tail point `(r₂(z), r₃(z))` in unitary `EuclideanSpace ℂ (Fin 2)` along `B`
(used in Definition `\ref{D-distance0}`). -/
noncomputable def branchTail (B : SpaceInfinityBranch) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![branchEval B.φ₂ z, branchEval B.φ₃ z]

theorem branchTail_def (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z = WithLp.toLp 2 ![branchEval B.φ₂ z, branchEval B.φ₃ z] := by
  rw [branchTail]

@[simp]
theorem branchTail_zero (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z 0 = branchEval B.φ₂ z := by
  rw [branchTail_def]; rfl

@[simp]
theorem branchTail_one (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z 1 = branchEval B.φ₃ z := by
  rw [branchTail_def]; rfl

/-- The point at infinity `P = (1 : m₂ : m₃ : 0) ∈ ℙ³(ℂ)` associated with a space infinity branch,
where `m_k = φ_k(0)`. -/
noncomputable def spaceInfinityPoint (B : SpaceInfinityBranch) : ℙ ℂ (Fin 4 → ℂ) :=
  Projectivization.mk ℂ ![1, puiseuxCoeff B.φ₂ 0, puiseuxCoeff B.φ₃ 0, 0]
    (by intro h; have := congrFun h 0; simp at this)

theorem spaceInfinityPoint_def (B : SpaceInfinityBranch) :
    spaceInfinityPoint B =
      Projectivization.mk ℂ ![1, puiseuxCoeff B.φ₂ 0, puiseuxCoeff B.φ₃ 0, 0]
        (by intro h; have := congrFun h 0; simp at this) := by
  rw [spaceInfinityPoint]

/-- The point at infinity `P = (1 : m₂ : 0) ∈ ℙ²(ℂ)` associated with a plane infinity branch. -/
noncomputable def planeInfinityPoint (Bp : PlaneInfinityBranch) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ ![1, puiseuxCoeff Bp.φ₂ 0, 0]
    (by intro h; have := congrFun h 0; simp at this)

theorem planeInfinityPoint_def (Bp : PlaneInfinityBranch) :
    planeInfinityPoint Bp =
      Projectivization.mk ℂ ![1, puiseuxCoeff Bp.φ₂ 0, 0]
        (by intro h; have := congrFun h 0; simp at this) := by
  rw [planeInfinityPoint]

/-- Minimal common ramification index `ν(B) = lcm(N₂, N₃)` of a space infinity branch `B`. -/
noncomputable def branchRamificationIndex (B : SpaceInfinityBranch) : ℕ+ :=
  ⟨Nat.lcm (ramificationIndex B.φ₂) (ramificationIndex B.φ₃),
    Nat.lcm_pos (ramificationIndex B.φ₂).2 (ramificationIndex B.φ₃).2⟩

theorem branchRamificationIndex_def (B : SpaceInfinityBranch) :
    (branchRamificationIndex B : ℕ) =
      Nat.lcm (ramificationIndex B.φ₂) (ramificationIndex B.φ₃) := by
  rw [branchRamificationIndex]; rfl

/-- Degree of a space infinity branch `deg(B) = lcm(n₂, n₃)` where `n_k` is the minimal common
denominator of the non-negative-exponent terms of `r_k(z)` (Definition `\ref{D-degreebranch}`). -/
noncomputable def branchDegree (B : SpaceInfinityBranch) : ℕ+ :=
  ⟨Nat.lcm (ramificationIndex (truncNonneg B.φ₂)) (ramificationIndex (truncNonneg B.φ₃)),
    Nat.lcm_pos (ramificationIndex (truncNonneg B.φ₂)).2
      (ramificationIndex (truncNonneg B.φ₃)).2⟩

theorem branchDegree_def (B : SpaceInfinityBranch) :
    (branchDegree B : ℕ) =
      Nat.lcm (ramificationIndex (truncNonneg B.φ₂))
        (ramificationIndex (truncNonneg B.φ₃)) := by
  rw [branchDegree]; rfl

/-- Degree of a plane infinity branch `deg(B_p) = n₂`. -/
noncomputable def planeBranchDegree (Bp : PlaneInfinityBranch) : ℕ+ :=
  ramificationIndex (truncNonneg Bp.φ₂)

theorem planeBranchDegree_def (Bp : PlaneInfinityBranch) :
    planeBranchDegree Bp = ramificationIndex (truncNonneg Bp.φ₂) := by
  rw [planeBranchDegree]

/-- `deg(B) ∣ ν(B)`. -/
theorem branchDegree_dvd_ramificationIndex (B : SpaceInfinityBranch) :
    branchDegree B ∣ branchRamificationIndex B := by
  rw [PNat.dvd_iff, branchDegree_def, branchRamificationIndex_def]
  exact Nat.lcm_dvd
    ((PNat.dvd_iff.mp (ramificationIndex_truncNonneg_dvd B.φ₂)).trans (Nat.dvd_lcm_left _ _))
    ((PNat.dvd_iff.mp (ramificationIndex_truncNonneg_dvd B.φ₃)).trans (Nat.dvd_lcm_right _ _))

/-- `deg(B) ≤ ν(B)`. -/
theorem branchDegree_le_ramificationIndex (B : SpaceInfinityBranch) :
    (branchDegree B : ℕ) ≤ (branchRamificationIndex B : ℕ) :=
  Nat.le_of_dvd (branchRamificationIndex B).2
    (PNat.dvd_iff.mp (branchDegree_dvd_ramificationIndex B))

/-! ### Algebraic Space Curves, Plane Curves, Projective Closure, and Projections -/

/-- Affine zero locus in `ℂ³` of an ideal `I ⊆ ℂ[x₁, x₂, x₃]`. -/
noncomputable def spaceCurveLocus (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Set (Fin 3 → ℂ) :=
  MvPolynomial.zeroLocus ℂ I

@[simp]
theorem mem_spaceCurveLocus {I : Ideal (MvPolynomial (Fin 3) ℂ)} {x : Fin 3 → ℂ} :
    x ∈ spaceCurveLocus I ↔ ∀ p ∈ I, MvPolynomial.eval x p = 0 := by
  rw [spaceCurveLocus]
  simp [MvPolynomial.zeroLocus, MvPolynomial.aeval_def, MvPolynomial.eval₂_id]

/-- Affine zero locus in unitary `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def spaceCurveEuclidean (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    Set (EuclideanSpace ℂ (Fin 3)) :=
  (EuclideanSpace.equiv (Fin 3) ℂ) ⁻¹' spaceCurveLocus I

@[simp]
theorem mem_spaceCurveEuclidean {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {x : EuclideanSpace ℂ (Fin 3)} :
    x ∈ spaceCurveEuclidean I ↔ (fun i ↦ x i) ∈ spaceCurveLocus I := by
  rw [spaceCurveEuclidean]
  rfl

/-- Affine zero locus in `ℂ²` of a bivariate polynomial `f ∈ ℂ[x₁, x₂]`. -/
noncomputable def planeCurveLocus (f : MvPolynomial (Fin 2) ℂ) : Set (Fin 2 → ℂ) :=
  TauCeti.affineZeroLocus (fun _ : Unit ↦ f)

@[simp]
theorem mem_planeCurveLocus {f : MvPolynomial (Fin 2) ℂ} {x : Fin 2 → ℂ} :
    x ∈ planeCurveLocus f ↔ MvPolynomial.eval x f = 0 := by
  rw [planeCurveLocus]
  simp [TauCeti.mem_affineZeroLocus]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Projective closure `C* ⊆ ℙ³(ℂ)` of `V(I)` via homogenization in the fourth coordinate `x₄`
(index `3 : Fin 4`). -/
noncomputable def projectiveClosure (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    Set (ℙ ℂ (Fin 4 → ℂ)) :=
  TauCeti.complexProjectiveZeroLocus
    (fun p : (I.homogenization 3).toIdeal ↦ (p : MvPolynomial (Fin 4) ℂ))

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem mem_projectiveClosure_iff {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {L : ℙ ℂ (Fin 4 → ℂ)} :
    L ∈ projectiveClosure I ↔
      ∀ (d : ℕ) (p : MvPolynomial (Fin 4) ℂ),
        p.IsHomogeneous d → TauCeti.dehomogenize 3 p ∈ I →
          ∀ v ∈ L.submodule, MvPolynomial.eval v p = 0 := by
  rw [projectiveClosure]
  simp only [TauCeti.mem_complexProjectiveZeroLocus, Subtype.forall]
  constructor
  · intro h d p hp hdeh v hv
    exact h p ((Ideal.mem_homogenization_iff_of_isHomogeneous hp).mpr hdeh) v hv
  · intro h p hp v hv
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    exact h d (MvPolynomial.homogeneousComponent d p)
      (MvPolynomial.homogeneousComponent_isHomogeneous d p)
      (Ideal.mem_homogenization_iff.mp hp d) v hv

/-- Standing assumption (L279, L653, L783): every point at infinity (`x₄ = 0`) of the projective
closure `C*` has the form `(1 : m₂ : m₃ : 0)`, i.e., `x₁ ≠ 0`. -/
def HasAllInfinityPointsStandard (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  ∀ L ∈ projectiveClosure I, ∀ v ∈ L.submodule, v ≠ 0 → v 3 = 0 → v 0 ≠ 0

theorem hasAllInfinityPointsStandard_iff (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    HasAllInfinityPointsStandard I ↔
      ∀ L ∈ projectiveClosure I, ∀ v ∈ L.submodule, v ≠ 0 → v 3 = 0 → v 0 ≠ 0 := by
  rw [HasAllInfinityPointsStandard]

/-- An ideal `I ⊆ ℂ[x₁, x₂, x₃]` defines an **algebraic space curve** over `ℂ` (with non-vertical
1-dimensional locus) when its affine zero locus is infinite, contains no vertical hyperplane
`x₁ = c`, and `I` contains nonzero elimination polynomials in `(x₁, x₂)` (of positive degree in
`x₂`) and in `(x₁, x₃)` (of positive degree in `x₃`). -/
def IsAlgebraicSpaceCurve (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  (spaceCurveLocus I).Infinite ∧
    (∀ c : ℂ, ¬ ({x : Fin 3 → ℂ | x 0 = c} ⊆ spaceCurveLocus I)) ∧
    (∃ p₁ : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.rename ![0, 1] p₁ ∈ I ∧ 0 < MvPolynomial.degreeOf 1 p₁) ∧
    (∃ p₂ : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.rename ![0, 2] p₂ ∈ I ∧ 0 < MvPolynomial.degreeOf 1 p₂)

theorem isAlgebraicSpaceCurve_iff (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    IsAlgebraicSpaceCurve I ↔
      (spaceCurveLocus I).Infinite ∧
        (∀ c : ℂ, ¬ ({x : Fin 3 → ℂ | x 0 = c} ⊆ spaceCurveLocus I)) ∧
        (∃ p₁ : MvPolynomial (Fin 2) ℂ,
          MvPolynomial.rename ![0, 1] p₁ ∈ I ∧ 0 < MvPolynomial.degreeOf 1 p₁) ∧
        (∃ p₂ : MvPolynomial (Fin 2) ℂ,
          MvPolynomial.rename ![0, 2] p₂ ∈ I ∧ 0 < MvPolynomial.degreeOf 1 p₂) := by
  rw [IsAlgebraicSpaceCurve]

/-- Valid `x₃`-axis projection of a space curve `V(I)` onto the plane curve `V(f^p)` with
birational lift `h(x₁, x₂) = h₁(x₁, x₂) / h₂(x₁, x₂)` (Subsection
`\ref{Sub-computationinfinitybranches}`):
1. Every point `(x₁, x₂, x₃) ∈ V(I)` projects to `(x₁, x₂) ∈ V(f^p)` and satisfies
   `h₂(x₁, x₂) * x₃ - h₁(x₁, x₂) = 0`.
2. Conversely, wherever `h₂(x₁, x₂) ≠ 0`, every point with `(x₁, x₂) ∈ V(f^p)` and
   `h₂(x₁, x₂) * x₃ - h₁(x₁, x₂) = 0` belongs to `V(I)`. -/
def IsValidX3Projection (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (fp h₁ h₂ : MvPolynomial (Fin 2) ℂ) : Prop :=
  (∀ x ∈ spaceCurveLocus I,
      ![x 0, x 1] ∈ planeCurveLocus fp ∧
        MvPolynomial.eval ![x 0, x 1] h₂ * x 2 - MvPolynomial.eval ![x 0, x 1] h₁ = 0) ∧
    (∀ x : Fin 3 → ℂ,
      ![x 0, x 1] ∈ planeCurveLocus fp →
      MvPolynomial.eval ![x 0, x 1] h₂ ≠ 0 →
      MvPolynomial.eval ![x 0, x 1] h₂ * x 2 - MvPolynomial.eval ![x 0, x 1] h₁ = 0 →
      x ∈ spaceCurveLocus I)

theorem isValidX3Projection_iff (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (fp h₁ h₂ : MvPolynomial (Fin 2) ℂ) :
    IsValidX3Projection I fp h₁ h₂ ↔
      (∀ x ∈ spaceCurveLocus I,
          ![x 0, x 1] ∈ planeCurveLocus fp ∧
            MvPolynomial.eval ![x 0, x 1] h₂ * x 2 - MvPolynomial.eval ![x 0, x 1] h₁ = 0) ∧
        (∀ x : Fin 3 → ℂ,
          ![x 0, x 1] ∈ planeCurveLocus fp →
          MvPolynomial.eval ![x 0, x 1] h₂ ≠ 0 →
          MvPolynomial.eval ![x 0, x 1] h₂ * x 2 - MvPolynomial.eval ![x 0, x 1] h₁ = 0 →
          x ∈ spaceCurveLocus I) := by
  rw [IsValidX3Projection]

/-! ### Branch Membership, Convergence, Approaching Curves, Degree, and g-Asymptotes -/

/-- `B` is an infinity branch of the space curve `V(I)` if there exists `M > 0` such that
`(z, r₂(z), r₃(z)) ∈ V(I)` for all `z ∈ ℂ` with `‖z‖ > M` (Definition `\ref{D-infinitybranch}`). -/
def IsSpaceInfinityBranchOf (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (B : SpaceInfinityBranch) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → spaceBranchCoords B z ∈ spaceCurveLocus I

theorem isSpaceInfinityBranchOf_iff (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (B : SpaceInfinityBranch) :
    IsSpaceInfinityBranchOf I B ↔
      ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → spaceBranchCoords B z ∈ spaceCurveLocus I := by
  rw [IsSpaceInfinityBranchOf]

/-- `Bp` is an infinity branch of the plane curve `V(f)` if there exists `M > 0` such that
`(z, r₂(z)) ∈ V(f)` for all `z ∈ ℂ` with `‖z‖ > M`. -/
def IsPlaneInfinityBranchOf (f : MvPolynomial (Fin 2) ℂ) (Bp : PlaneInfinityBranch) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → planeBranchCoords Bp z ∈ planeCurveLocus f

theorem isPlaneInfinityBranchOf_iff (f : MvPolynomial (Fin 2) ℂ) (Bp : PlaneInfinityBranch) :
    IsPlaneInfinityBranchOf f Bp ↔
      ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → planeBranchCoords Bp z ∈ planeCurveLocus f := by
  rw [IsPlaneInfinityBranchOf]

/-- Two space infinity branches `B₁` and `B₂` **converge** if the unitary distance between
`(r₂(z), r₃(z))` and `(r̄₂(z), r̄₃(z))` tends to `0` as `‖z‖ → ∞`
(Definition `\ref{D-distance0}`). -/
def BranchesConverge (B₁ B₂ : SpaceInfinityBranch) : Prop :=
  Tendsto (fun z : ℂ ↦ dist (branchTail B₁ z) (branchTail B₂ z)) (cobounded ℂ) (𝓝 0)

theorem branchesConverge_iff (B₁ B₂ : SpaceInfinityBranch) :
    BranchesConverge B₁ B₂ ↔
      Tendsto (fun z : ℂ ↦ dist (branchTail B₁ z) (branchTail B₂ z)) (cobounded ℂ) (𝓝 0) := by
  rw [BranchesConverge]

/-- The curve `V(J)` **approaches** the branch `B` if `V(J)` is nonempty and
`Metric.infDist (z, r₂(z), r₃(z)) V(J) → 0` as `‖z‖ → ∞` (Definition `\ref{D-distance1}`).
Nonemptiness guards against the totalized default `Metric.infDist x ∅ = 0`. -/
def ApproachesAt (J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) : Prop :=
  (spaceCurveLocus J).Nonempty ∧
    Tendsto (fun z : ℂ ↦ Metric.infDist (branchPoint B z) (spaceCurveEuclidean J))
      (cobounded ℂ) (𝓝 0)

theorem approachesAt_iff (J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) :
    ApproachesAt J B ↔
      (spaceCurveLocus J).Nonempty ∧
        Tendsto (fun z : ℂ ↦ Metric.infDist (branchPoint B z) (spaceCurveEuclidean J))
          (cobounded ℂ) (𝓝 0) := by
  rw [ApproachesAt]

/-- Two space curves `V(I)` and `V(J)` **approach each other** if `V(J)` approaches `V(I)` at
some infinity branch `B` of `V(I)`. -/
def CurvesApproach (I J : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  ∃ B : SpaceInfinityBranch, IsSpaceInfinityBranchOf I B ∧ ApproachesAt J B

theorem curvesApproach_iff (I J : Ideal (MvPolynomial (Fin 3) ℂ)) :
    CurvesApproach I J ↔
      ∃ B : SpaceInfinityBranch, IsSpaceInfinityBranchOf I B ∧ ApproachesAt J B := by
  rw [CurvesApproach]

/-- An affine hyperplane `{x ∈ ℂ³ | ∑ aᵢ xᵢ = b}` with `a ≠ 0`. -/
def IsAffineHyperplane (H : Set (Fin 3 → ℂ)) : Prop :=
  ∃ (a : Fin 3 → ℂ) (b : ℂ), a ≠ 0 ∧ H = {x : Fin 3 → ℂ | ∑ i : Fin 3, a i * x i = b}

theorem isAffineHyperplane_iff (H : Set (Fin 3 → ℂ)) :
    IsAffineHyperplane H ↔
      ∃ (a : Fin 3 → ℂ) (b : ℂ), a ≠ 0 ∧
        H = {x : Fin 3 → ℂ | ∑ i : Fin 3, a i * x i = b} := by
  rw [IsAffineHyperplane]

/-- The coordinate hyperplane `{x ∈ ℂ³ | x₀ = z}` is an affine hyperplane. -/
theorem isAffineHyperplane_coordZero (z : ℂ) :
    IsAffineHyperplane {x : Fin 3 → ℂ | x 0 = z} := by
  refine ⟨![1, 0, 0], z, ?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · ext x
    simp [Fin.sum_univ_three]

/-- Geometric hyperplane degree of a subset `S ⊆ ℂ³` in `ℕ∞`: the supremum of `(S ∩ H).encard`
over all affine hyperplanes `H ⊆ ℂ³` meeting `S` in finitely many points. -/
noncomputable def curveDegree (S : Set (Fin 3 → ℂ)) : ℕ∞ :=
  ⨆ (H : Set (Fin 3 → ℂ)) (_ : IsAffineHyperplane H) (_ : (S ∩ H).Finite), (S ∩ H).encard

theorem curveDegree_def (S : Set (Fin 3 → ℂ)) :
    curveDegree S =
      ⨆ (H : Set (Fin 3 → ℂ)) (_ : IsAffineHyperplane H) (_ : (S ∩ H).Finite),
        (S ∩ H).encard := by
  rw [curveDegree]

theorem le_curveDegree_of_inter_finite {S H : Set (Fin 3 → ℂ)}
    (hH : IsAffineHyperplane H) (hfin : (S ∩ H).Finite) :
    (S ∩ H).encard ≤ curveDegree S := by
  rw [curveDegree_def]
  exact le_iSup_of_le H (le_iSup_of_le hH (le_iSup_of_le hfin le_rfl))

theorem curveDegree_le_of_forall {S : Set (Fin 3 → ℂ)} {d : ℕ∞}
    (h : ∀ H, IsAffineHyperplane H → (S ∩ H).Finite → (S ∩ H).encard ≤ d) :
    curveDegree S ≤ d := by
  rw [curveDegree_def]
  exact iSup_le fun H ↦ iSup_le fun hH ↦ iSup_le fun hfin ↦ h H hH hfin

/-- A space curve `V(I)` is a **perfect curve** if it cannot be approached by any algebraic space
curve of strictly smaller degree (Definition `\ref{D-perfect-curve}`). -/
def IsPerfectCurve (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  IsAlgebraicSpaceCurve I ∧
    ∀ J : Ideal (MvPolynomial (Fin 3) ℂ),
      IsAlgebraicSpaceCurve J → CurvesApproach I J →
        curveDegree (spaceCurveLocus I) ≤ curveDegree (spaceCurveLocus J)

theorem isPerfectCurve_iff (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    IsPerfectCurve I ↔
      IsAlgebraicSpaceCurve I ∧
        ∀ J : Ideal (MvPolynomial (Fin 3) ℂ),
          IsAlgebraicSpaceCurve J → CurvesApproach I J →
            curveDegree (spaceCurveLocus I) ≤ curveDegree (spaceCurveLocus J) := by
  rw [IsPerfectCurve]

/-- A **g-asymptote** (generalized asymptote) of a curve `V(I)` at an infinity branch `B` is a
perfect curve `V(J)` that approaches `V(I)` at `B` (Definition `\ref{D-asymptote}`). -/
def IsGAsymptote (I J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) : Prop :=
  IsSpaceInfinityBranchOf I B ∧ IsPerfectCurve J ∧ ApproachesAt J B

theorem isGAsymptote_iff (I J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) :
    IsGAsymptote I J B ↔
      IsSpaceInfinityBranchOf I B ∧ IsPerfectCurve J ∧ ApproachesAt J B := by
  rw [IsGAsymptote]

end Papers.arxiv_2503_03390
