module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SingularSturmLiouville.Defs
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions for NSBF Spherically Symmetric Transmission Eigenvalue Problems

This module defines the core mathematical objects, differential equations, fundamental solutions,
Neumann series of Bessel functions (NSBF) partial sums and recursive coefficients, the
non-standard Liouville transformation, and the direct and inverse characteristic functions for the
spherically symmetric interior transmission eigenvalue problem.

## Main declarations

* `Papers.arxiv_2507_16554.IsClassicalSLSol`, `Papers.arxiv_2507_16554.slPrimitive`,
  `Papers.arxiv_2507_16554.slPhi`, `Papers.arxiv_2507_16554.slS`,
  `Papers.arxiv_2507_16554.slT`: classical Sturm–Liouville equation `-y'' + q(x) y = ρ² y` on
  `[0, L]` (`0 < L`) and its canonical fundamental solutions `φ(ρ, x)`, `S(ρ, x)`, and `T(ρ, x)`.
* `Papers.arxiv_2507_16554.complexSinc`, `Papers.arxiv_2507_16554.sphericalBesselOddKernel`,
  `Papers.arxiv_2507_16554.nsbfPartialS`, `Papers.arxiv_2507_16554.nsbfPartialPhi`,
  `Papers.arxiv_2507_16554.nsbfPartialT`: entire complex sinc and odd spherical Bessel kernels
  together with the truncated NSBF partial sums `S_N`, `φ_N`, and `T_N`.
* `Papers.arxiv_2507_16554.nsbfCoeffG0`, `Papers.arxiv_2507_16554.nsbfCoeffS0`,
  `Papers.arxiv_2507_16554.nsbfOmega`, `Papers.arxiv_2507_16554.nsbfRecSigma`,
  `Papers.arxiv_2507_16554.nsbfRecCoeffG`, `Papers.arxiv_2507_16554.nsbfRecCoeffS`: zeroth
  NSBF coefficients, integrated potential `ω(x)`, and the recursive integration procedure.
* `Papers.arxiv_2507_16554.IsAdmissibleRefractiveIndex`,
  `Papers.arxiv_2507_16554.IsRadialTEPSol`, `Papers.arxiv_2507_16554.charFuncD0`,
  `Papers.arxiv_2507_16554.IsTransmissionEigenvalue`: radial transmission eigenvalue problem and
  its characteristic function `D₀(k)`.
* `Papers.arxiv_2507_16554.liouvilleZeta`, `Papers.arxiv_2507_16554.liouvilleDelta`,
  `Papers.arxiv_2507_16554.liouvilleRadius`, `Papers.arxiv_2507_16554.liouvillePotential`,
  `Papers.arxiv_2507_16554.charCoeffA`, `Papers.arxiv_2507_16554.charCoeffB`,
  `Papers.arxiv_2507_16554.truncCharFuncD0`: the Liouville coordinate transformation `ζ(r)`,
  transformed interval length `δ`, inverse coordinate `r(ζ)`, transformed potential `p(ζ)`, and
  truncated characteristic function `D_{0,N}(k)`.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Section 2 (`eq:PrincipalEq`–`RemarkAbelForS`), Section 3
  (`eq:MainSL`–`eq:NewCharEq`), and Section 4 (`eq:NewCharEqTrunca`–`eq:LAstSystem`).

## Formalization Notes

None in this definitions module; see `LiouvilleTransform.lean` and `README.md#formalization-notes`
for sign and scaling
discrepancies in intermediate display equations of Section 3.
-/

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_16554

public section

/-! ### Classical Sturm–Liouville Equations and Fundamental Solutions -/

/-- Classical twice-differentiable Sturm–Liouville solution `-y'' + q(x) y = lam * y` on
`[0, L]` (`0 < L`), formulated using derivatives within `[0, L]`. -/
def IsClassicalSLSol (L : ℝ) (q : ℝ → ℝ) (lam : ℂ) (y : ℝ → ℂ) : Prop :=
  0 < L ∧ ContinuousOn q (Icc 0 L) ∧
    (∀ x ∈ Icc 0 L, HasDerivWithinAt y (derivWithin y (Icc 0 L) x) (Icc 0 L) x) ∧
    (∀ x ∈ Icc 0 L,
      HasDerivWithinAt (derivWithin y (Icc 0 L)) (((q x : ℂ) - lam) * y x) (Icc 0 L) x)

@[simp, grind =]
theorem isClassicalSLSol_iff {L : ℝ} {q : ℝ → ℝ} {lam : ℂ} {y : ℝ → ℂ} :
    IsClassicalSLSol L q lam y ↔
      0 < L ∧ ContinuousOn q (Icc 0 L) ∧
        (∀ x ∈ Icc 0 L, HasDerivWithinAt y (derivWithin y (Icc 0 L) x) (Icc 0 L) x) ∧
        (∀ x ∈ Icc 0 L,
          HasDerivWithinAt (derivWithin y (Icc 0 L)) (((q x : ℂ) - lam) * y x) (Icc 0 L) x) :=
  Iff.rfl

/-- Any function continuous on `[0, L]` belongs to `L²(0, L)`. -/
theorem memLp_of_continuousOn {L : ℝ} {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 L)) :
    MemLp q 2 (volume.restrict (Ioc 0 L)) := by
  have hae : AEStronglyMeasurable q (volume.restrict (Ioc 0 L)) :=
    (hq.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  refine MemLp.of_bound hae C ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
  exact Eventually.of_forall fun x hx ↦ hC x ⟨hx.1.le, hx.2⟩

/-- Any function in `L²(0, L)` (`0 ≤ L`) is interval-integrable on `[0, L]`. -/
theorem intervalIntegrable_of_memLp {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) : IntervalIntegrable q volume 0 L := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr (hq.integrable one_le_two)

/-- Primitive `σ(x) = ∫ t in 0..x, q(t)` linking a Sturm–Liouville potential `q ∈ L²(0, L)` to
the Savchuk–Shkalikov Carathéodory representation. -/
noncomputable def slPrimitive (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, q t

theorem slPrimitive_def (q : ℝ → ℝ) :
    slPrimitive q = fun x ↦ ∫ t in (0 : ℝ)..x, q t := by
  ext x; simp [slPrimitive]

@[simp, grind =]
theorem slPrimitive_zero (q : ℝ → ℝ) : slPrimitive q 0 = 0 := by
  simp [slPrimitive]

theorem hasDerivAt_slPrimitive {L : ℝ} {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 L))
    {x : ℝ} (hx : x ∈ Ioo 0 L) : HasDerivAt (slPrimitive q) (q x) x := by
  have hint : IntervalIntegrable q volume 0 L :=
    hq.intervalIntegrable_of_Icc (hx.1.trans hx.2).le
  have hsub := uIcc_subset_uIcc_left (uIcc_of_le (hx.1.trans hx.2).le ▸ Ioo_subset_Icc_self hx)
  have hcat := hq.continuousAt (Icc_mem_nhds hx.1 hx.2)
  exact intervalIntegral.integral_hasDerivAt_right (hint.mono_set hsub)
    ((hq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx) hcat

theorem continuousOn_slPrimitive {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) : ContinuousOn (slPrimitive q) (Icc 0 L) := by
  have hint : IntervalIntegrable q volume 0 L := intervalIntegrable_of_memLp hL hq
  exact uIcc_of_le hL ▸
    (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc).congr fun _ _ ↦ rfl

theorem memLp_slPrimitive {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) :
    MemLp (slPrimitive q) 2 (volume.restrict (Ioc 0 L)) :=
  memLp_of_continuousOn (continuousOn_slPrimitive hL hq)

/-- Canonical cosine-type Sturm–Liouville solution `φ(ρ, x)` on `[0, L]` satisfying
`φ(ρ, 0) = 1` and `φ'(ρ, 0) = 0`. -/
noncomputable def slPhi (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  SingularSturmLiouville.fundC L (slPrimitive q) x (ρ ^ 2)

theorem slPhi_apply (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    slPhi L q ρ x = SingularSturmLiouville.fundC L (slPrimitive q) x (ρ ^ 2) := by
  simp [slPhi]

/-- Canonical sine-type Sturm–Liouville solution `S(ρ, x)` on `[0, L]` satisfying
`S(ρ, 0) = 0` and `S'(ρ, 0) = 1`. -/
noncomputable def slS (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  SingularSturmLiouville.fundS L (slPrimitive q) x (ρ ^ 2)

theorem slS_apply (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    slS L q ρ x = SingularSturmLiouville.fundS L (slPrimitive q) x (ρ ^ 2) := by
  simp [slS]

/-- Canonical right-endpoint Sturm–Liouville solution `T(ρ, x)` on `[0, L]` satisfying
`T(ρ, L) = 0` and `T'(ρ, L) = 1`, defined via the fundamental basis `{φ, S}`. -/
noncomputable def slT (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  slPhi L q ρ L * slS L q ρ x - slPhi L q ρ x * slS L q ρ L

theorem slT_def (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    slT L q ρ x = slPhi L q ρ L * slS L q ρ x - slPhi L q ρ x * slS L q ρ L := by
  simp [slT]

@[simp, grind =]
theorem slPhi_zero (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) : slPhi L q ρ 0 = 1 := by
  simp [slPhi]

@[simp, grind =]
theorem slS_zero (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) : slS L q ρ 0 = 0 := by
  simp [slS]

@[simp, grind =]
theorem slT_right (L : ℝ) (q : ℝ → ℝ) (ρ : ℂ) : slT L q ρ L = 0 := by
  simp [slT]

theorem differentiable_slPhi {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ slPhi L q ρ x) :=
  (SingularSturmLiouville.differentiable_fundC hL (memLp_slPrimitive hL hq) hx).comp
    (differentiable_id.pow 2)

theorem differentiable_slS {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ slS L q ρ x) :=
  (SingularSturmLiouville.differentiable_fundS hL (memLp_slPrimitive hL hq) hx).comp
    (differentiable_id.pow 2)

theorem differentiable_slT {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Differentiable ℂ (fun ρ ↦ slT L q ρ x) := by
  have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  exact ((differentiable_slPhi hL hq hLmem).mul (differentiable_slS hL hq hx)).sub
    ((differentiable_slPhi hL hq hx).mul (differentiable_slS hL hq hLmem))

theorem slPhi_conj {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) (ρ : ℂ) :
    slPhi L q (starRingEnd ℂ ρ) x = starRingEnd ℂ (slPhi L q ρ x) := by
  simp only [slPhi]; rw [← map_pow]
  exact SingularSturmLiouville.fundC_conj hL (memLp_slPrimitive hL hq) hx (ρ ^ 2)

theorem slS_conj {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) (ρ : ℂ) :
    slS L q (starRingEnd ℂ ρ) x = starRingEnd ℂ (slS L q ρ x) := by
  simp only [slS]; rw [← map_pow]
  exact SingularSturmLiouville.fundS_conj hL (memLp_slPrimitive hL hq) hx (ρ ^ 2)

/-! ### Entire Sinc / Odd Spherical Bessel Kernels and NSBF Partial Sums -/

/-- Entire complex sinc function `dslope Complex.sin 0 z`, equal to `sin z / z` for `z ≠ 0` and `1`
at `z = 0`. -/
noncomputable def complexSinc (z : ℂ) : ℂ :=
  dslope Complex.sin 0 z

theorem complexSinc_def : complexSinc = dslope Complex.sin 0 := by
  ext z; simp [complexSinc]

@[simp, grind =]
theorem complexSinc_zero : complexSinc 0 = 1 := by
  simp [complexSinc]

theorem complexSinc_of_ne_zero {z : ℂ} (hz : z ≠ 0) : complexSinc z = Complex.sin z / z := by
  simp [complexSinc, dslope_of_ne _ hz, slope_def_field]

@[simp]
theorem mul_complexSinc (z : ℂ) : z * complexSinc z = Complex.sin z := by
  simpa [complexSinc] using sub_smul_dslope Complex.sin 0 z

theorem differentiable_complexSinc : Differentiable ℂ complexSinc := by
  intro z
  exact (Complex.analyticOnNhd_sin.dslope 0).differentiableOn.differentiableAt Filter.univ_mem

/-- Entire removable-singularity kernel
`dslope (Complex.sphericalBesselJ (2 * n + 1)) 0 (ρ * x) * x`, equal to `j_{2n+1}(ρ x) / ρ` for
`ρ ≠ 0`, `x / 3` at `ρ = 0, n = 0`, and `0` at `ρ = 0, n ≥ 1`. -/
noncomputable def sphericalBesselOddKernel (n : ℕ) (x ρ : ℂ) : ℂ :=
  dslope (Complex.sphericalBesselJ (2 * n + 1)) 0 (ρ * x) * x

theorem sphericalBesselOddKernel_def (n : ℕ) (x ρ : ℂ) :
    sphericalBesselOddKernel n x ρ =
      dslope (Complex.sphericalBesselJ (2 * n + 1)) 0 (ρ * x) * x := by
  simp [sphericalBesselOddKernel]

@[simp, grind =]
theorem sphericalBesselOddKernel_zero_arg (n : ℕ) (x : ℂ) :
    sphericalBesselOddKernel n x 0 = if n = 0 then x / 3 else 0 := by
  simp only [sphericalBesselOddKernel, zero_mul, dslope_same,
    (Complex.hasDerivAt_sphericalBesselJ_zero (2 * n + 1)).deriv]
  by_cases hn : n = 0
  · subst hn; simp [div_eq_mul_inv, mul_comm]
  · simp [hn]

theorem sphericalBesselOddKernel_of_ne_zero (n : ℕ) (x : ℂ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    sphericalBesselOddKernel n x ρ = Complex.sphericalBesselJ (2 * n + 1) (ρ * x) / ρ := by
  by_cases hx : x = 0
  · simp [sphericalBesselOddKernel, hx, Complex.sphericalBesselJ_succ_zero_arg]
  · have hρx : ρ * x ≠ 0 := mul_ne_zero hρ hx
    rw [sphericalBesselOddKernel, dslope_of_ne _ hρx, slope_def_field]
    simp only [sub_zero, Complex.sphericalBesselJ_succ_zero_arg]
    field_simp

theorem differentiable_sphericalBesselOddKernel (n : ℕ) (x : ℂ) :
    Differentiable ℂ (sphericalBesselOddKernel n x) := by
  have han : AnalyticOnNhd ℂ (Complex.sphericalBesselJ (2 * n + 1)) univ :=
    fun z _ ↦ (Complex.differentiable_sphericalBesselJ (2 * n + 1)).analyticAt z
  have hd : Differentiable ℂ (dslope (Complex.sphericalBesselJ (2 * n + 1)) 0) :=
    fun z ↦ (han.dslope 0).differentiableOn.differentiableAt Filter.univ_mem
  exact (hd.comp (differentiable_id.mul_const x)).mul_const x

/-- Truncated NSBF partial sum `S_N(ρ, x)` for the sine-type Sturm–Liouville solution, extended
holomorphically across `ρ = 0`. -/
noncomputable def nsbfPartialS (N : ℕ) (s : ℕ → ℂ) (ρ : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * complexSinc (ρ * (x : ℂ)) +
    ∑ n ∈ Finset.range N, s n * sphericalBesselOddKernel n (x : ℂ) ρ

theorem nsbfPartialS_apply (N : ℕ) (s : ℕ → ℂ) (ρ : ℂ) (x : ℝ) :
    nsbfPartialS N s ρ x =
      (x : ℂ) * complexSinc (ρ * (x : ℂ)) +
        ∑ n ∈ Finset.range N, s n * sphericalBesselOddKernel n (x : ℂ) ρ := by
  simp [nsbfPartialS]

/-- Truncated NSBF partial sum `φ_N(ρ, x)` for the cosine-type Sturm–Liouville solution. -/
noncomputable def nsbfPartialPhi (N : ℕ) (g : ℕ → ℂ) (ρ : ℂ) (x : ℝ) : ℂ :=
  Complex.cos (ρ * (x : ℂ)) +
    ∑ n ∈ Finset.range N, g n * Complex.sphericalBesselJ (2 * n) (ρ * (x : ℂ))

theorem nsbfPartialPhi_apply (N : ℕ) (g : ℕ → ℂ) (ρ : ℂ) (x : ℝ) :
    nsbfPartialPhi N g ρ x =
      Complex.cos (ρ * (x : ℂ)) +
        ∑ n ∈ Finset.range N, g n * Complex.sphericalBesselJ (2 * n) (ρ * (x : ℂ)) := by
  simp [nsbfPartialPhi]

/-- Truncated NSBF partial sum `T_N(ρ, x)` for the right-endpoint Sturm–Liouville solution on
`[0, L]`. -/
noncomputable def nsbfPartialT (N : ℕ) (L : ℝ) (t : ℕ → ℂ) (ρ : ℂ) (x : ℝ) : ℂ :=
  ((x - L : ℝ) : ℂ) * complexSinc (ρ * ((x - L : ℝ) : ℂ)) +
    ∑ n ∈ Finset.range N, t n * sphericalBesselOddKernel n ((L - x : ℝ) : ℂ) ρ

theorem nsbfPartialT_apply (N : ℕ) (L : ℝ) (t : ℕ → ℂ) (ρ : ℂ) (x : ℝ) :
    nsbfPartialT N L t ρ x =
      ((x - L : ℝ) : ℂ) * complexSinc (ρ * ((x - L : ℝ) : ℂ)) +
        ∑ n ∈ Finset.range N, t n * sphericalBesselOddKernel n ((L - x : ℝ) : ℂ) ρ := by
  simp [nsbfPartialT]

theorem nsbfPartialS_of_ne_zero (N : ℕ) (s : ℕ → ℂ) {ρ : ℂ} (hρ : ρ ≠ 0) (x : ℝ) :
    nsbfPartialS N s ρ x =
      Complex.sin (ρ * (x : ℂ)) / ρ +
        (1 / ρ) * ∑ n ∈ Finset.range N,
          s n * Complex.sphericalBesselJ (2 * n + 1) (ρ * (x : ℂ)) := by
  simp only [nsbfPartialS]
  by_cases hx : x = 0
  · subst hx
    simp [sphericalBesselOddKernel, Complex.sphericalBesselJ_succ_zero_arg]
  · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hρx : ρ * (x : ℂ) ≠ 0 := mul_ne_zero hρ hx'
    rw [complexSinc_of_ne_zero hρx]
    simp_rw [sphericalBesselOddKernel_of_ne_zero _ _ hρ]
    rw [Finset.mul_sum]
    have h1 : (x : ℂ) * (Complex.sin (ρ * (x : ℂ)) / (ρ * (x : ℂ))) =
        Complex.sin (ρ * (x : ℂ)) / ρ := by field_simp
    rw [h1]; congr 1; apply Finset.sum_congr rfl; intro n _; ring

theorem differentiable_nsbfPartialS (N : ℕ) (s : ℕ → ℂ) (x : ℝ) :
    Differentiable ℂ (fun ρ ↦ nsbfPartialS N s ρ x) :=
  ((differentiable_complexSinc.comp (differentiable_id.mul_const (x : ℂ))).const_mul (x : ℂ)).add
    (Differentiable.fun_sum fun n _ ↦
      (differentiable_sphericalBesselOddKernel n (x : ℂ)).const_mul (s n))

theorem differentiable_nsbfPartialPhi (N : ℕ) (g : ℕ → ℂ) (x : ℝ) :
    Differentiable ℂ (fun ρ ↦ nsbfPartialPhi N g ρ x) :=
  (Complex.differentiable_cos.comp (differentiable_id.mul_const (x : ℂ))).add
    (Differentiable.fun_sum fun n _ ↦
      ((Complex.differentiable_sphericalBesselJ (2 * n)).comp
        (differentiable_id.mul_const (x : ℂ))).const_mul (g n))

theorem differentiable_nsbfPartialT (N : ℕ) (L : ℝ) (t : ℕ → ℂ) (x : ℝ) :
    Differentiable ℂ (fun ρ ↦ nsbfPartialT N L t ρ x) :=
  ((differentiable_complexSinc.comp
    (differentiable_id.mul_const ((x - L : ℝ) : ℂ))).const_mul ((x - L : ℝ) : ℂ)).add
    (Differentiable.fun_sum fun n _ ↦
      (differentiable_sphericalBesselOddKernel n ((L - x : ℝ) : ℂ)).const_mul (t n))

/-! ### Zeroth NSBF Coefficients, Integrated Potential, and Recursive Formulas -/

/-- Zeroth cosine-type NSBF coefficient `g₀(x) = φ(0, x) - 1`. -/
noncomputable def nsbfCoeffG0 (L : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℂ :=
  slPhi L q 0 x - 1

theorem nsbfCoeffG0_apply (L : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    nsbfCoeffG0 L q x = slPhi L q 0 x - 1 := by
  simp [nsbfCoeffG0]

/-- Zeroth sine-type NSBF coefficient `s₀(x) = 3 (S(0, x) / x - 1)`. -/
noncomputable def nsbfCoeffS0 (L : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℂ :=
  3 * (slS L q 0 x / (x : ℂ) - 1)

theorem nsbfCoeffS0_apply (L : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    nsbfCoeffS0 L q x = 3 * (slS L q 0 x / (x : ℂ) - 1) := by
  simp [nsbfCoeffS0]

theorem nsbfCoeffG0_eq (L : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    slPhi L q 0 x = nsbfCoeffG0 L q x + 1 := by
  simp [nsbfCoeffG0]

theorem nsbfCoeffS0_eq (L : ℝ) (q : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    slS L q 0 x = (nsbfCoeffS0 L q x / 3 + 1) * (x : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  simp only [nsbfCoeffS0]; field_simp; ring

/-- Integrated potential `ω(x) = (1 / 2) ∫ t in 0..x, q(t)`. -/
noncomputable def nsbfOmega (q : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, q t : ℝ)

theorem nsbfOmega_apply (q : ℝ → ℝ) (x : ℝ) :
    nsbfOmega q x = ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, q t : ℝ) := by
  simp [nsbfOmega]

/-- Uniform strip approximation property of the NSBF partial sums `S_N` and `φ_N` on
`|Im ρ| ≤ C`. -/
def HasUniformNsbfApprox (L : ℝ) (q : ℝ → ℝ) (g s : ℕ → ℝ → ℂ) : Prop :=
  ∀ C > 0, ∀ x ∈ Icc 0 L, ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ρ : ℂ, |ρ.im| ≤ C →
    ‖ρ * slS L q ρ x - ρ * nsbfPartialS N (fun n ↦ s n x) ρ x‖ ≤ ε ∧
      ‖slPhi L q ρ x - nsbfPartialPhi N (fun n ↦ g n x) ρ x‖ ≤ ε

theorem hasUniformNsbfApprox_iff {L : ℝ} {q : ℝ → ℝ} {g s : ℕ → ℝ → ℂ} :
    HasUniformNsbfApprox L q g s ↔
      ∀ C > 0, ∀ x ∈ Icc 0 L, ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ρ : ℂ, |ρ.im| ≤ C →
        ‖ρ * slS L q ρ x - ρ * nsbfPartialS N (fun n ↦ s n x) ρ x‖ ≤ ε ∧
          ‖slPhi L q ρ x - nsbfPartialPhi N (fun n ↦ g n x) ρ x‖ ≤ ε :=
  Iff.rfl

/-- Recursive auxiliary functions `σ_{m-1}(x)` indexed by `m : ℕ` (`m = 0` corresponds to
`σ_{-1}(x) = 1 / (2 x)`, `m = 1` to `σ_0(x) = (f(x) - 1) / 2`, and `m = k + 1` to `σ_k(x)`). -/
noncomputable def nsbfRecSigma (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, x => 1 / (2 * (x : ℂ))
  | 1, x => (f x - 1) / 2
  | k + 2, x =>
    let idx : ℕ := k + 1
    let ck : ℂ := if idx = 1 then 1 else 2 * (2 * (idx : ℂ) - 1)
    let prev : ℝ → ℂ := nsbfRecSigma f k
    let eta : ℝ → ℂ := fun t ↦
      ∫ u in (0 : ℝ)..t, ((u : ℂ) * deriv f u + ((idx : ℂ) - 1) * f u) * prev u
    let theta : ℝ → ℂ := fun t ↦
      ∫ u in (0 : ℝ)..t, (1 / f u ^ 2) * (eta u - (u : ℂ) * f u * prev u)
    ((2 * (idx : ℂ) + 1) / (2 * (idx : ℂ) - 3)) *
      ((x : ℂ) ^ 2 * prev x + ck * f x * theta x)

@[simp, grind =]
theorem nsbfRecSigma_zero (f : ℝ → ℂ) (x : ℝ) :
    nsbfRecSigma f 0 x = 1 / (2 * (x : ℂ)) := by
  simp [nsbfRecSigma]

@[simp, grind =]
theorem nsbfRecSigma_one (f : ℝ → ℂ) (x : ℝ) :
    nsbfRecSigma f 1 x = (f x - 1) / 2 := by
  simp [nsbfRecSigma]

theorem nsbfRecSigma_succ_succ (f : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    nsbfRecSigma f (k + 2) x =
      let idx : ℕ := k + 1
      let ck : ℂ := if idx = 1 then 1 else 2 * (2 * (idx : ℂ) - 1)
      let prev : ℝ → ℂ := nsbfRecSigma f k
      let eta : ℝ → ℂ := fun t ↦
        ∫ u in (0 : ℝ)..t, ((u : ℂ) * deriv f u + ((idx : ℂ) - 1) * f u) * prev u
      let theta : ℝ → ℂ := fun t ↦
        ∫ u in (0 : ℝ)..t, (1 / f u ^ 2) * (eta u - (u : ℂ) * f u * prev u)
      ((2 * (idx : ℂ) + 1) / (2 * (idx : ℂ) - 3)) *
        ((x : ℂ) ^ 2 * prev x + ck * f x * theta x) := by
  simp [nsbfRecSigma]

/-- Recursively generated cosine-type NSBF coefficient `g_n(x) = 2 σ_{2n}(x) / x^{2n}`. -/
noncomputable def nsbfRecCoeffG (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  2 * nsbfRecSigma f (2 * n + 1) x / (x : ℂ) ^ (2 * n)

theorem nsbfRecCoeffG_apply (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    nsbfRecCoeffG f n x = 2 * nsbfRecSigma f (2 * n + 1) x / (x : ℂ) ^ (2 * n) := by
  simp [nsbfRecCoeffG]

/-- Recursively generated sine-type NSBF coefficient `s_n(x) = 2 σ_{2n+1}(x) / x^{2n+1}`. -/
noncomputable def nsbfRecCoeffS (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  2 * nsbfRecSigma f (2 * n + 2) x / (x : ℂ) ^ (2 * n + 1)

theorem nsbfRecCoeffS_apply (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    nsbfRecCoeffS f n x = 2 * nsbfRecSigma f (2 * n + 2) x / (x : ℂ) ^ (2 * n + 1) := by
  simp [nsbfRecCoeffS]

/-! ### Spherically Symmetric Transmission Eigenvalue Problem and Liouville Map -/

/-- Admissibility of a radial refractive index `n : ℝ → ℝ` on `[0, 1]`: strictly positive on
`[0, 1]`, continuously differentiable on `[0, 1]`, and with square-integrable weak second
derivative `n'' ∈ L²(0, 1)`. -/
def IsAdmissibleRefractiveIndex (n : ℝ → ℝ) : Prop :=
  (∀ r ∈ Icc (0 : ℝ) 1, 0 < n r) ∧
    ContDiffOn ℝ 1 n (Icc (0 : ℝ) 1) ∧
    ∃ n2 : ℝ → ℝ, MemLp n2 2 (volume.restrict (Ioc (0 : ℝ) 1)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1,
        derivWithin n (Icc (0 : ℝ) 1) r =
          derivWithin n (Icc (0 : ℝ) 1) 0 + ∫ t in (0 : ℝ)..r, n2 t

@[simp, grind =]
theorem isAdmissibleRefractiveIndex_iff {n : ℝ → ℝ} :
    IsAdmissibleRefractiveIndex n ↔
      (∀ r ∈ Icc (0 : ℝ) 1, 0 < n r) ∧
        ContDiffOn ℝ 1 n (Icc (0 : ℝ) 1) ∧
        ∃ n2 : ℝ → ℝ, MemLp n2 2 (volume.restrict (Ioc (0 : ℝ) 1)) ∧
          ∀ r ∈ Icc (0 : ℝ) 1,
            derivWithin n (Icc (0 : ℝ) 1) r =
              derivWithin n (Icc (0 : ℝ) 1) 0 + ∫ t in (0 : ℝ)..r, n2 t :=
  Iff.rfl

/-- Any strictly positive `C²` function on `[0, 1]` is an admissible refractive index. -/
theorem isAdmissibleRefractiveIndex_of_contDiffOn {n : ℝ → ℝ}
    (hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < n r) (hc2 : ContDiffOn ℝ 2 n (Icc (0 : ℝ) 1)) :
    IsAdmissibleRefractiveIndex n := by
  have hc1 : ContDiffOn ℝ 1 n (Icc (0 : ℝ) 1) := hc2.of_le (by norm_num)
  have hd1 : ContDiffOn ℝ 1 (derivWithin n (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hc2.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  let n2 : ℝ → ℝ := derivWithin (derivWithin n (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)
  have hn2_c : ContinuousOn n2 (Icc (0 : ℝ) 1) :=
    hd1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  refine isAdmissibleRefractiveIndex_iff.mpr
    ⟨hpos, hc1, n2, memLp_of_continuousOn hn2_c, fun r hr ↦ ?_⟩
  have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr.2
  have hint :
      ∫ t in (0 : ℝ)..r, deriv (derivWithin n (Icc (0 : ℝ) 1)) t =
        derivWithin n (Icc (0 : ℝ) 1) r - derivWithin n (Icc (0 : ℝ) 1) 0 :=
    intervalIntegral.integral_deriv_of_contDiffOn_Icc (hd1.mono hsub) hr.1
  have hcongr : ∫ t in (0 : ℝ)..r, n2 t =
      ∫ t in (0 : ℝ)..r, deriv (derivWithin n (Icc (0 : ℝ) 1)) t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hr.1] at ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hr.2⟩
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht1.1 ht1.2)
  linarith [hcongr, hint]

/-- Any positive constant refractive index is admissible. -/
theorem isAdmissibleRefractiveIndex_const {c : ℝ} (hc : 0 < c) :
    IsAdmissibleRefractiveIndex (fun _ ↦ c) :=
  isAdmissibleRefractiveIndex_of_contDiffOn (fun _ _ ↦ hc) contDiffOn_const

/-- Pointwise strict positivity of an admissible refractive index on `[0, 1]`. -/
theorem IsAdmissibleRefractiveIndex.pos {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 < n r :=
  hn.1 r hr

/-- `C¹` regularity of an admissible refractive index on `[0, 1]`. -/
theorem IsAdmissibleRefractiveIndex.contDiffOn {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    ContDiffOn ℝ 1 n (Icc (0 : ℝ) 1) :=
  hn.2.1

/-- Continuity of an admissible refractive index on `[0, 1]`. -/
theorem IsAdmissibleRefractiveIndex.continuousOn {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    ContinuousOn n (Icc (0 : ℝ) 1) :=
  hn.contDiffOn.continuousOn

/-- Continuity of `derivWithin n (Icc 0 1)` on `[0, 1]` for an admissible refractive index. -/
theorem IsAdmissibleRefractiveIndex.continuousOn_derivWithin {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) :
    ContinuousOn (derivWithin n (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  hn.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

/-- Interval differentiability of an admissible refractive index at every point of `[0, 1]`. -/
theorem IsAdmissibleRefractiveIndex.hasDerivWithinAt {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt n (derivWithin n (Icc (0 : ℝ) 1) r) (Icc (0 : ℝ) 1) r :=
  (hn.contDiffOn.differentiableOn one_ne_zero r hr).hasDerivWithinAt

/-- Liouville travel-time coordinate `ζ(r) = ∫ t in r..1, √(n(t))`. -/
noncomputable def liouvilleZeta (n : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in r..(1 : ℝ), Real.sqrt (n t)

theorem liouvilleZeta_def (n : ℝ → ℝ) (r : ℝ) :
    liouvilleZeta n r = ∫ t in r..(1 : ℝ), Real.sqrt (n t) := by
  simp [liouvilleZeta]

@[simp, grind =]
theorem liouvilleZeta_one (n : ℝ → ℝ) : liouvilleZeta n 1 = 0 := by
  simp [liouvilleZeta]

/-- Transformed Sturm–Liouville interval length `δ = ζ(0) = ∫ t in 0..1, √(n(t))`. -/
noncomputable def liouvilleDelta (n : ℝ → ℝ) : ℝ :=
  liouvilleZeta n 0

theorem liouvilleDelta_def (n : ℝ → ℝ) :
    liouvilleDelta n = ∫ t in (0 : ℝ)..(1 : ℝ), Real.sqrt (n t) := by
  simp [liouvilleDelta, liouvilleZeta]

/-- Inverse coordinate map `r(ζ)` inverting `ζ(r)` on `[0, 1]`. -/
noncomputable def liouvilleRadius (n : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  Function.invFunOn (liouvilleZeta n) (Icc (0 : ℝ) 1) ζ

theorem liouvilleRadius_apply (n : ℝ → ℝ) (ζ : ℝ) :
    liouvilleRadius n ζ = Function.invFunOn (liouvilleZeta n) (Icc (0 : ℝ) 1) ζ := by
  simp [liouvilleRadius]

/-- Transformed Sturm–Liouville potential in the `r` variable using derivatives within `[0, 1]`:
`p_r(r) = n''(r) / (4 n(r)²) - 5 (n'(r))² / (16 n(r)³)`. -/
noncomputable def liouvillePotentialOfRadius (n : ℝ → ℝ) (r : ℝ) : ℝ :=
  derivWithin (derivWithin n (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) r / (4 * n r ^ 2) -
    5 * (derivWithin n (Icc (0 : ℝ) 1) r) ^ 2 / (16 * n r ^ 3)

theorem liouvillePotentialOfRadius_apply (n : ℝ → ℝ) (r : ℝ) :
    liouvillePotentialOfRadius n r =
      derivWithin (derivWithin n (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) r / (4 * n r ^ 2) -
        5 * (derivWithin n (Icc (0 : ℝ) 1) r) ^ 2 / (16 * n r ^ 3) := by
  simp [liouvillePotentialOfRadius]

/-- Transformed Sturm–Liouville potential `p(ζ) = p_r(r(ζ))` on `[0, δ]`. -/
noncomputable def liouvillePotential (n : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  liouvillePotentialOfRadius n (liouvilleRadius n ζ)

theorem liouvillePotential_apply (n : ℝ → ℝ) (ζ : ℝ) :
    liouvillePotential n ζ = liouvillePotentialOfRadius n (liouvilleRadius n ζ) := by
  simp [liouvillePotential]

/-- Transformed Sturm–Liouville solution `z(k, ζ)` on `[0, δ]` solving `-z'' + p(ζ) z = k² z`
with `z(k, δ) = 0` and `z'(k, δ) = -n(0)^{-1/4}`. -/
noncomputable def liouvilleTransformedSol (n : ℝ → ℝ) (k : ℂ) (ζ : ℝ) : ℂ :=
  -((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
    (slS (liouvilleDelta n) (liouvillePotential n) k ζ *
      slPhi (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) -
    slPhi (liouvilleDelta n) (liouvillePotential n) k ζ *
      slS (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n))

theorem liouvilleTransformedSol_apply (n : ℝ → ℝ) (k : ℂ) (ζ : ℝ) :
    liouvilleTransformedSol n k ζ =
      -((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        (slS (liouvilleDelta n) (liouvillePotential n) k ζ *
          slPhi (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n) -
        slPhi (liouvilleDelta n) (liouvillePotential n) k ζ *
          slS (liouvilleDelta n) (liouvillePotential n) k (liouvilleDelta n)) := by
  simp [liouvilleTransformedSol]

/-- Canonical normalized radial transmission ODE solution `y(k, r) = z(k, ζ(r)) n(r)^{-1/4}`
satisfying `y''(r) + k² n(r) y(r) = 0`, `y(0) = 0`, and `y'(0) = 1`. -/
noncomputable def radialTEPSol (n : ℝ → ℝ) (k : ℂ) (r : ℝ) : ℂ :=
  liouvilleTransformedSol n k (liouvilleZeta n r) * ((Real.rpow (n r) (-(1 / 4 : ℝ)) : ℝ) : ℂ)

theorem radialTEPSol_apply (n : ℝ → ℝ) (k : ℂ) (r : ℝ) :
    radialTEPSol n k r =
      liouvilleTransformedSol n k (liouvilleZeta n r) *
        ((Real.rpow (n r) (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
  simp [radialTEPSol]

/-- Normalized radial transmission ODE predicate `y''(r) + k² n(r) y(r) = 0` on `[0, 1]` with
`y(0) = 0` and `y'(0) = 1`, formulated using derivatives within `[0, 1]`. -/
def IsRadialTEPSol (n : ℝ → ℝ) (k : ℂ) (y : ℝ → ℂ) : Prop :=
  (∀ r ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt y (derivWithin y (Icc (0 : ℝ) 1) r) (Icc (0 : ℝ) 1) r) ∧
    (∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin y (Icc (0 : ℝ) 1)) (-k ^ 2 * (n r : ℂ) * y r)
        (Icc (0 : ℝ) 1) r) ∧
    y 0 = 0 ∧ derivWithin y (Icc (0 : ℝ) 1) 0 = 1

@[simp, grind =]
theorem isRadialTEPSol_iff {n : ℝ → ℝ} {k : ℂ} {y : ℝ → ℂ} :
    IsRadialTEPSol n k y ↔
      (∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt y (derivWithin y (Icc (0 : ℝ) 1) r) (Icc (0 : ℝ) 1) r) ∧
        (∀ r ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (derivWithin y (Icc (0 : ℝ) 1)) (-k ^ 2 * (n r : ℂ) * y r)
            (Icc (0 : ℝ) 1) r) ∧
        y 0 = 0 ∧ derivWithin y (Icc (0 : ℝ) 1) 0 = 1 :=
  Iff.rfl

/-- Characteristic function `D₀(k) = (sin k / k) y'(1) - cos(k) y(1)` of the spherically symmetric
transmission eigenvalue problem, extended holomorphically across `k = 0`. -/
noncomputable def charFuncD0 (n : ℝ → ℝ) (k : ℂ) : ℂ :=
  complexSinc k * derivWithin (radialTEPSol n k) (Icc (0 : ℝ) 1) 1 -
    Complex.cos k * radialTEPSol n k 1

theorem charFuncD0_apply (n : ℝ → ℝ) (k : ℂ) :
    charFuncD0 n k =
      complexSinc k * derivWithin (radialTEPSol n k) (Icc (0 : ℝ) 1) 1 -
        Complex.cos k * radialTEPSol n k 1 := by
  simp [charFuncD0]

/-- A complex number `k : ℂ` is a special spherically symmetric transmission eigenvalue of `n`
if `D₀(k) = 0`. -/
def IsTransmissionEigenvalue (n : ℝ → ℝ) (k : ℂ) : Prop :=
  charFuncD0 n k = 0

@[simp, grind =]
theorem isTransmissionEigenvalue_iff {n : ℝ → ℝ} {k : ℂ} :
    IsTransmissionEigenvalue n k ↔ charFuncD0 n k = 0 := by
  simp [IsTransmissionEigenvalue]

/-- Boundary coefficient `a(k) = n(1)^{1/4} (sin k / k)` in the fundamental-solution
decomposition of `D₀(k)`. -/
noncomputable def charCoeffA (n : ℝ → ℝ) (k : ℂ) : ℂ :=
  ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) * complexSinc k

theorem charCoeffA_apply (n : ℝ → ℝ) (k : ℂ) :
    charCoeffA n k = ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) * complexSinc k := by
  simp [charCoeffA]

/-- Boundary coefficient `b(k) = -(cos(k) / n(1)^{1/4} + n'(1) sin(k) / (4 n(1)^{5/4} k))` in the
fundamental-solution decomposition of `D₀(k)`. -/
noncomputable def charCoeffB (n : ℝ → ℝ) (k : ℂ) : ℂ :=
  -(Complex.cos k / ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) +
    ((derivWithin n (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ) * complexSinc k /
      (4 * ((Real.rpow (n 1) (5 / 4 : ℝ) : ℝ) : ℂ)))

theorem charCoeffB_apply (n : ℝ → ℝ) (k : ℂ) :
    charCoeffB n k =
      -(Complex.cos k / ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) +
        ((derivWithin n (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ) * complexSinc k /
          (4 * ((Real.rpow (n 1) (5 / 4 : ℝ) : ℝ) : ℂ))) := by
  simp [charCoeffB]

/-- Truncated NSBF characteristic function `D_{0,N}(k) = a(k) φ_N(k, δ) + b(k) S_N(k, δ)` for
given NSBF coefficient sequences `g, s` at `ζ = δ`. -/
noncomputable def truncCharFuncD0 (n : ℝ → ℝ) (N : ℕ) (g s : ℕ → ℂ) (k : ℂ) : ℂ :=
  let δ := liouvilleDelta n
  charCoeffA n k * nsbfPartialPhi N g k δ + charCoeffB n k * nsbfPartialS N s k δ

theorem truncCharFuncD0_apply (n : ℝ → ℝ) (N : ℕ) (g s : ℕ → ℂ) (k : ℂ) :
    truncCharFuncD0 n N g s k =
      charCoeffA n k * nsbfPartialPhi N g k (liouvilleDelta n) +
        charCoeffB n k * nsbfPartialS N s k (liouvilleDelta n) := by
  simp [truncCharFuncD0]

theorem differentiable_charCoeffA (n : ℝ → ℝ) : Differentiable ℂ (charCoeffA n) :=
  differentiable_complexSinc.const_mul _

theorem differentiable_charCoeffB (n : ℝ → ℝ) : Differentiable ℂ (charCoeffB n) :=
  ((Complex.differentiable_cos.div_const _).add
    ((differentiable_complexSinc.const_mul _).div_const _)).neg

theorem differentiable_truncCharFuncD0 (n : ℝ → ℝ) (N : ℕ) (g s : ℕ → ℂ) :
    Differentiable ℂ (truncCharFuncD0 n N g s) :=
  ((differentiable_charCoeffA n).mul (differentiable_nsbfPartialPhi N g (liouvilleDelta n))).add
    ((differentiable_charCoeffB n).mul (differentiable_nsbfPartialS N s (liouvilleDelta n)))

end

end Papers.arxiv_2507_16554
