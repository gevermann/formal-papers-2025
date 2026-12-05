module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Tucek, Miloslav Capek, Lukas Jelinek,
   "Density-Based Topology Optimization for Characteristic Modes Manipulation",
   arXiv:2502.03985v1, https://arxiv.org/abs/2502.03985v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_03985/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Material Interpolation and Surface-Resistivity Parametrization

This module formalizes the rational-exponent material interpolation law for surface resistivity,
its benchmark vacuum and metallic endpoints, the assembled finite-element material matrix over
triangular discretization elements, its Fréchet and coordinate sensitivities, and the three-region
passive/fixed/design density parametrization used in density-based topology optimization of
characteristic modes (`arXiv:2502.03985v1`).

## Main declarations

* `Papers.arxiv_2502_03985.interpExponent`: rational interpolation exponent $\rho / (2 - \rho)$,
  with boundary and midpoint evaluations (`interpExponent_zero`, `interpExponent_one`,
  `interpExponent_half`), range bounds (`interpExponent_nonneg`, `interpExponent_le_one`,
  `interpExponent_lt_one`, `interpExponent_mem_Icc`), and strict monotonicity
  (`strictMonoOn_interpExponent_Iio`, `strictMonoOn_interpExponent_Icc`).
* `Papers.arxiv_2502_03985.surfaceResistivity`: surface-resistivity interpolation
  $R_{\mathrm{s}}(\rho) = R_{\mathrm{vac}}
  (R_{\mathrm{met}} / R_{\mathrm{vac}})^{\rho / (2 - \rho)}$,
  with boundary evaluations (`surfaceResistivity_zero`, `surfaceResistivity_one`), positivity
  (`surfaceResistivity_pos`), strict antitonicity in $\rho$ (`strictAntiOn_surfaceResistivity`,
  `strictAntiOn_surfaceResistivity_Icc`), interval bounds (`surfaceResistivity_mem_Icc`), and
  strict monotonicity with respect to $R_{\mathrm{vac}}$ on $[0, 1)$
  (`strictMonoOn_surfaceResistivity_vacuum`).
* `Papers.arxiv_2502_03985.surfaceResistivityDeriv`: closed-form derivative
  $R_{\mathrm{s}}'(\rho) = R_{\mathrm{s}}(\rho) \log(R_{\mathrm{met}} / R_{\mathrm{vac}})
  \cdot 2 / (2 - \rho)^2$, certified by `hasDerivAt_interpExponent`,
  `hasDerivAt_surfaceResistivity`, `contDiffOn_surfaceResistivity`,
  `surfaceResistivityDeriv_neg`, and vacuum-sensitivity monotonicity
  `strictMonoOn_neg_surfaceResistivityDeriv_vacuum`.
* `Papers.arxiv_2502_03985.benchmarkVacuumResistivity` and
  `Papers.arxiv_2502_03985.benchmarkMetalResistivity`: numerical optimization endpoints
  $R_{\mathrm{vac}} = 10^5$ and $R_{\mathrm{met}} = 1 / 100$ with endpoint specializations
  `surfaceResistivity_benchmark_zero` and `surfaceResistivity_benchmark_one`.
* `Papers.arxiv_2502_03985.materialMatrix`: assembled material matrix
  $\mathbf{R}_\rho(\rho) = \sum_i R_{\mathrm{s}}(\rho_i) \mathbf{\Psi}_i$, preserving symmetry
  (`isSymm_materialMatrix`), positive semidefiniteness (`posSemidef_materialMatrix`), and positive
  definiteness (`posDef_materialMatrix_of_exists_posDef`, `posDef_materialMatrix_of_sum_posDef`),
  with exact coordinate, curve, and bilinear-form derivatives
  (`hasDerivAt_materialMatrix_coord_apply`, `hasDerivAt_materialMatrix_coord`,
  `hasDerivAt_materialMatrix_comp_apply`, `hasDerivAt_materialMatrix_comp`,
  `hasDerivAt_dotProduct_materialMatrix_mulVec_coord`,
  `hasDerivAt_dotProduct_materialMatrix_mulVec_comp`).
* `Papers.arxiv_2502_03985.regionDensity`: three-region density profile assigning $0$ on a
  passive vacuum region, $1$ on a fixed conductor region, and $\rho_{\mathrm{design}}$ on the
  active design region, together with additive decomposition (`materialMatrix_regionDensity`,
  `materialMatrix_regionDensity_finset`) and design-parameter derivatives
  (`hasDerivAt_materialMatrix_regionDensity`, `hasDerivAt_materialMatrix_regionDensity_finset`).

## Source correspondence

* Subsection II-A (`main.tex` lines 571–598): `\label{eq:Interpolation}` (Eq. 7) via
  `interpExponent` and `surfaceResistivity`; Eq. 8 (`main.tex` lines 580–582) and
  `\label{eq:lossy CMA}` via `materialMatrix`, `isSymm_materialMatrix`, `posSemidef_materialMatrix`,
  `posDef_materialMatrix_of_sum_posDef`, `hasDerivAt_materialMatrix_coord`, and
  `hasDerivAt_materialMatrix_comp`;
  `\label{eq:Resistivities}` (Eqs. 9–10) via `benchmarkVacuumResistivity`,
  `benchmarkMetalResistivity`, `surfaceResistivity_benchmark_zero`, and
  `surfaceResistivity_benchmark_one`; `\label{fig:structure for material model investigations}`
  (Fig. 1) via `regionDensity`, `materialMatrix_regionDensity`, and
  `materialMatrix_regionDensity_finset`.
* Appendix A (`\label{app:Interpolation behavior Zs}`,
  `main.tex` lines 1095–1110): dependence of $R_{\mathrm{s}}(\rho)$ and $|R_{\mathrm{s}}'(\rho)|$
  on the vacuum resistivity setting $R_{\mathrm{vac}}$ at fixed $R_{\mathrm{met}}$ across the
  three-region structure via `strictMonoOn_surfaceResistivity_vacuum`,
  `surfaceResistivity_one_eq_of_pos`, `strictMonoOn_neg_surfaceResistivityDeriv_vacuum`, and
  `hasDerivAt_materialMatrix_regionDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03985

open scoped Matrix Topology

/-! ### Rational interpolation exponent -/

section InterpExponent

/-- The rational material-interpolation exponent $\rho \mapsto \rho / (2 - \rho)$ mapping design
densities $\rho \in [0, 1]$ onto $[0, 1]$. -/
noncomputable def interpExponent (ρ : ℝ) : ℝ :=
  ρ / (2 - ρ)

/-- Explicit formula for `interpExponent`. -/
theorem interpExponent_def (ρ : ℝ) : interpExponent ρ = ρ / (2 - ρ) := by
  rfl

@[simp, grind =]
theorem interpExponent_zero : interpExponent 0 = 0 := by
  simp [interpExponent]

@[simp, grind =]
theorem interpExponent_one : interpExponent 1 = 1 := by
  norm_num [interpExponent]

/-- At the midpoint density $\rho = 1 / 2$, the interpolation exponent equals $1 / 3$. -/
theorem interpExponent_half : interpExponent (1 / 2) = 1 / 3 := by
  norm_num [interpExponent]

/-- For $\rho \in [0, 2)$, the interpolation exponent $\rho / (2 - \rho)$ is nonnegative. -/
theorem interpExponent_nonneg {ρ : ℝ} (hρ : ρ ∈ Set.Ico 0 2) : 0 ≤ interpExponent ρ := by
  rw [interpExponent_def]
  exact div_nonneg hρ.1 (sub_pos.mpr hρ.2).le

/-- For $\rho \in (0, 2)$, the interpolation exponent $\rho / (2 - \rho)$ is strictly positive. -/
theorem interpExponent_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 2) : 0 < interpExponent ρ := by
  rw [interpExponent_def]
  exact div_pos hρ.1 (sub_pos.mpr hρ.2)

/-- For $\rho \le 1$, the interpolation exponent satisfies $\rho / (2 - \rho) \le 1$. -/
theorem interpExponent_le_one {ρ : ℝ} (hρ : ρ ≤ 1) : interpExponent ρ ≤ 1 := by
  have hden : 0 < 2 - ρ := by linarith
  rw [interpExponent_def, div_le_one hden]
  linarith

/-- For $\rho < 1$, the interpolation exponent satisfies $\rho / (2 - \rho) < 1$. -/
theorem interpExponent_lt_one {ρ : ℝ} (hρ : ρ < 1) : interpExponent ρ < 1 := by
  have hden : 0 < 2 - ρ := by linarith
  rw [interpExponent_def, div_lt_one hden]
  linarith

/-- The interpolation exponent maps the unit design interval $[0, 1]$ into $[0, 1]$. -/
theorem interpExponent_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) :
    interpExponent ρ ∈ Set.Icc 0 1 :=
  ⟨interpExponent_nonneg ⟨hρ.1, by linarith [hρ.2]⟩, interpExponent_le_one hρ.2⟩

/-- On $(-\infty, 2)$, the interpolation exponent $\rho \mapsto \rho / (2 - \rho)$ is strictly
increasing. -/
theorem strictMonoOn_interpExponent_Iio : StrictMonoOn interpExponent (Set.Iio 2) := by
  intro x hx y hy hxy
  have hx' : 0 < 2 - x := sub_pos.mpr hx
  have hy' : 0 < 2 - y := sub_pos.mpr hy
  rw [interpExponent_def, interpExponent_def, div_lt_div_iff₀ hx' hy']
  nlinarith

/-- On the design interval $[0, 1]$, `interpExponent` is strictly increasing. -/
theorem strictMonoOn_interpExponent_Icc : StrictMonoOn interpExponent (Set.Icc 0 1) :=
  strictMonoOn_interpExponent_Iio.mono fun _ hρ ↦ lt_of_le_of_lt hρ.2 one_lt_two

/-- At every $\rho \ne 2$, `interpExponent` has derivative $2 / (2 - \rho)^2$. -/
theorem hasDerivAt_interpExponent {ρ : ℝ} (hρ : ρ ≠ 2) :
    HasDerivAt interpExponent (2 / (2 - ρ) ^ 2) ρ := by
  have hden : 2 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 ρ := hasDerivAt_id ρ
  have hsub : HasDerivAt (fun x : ℝ ↦ 2 - x) (0 - 1) ρ :=
    (hasDerivAt_const ρ (2 : ℝ)).sub (hasDerivAt_id ρ)
  exact (hnum.fun_div hsub hden).congr_deriv (by ring)

end InterpExponent

/-! ### Surface-resistivity interpolation and benchmark endpoints -/

section SurfaceResistivity

/-- Logarithmic-rational surface-resistivity interpolation
$R_{\mathrm{s}}(\rho) = R_{\mathrm{vac}} (R_{\mathrm{met}} / R_{\mathrm{vac}})^{\rho / (2 - \rho)}$
between vacuum resistivity $R_{\mathrm{vac}}$ and conductor resistivity $R_{\mathrm{met}}$. -/
noncomputable def surfaceResistivity (Rvac Rmet ρ : ℝ) : ℝ :=
  Rvac * (Rmet / Rvac) ^ interpExponent ρ

/-- Explicit formula for `surfaceResistivity`. -/
theorem surfaceResistivity_def (Rvac Rmet ρ : ℝ) :
    surfaceResistivity Rvac Rmet ρ = Rvac * (Rmet / Rvac) ^ interpExponent ρ := by
  rfl

/-- Closed-form derivative of `surfaceResistivity` with respect to the density $\rho$:
$R_{\mathrm{s}}'(\rho) = R_{\mathrm{s}}(\rho) \log(R_{\mathrm{met}} / R_{\mathrm{vac}})
\cdot 2 / (2 - \rho)^2$. -/
noncomputable def surfaceResistivityDeriv (Rvac Rmet ρ : ℝ) : ℝ :=
  surfaceResistivity Rvac Rmet ρ * Real.log (Rmet / Rvac) * (2 / (2 - ρ) ^ 2)

/-- Explicit formula for `surfaceResistivityDeriv`. -/
theorem surfaceResistivityDeriv_def (Rvac Rmet ρ : ℝ) :
    surfaceResistivityDeriv Rvac Rmet ρ =
      surfaceResistivity Rvac Rmet ρ * Real.log (Rmet / Rvac) * (2 / (2 - ρ) ^ 2) := by
  rfl

/-- Benchmark vacuum surface resistivity $R_{\mathrm{vac}} = 10^5\,\Omega$. -/
noncomputable def benchmarkVacuumResistivity : ℝ :=
  10 ^ 5

/-- Explicit value of `benchmarkVacuumResistivity`. -/
theorem benchmarkVacuumResistivity_def : benchmarkVacuumResistivity = 10 ^ 5 := by
  rfl

/-- Benchmark conductor surface resistivity $R_{\mathrm{met}} = 0.01\,\Omega = 1 / 100\,\Omega$. -/
noncomputable def benchmarkMetalResistivity : ℝ :=
  (1 : ℝ) / 100

/-- Explicit value of `benchmarkMetalResistivity`. -/
theorem benchmarkMetalResistivity_def : benchmarkMetalResistivity = (1 : ℝ) / 100 := by
  rfl

/-- The benchmark vacuum surface resistivity is strictly positive. -/
theorem benchmarkVacuumResistivity_pos : 0 < benchmarkVacuumResistivity := by
  norm_num [benchmarkVacuumResistivity]

/-- The benchmark conductor surface resistivity is strictly positive. -/
theorem benchmarkMetalResistivity_pos : 0 < benchmarkMetalResistivity := by
  norm_num [benchmarkMetalResistivity]

/-- The benchmark conductor resistivity is strictly smaller than the benchmark vacuum
resistivity. -/
theorem benchmarkMetalResistivity_lt_benchmarkVacuumResistivity :
    benchmarkMetalResistivity < benchmarkVacuumResistivity := by
  norm_num [benchmarkMetalResistivity, benchmarkVacuumResistivity]

@[simp, grind =]
theorem surfaceResistivity_zero (Rvac Rmet : ℝ) : surfaceResistivity Rvac Rmet 0 = Rvac := by
  simp [surfaceResistivity]

/-- Weighted geometric-mean factorization
$R_{\mathrm{s}}(\rho) = R_{\mathrm{vac}}^{1 - e(\rho)} R_{\mathrm{met}}^{e(\rho)}$ valid for
$R_{\mathrm{vac}} > 0$ and $R_{\mathrm{met}} \ge 0$, where $e(\rho) = \rho / (2 - \rho)$. -/
theorem surfaceResistivity_eq_rpow_mul_rpow {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 ≤ Rmet)
    (ρ : ℝ) :
    surfaceResistivity Rvac Rmet ρ =
      Rvac ^ (1 - interpExponent ρ) * Rmet ^ interpExponent ρ := by
  rw [surfaceResistivity_def, Real.div_rpow hmet hvac.le, Real.rpow_sub hvac, Real.rpow_one]
  ring

/-- At unit density $\rho = 1$, the interpolated surface resistivity equals $R_{\mathrm{met}}$
whenever $R_{\mathrm{vac}} > 0$ and $R_{\mathrm{met}} \ge 0$. -/
theorem surfaceResistivity_one {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 ≤ Rmet) :
    surfaceResistivity Rvac Rmet 1 = Rmet := by
  rw [surfaceResistivity_eq_rpow_mul_rpow hvac hmet 1, interpExponent_one, sub_self,
    Real.rpow_zero, Real.rpow_one, one_mul]

/-- At $\rho = 1$, the interpolated surface resistivity depends only on $R_{\mathrm{met}}$ and is
invariant under changes of the positive vacuum resistivity $R_{\mathrm{vac}}$. -/
theorem surfaceResistivity_one_eq_of_pos {Rvac₁ Rvac₂ Rmet : ℝ} (h₁ : 0 < Rvac₁) (h₂ : 0 < Rvac₂)
    (hmet : 0 ≤ Rmet) :
    surfaceResistivity Rvac₁ Rmet 1 = surfaceResistivity Rvac₂ Rmet 1 := by
  rw [surfaceResistivity_one h₁ hmet, surfaceResistivity_one h₂ hmet]

/-- At the midpoint density $\rho = 1 / 2$, the interpolated surface resistivity equals the
weighted geometric mean $R_{\mathrm{vac}}^{2/3} R_{\mathrm{met}}^{1/3}$. -/
theorem surfaceResistivity_half {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 ≤ Rmet) :
    surfaceResistivity Rvac Rmet (1 / 2) = Rvac ^ ((2 : ℝ) / 3) * Rmet ^ ((1 : ℝ) / 3) := by
  rw [surfaceResistivity_eq_rpow_mul_rpow hvac hmet (1 / 2), interpExponent_half]
  norm_num

/-- At $\rho = 0$, the benchmark interpolated surface resistivity equals $10^5\,\Omega$. -/
theorem surfaceResistivity_benchmark_zero :
    surfaceResistivity benchmarkVacuumResistivity benchmarkMetalResistivity 0 = 10 ^ 5 := by
  rw [surfaceResistivity_zero, benchmarkVacuumResistivity_def]

/-- At $\rho = 1$, the benchmark interpolated surface resistivity equals $1 / 100\,\Omega$. -/
theorem surfaceResistivity_benchmark_one :
    surfaceResistivity benchmarkVacuumResistivity benchmarkMetalResistivity 1 = (1 : ℝ) / 100 := by
  rw [surfaceResistivity_one benchmarkVacuumResistivity_pos benchmarkMetalResistivity_pos.le,
    benchmarkMetalResistivity_def]

/-- For strictly positive endpoint resistivities $R_{\mathrm{vac}}, R_{\mathrm{met}} > 0$, the
interpolated surface resistivity is strictly positive at every real argument $\rho$. -/
theorem surfaceResistivity_pos {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (ρ : ℝ) :
    0 < surfaceResistivity Rvac Rmet ρ :=
  mul_pos hvac (Real.rpow_pos_of_pos (div_pos hmet hvac) (interpExponent ρ))

/-- When $0 < R_{\mathrm{met}} < R_{\mathrm{vac}}$, the interpolated surface resistivity is
strictly decreasing on $(-\infty, 2)$. -/
theorem strictAntiOn_surfaceResistivity {Rvac Rmet : ℝ} (hmet : 0 < Rmet) (hlt : Rmet < Rvac) :
    StrictAntiOn (surfaceResistivity Rvac Rmet) (Set.Iio 2) := by
  have hvac : 0 < Rvac := hmet.trans hlt
  have hratio_pos : 0 < Rmet / Rvac := div_pos hmet hvac
  have hratio_lt : Rmet / Rvac < 1 := (div_lt_one hvac).mpr hlt
  intro x hx y hy hxy
  rw [surfaceResistivity_def, surfaceResistivity_def]
  have hpow_lt := Real.rpow_lt_rpow_of_exponent_gt hratio_pos hratio_lt
    (strictMonoOn_interpExponent_Iio hx hy hxy)
  exact mul_lt_mul_of_pos_left hpow_lt hvac

/-- When $0 < R_{\mathrm{met}} < R_{\mathrm{vac}}$, the interpolated surface resistivity is
strictly decreasing on the design interval $[0, 1]$. -/
theorem strictAntiOn_surfaceResistivity_Icc {Rvac Rmet : ℝ} (hmet : 0 < Rmet) (hlt : Rmet < Rvac) :
    StrictAntiOn (surfaceResistivity Rvac Rmet) (Set.Icc 0 1) :=
  (strictAntiOn_surfaceResistivity hmet hlt).mono fun _ hρ ↦ lt_of_le_of_lt hρ.2 one_lt_two

/-- When $0 < R_{\mathrm{met}} \le R_{\mathrm{vac}}$, the interpolated surface resistivity is
antitone on $[0, 1]$. -/
theorem antitoneOn_surfaceResistivity_Icc {Rvac Rmet : ℝ} (hmet : 0 < Rmet) (hle : Rmet ≤ Rvac) :
    AntitoneOn (surfaceResistivity Rvac Rmet) (Set.Icc 0 1) := by
  have hvac : 0 < Rvac := hmet.trans_le hle
  have hratio_pos : 0 < Rmet / Rvac := div_pos hmet hvac
  have hratio_le : Rmet / Rvac ≤ 1 := (div_le_one hvac).mpr hle
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rw [surfaceResistivity_def, surfaceResistivity_def]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le
        (strictMonoOn_interpExponent_Icc hx hy hlt).le)
      hvac.le

/-- For $0 < R_{\mathrm{met}} \le R_{\mathrm{vac}}$ and $\rho \in [0, 1]$, the interpolated surface
resistivity lies in $[R_{\mathrm{met}}, R_{\mathrm{vac}}]$. -/
theorem surfaceResistivity_mem_Icc {Rvac Rmet ρ : ℝ} (hmet : 0 < Rmet) (hlt : Rmet ≤ Rvac)
    (hρ : ρ ∈ Set.Icc 0 1) :
    surfaceResistivity Rvac Rmet ρ ∈ Set.Icc Rmet Rvac := by
  have hvac : 0 < Rvac := hmet.trans_le hlt
  have hanti := antitoneOn_surfaceResistivity_Icc hmet hlt
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [surfaceResistivity_one hvac hmet.le] using hanti hρ h1 hρ.2
  · simpa only [surfaceResistivity_zero] using hanti h0 hρ hρ.1

/-- For fixed $R_{\mathrm{met}} > 0$ and any non-conductor density $\rho \in [0, 1)$, the map
$R_{\mathrm{vac}} \mapsto R_{\mathrm{s}}(R_{\mathrm{vac}}, R_{\mathrm{met}}, \rho)$ is strictly
increasing on $(0, \infty)$. -/
theorem strictMonoOn_surfaceResistivity_vacuum {Rmet ρ : ℝ} (hmet : 0 < Rmet)
    (hρ : ρ ∈ Set.Ico 0 1) :
    StrictMonoOn (fun Rvac ↦ surfaceResistivity Rvac Rmet ρ) (Set.Ioi 0) := by
  have hexp : 0 < 1 - interpExponent ρ := sub_pos.mpr (interpExponent_lt_one hρ.2)
  have hmet_pow : 0 < Rmet ^ interpExponent ρ := Real.rpow_pos_of_pos hmet (interpExponent ρ)
  intro x hx y hy hxy
  dsimp only
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [surfaceResistivity_eq_rpow_mul_rpow hx' hmet.le ρ,
    surfaceResistivity_eq_rpow_mul_rpow hy' hmet.le ρ]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hx'.le hxy hexp) hmet_pow

/-- Exact derivative of `surfaceResistivity Rvac Rmet` at any $\rho \ne 2$ for
$R_{\mathrm{vac}}, R_{\mathrm{met}} > 0$. -/
theorem hasDerivAt_surfaceResistivity {Rvac Rmet ρ : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (hρ : ρ ≠ 2) :
    HasDerivAt (surfaceResistivity Rvac Rmet) (surfaceResistivityDeriv Rvac Rmet ρ) ρ := by
  have hratio : 0 < Rmet / Rvac := div_pos hmet hvac
  have hpow : HasDerivAt (fun x ↦ (Rmet / Rvac) ^ interpExponent x)
      (Real.log (Rmet / Rvac) * (2 / (2 - ρ) ^ 2) * (Rmet / Rvac) ^ interpExponent ρ) ρ :=
    (hasDerivAt_interpExponent hρ).const_rpow hratio
  have hmul : HasDerivAt (surfaceResistivity Rvac Rmet)
      (Rvac * (Real.log (Rmet / Rvac) * (2 / (2 - ρ) ^ 2) *
        (Rmet / Rvac) ^ interpExponent ρ)) ρ :=
    hpow.const_mul Rvac
  refine hmul.congr_deriv ?_
  rw [surfaceResistivityDeriv_def, surfaceResistivity_def]
  ring

/-- Value of `deriv (surfaceResistivity Rvac Rmet)` at any $\rho \ne 2$ when
$R_{\mathrm{vac}}, R_{\mathrm{met}} > 0$. -/
theorem deriv_surfaceResistivity {Rvac Rmet ρ : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (hρ : ρ ≠ 2) :
    deriv (surfaceResistivity Rvac Rmet) ρ = surfaceResistivityDeriv Rvac Rmet ρ :=
  (hasDerivAt_surfaceResistivity hvac hmet hρ).deriv

/-- Smoothness ($C^\infty$ / analytic order `⊤`) of `surfaceResistivity Rvac Rmet` on the design
interval $[0, 1]$ whenever $R_{\mathrm{vac}}, R_{\mathrm{met}} > 0$. -/
theorem contDiffOn_surfaceResistivity {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) :
    ContDiffOn ℝ ⊤ (surfaceResistivity Rvac Rmet) (Set.Icc 0 1) := by
  have hratio : Rmet / Rvac ≠ 0 := (div_pos hmet hvac).ne'
  have hexp : ContDiffOn ℝ ⊤ interpExponent (Set.Icc 0 1) :=
    contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun x hx ↦ by linarith [hx.2]
  exact contDiffOn_const.mul (contDiffOn_const.rpow hexp fun _ _ ↦ hratio)

@[simp, grind =]
theorem surfaceResistivityDeriv_self (R ρ : ℝ) : surfaceResistivityDeriv R R ρ = 0 := by
  rw [surfaceResistivityDeriv_def]
  by_cases hR : R = 0
  · simp [hR]
  · simp [div_self hR]

/-- When $0 < R_{\mathrm{met}} < R_{\mathrm{vac}}$ and $\rho \ne 2$, the derivative of the surface
resistivity with respect to $\rho$ is strictly negative. -/
theorem surfaceResistivityDeriv_neg {Rvac Rmet ρ : ℝ} (hmet : 0 < Rmet) (hlt : Rmet < Rvac)
    (hρ : ρ ≠ 2) :
    surfaceResistivityDeriv Rvac Rmet ρ < 0 := by
  have hvac : 0 < Rvac := hmet.trans hlt
  have hsr : 0 < surfaceResistivity Rvac Rmet ρ := surfaceResistivity_pos hvac hmet ρ
  have hlog : Real.log (Rmet / Rvac) < 0 :=
    Real.log_neg (div_pos hmet hvac) ((div_lt_one hvac).mpr hlt)
  have hden : 0 < 2 / (2 - ρ) ^ 2 :=
    div_pos zero_lt_two (sq_pos_of_ne_zero (sub_ne_zero.mpr hρ.symm))
  rw [surfaceResistivityDeriv_def]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsr hlog) hden

/-- For fixed $R_{\mathrm{met}} > 0$ and $\rho \in [0, 1)$, the sensitivity magnitude
$-R_{\mathrm{s}}'(\rho)$ is strictly increasing with respect to $R_{\mathrm{vac}}$ on
$[R_{\mathrm{met}}, \infty)$. -/
theorem strictMonoOn_neg_surfaceResistivityDeriv_vacuum {Rmet ρ : ℝ} (hmet : 0 < Rmet)
    (hρ : ρ ∈ Set.Ico 0 1) :
    StrictMonoOn (fun Rvac ↦ -surfaceResistivityDeriv Rvac Rmet ρ) (Set.Ici Rmet) := by
  have hden : 0 < 2 / (2 - ρ) ^ 2 := div_pos zero_lt_two (sq_pos_of_pos (by linarith [hρ.2]))
  intro x hx y hy hxy
  dsimp only
  have hx_pos : 0 < x := hmet.trans_le hx
  have hy_pos : 0 < y := hmet.trans_le hy
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · rw [surfaceResistivityDeriv_self, neg_zero, neg_pos]
    exact surfaceResistivityDeriv_neg hmet hxy (by linarith [hρ.2])
  · have hsr_lt : surfaceResistivity x Rmet ρ < surfaceResistivity y Rmet ρ :=
      strictMonoOn_surfaceResistivity_vacuum hmet hρ hx_pos hy_pos hxy
    have hsr_x : 0 < surfaceResistivity x Rmet ρ := surfaceResistivity_pos hx_pos hmet ρ
    have hlog_x : 0 < Real.log (x / Rmet) :=
      Real.log_pos ((one_lt_div hmet).mpr hx_gt)
    have hlog_lt : Real.log (x / Rmet) < Real.log (y / Rmet) :=
      Real.log_lt_log (div_pos hx_pos hmet) ((div_lt_div_iff_of_pos_right hmet).mpr hxy)
    have hrewrite (z : ℝ) :
        -surfaceResistivityDeriv z Rmet ρ =
          surfaceResistivity z Rmet ρ * Real.log (z / Rmet) * (2 / (2 - ρ) ^ 2) := by
      have hinv : Rmet / z = (z / Rmet)⁻¹ := (inv_div z Rmet).symm
      rw [surfaceResistivityDeriv_def, hinv, Real.log_inv]
      ring
    rw [hrewrite x, hrewrite y]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul'' hsr_lt hlog_lt hsr_x.le hlog_x.le) hden

end SurfaceResistivity

/-! ### Assembled material matrix and sensitivity calculus -/

section MaterialMatrix

/-- Assembled real material matrix $\mathbf{R}_\rho(\rho) = \sum_i R_{\mathrm{s}}(\rho_i)
\mathbf{\Psi}_i$ over a finite index type `t` of discretization elements. -/
noncomputable def materialMatrix {t n : Type*} [Fintype t] (Rvac Rmet : ℝ)
    (Ψ : t → Matrix n n ℝ) (ρ : t → ℝ) : Matrix n n ℝ :=
  ∑ i, surfaceResistivity Rvac Rmet (ρ i) • Ψ i

/-- Explicit sum formula for `materialMatrix`. -/
theorem materialMatrix_def {t n : Type*} [Fintype t] (Rvac Rmet : ℝ)
    (Ψ : t → Matrix n n ℝ) (ρ : t → ℝ) :
    materialMatrix Rvac Rmet Ψ ρ = ∑ i, surfaceResistivity Rvac Rmet (ρ i) • Ψ i := by
  rfl

@[simp, grind =]
theorem materialMatrix_apply {t n : Type*} [Fintype t] (Rvac Rmet : ℝ)
    (Ψ : t → Matrix n n ℝ) (ρ : t → ℝ) (a b : n) :
    materialMatrix Rvac Rmet Ψ ρ a b = ∑ i, surfaceResistivity Rvac Rmet (ρ i) * Ψ i a b := by
  simp [materialMatrix, Matrix.sum_apply]

@[simp, grind =]
theorem materialMatrix_zero_elem {t n : Type*} [Fintype t] (Rvac Rmet : ℝ) (ρ : t → ℝ) :
    materialMatrix Rvac Rmet (0 : t → Matrix n n ℝ) ρ = 0 := by
  simp [materialMatrix]

/-- Transpose of `materialMatrix` distributes onto each element matrix. -/
theorem transpose_materialMatrix {t n : Type*} [Fintype t] (Rvac Rmet : ℝ)
    (Ψ : t → Matrix n n ℝ) (ρ : t → ℝ) :
    (materialMatrix Rvac Rmet Ψ ρ)ᵀ = materialMatrix Rvac Rmet (fun i ↦ (Ψ i)ᵀ) ρ := by
  ext a b
  simp

/-- If every element matrix $\mathbf{\Psi}_i$ is symmetric, then the assembled material matrix
$\mathbf{R}_\rho(\rho)$ is symmetric. -/
theorem isSymm_materialMatrix {t n : Type*} [Fintype t] (Rvac Rmet : ℝ)
    (Ψ : t → Matrix n n ℝ) (ρ : t → ℝ) (hΨ : ∀ i, (Ψ i).IsSymm) :
    (materialMatrix Rvac Rmet Ψ ρ).IsSymm := by
  rw [Matrix.IsSymm, transpose_materialMatrix]
  congr 1
  ext i : 1
  exact hΨ i

/-- If $R_{\mathrm{vac}}, R_{\mathrm{met}} > 0$ and every element matrix $\mathbf{\Psi}_i$ is
positive semidefinite, then the assembled material matrix $\mathbf{R}_\rho(\rho)$ is positive
semidefinite. -/
theorem posSemidef_materialMatrix {t n : Type*} [Fintype t] {Rvac Rmet : ℝ}
    (hvac : 0 < Rvac) (hmet : 0 < Rmet) {Ψ : t → Matrix n n ℝ} (ρ : t → ℝ)
    (hΨ : ∀ i, (Ψ i).PosSemidef) :
    (materialMatrix Rvac Rmet Ψ ρ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ ↦
    (hΨ i).smul (surfaceResistivity_pos hvac hmet (ρ i)).le

private lemma posDef_smul {n : Type*} {c : ℝ} (hc : 0 < c) {M : Matrix n n ℝ} (hM : M.PosDef) :
    (c • M).PosDef :=
  ⟨IsSelfAdjoint.smul (.of_nonneg hc.le) hM.1, fun x hx ↦ by
    simpa only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc,
      ← Finsupp.smul_sum] using smul_pos hc (hM.2 hx)⟩

/-- If $R_{\mathrm{vac}}, R_{\mathrm{met}} > 0$, every element matrix $\mathbf{\Psi}_i$ is positive
semidefinite, and at least one element matrix is positive definite, then $\mathbf{R}_\rho(\rho)$
is positive definite. -/
theorem posDef_materialMatrix_of_exists_posDef {t n : Type*} [Fintype t] {Rvac Rmet : ℝ}
    (hvac : 0 < Rvac) (hmet : 0 < Rmet) {Ψ : t → Matrix n n ℝ} (ρ : t → ℝ)
    (hΨ : ∀ i, (Ψ i).PosSemidef) (hex : ∃ i, (Ψ i).PosDef) :
    (materialMatrix Rvac Rmet Ψ ρ).PosDef := by
  classical
  rcases hex with ⟨i₀, hi₀⟩
  rw [materialMatrix_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  exact (posDef_smul (surfaceResistivity_pos hvac hmet (ρ i₀)) hi₀).add_posSemidef
    (Matrix.posSemidef_sum _ fun i _ ↦ (hΨ i).smul (surfaceResistivity_pos hvac hmet (ρ i)).le)

/-- If $R_{\mathrm{vac}}, R_{\mathrm{met}} > 0$, every element matrix $\mathbf{\Psi}_i$ is positive
semidefinite, and the total element sum $\sum_i \mathbf{\Psi}_i$ is positive definite, then the
assembled material matrix $\mathbf{R}_\rho(\rho)$ is positive definite. -/
theorem posDef_materialMatrix_of_sum_posDef {t n : Type*} [Fintype t] {Rvac Rmet : ℝ}
    (hvac : 0 < Rvac) (hmet : 0 < Rmet) {Ψ : t → Matrix n n ℝ} (ρ : t → ℝ)
    (hΨ : ∀ i, (Ψ i).PosSemidef) (hsum : (∑ i, Ψ i).PosDef) :
    (materialMatrix Rvac Rmet Ψ ρ).PosDef := by
  rcases isEmpty_or_nonempty t with hE | hNE
  · have hmat : materialMatrix Rvac Rmet Ψ ρ = 0 := by simp [materialMatrix_def]
    have hzero : (∑ i, Ψ i) = 0 := by simp
    rwa [hmat, ← hzero]
  · let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
      surfaceResistivity Rvac Rmet (ρ i)
    have hrmin_pos : 0 < rmin :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ surfaceResistivity_pos hvac hmet (ρ i)
    have hdecomp : materialMatrix Rvac Rmet Ψ ρ =
        rmin • ∑ i, Ψ i + ∑ i, (surfaceResistivity Rvac Rmet (ρ i) - rmin) • Ψ i := by
      rw [materialMatrix_def, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul, add_sub_cancel]
    rw [hdecomp]
    exact (posDef_smul hrmin_pos hsum).add_posSemidef
      (Matrix.posSemidef_sum Finset.univ fun i _ ↦
        (hΨ i).smul (sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))))

private lemma hasDerivAt_matrix_of_apply {n : Type*} {f : ℝ → Matrix n n ℝ} {f' : Matrix n n ℝ}
    {r₀ : ℝ} (h : ∀ a b, HasDerivAt (fun r ↦ f r a b) (f' a b) r₀) :
    HasDerivAt f f' r₀ := by
  have hzero_mat : ∀ᶠ p : ℝ × ℝ in 𝓝 r₀ ×ˢ pure r₀,
      p.1 - p.2 = 0 → f p.1 - f p.2 - (ContinuousLinearMap.toSpanSingleton ℝ f') (p.1 - p.2) = 0 :=
    Filter.Eventually.of_forall fun p hp ↦ by
      have hp' : p.1 = p.2 := sub_eq_zero.mp hp
      simp [hp']
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero_mat]
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  have hab := h a b
  have hzero_ab : ∀ᶠ p : ℝ × ℝ in 𝓝 r₀ ×ˢ pure r₀, p.1 - p.2 = 0 →
      f p.1 a b - f p.2 a b -
        (ContinuousLinearMap.toSpanSingleton ℝ (f' a b)) (p.1 - p.2) = 0 :=
    Filter.Eventually.of_forall fun p hp ↦ by
      have hp' : p.1 = p.2 := sub_eq_zero.mp hp
      simp [hp']
  rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero_ab] at hab
  exact hab

/-- Entrywise coordinate partial derivative of `materialMatrix` with respect to the $k$-th design
variable $\rho_k$ at any $\rho_k \ne 2$. -/
theorem hasDerivAt_materialMatrix_coord_apply {t n : Type*} [Fintype t] [DecidableEq t]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    (ρ : t → ℝ) {k : t} (hk : ρ k ≠ 2) (a b : n) :
    HasDerivAt (fun s ↦ materialMatrix Rvac Rmet Ψ (Function.update ρ k s) a b)
      (surfaceResistivityDeriv Rvac Rmet (ρ k) * Ψ k a b) (ρ k) := by
  have heq : (fun s ↦ materialMatrix Rvac Rmet Ψ (Function.update ρ k s) a b) =
      fun s ↦ surfaceResistivity Rvac Rmet s * Ψ k a b +
        ∑ i ∈ Finset.univ.erase k, surfaceResistivity Rvac Rmet (ρ i) * Ψ i a b := by
    ext s
    rw [materialMatrix_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq]
  exact ((hasDerivAt_surfaceResistivity hvac hmet hk).mul_const (Ψ k a b)).add_const _

/-- Matrix-valued coordinate derivative of `materialMatrix` with respect to the $k$-th design
variable $\rho_k$ at any $\rho_k \ne 2$:
$\partial \mathbf{R}_\rho(\rho) / \partial \rho_k = R_{\mathrm{s}}'(\rho_k) \mathbf{\Psi}_k$. -/
theorem hasDerivAt_materialMatrix_coord {t n : Type*} [Fintype t] [DecidableEq t]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    (ρ : t → ℝ) {k : t} (hk : ρ k ≠ 2) :
    HasDerivAt (fun s ↦ materialMatrix Rvac Rmet Ψ (Function.update ρ k s))
      (surfaceResistivityDeriv Rvac Rmet (ρ k) • Ψ k) (ρ k) :=
  hasDerivAt_matrix_of_apply fun a b ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      hasDerivAt_materialMatrix_coord_apply hvac hmet Ψ ρ hk a b

/-- Entrywise chain rule for `materialMatrix` along a differentiable density curve
$r \mapsto \rho(r)$ satisfying $\rho(r_0)_i \ne 2$ for every element $i$. -/
theorem hasDerivAt_materialMatrix_comp_apply {t n : Type*} [Fintype t]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    {ρ : ℝ → t → ℝ} {dρ : t → ℝ} {r₀ : ℝ}
    (hρ2 : ∀ i, ρ r₀ i ≠ 2) (hdρ : ∀ i, HasDerivAt (fun r ↦ ρ r i) (dρ i) r₀) (a b : n) :
    HasDerivAt (fun r ↦ materialMatrix Rvac Rmet Ψ (ρ r) a b)
      (∑ i, surfaceResistivityDeriv Rvac Rmet (ρ r₀ i) * dρ i * Ψ i a b) r₀ := by
  have hterm (i : t) :
      HasDerivAt (fun r ↦ surfaceResistivity Rvac Rmet (ρ r i) * Ψ i a b)
        (surfaceResistivityDeriv Rvac Rmet (ρ r₀ i) * dρ i * Ψ i a b) r₀ :=
    (HasDerivAt.comp r₀ (hasDerivAt_surfaceResistivity hvac hmet (hρ2 i)) (hdρ i)).mul_const
      (Ψ i a b)
  have hsum : HasDerivAt
      (fun r ↦ ∑ i : t, surfaceResistivity Rvac Rmet (ρ r i) * Ψ i a b)
      (∑ i : t, surfaceResistivityDeriv Rvac Rmet (ρ r₀ i) * dρ i * Ψ i a b) r₀ :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  simpa only [materialMatrix_apply] using hsum

/-- Matrix-valued chain rule for `materialMatrix` along a differentiable density curve
$r \mapsto \rho(r)$ satisfying $\rho(r_0)_i \ne 2$ for every element $i$. -/
theorem hasDerivAt_materialMatrix_comp {t n : Type*} [Fintype t]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    {ρ : ℝ → t → ℝ} {dρ : t → ℝ} {r₀ : ℝ}
    (hρ2 : ∀ i, ρ r₀ i ≠ 2) (hdρ : ∀ i, HasDerivAt (fun r ↦ ρ r i) (dρ i) r₀) :
    HasDerivAt (fun r ↦ materialMatrix Rvac Rmet Ψ (ρ r))
      (∑ i, (surfaceResistivityDeriv Rvac Rmet (ρ r₀ i) * dρ i) • Ψ i) r₀ :=
  hasDerivAt_matrix_of_apply fun a b ↦ by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      hasDerivAt_materialMatrix_comp_apply hvac hmet Ψ hρ2 hdρ a b

/-- Bilinear-form chain rule for $r \mapsto z^{\mathrm{T}} \mathbf{R}_\rho(\rho(r)) v$ along a
differentiable density curve $r \mapsto \rho(r)$ satisfying $\rho(r_0)_i \ne 2$ for all $i$. -/
theorem hasDerivAt_dotProduct_materialMatrix_mulVec_comp {t n : Type*} [Fintype t] [Fintype n]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    {ρ : ℝ → t → ℝ} {dρ : t → ℝ} {r₀ : ℝ}
    (hρ2 : ∀ i, ρ r₀ i ≠ 2) (hdρ : ∀ i, HasDerivAt (fun r ↦ ρ r i) (dρ i) r₀)
    (z v : n → ℝ) :
    HasDerivAt (fun r ↦ z ⬝ᵥ (materialMatrix Rvac Rmet Ψ (ρ r) *ᵥ v))
      (∑ i, surfaceResistivityDeriv Rvac Rmet (ρ r₀ i) * dρ i * (z ⬝ᵥ (Ψ i *ᵥ v))) r₀ := by
  have heq : (fun r ↦ z ⬝ᵥ (materialMatrix Rvac Rmet Ψ (ρ r) *ᵥ v)) =
      fun r ↦ ∑ i, surfaceResistivity Rvac Rmet (ρ r i) * (z ⬝ᵥ (Ψ i *ᵥ v)) := by
    ext r
    simp [materialMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec]
  rw [heq]
  have hterm (i : t) :
      HasDerivAt (fun r ↦ surfaceResistivity Rvac Rmet (ρ r i) * (z ⬝ᵥ (Ψ i *ᵥ v)))
        (surfaceResistivityDeriv Rvac Rmet (ρ r₀ i) * dρ i * (z ⬝ᵥ (Ψ i *ᵥ v))) r₀ :=
    (HasDerivAt.comp r₀ (hasDerivAt_surfaceResistivity hvac hmet (hρ2 i)) (hdρ i)).mul_const
      (z ⬝ᵥ (Ψ i *ᵥ v))
  exact HasDerivAt.fun_sum fun i _ ↦ hterm i

/-- Coordinate partial derivative of the bilinear form
$s \mapsto z^{\mathrm{T}} \mathbf{R}_\rho(\mathrm{update}\,\rho\,k\,s) v$ at any $\rho_k \ne 2$. -/
theorem hasDerivAt_dotProduct_materialMatrix_mulVec_coord {t n : Type*} [Fintype t]
    [DecidableEq t] [Fintype n] {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (Ψ : t → Matrix n n ℝ) (ρ : t → ℝ) {k : t} (hk : ρ k ≠ 2) (z v : n → ℝ) :
    HasDerivAt (fun s ↦ z ⬝ᵥ (materialMatrix Rvac Rmet Ψ (Function.update ρ k s) *ᵥ v))
      (surfaceResistivityDeriv Rvac Rmet (ρ k) * (z ⬝ᵥ (Ψ k *ᵥ v))) (ρ k) := by
  have heq : (fun s ↦ z ⬝ᵥ (materialMatrix Rvac Rmet Ψ (Function.update ρ k s) *ᵥ v)) =
      fun s ↦ surfaceResistivity Rvac Rmet s * (z ⬝ᵥ (Ψ k *ᵥ v)) +
        ∑ i ∈ Finset.univ.erase k, surfaceResistivity Rvac Rmet (ρ i) * (z ⬝ᵥ (Ψ i *ᵥ v)) := by
    ext s
    simp only [materialMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [heq]
  exact ((hasDerivAt_surfaceResistivity hvac hmet hk).mul_const (z ⬝ᵥ (Ψ k *ᵥ v))).add_const _

end MaterialMatrix

/-! ### Three-region passive / fixed / active design parametrization -/

section RegionDensity

/-- Three-region elementwise density profile assigning vacuum density $0$ on `passive`, conductor
density $1$ on `fixed \ passive`, and uniform design density `ρDesign` on the active design region
`(passive ∪ fixed)ᶜ`. -/
noncomputable def regionDensity {t : Type*} (passive fixed : Set t) (ρDesign : ℝ) (i : t) : ℝ := by
  classical
  exact if i ∈ passive then 0 else if i ∈ fixed then 1 else ρDesign

@[simp, grind =]
theorem regionDensity_of_mem_passive {t : Type*} (passive fixed : Set t) (ρDesign : ℝ) {i : t}
    (hi : i ∈ passive) :
    regionDensity passive fixed ρDesign i = 0 := by
  classical
  simp [regionDensity, hi]

@[simp, grind =]
theorem regionDensity_of_notMem_passive_of_mem_fixed {t : Type*} (passive fixed : Set t)
    (ρDesign : ℝ) {i : t} (hpas : i ∉ passive) (hfix : i ∈ fixed) :
    regionDensity passive fixed ρDesign i = 1 := by
  classical
  simp [regionDensity, hpas, hfix]

/-- When `passive` and `fixed` are disjoint, `regionDensity` evaluates to $1$ on `fixed`. -/
theorem regionDensity_of_mem_fixed {t : Type*} {passive fixed : Set t}
    (hdisj : Disjoint passive fixed) (ρDesign : ℝ) {i : t} (hi : i ∈ fixed) :
    regionDensity passive fixed ρDesign i = 1 :=
  regionDensity_of_notMem_passive_of_mem_fixed passive fixed ρDesign
    (Set.disjoint_right.mp hdisj hi) hi

@[simp, grind =]
theorem regionDensity_of_notMem {t : Type*} (passive fixed : Set t) (ρDesign : ℝ) {i : t}
    (hpas : i ∉ passive) (hfix : i ∉ fixed) :
    regionDensity passive fixed ρDesign i = ρDesign := by
  classical
  simp [regionDensity, hpas, hfix]

/-- On the active design region `(passive ∪ fixed)ᶜ`, `regionDensity` evaluates to `ρDesign`. -/
theorem regionDensity_of_mem_compl_union {t : Type*} (passive fixed : Set t) (ρDesign : ℝ) {i : t}
    (hi : i ∈ (passive ∪ fixed)ᶜ) :
    regionDensity passive fixed ρDesign i = ρDesign := by
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hi
  exact regionDensity_of_notMem passive fixed ρDesign hi.1 hi.2

/-- Whenever $\rho_{\mathrm{design}} \in [0, 1]$, every element density in `regionDensity` lies in
$[0, 1]$. -/
theorem regionDensity_mem_Icc {t : Type*} (passive fixed : Set t) {ρDesign : ℝ}
    (hρ : ρDesign ∈ Set.Icc 0 1) (i : t) :
    regionDensity passive fixed ρDesign i ∈ Set.Icc 0 1 := by
  by_cases hpas : i ∈ passive
  · rw [regionDensity_of_mem_passive passive fixed ρDesign hpas]
    exact ⟨le_rfl, zero_le_one⟩
  · by_cases hfix : i ∈ fixed
    · rw [regionDensity_of_notMem_passive_of_mem_fixed passive fixed ρDesign hpas hfix]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [regionDensity_of_notMem passive fixed ρDesign hpas hfix]
      exact hρ

/-- Whenever $\rho_{\mathrm{design}} \ne 2$, `regionDensity` avoids the pole $2$ at every
element. -/
theorem regionDensity_ne_two {t : Type*} (passive fixed : Set t) {ρDesign : ℝ} (hρ : ρDesign ≠ 2)
    (i : t) :
    regionDensity passive fixed ρDesign i ≠ 2 := by
  by_cases hpas : i ∈ passive
  · rw [regionDensity_of_mem_passive passive fixed ρDesign hpas]
    norm_num
  · by_cases hfix : i ∈ fixed
    · rw [regionDensity_of_notMem_passive_of_mem_fixed passive fixed ρDesign hpas hfix]
      norm_num
    · rw [regionDensity_of_notMem passive fixed ρDesign hpas hfix]
      exact hρ

/-- At the lower design endpoint $\rho_{\mathrm{design}} = 0$ with disjoint `passive` and `fixed`,
the active design region merges with the passive vacuum region so that only `fixed` carries unit
density. -/
theorem regionDensity_zero_eq {t : Type*} {passive fixed : Set t}
    (hdisj : Disjoint passive fixed) :
    regionDensity passive fixed 0 = regionDensity fixedᶜ fixed 0 := by
  ext i
  by_cases hfix : i ∈ fixed
  · rw [regionDensity_of_mem_fixed hdisj 0 hfix,
      regionDensity_of_mem_fixed disjoint_compl_left 0 hfix]
  · by_cases hpas : i ∈ passive
    · rw [regionDensity_of_mem_passive passive fixed 0 hpas,
        regionDensity_of_mem_passive fixedᶜ fixed 0 hfix]
    · rw [regionDensity_of_notMem passive fixed 0 hpas hfix,
        regionDensity_of_mem_passive fixedᶜ fixed 0 hfix]

/-- At the upper design endpoint $\rho_{\mathrm{design}} = 1$, the active design region merges with
the fixed conductor region so that every element outside `passive` carries unit density. -/
theorem regionDensity_one_eq {t : Type*} (passive fixed : Set t) :
    regionDensity passive fixed 1 = regionDensity passive passiveᶜ 1 := by
  ext i
  by_cases hpas : i ∈ passive
  · rw [regionDensity_of_mem_passive passive fixed 1 hpas,
      regionDensity_of_mem_passive passive passiveᶜ 1 hpas]
  · by_cases hfix : i ∈ fixed
    · rw [regionDensity_of_notMem_passive_of_mem_fixed passive fixed 1 hpas hfix,
        regionDensity_of_notMem_passive_of_mem_fixed passive passiveᶜ 1 hpas hpas]
    · rw [regionDensity_of_notMem passive fixed 1 hpas hfix,
        regionDensity_of_notMem_passive_of_mem_fixed passive passiveᶜ 1 hpas hpas]

/-- On `passive`, the surface resistivity under `regionDensity` equals $R_{\mathrm{vac}}$. -/
theorem surfaceResistivity_regionDensity_of_mem_passive {t : Type*} (Rvac Rmet : ℝ)
    (passive fixed : Set t) (ρDesign : ℝ) {i : t} (hi : i ∈ passive) :
    surfaceResistivity Rvac Rmet (regionDensity passive fixed ρDesign i) = Rvac := by
  rw [regionDensity_of_mem_passive passive fixed ρDesign hi, surfaceResistivity_zero]

/-- On `fixed` (disjoint from `passive`), the surface resistivity under `regionDensity` equals
$R_{\mathrm{met}}$. -/
theorem surfaceResistivity_regionDensity_of_mem_fixed {t : Type*} {Rvac Rmet : ℝ}
    (hvac : 0 < Rvac) (hmet : 0 ≤ Rmet) {passive fixed : Set t} (hdisj : Disjoint passive fixed)
    (ρDesign : ℝ) {i : t} (hi : i ∈ fixed) :
    surfaceResistivity Rvac Rmet (regionDensity passive fixed ρDesign i) = Rmet := by
  rw [regionDensity_of_mem_fixed hdisj ρDesign hi, surfaceResistivity_one hvac hmet]

/-- On the active design region `(passive ∪ fixed)ᶜ`, the surface resistivity under `regionDensity`
equals `surfaceResistivity Rvac Rmet ρDesign`. -/
theorem surfaceResistivity_regionDensity_of_mem_compl_union {t : Type*} (Rvac Rmet : ℝ)
    (passive fixed : Set t) (ρDesign : ℝ) {i : t} (hi : i ∈ (passive ∪ fixed)ᶜ) :
    surfaceResistivity Rvac Rmet (regionDensity passive fixed ρDesign i) =
      surfaceResistivity Rvac Rmet ρDesign := by
  rw [regionDensity_of_mem_compl_union passive fixed ρDesign hi]

/-- Decomposition of the assembled material matrix under `regionDensity` into passive vacuum,
fixed conductor, and active design contributions over arbitrary disjoint subsets `passive` and
`fixed`. -/
theorem materialMatrix_regionDensity {t n : Type*} [Fintype t] {Rvac Rmet : ℝ}
    (hvac : 0 < Rvac) (hmet : 0 ≤ Rmet) {passive fixed : Set t} (hdisj : Disjoint passive fixed)
    (Ψ : t → Matrix n n ℝ) (ρDesign : ℝ) :
    materialMatrix Rvac Rmet Ψ (regionDensity passive fixed ρDesign) =
      Rvac • (∑ i, passive.indicator Ψ i) +
        Rmet • (∑ i, fixed.indicator Ψ i) +
        surfaceResistivity Rvac Rmet ρDesign • (∑ i, (passive ∪ fixed)ᶜ.indicator Ψ i) := by
  rw [materialMatrix_def, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpas : i ∈ passive
  · have hfix : i ∉ fixed := Set.disjoint_left.mp hdisj hpas
    simp [hpas, hfix]
  · by_cases hfix : i ∈ fixed
    · simp [hpas, hfix, surfaceResistivity_one hvac hmet]
    · simp [hpas, hfix]

/-- Finset-indexed three-region decomposition of `materialMatrix` into explicit sums over
`passive`, `fixed`, and `(passive ∪ fixed)ᶜ`. -/
theorem materialMatrix_regionDensity_finset {t n : Type*} [Fintype t] [DecidableEq t]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 ≤ Rmet) {passive fixed : Finset t}
    (hdisj : Disjoint passive fixed) (Ψ : t → Matrix n n ℝ) (ρDesign : ℝ) :
    materialMatrix Rvac Rmet Ψ (regionDensity (↑passive) (↑fixed) ρDesign) =
      Rvac • (∑ i ∈ passive, Ψ i) +
        Rmet • (∑ i ∈ fixed, Ψ i) +
        surfaceResistivity Rvac Rmet ρDesign • (∑ i ∈ (passive ∪ fixed)ᶜ, Ψ i) := by
  have hind (s : Finset t) : ∑ i, (s : Set t).indicator Ψ i = ∑ i ∈ s, Ψ i :=
    Finset.sum_indicator_subset Ψ (Finset.subset_univ s)
  have hcompl : (((passive : Set t) ∪ (fixed : Set t))ᶜ : Set t) =
      (((passive ∪ fixed)ᶜ : Finset t) : Set t) := by
    rw [Finset.coe_compl, Finset.coe_union]
  rw [materialMatrix_regionDensity hvac hmet (Finset.disjoint_coe.mpr hdisj) Ψ ρDesign,
    hind passive, hind fixed, hcompl, hind ((passive ∪ fixed)ᶜ)]

private lemma hasDerivAt_materialMatrix_regionDensity_apply {t n : Type*} [Fintype t]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (passive fixed : Set t)
    (Ψ : t → Matrix n n ℝ) {ρDesign : ℝ} (hρ : ρDesign ≠ 2) (a b : n) :
    HasDerivAt (fun r ↦ materialMatrix Rvac Rmet Ψ (regionDensity passive fixed r) a b)
      ((surfaceResistivityDeriv Rvac Rmet ρDesign • ∑ i, (passive ∪ fixed)ᶜ.indicator Ψ i) a b)
      ρDesign := by
  classical
  let dρ : t → ℝ := fun i ↦ if i ∈ (passive ∪ fixed)ᶜ then 1 else 0
  have hdρ : ∀ i, HasDerivAt (fun r ↦ regionDensity passive fixed r i) (dρ i) ρDesign := by
    intro i
    by_cases hpas : i ∈ passive
    · have hcomp : i ∉ (passive ∪ fixed)ᶜ := by simp [hpas]
      simp only [regionDensity_of_mem_passive passive fixed _ hpas, dρ, hcomp, ↓reduceIte]
      exact hasDerivAt_const ρDesign 0
    · by_cases hfix : i ∈ fixed
      · have hcomp : i ∉ (passive ∪ fixed)ᶜ := by simp [hfix]
        simp only [regionDensity_of_notMem_passive_of_mem_fixed passive fixed _ hpas hfix,
          dρ, hcomp, ↓reduceIte]
        exact hasDerivAt_const ρDesign 1
      · have hcomp : i ∈ (passive ∪ fixed)ᶜ := by simp [hpas, hfix]
        simp only [regionDensity_of_notMem passive fixed _ hpas hfix, dρ, hcomp, ↓reduceIte]
        exact hasDerivAt_id ρDesign
  have hcomp := hasDerivAt_materialMatrix_comp_apply hvac hmet Ψ
    (fun i ↦ regionDensity_ne_two passive fixed hρ i) hdρ a b
  refine hcomp.congr_deriv ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ (passive ∪ fixed)ᶜ
  · rw [Set.indicator_of_mem hi, regionDensity_of_mem_compl_union passive fixed ρDesign hi]
    simp only [dρ, hi, ↓reduceIte, mul_one]
  · rw [Set.indicator_of_notMem hi]
    simp only [dρ, hi, ↓reduceIte, mul_zero, zero_mul, Matrix.zero_apply]

/-- Exact derivative of the three-region material matrix with respect to the active design density
$\rho_{\mathrm{design}}$ at any $\rho_{\mathrm{design}} \ne 2$: passive and fixed elements have
zero sensitivity, while the active design region contributes
$R_{\mathrm{s}}'(\rho_{\mathrm{design}}) \sum_{i \notin \mathrm{passive} \cup \mathrm{fixed}}
\mathbf{\Psi}_i$. -/
theorem hasDerivAt_materialMatrix_regionDensity {t n : Type*} [Fintype t]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (passive fixed : Set t)
    (Ψ : t → Matrix n n ℝ) {ρDesign : ℝ} (hρ : ρDesign ≠ 2) :
    HasDerivAt (fun r ↦ materialMatrix Rvac Rmet Ψ (regionDensity passive fixed r))
      (surfaceResistivityDeriv Rvac Rmet ρDesign • ∑ i, (passive ∪ fixed)ᶜ.indicator Ψ i)
      ρDesign :=
  hasDerivAt_matrix_of_apply
    (hasDerivAt_materialMatrix_regionDensity_apply hvac hmet passive fixed Ψ hρ)

/-- Finset-indexed derivative of the three-region material matrix with respect to the active design
density $\rho_{\mathrm{design}}$ at any $\rho_{\mathrm{design}} \ne 2$. -/
theorem hasDerivAt_materialMatrix_regionDensity_finset {t n : Type*} [Fintype t] [DecidableEq t]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (passive fixed : Finset t)
    (Ψ : t → Matrix n n ℝ) {ρDesign : ℝ} (hρ : ρDesign ≠ 2) :
    HasDerivAt (fun r ↦ materialMatrix Rvac Rmet Ψ (regionDensity (↑passive) (↑fixed) r))
      (surfaceResistivityDeriv Rvac Rmet ρDesign • ∑ i ∈ (passive ∪ fixed)ᶜ, Ψ i)
      ρDesign := by
  have hcompl : (((passive : Set t) ∪ (fixed : Set t))ᶜ : Set t) =
      (((passive ∪ fixed)ᶜ : Finset t) : Set t) := by
    rw [Finset.coe_compl, Finset.coe_union]
  have hind (a b : n) :
      (∑ i, (((passive : Set t) ∪ (fixed : Set t))ᶜ).indicator Ψ i) a b =
        (∑ i ∈ (passive ∪ fixed)ᶜ, Ψ i) a b := by
    rw [hcompl, Finset.sum_indicator_subset Ψ (Finset.subset_univ _)]
  refine hasDerivAt_matrix_of_apply fun a b ↦ ?_
  refine (hasDerivAt_materialMatrix_regionDensity_apply hvac hmet
    (passive : Set t) (fixed : Set t) Ψ hρ a b).congr_deriv ?_
  simp only [Matrix.smul_apply, hind a b]

end RegionDensity

end Papers.arxiv_2502_03985

end
