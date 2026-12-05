module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Plumridge, Cory Hauck, Steffen
   Schotthofer, "Data-Driven Filtering of the Spherical Harmonics Method", arXiv:2510.05452,
   https://arxiv.org/abs/2510.05452. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05452.Defs
public import Papers.arxiv_2510_05452.DiscretizationAndOptimization
public import Papers.arxiv_2510_05452.FluxAndReductions
public import Papers.arxiv_2510_05452.RotationalInvariance

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Source Discrepancies (`arXiv:2510.05452v1`)

This module compiles explicit mathematical counterexamples on genuine carriers for the source
statement discrepancies found in `NN_FPN.tex` (`arXiv:2510.05452v1`),
corresponding one-to-one with `README.md#formalization-notes`:

1. **Inflow boundary condition** (Section 2.1, Eq. (3), `NN_FPN.tex` line 198): the literal sign
   $\pm \mathbf{n}(\bm{x}) \cdot \bm{\Omega} \ge 0$ fails to characterize the inflow boundary
   $\Gamma^- = \{(\bm{x}, \bm{\Omega}) \in \partial X \times \mathbb{S}^2 :
   \mathbf{n}(\bm{x}) \cdot \bm{\Omega} \le 0\}$ under either sign reading ($+$, disjunction, or
   conjunction), witnessed on the unit open ball $X = B(0, 1) \subset \mathbb{R}^3$.
2. **Complex spherical harmonic recursion** (Appendix A, `\label{eq:recursion_complex}`,
   `NN_FPN.tex` lines 1655–1660, sequential Eq. (72)): refuted in all three vector components due
   to the spurious outer factor $i$ in $\frac{1}{2}i$, missing complex conjugation bars on $Y$ in
   row 2, and $r_{\ell+1}^m$ in place of $b_{\ell+1}^m$ in row 3, with all neighbor harmonic
   indices strictly in bounds.
3. **Real spherical harmonic recursion** (Appendix A, `\label{eq:recursion_real}`, `NN_FPN.tex`
   lines 1671–1678 and 1681–1698, sequential Eq. (75)): modeled verbatim with unguarded
   $\tilde{c}, \tilde{d}, \tilde{e}, \tilde{f}$ and the fourth row-2 magnetic index $-|m| + 1$;
   refuted in all three vector components due to $(1 - \delta_{\ell, 1})$, degree $\ell - 1$ on
   $d$ and $f$ terms, erroneous magnetic orders, outer $\mathrm{sgn}(m)/2$ in row 2, and outer
   $\mathrm{sgn}(m)$ sign flip for $m < 0$ in row 3, using strictly well-defined real coefficients
   (`rawTildeCoeff*`) and all-in-bounds modes $(\ell, m) = (3, 1)$, $(2, 2)$, and $(2, -1)$.
4. **Legendre $L^2([-1, 1])$ normalization** (Appendix B.1, fourth body footnote at `NN_FPN.tex`
   line 1710): the printed expression $\frac{2\ell + 1}{2}$ is the reciprocal of
   $\int_{-1}^1 |P_\ell(\mu)|^2 \, d\mu = \frac{2}{2\ell + 1}$ for every $\ell \in \mathbb{N}$
   (matching Section 2.2, line 227).
5. **Heun RK2 stage averaging** (Appendix B.3, third subequation of `\label{eq:Heun}`, `NN_FPN.tex`
   lines 1834–1839, sequential Eq. (91c)): the printed update
   $\frac{1}{2}(\vec{\mathbf{v}}^{(1)} + \vec{\mathbf{v}}^{(2)})$ disagrees with the Shu–Osher Heun
   update $\frac{1}{2}(\vec{\mathbf{v}}^k + \vec{\mathbf{v}}^{(2)})$ and fails first-order
   consistency even on constant-source steps of `fvHeunStepHarmonic`.

## Main declarations

* `Papers.«arxiv-2510.05452».erratum_eq3_inflow_boundary_counterexample`
* `Papers.«arxiv-2510.05452».erratum_eq43_complex_row0_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq43_complex_row1_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq43_complex_row1_no_outer_i_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq43_complex_row2_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq43_complex_row2_r_coeff_counterexample`
* `Papers.«arxiv-2510.05452».rawRecCoeffC`, `Papers.«arxiv-2510.05452».rawRecCoeffD`,
  `Papers.«arxiv-2510.05452».rawRecCoeffE`, `Papers.«arxiv-2510.05452».rawRecCoeffF`,
  `Papers.«arxiv-2510.05452».rawTildeCoeffC`, `Papers.«arxiv-2510.05452».rawTildeCoeffD`,
  `Papers.«arxiv-2510.05452».rawTildeCoeffE`, `Papers.«arxiv-2510.05452».rawTildeCoeffF`,
  `Papers.«arxiv-2510.05452».erratum_eq46_real_row0_deg3_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq46_real_row0_deg2_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq46_real_row1_deg3_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq46_real_row1_deg2_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq46_real_row2_neg_m_counterexample`
* `Papers.«arxiv-2510.05452».erratum_footnote5_legendre_norm_counterexample`
* `Papers.«arxiv-2510.05452».erratum_eq55c_heun_general_counterexample`,
  `Papers.«arxiv-2510.05452».erratum_eq55c_heun_fv_counterexample`
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05452

open MeasureTheory Metric Set Real SphericalHarmonic
open scoped Matrix RealInnerProductSpace

/-! ### 1. Section 2.1, Eq. (3): Inflow boundary condition -/

/-- Counterexample to the literal inflow boundary formula
$\Gamma^- = \{(\bm{x}, \bm{\Omega}) \in \partial X \times \mathbb{S}^2 :
\pm \mathbf{n}(\bm{x}) \cdot \bm{\Omega} \ge 0\}$ in `NN_FPN.tex` Eq. (3) (line 198):
on the open unit ball $X = B(0, 1) \subset \mathbb{R}^3$ with outward unit normal
$\mathbf{n}(\bm{x}) = \bm{x}$, at $\bm{x}_0 = \mathbf{e}_0 \in \partial X$:
- the outward direction $\bm{\Omega}_{\mathrm{out}} = \mathbf{e}_0$ satisfies
  $+\mathbf{n}(\bm{x}_0) \cdot \bm{\Omega}_{\mathrm{out}} > 0$ (and hence the disjunction
  $+\mathbf{n}\cdot\bm{\Omega} \ge 0 \lor -\mathbf{n}\cdot\bm{\Omega} \ge 0$) while violating
  inflow $\mathbf{n}(\bm{x}_0) \cdot \bm{\Omega}_{\mathrm{out}} \le 0$; and
- the strict inflow direction $\bm{\Omega}_{\mathrm{in}} = -\mathbf{e}_0$ satisfies
  $\mathbf{n}(\bm{x}_0) \cdot \bm{\Omega}_{\mathrm{in}} < 0$ (the repaired inflow condition in
  `SatisfiesRTEIBVP`), yet violates both $+\mathbf{n}\cdot\bm{\Omega} \ge 0$ and the conjunction
  $+\mathbf{n}\cdot\bm{\Omega} \ge 0 \land -\mathbf{n}\cdot\bm{\Omega} \ge 0$. -/
theorem erratum_eq3_inflow_boundary_counterexample :
    let X : Set Space3 := Metric.ball (0 : Space3) 1
    let nOut : Space3 → Space3 := fun x ↦ x
    let e0 : Space3 := EuclideanSpace.single 0 (1 : ℝ)
    let ωOut : Sphere2 := ⟨e0, by simp [e0]⟩
    let ωIn : Sphere2 := ⟨-e0, by simp [e0]⟩
    e0 ∈ frontier X ∧
      (0 < ⟪nOut e0, (ωOut : Space3)⟫ ∧ ¬(⟪nOut e0, (ωOut : Space3)⟫ ≤ 0)) ∧
      (⟪nOut e0, (ωIn : Space3)⟫ ≤ 0 ∧
        ¬(0 ≤ ⟪nOut e0, (ωIn : Space3)⟫) ∧
        ¬(0 ≤ ⟪nOut e0, (ωIn : Space3)⟫ ∧ 0 ≤ -⟪nOut e0, (ωIn : Space3)⟫)) := by
  intro X nOut e0 ωOut ωIn
  have he0norm : ‖e0‖ = 1 := by simp [e0]
  have hfront : e0 ∈ frontier X := by
    change e0 ∈ frontier (Metric.ball (0 : Space3) 1)
    rw [frontier_ball (0 : Space3) (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa [Metric.mem_sphere, dist_zero_right] using he0norm
  have hout : ⟪nOut e0, (ωOut : Space3)⟫ = 1 := by
    change ⟪e0, e0⟫ = 1
    rw [real_inner_self_eq_norm_sq, he0norm, one_pow]
  have hin : ⟪nOut e0, (ωIn : Space3)⟫ = -1 := by
    change ⟪e0, -e0⟫ = -1
    rw [inner_neg_right, real_inner_self_eq_norm_sq, he0norm, one_pow]
  refine ⟨hfront, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith, fun h ↦ by linarith [h.1]⟩⟩

/-! ### 2. Appendix A, `\label{eq:recursion_complex}`: Complex spherical harmonic recursion -/

/-- Literal printed RHS for row 1 ($\Omega^{(0)} \overline{Y}_\ell^m$) of
`\label{eq:recursion_complex}` (`NN_FPN.tex`, lines 1655–1658; sequential Eq. (72)). -/
def printedComplexRecRow0 (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℂ :=
  (Complex.I / 2) *
    (-(recCoeffC ((ℓ : ℤ) - 1) (m - 1) : ℂ) *
        star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m - 1) ω) +
      (recCoeffD ((ℓ : ℤ) + 1) (m - 1) : ℂ) * star (sphereHarmonic3D (ℓ + 1) (m - 1) ω) +
      (recCoeffE ((ℓ : ℤ) - 1) (m + 1) : ℂ) *
        star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m + 1) ω) -
      (recCoeffF ((ℓ : ℤ) + 1) (m + 1) : ℂ) * star (sphereHarmonic3D (ℓ + 1) (m + 1) ω))

/-- Literal printed RHS for row 2 ($\Omega^{(1)} \overline{Y}_\ell^m$) of
`\label{eq:recursion_complex}` (`NN_FPN.tex`, lines 1655–1659; sequential Eq. (72)), featuring
both the outer factor $\frac{1}{2}i$ and unconjugated $Y_{\ell \pm 1}^{m \pm 1}$. -/
def printedComplexRecRow1 (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℂ :=
  (Complex.I / 2) * (Complex.I *
    ((recCoeffC ((ℓ : ℤ) - 1) (m - 1) : ℂ) * sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m - 1) ω -
      (recCoeffD ((ℓ : ℤ) + 1) (m - 1) : ℂ) * sphereHarmonic3D (ℓ + 1) (m - 1) ω +
      (recCoeffE ((ℓ : ℤ) - 1) (m + 1) : ℂ) * sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m + 1) ω -
      (recCoeffF ((ℓ : ℤ) + 1) (m + 1) : ℂ) * sphereHarmonic3D (ℓ + 1) (m + 1) ω))

/-- Partially repaired row 2 of `\label{eq:recursion_complex}` with outer $\frac{1}{2}$ instead
of $\frac{1}{2}i$, still preserving the unconjugated $Y_{\ell \pm 1}^{m \pm 1}$ typo of line
1659. -/
def printedComplexRecRow1NoOuterI (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℂ :=
  (Complex.I / 2) *
    ((recCoeffC ((ℓ : ℤ) - 1) (m - 1) : ℂ) * sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m - 1) ω -
      (recCoeffD ((ℓ : ℤ) + 1) (m - 1) : ℂ) * sphereHarmonic3D (ℓ + 1) (m - 1) ω +
      (recCoeffE ((ℓ : ℤ) - 1) (m + 1) : ℂ) * sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m + 1) ω -
      (recCoeffF ((ℓ : ℤ) + 1) (m + 1) : ℂ) * sphereHarmonic3D (ℓ + 1) (m + 1) ω)

/-- Literal printed RHS for row 3 ($\Omega^{(2)} \overline{Y}_\ell^m$) of
`\label{eq:recursion_complex}` (`NN_FPN.tex`, lines 1655–1660; sequential Eq. (72)), featuring
both the outer factor $\frac{1}{2}i$ and $r_{\ell+1}^m(\bm{\Omega})$ in place of
$b_{\ell+1}^m$. -/
def printedComplexRecRow2 (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℂ :=
  (Complex.I / 2) * (2 *
    ((recCoeffA ((ℓ : ℤ) - 1) m : ℂ) * star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) m ω) +
      (realSphereHarmonic (ℓ + 1) m ω : ℂ) * star (sphereHarmonic3D (ℓ + 1) m ω)))

/-- Partially repaired row 3 of `\label{eq:recursion_complex}` with outer $\frac{1}{2}$ instead
of $\frac{1}{2}i$, still preserving $r_{\ell+1}^m(\bm{\Omega})$ in place of $b_{\ell+1}^m$. -/
def printedComplexRecRow2NoOuterI (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℂ :=
  (recCoeffA ((ℓ : ℤ) - 1) m : ℂ) * star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) m ω) +
    (realSphereHarmonic (ℓ + 1) m ω : ℂ) * star (sphereHarmonic3D (ℓ + 1) m ω)

private lemma sphereHarmonic3D_two_zero_equator (φ : ℝ) :
    star (sphereHarmonic3D 2 0 (colatSpherePoint (π / 2) φ)) =
      ((-(Real.sqrt (5 / (4 * π)) / 2) : ℝ) : ℂ) := by
  have hθ : (π / 2 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [sphereHarmonic3D_colatSpherePoint 2 0 hθ φ, sphericalHarmonic_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.star_def,
    Complex.conj_ofReal, Real.cos_pi_div_two, Real.assocLegendre_two_zero, normFactor_zero_right]
  have h5 : (2 * ((2 : ℕ) : ℝ) + 1) / (4 * π) = 5 / (4 * π) := by norm_num
  rw [h5]
  congr 1; ring

private lemma star_sphereHarmonic3D_one_zero_north :
    star (sphereHarmonic3D 1 0 (colatSpherePoint 0 0)) =
      ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) := by
  have hθ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨le_rfl, Real.pi_pos.le⟩
  rw [sphereHarmonic3D_colatSpherePoint 1 0 hθ 0, sphericalHarmonic_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.star_def,
    Complex.conj_ofReal, Real.cos_zero, Real.assocLegendre_one_zero, normFactor_zero_right]
  have h3 : (2 * ((1 : ℕ) : ℝ) + 1) / (4 * π) = 3 / (4 * π) := by norm_num
  rw [h3]

private lemma star_sphereHarmonic3D_two_zero_north :
    star (sphereHarmonic3D 2 0 (colatSpherePoint 0 0)) =
      ((Real.sqrt (5 / (4 * π)) : ℝ) : ℂ) := by
  have hθ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨le_rfl, Real.pi_pos.le⟩
  rw [sphereHarmonic3D_colatSpherePoint 2 0 hθ 0, sphericalHarmonic_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.star_def,
    Complex.conj_ofReal, Real.cos_zero, Real.assocLegendre_two_zero, normFactor_zero_right]
  have h5 : (2 * ((2 : ℕ) : ℝ) + 1) / (4 * π) = 5 / (4 * π) := by norm_num
  rw [h5]
  congr 1; norm_num

/-- Counterexample to `\label{eq:recursion_complex}` row 1 at the strictly in-bounds mode
$(\ell, m) = (2, 0)$ and $\bm{\Omega} = \mathbf{e}_0 = \mathrm{colatSpherePoint}(\pi/2, 0)$:
multiplying the repaired identity `mul_star_sphereHarmonic3D_zero` by $i$ shows that equality with
`printedComplexRecRow0` would force $\Omega^{(0)} \overline{Y}_2^0(\mathbf{e}_0) = 0$, whereas
its value is $-\frac{1}{2}\sqrt{5/(4\pi)} \ne 0$. -/
theorem erratum_eq43_complex_row0_counterexample :
    let ω : Sphere2 := colatSpherePoint (π / 2) 0
    ((ω : Space3) 0 : ℂ) * star (sphereHarmonic3D 2 0 ω) ≠ printedComplexRecRow0 2 0 ω := by
  intro ω hEq
  have hrep := mul_star_sphereHarmonic3D_zero (ℓ := 2) (m := 0) (by norm_num) ω
  have hprint : printedComplexRecRow0 2 0 ω =
      Complex.I * (((ω : Space3) 0 : ℂ) * star (sphereHarmonic3D 2 0 ω)) := by
    rw [printedComplexRecRow0, hrep]; ring
  have hzero : (1 - Complex.I) * (((ω : Space3) 0 : ℂ) * star (sphereHarmonic3D 2 0 ω)) = 0 := by
    calc (1 - Complex.I) * (((ω : Space3) 0 : ℂ) * star (sphereHarmonic3D 2 0 ω))
        = ((ω : Space3) 0 : ℂ) * star (sphereHarmonic3D 2 0 ω) - printedComplexRecRow0 2 0 ω := by
            rw [hprint]; ring
      _ = 0 := sub_eq_zero.mpr hEq
  have h1i : (1 - Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hval := (mul_eq_zero.mp hzero).resolve_left h1i
  have hcoord : (ω : Space3) 0 = 1 := by
    simp [ω, coe_colatSpherePoint, polarPoint3D_zero]
  rw [hcoord, sphereHarmonic3D_two_zero_equator 0] at hval
  have hre := congrArg Complex.re hval
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_re, Complex.zero_re] at hre
  have hpos : (0 : ℝ) < Real.sqrt (5 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
  linarith

private lemma star_eq_neg_self_at_pi_div_two (n : ℕ) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    sphereHarmonic3D n k (colatSpherePoint (π / 2) (π / 2)) =
      -star (sphereHarmonic3D n k (colatSpherePoint (π / 2) (π / 2))) := by
  have hθ : (π / 2 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [sphereHarmonic3D_colatSpherePoint n k hθ (π / 2), sphericalHarmonic_def,
    Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hexp : Complex.exp (Complex.I * (k : ℂ) * ((π / 2 : ℝ) : ℂ)) =
      -Complex.exp ((starRingEnd ℂ) (Complex.I * (k : ℂ) * ((π / 2 : ℝ) : ℂ))) := by
    rcases hk with rfl | rfl
    · have ha : Complex.I * ((1 : ℤ) : ℂ) * ((π / 2 : ℝ) : ℂ) =
          ((π / 2 : ℝ) : ℂ) * Complex.I := by ring
      have hb : (starRingEnd ℂ) (Complex.I * ((1 : ℤ) : ℂ) * ((π / 2 : ℝ) : ℂ)) =
          ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
        simp only [Int.cast_one, mul_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
          Complex.ofReal_neg]; ring
      rw [hb, ha, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · have ha : Complex.I * ((-1 : ℤ) : ℂ) * ((π / 2 : ℝ) : ℂ) =
          ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
        simp only [Int.cast_neg, Int.cast_one, Complex.ofReal_neg]; ring
      have hb : (starRingEnd ℂ) (Complex.I * ((-1 : ℤ) : ℂ) * ((π / 2 : ℝ) : ℂ)) =
          ((π / 2 : ℝ) : ℂ) * Complex.I := by
        simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, map_neg, map_mul, Complex.conj_I,
          Complex.conj_ofReal]; ring
      rw [hb, ha, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
  rw [hexp]; ring

/-- Counterexample to `\label{eq:recursion_complex}` row 2 at the strictly in-bounds mode
$(\ell, m) = (2, 0)$ and $\bm{\Omega} = \mathbf{e}_1 = \mathrm{colatSpherePoint}(\pi/2, \pi/2)$:
both the overall factor $\frac{1}{2}i \cdot i = -\frac{1}{2}$ and the missing conjugation bars on
$Y$ make the literal RHS evaluate to $+\Omega^{(1)} \overline{Y}_2^0(\mathbf{e}_1)$ only up to a
spurious $-i$, forcing $\Omega^{(1)} \overline{Y}_2^0(\mathbf{e}_1) = 0$ contrary to
$-\frac{1}{2}\sqrt{5/(4\pi)} \ne 0$. -/
theorem erratum_eq43_complex_row1_counterexample :
    let ω : Sphere2 := colatSpherePoint (π / 2) (π / 2)
    ((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω) ≠ printedComplexRecRow1 2 0 ω := by
  intro ω hEq
  have hrep := mul_star_sphereHarmonic3D_one (ℓ := 2) (m := 0) (by norm_num) ω
  have hz1 : sphereHarmonic3DZ (((2 : ℕ) : ℤ) - 1) (-1) ω =
      -star (sphereHarmonic3DZ (((2 : ℕ) : ℤ) - 1) (-1) ω) := by
    rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by rfl, sphereHarmonic3DZ_natCast]
    exact star_eq_neg_self_at_pi_div_two 1 (-1) (Or.inr rfl)
  have hz2 : sphereHarmonic3DZ (((2 : ℕ) : ℤ) - 1) 1 ω =
      -star (sphereHarmonic3DZ (((2 : ℕ) : ℤ) - 1) 1 ω) := by
    rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by rfl, sphereHarmonic3DZ_natCast]
    exact star_eq_neg_self_at_pi_div_two 1 1 (Or.inl rfl)
  have h3m1 := star_eq_neg_self_at_pi_div_two 3 (-1) (Or.inr rfl)
  have h3p1 := star_eq_neg_self_at_pi_div_two 3 1 (Or.inl rfl)
  have hprint : printedComplexRecRow1 2 0 ω =
      (-Complex.I) * (((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω)) := by
    rw [printedComplexRecRow1, zero_sub, zero_add]
    have hx := hrep
    simp only [zero_sub, zero_add] at hx
    rw [hz1, hz2, show (2 : ℕ) + 1 = 3 by rfl, h3m1, h3p1, hx]
    ring
  have hzero : (1 + Complex.I) * (((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω)) = 0 := by
    calc (1 + Complex.I) * (((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω))
        = ((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω) - printedComplexRecRow1 2 0 ω := by
            rw [hprint]; ring
      _ = 0 := sub_eq_zero.mpr hEq
  have h1i : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hval := (mul_eq_zero.mp hzero).resolve_left h1i
  have hcoord : (ω : Space3) 1 = 1 := by
    simp [ω, coe_colatSpherePoint, polarPoint3D_one, Real.sin_pi_div_two]
  rw [hcoord, sphereHarmonic3D_two_zero_equator (π / 2)] at hval
  have hre := congrArg Complex.re hval
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_re, Complex.zero_re] at hre
  have hpos : (0 : ℝ) < Real.sqrt (5 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Isolating the missing complex conjugation bars on $Y$ in `\label{eq:recursion_complex}` row 2:
even after repairing the spurious outer factor $\frac{1}{2}i$ to $\frac{1}{2}$, replacing
$\overline{Y}$ by $Y$ still flips the sign of the entire RHS at $(\ell, m) = (2, 0)$,
$\bm{\Omega} = \mathbf{e}_1$. -/
theorem erratum_eq43_complex_row1_no_outer_i_counterexample :
    let ω : Sphere2 := colatSpherePoint (π / 2) (π / 2)
    ((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω) ≠
      printedComplexRecRow1NoOuterI 2 0 ω := by
  intro ω hEq
  have hrep := mul_star_sphereHarmonic3D_one (ℓ := 2) (m := 0) (by norm_num) ω
  have hz1 : sphereHarmonic3DZ (((2 : ℕ) : ℤ) - 1) (-1) ω =
      -star (sphereHarmonic3DZ (((2 : ℕ) : ℤ) - 1) (-1) ω) := by
    rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by rfl, sphereHarmonic3DZ_natCast]
    exact star_eq_neg_self_at_pi_div_two 1 (-1) (Or.inr rfl)
  have hz2 : sphereHarmonic3DZ (((2 : ℕ) : ℤ) - 1) 1 ω =
      -star (sphereHarmonic3DZ (((2 : ℕ) : ℤ) - 1) 1 ω) := by
    rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by rfl, sphereHarmonic3DZ_natCast]
    exact star_eq_neg_self_at_pi_div_two 1 1 (Or.inl rfl)
  have h3m1 := star_eq_neg_self_at_pi_div_two 3 (-1) (Or.inr rfl)
  have h3p1 := star_eq_neg_self_at_pi_div_two 3 1 (Or.inl rfl)
  have hprint : printedComplexRecRow1NoOuterI 2 0 ω =
      -(((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω)) := by
    rw [printedComplexRecRow1NoOuterI, zero_sub, zero_add]
    have hx := hrep
    simp only [zero_sub, zero_add] at hx
    rw [hz1, hz2, show (2 : ℕ) + 1 = 3 by rfl, h3m1, h3p1, hx]; ring
  have hval : ((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω) = 0 := by
    have h2 : (2 : ℂ) * (((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω)) = 0 := by
      calc (2 : ℂ) * (((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω))
          = ((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D 2 0 ω) -
              printedComplexRecRow1NoOuterI 2 0 ω := by rw [hprint]; ring
        _ = 0 := sub_eq_zero.mpr hEq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcoord : (ω : Space3) 1 = 1 := by
    simp [ω, coe_colatSpherePoint, polarPoint3D_one, Real.sin_pi_div_two]
  rw [hcoord, sphereHarmonic3D_two_zero_equator (π / 2)] at hval
  have hre := congrArg Complex.re hval
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_re, Complex.zero_re] at hre
  have hpos : (0 : ℝ) < Real.sqrt (5 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Counterexample to `\label{eq:recursion_complex}` row 3 at $(\ell, m) = (1, 0)$ and north pole
$\bm{\Omega} = \mathbf{e}_2 = \mathrm{colatSpherePoint}(0, 0)$: all terms inside the parentheses
are real, so the spurious outer factor $\frac{1}{2}i \cdot 2 = i$ makes the printed RHS purely
imaginary ($\mathrm{Re} = 0$), whereas $\Omega^{(2)} \overline{Y}_1^0(\mathbf{e}_2) =
\sqrt{3/(4\pi)} > 0$. -/
theorem erratum_eq43_complex_row2_counterexample :
    let ω : Sphere2 := colatSpherePoint 0 0
    ((ω : Space3) 2 : ℂ) * star (sphereHarmonic3D 1 0 ω) ≠ printedComplexRecRow2 1 0 ω := by
  intro ω hEq
  have hre := congrArg Complex.re hEq
  have hlhs_coord : (ω : Space3) 2 = 1 := by
    simp [ω, coe_colatSpherePoint, polarPoint3D_two, Real.cos_zero]
  have hrhs_re : (printedComplexRecRow2 1 0 ω).re = 0 := by
    rw [printedComplexRecRow2, star_sphereHarmonic3D_two_zero_north]
    have h00 : star (sphereHarmonic3DZ (((1 : ℕ) : ℤ) - 1) 0 ω) =
        ((1 / Real.sqrt (4 * π) : ℝ) : ℂ) := by
      rw [show ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) by rfl, sphereHarmonic3DZ_natCast]
      have h0 := congrArg (star : ℂ → ℂ) (coe_realSphereHarmonic_eq_complexExpr 0 0 ω)
      rw [realHarmonicComplexExpr_def] at h0
      simp only [lt_irrefl, ↓reduceIte, realSphereHarmonic_zero_zero] at h0
      rw [← h0, Complex.star_def, Complex.conj_ofReal]
    rw [h00]
    have hc : (Complex.I / 2) * (2 * ((recCoeffA (((1 : ℕ) : ℤ) - 1) 0 : ℂ) *
        ((1 / Real.sqrt (4 * π) : ℝ) : ℂ) +
        (realSphereHarmonic (1 + 1) 0 ω : ℂ) * ((Real.sqrt (5 / (4 * π)) : ℝ) : ℂ))) =
        (((recCoeffA (((1 : ℕ) : ℤ) - 1) 0 * (1 / Real.sqrt (4 * π)) +
          realSphereHarmonic (1 + 1) 0 ω * Real.sqrt (5 / (4 * π)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs_coord, star_sphereHarmonic3D_one_zero_north, hrhs_re] at hre
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_re] at hre
  have hpos : (0 : ℝ) < Real.sqrt (3 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Isolating the $r_{\ell+1}^m$ vs $b_{\ell+1}^m$ discrepancy in `\label{eq:recursion_complex}`
row 3: even after removing the outer factor $i$, using $r_2^0(\mathbf{e}_2) = \sqrt{5/(4\pi)}$
instead of $b_2^0 = 2/\sqrt{15}$ fails at $(\ell, m) = (1, 0)$, $\bm{\Omega} = \mathbf{e}_2$. -/
theorem erratum_eq43_complex_row2_r_coeff_counterexample :
    let ω : Sphere2 := colatSpherePoint 0 0
    ((ω : Space3) 2 : ℂ) * star (sphereHarmonic3D 1 0 ω) ≠
      printedComplexRecRow2NoOuterI 1 0 ω := by
  intro ω hEq
  have hrep := mul_star_sphereHarmonic3D_two (ℓ := 1) (m := 0) (by norm_num) ω
  have hsub := congrArg (fun z : ℂ ↦ z - (((recCoeffA (((1 : ℕ) : ℤ) - 1) 0 : ℂ) *
      star (sphereHarmonic3DZ (((1 : ℕ) : ℤ) - 1) 0 ω)))) hEq
  rw [hrep, printedComplexRecRow2NoOuterI] at hsub
  simp only [add_sub_cancel_left] at hsub
  have hdiff : (((recCoeffB (((1 : ℕ) : ℤ) + 1) 0 : ℂ) - (realSphereHarmonic 2 0 ω : ℂ)) *
      star (sphereHarmonic3D 2 0 ω)) = 0 := by
    linear_combination hsub
  have hYnz : star (sphereHarmonic3D 2 0 ω) ≠ 0 := by
    rw [star_sphereHarmonic3D_two_zero_north]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcoef := congrArg Complex.re ((mul_eq_zero.mp hdiff).resolve_right hYnz)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re, sub_eq_zero] at hcoef
  have hb2 : recCoeffB (((1 : ℕ) : ℤ) + 1) 0 = Real.sqrt (4 / 15) := by
    rw [show ((1 : ℕ) : ℤ) + 1 = (2 : ℤ) by rfl,
      recCoeffB_apply_of_abs_le (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hr2 : realSphereHarmonic 2 0 ω = Real.sqrt (5 / (4 * π)) := by
    rw [realSphereHarmonic_apply_re_im]
    simp only [lt_irrefl, ↓reduceIte]
    have hre := congrArg Complex.re star_sphereHarmonic3D_two_zero_north
    simpa only [Complex.star_def, Complex.conj_re, Complex.ofReal_re] using hre
  rw [hb2, hr2] at hcoef
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hcoef
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hpi4 : π < 4 := Real.pi_lt_four
  have hcross : 4 * (4 * π) = 5 * 15 := by
    field_simp [Real.pi_ne_zero] at hsq
    linarith
  nlinarith

/-! ### 3. Appendix A, `\label{eq:recursion_real}`: Real spherical harmonic recursion -/

/-- Unguarded complex spherical harmonic recursion coefficient $c_\ell^m$ from
`NN_FPN.tex` line 1665, omitting the domain cutoff of `recCoeffC`. -/
def rawRecCoeffC (ℓ m : ℤ) : ℝ :=
  Real.sqrt (((ℓ + m + 1) * (ℓ + m + 2) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1)))

/-- Unguarded complex spherical harmonic recursion coefficient $d_\ell^m$ from
`NN_FPN.tex` line 1666, omitting the domain cutoff of `recCoeffD`. -/
def rawRecCoeffD (ℓ m : ℤ) : ℝ :=
  Real.sqrt (((ℓ - m) * (ℓ - m - 1) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1)))

/-- Unguarded complex spherical harmonic recursion coefficient $e_\ell^m$ from
`NN_FPN.tex` line 1666, omitting the domain cutoff of `recCoeffE`. -/
def rawRecCoeffE (ℓ m : ℤ) : ℝ :=
  Real.sqrt (((ℓ - m + 1) * (ℓ - m + 2) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1)))

/-- Unguarded complex spherical harmonic recursion coefficient $f_\ell^m$ from
`NN_FPN.tex` line 1666, omitting the domain cutoff of `recCoeffF` (so e.g. $f_1^3 = 2$). -/
def rawRecCoeffF (ℓ m : ℤ) : ℝ :=
  Real.sqrt (((ℓ + m) * (ℓ + m - 1) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1)))

/-- Literal real recursion coefficient $\tilde{c}_\ell^m$ (`NN_FPN.tex`, lines 1683–1686) using
unguarded `rawRecCoeffC`. -/
def rawTildeCoeffC (ℓ m : ℤ) : ℝ :=
  if m < 0 then 0 else if m = 0 then Real.sqrt 2 * rawRecCoeffC ℓ m else rawRecCoeffC ℓ m

/-- Literal real recursion coefficient $\tilde{d}_\ell^m$ (`NN_FPN.tex`, lines 1687–1691) using
unguarded `rawRecCoeffD`. -/
def rawTildeCoeffD (ℓ m : ℤ) : ℝ :=
  if m < 0 then 0 else if m = 0 then Real.sqrt 2 * rawRecCoeffD ℓ m else rawRecCoeffD ℓ m

/-- Literal real recursion coefficient $\tilde{e}_\ell^m$ (`NN_FPN.tex`, lines 1692–1695) using
unguarded `rawRecCoeffE`. -/
def rawTildeCoeffE (ℓ m : ℤ) : ℝ :=
  if m < 1 then 0 else if m = 1 then Real.sqrt 2 * rawRecCoeffE ℓ m else rawRecCoeffE ℓ m

/-- Literal real recursion coefficient $\tilde{f}_\ell^m$ (`NN_FPN.tex`, lines 1695–1698) using
unguarded `rawRecCoeffF`. -/
def rawTildeCoeffF (ℓ m : ℤ) : ℝ :=
  if m < 1 then 0 else if m = 1 then Real.sqrt 2 * rawRecCoeffF ℓ m else rawRecCoeffF ℓ m

/-- Literal printed RHS for row 1 ($\Omega^{(0)} R_\ell^m$) of `\label{eq:recursion_real}`
(`NN_FPN.tex`, lines 1672–1674; sequential Eq. (75)), faithfully reproducing
$(1 - \delta_{\ell, 1})$, unguarded $\tilde{c}, \tilde{d}, \tilde{e}, \tilde{f}$, degree-$\ell-1$
indices on $\tilde{d}$ and $\tilde{f}$, and magnetic orders $|m| \pm 1$. -/
def printedRealRecRow0 (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℝ :=
  (harmonicSgn m / 2) *
    ((if ℓ = 1 then 0 else 1) *
        (rawTildeCoeffC ((ℓ : ℤ) - 1) (|m| - 1) *
            realSphereHarmonicZ ((ℓ : ℤ) - 1) (|m| - 1) ω -
          rawTildeCoeffD ((ℓ : ℤ) - 1) (|m| - 1) *
            realSphereHarmonicZ ((ℓ : ℤ) - 1) (|m| - 1) ω) -
      rawTildeCoeffE ((ℓ : ℤ) - 1) (|m| + 1) *
        realSphereHarmonicZ ((ℓ : ℤ) - 1) (|m| + 1) ω +
      rawTildeCoeffF ((ℓ : ℤ) - 1) (|m| + 1) *
        realSphereHarmonicZ ((ℓ : ℤ) - 1) (|m| + 1) ω)

/-- Literal printed RHS for row 2 ($\Omega^{(1)} R_\ell^m$) of `\label{eq:recursion_real}`
(`NN_FPN.tex`, lines 1672 and 1675; sequential Eq. (75)), faithfully reproducing the outer
$\frac{1}{2}\mathrm{sgn}(m)$, $(1 - \delta_{\ell, 1})$, unguarded
$\tilde{c}, \tilde{d}, \tilde{e}, \tilde{f}$, degree $\ell - 1$ indices, $-|m| - 1$ on the first
three terms, and $-|m| + 1$ on the fourth term. -/
def printedRealRecRow1 (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℝ :=
  (harmonicSgn m / 2) *
    ((if ℓ = 1 then 0 else 1) *
        (-rawTildeCoeffC ((ℓ : ℤ) - 1) (|m| - 1) *
            realSphereHarmonicZ ((ℓ : ℤ) - 1) (-|m| - 1) ω +
          rawTildeCoeffD ((ℓ : ℤ) - 1) (|m| - 1) *
            realSphereHarmonicZ ((ℓ : ℤ) - 1) (-|m| - 1) ω) -
      rawTildeCoeffE ((ℓ : ℤ) - 1) (|m| + 1) *
        realSphereHarmonicZ ((ℓ : ℤ) - 1) (-|m| - 1) ω +
      rawTildeCoeffF ((ℓ : ℤ) - 1) (|m| + 1) *
        realSphereHarmonicZ ((ℓ : ℤ) - 1) (-|m| + 1) ω)

/-- Literal printed RHS for row 3 ($\Omega^{(2)} R_\ell^m$) of `\label{eq:recursion_real}`
(`NN_FPN.tex`, lines 1672 and 1676; sequential Eq. (75)), substituting the intended coefficients
$a_{\ell-1}^m, b_{\ell+1}^m$ for the undefined $\tilde{a}, \tilde{b}$ notation while retaining the
spurious outer $\mathrm{sgn}(m)$ factor. -/
def printedRealRecRow2 (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℝ :=
  (harmonicSgn m / 2) * (2 *
    (recCoeffA ((ℓ : ℤ) - 1) m * realSphereHarmonicZ ((ℓ : ℤ) - 1) m ω +
      recCoeffB ((ℓ : ℤ) + 1) m * realSphereHarmonic (ℓ + 1) m ω))

private lemma sqrt_two_mul_normFactor_one_one :
    Real.sqrt 2 * normFactor 1 1 = Real.sqrt (3 / (4 * π)) := by
  rw [normFactor_of_abs_le (by norm_num), ← Real.sqrt_mul (by positivity)]
  congr 1; norm_num [Nat.factorial]; ring

private lemma sqrt_two_mul_normFactor_two_two_mul_three :
    Real.sqrt 2 * (normFactor 2 2 * 3) = Real.sqrt (15 / (16 * π)) := by
  have h3 : (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [normFactor_of_abs_le (by norm_num), h3, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1; norm_num [Nat.factorial]; ring

private lemma sqrt_two_mul_normFactor_two_one_mul_three :
    Real.sqrt 2 * (normFactor 2 1 * 3) = Real.sqrt (15 / (4 * π)) := by
  have h3 : (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [normFactor_of_abs_le (by norm_num), h3, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1; norm_num [Nat.factorial]; ring

private lemma realSphereHarmonic_one_one_colat (θ φ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    realSphereHarmonic 1 1 (colatSpherePoint θ φ) =
      Real.sqrt (3 / (4 * π)) * Real.sin θ * Real.cos φ := by
  rw [realSphereHarmonic_apply_re_im]
  simp only [zero_lt_one, ↓reduceIte, zpow_one, sphereHarmonic3D_colatSpherePoint 1 1 hθ φ,
    sphericalHarmonic_def, Real.assocLegendre_one_one]
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsqrt : (1 - Real.cos θ ^ 2) ^ (1 / 2 : ℝ) = Real.sin θ := by
    rw [h1c, ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  have hexp : (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (φ : ℂ))).re = Real.cos φ := by
    rw [Int.cast_one, mul_one, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hsqrt, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp,
    ← sqrt_two_mul_normFactor_one_one]
  ring

private lemma realSphereHarmonic_one_neg_one_colat (θ φ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    realSphereHarmonic 1 (-1) (colatSpherePoint θ φ) =
      Real.sqrt (3 / (4 * π)) * Real.sin θ * Real.sin φ := by
  rw [realSphereHarmonic_apply_re_im]
  simp only [show ¬(0 < (-1 : ℤ)) by omega, show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte, neg_neg,
    sphereHarmonic3D_colatSpherePoint 1 1 hθ φ, sphericalHarmonic_def, Real.assocLegendre_one_one]
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsqrt : (1 - Real.cos θ ^ 2) ^ (1 / 2 : ℝ) = Real.sin θ := by
    rw [h1c, ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  have hexp : (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (φ : ℂ))).im = Real.sin φ := by
    rw [Int.cast_one, mul_one, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hsqrt, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hexp,
    ← sqrt_two_mul_normFactor_one_one]
  ring

private lemma realSphereHarmonic_two_two_colat (θ φ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    realSphereHarmonic 2 2 (colatSpherePoint θ φ) =
      Real.sqrt (15 / (16 * π)) * Real.sin θ ^ 2 * Real.cos (2 * φ) := by
  rw [realSphereHarmonic_apply_re_im]
  simp only [show (0 : ℤ) < 2 by omega, ↓reduceIte, zpow_two,
    sphereHarmonic3D_colatSpherePoint 2 2 hθ φ, sphericalHarmonic_def, Real.assocLegendre_two_two]
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hexp : (Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (φ : ℂ))).re = Real.cos (2 * φ) := by
    rw [show Complex.I * ((2 : ℤ) : ℂ) * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by
        simp only [Int.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [h1c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp,
    ← sqrt_two_mul_normFactor_two_two_mul_three]
  ring

private lemma realSphereHarmonic_two_neg_one_colat (θ φ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    realSphereHarmonic 2 (-1) (colatSpherePoint θ φ) =
      Real.sqrt (15 / (4 * π)) * Real.cos θ * Real.sin θ * Real.sin φ := by
  rw [realSphereHarmonic_apply_re_im]
  simp only [show ¬(0 < (-1 : ℤ)) by omega, show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte, neg_neg,
    sphereHarmonic3D_colatSpherePoint 2 1 hθ φ, sphericalHarmonic_def, Real.assocLegendre_two_one]
  have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsqrt : (1 - Real.cos θ ^ 2) ^ (1 / 2 : ℝ) = Real.sin θ := by
    rw [h1c, ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  have hexp : (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (φ : ℂ))).im = Real.sin φ := by
    rw [Int.cast_one, mul_one, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hsqrt, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hexp,
    ← sqrt_two_mul_normFactor_two_one_mul_three]
  ring

private lemma realSphereHarmonic_two_zero_north :
    realSphereHarmonic 2 0 (colatSpherePoint 0 0) = Real.sqrt (5 / (4 * π)) := by
  rw [realSphereHarmonic_apply_re_im]
  simp only [lt_irrefl, ↓reduceIte]
  have hre := congrArg Complex.re star_sphereHarmonic3D_two_zero_north
  simpa only [Complex.star_def, Complex.conj_re, Complex.ofReal_re] using hre

private lemma realSphereHarmonic_two_neg_two_north :
    realSphereHarmonic 2 (-2) (colatSpherePoint 0 0) = 0 := by
  have hθ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨le_rfl, Real.pi_pos.le⟩
  rw [realSphereHarmonic_apply_re_im]
  simp only [show ¬(0 < (-2 : ℤ)) by omega, show (-2 : ℤ) ≠ 0 by omega, ↓reduceIte, neg_neg,
    sphereHarmonic3D_colatSpherePoint 2 2 hθ 0, sphericalHarmonic_def, Real.assocLegendre_two_two,
    Real.cos_zero]
  norm_num

/-- Counterexample to `\label{eq:recursion_real}` row 1 at the strictly all-in-bounds mode
$(\ell, m) = (3, 1)$ and north pole $\bm{\Omega} = \mathbf{e}_2 = \mathrm{colatSpherePoint}(0, 0)$:
every coefficient ($\tilde{c}_2^0, \tilde{d}_2^0, \tilde{e}_2^2, \tilde{f}_2^2$) and every
degree-$2$ harmonic ($r_2^0, r_2^2$) has $|q| \le 2$ with positive denominators and radicands, yet
the printed RHS evaluates to $\frac{\sqrt{2}}{2}(\sqrt{12/35} - \sqrt{2/15})\sqrt{5/(4\pi)} > 0$
whereas $\Omega^{(0)} r_3^1(\mathbf{e}_2) = 0$. -/
theorem erratum_eq46_real_row0_deg3_counterexample :
    let ω : Sphere2 := colatSpherePoint 0 0
    ((ω : Space3) 0) * realSphereHarmonic 3 1 ω ≠ printedRealRecRow0 3 1 ω := by
  intro ω hEq
  have hlhs : ((ω : Space3) 0) * realSphereHarmonic 3 1 ω = 0 := by
    have hcoord : (ω : Space3) 0 = 0 := by
      simp [ω, coe_colatSpherePoint, polarPoint3D_zero, Real.sin_zero]
    rw [hcoord, zero_mul]
  have hr22 : realSphereHarmonicZ (((3 : ℕ) : ℤ) - 1) (|(1 : ℤ)| + 1) ω = 0 := by
    rw [show ((3 : ℕ) : ℤ) - 1 = (2 : ℕ) by rfl, show (|(1 : ℤ)| + 1 : ℤ) = 2 by norm_num,
      realSphereHarmonicZ_natCast, realSphereHarmonic_two_two_colat 0 0 ⟨le_rfl, Real.pi_pos.le⟩,
      Real.sin_zero]
    ring
  have hr20 : realSphereHarmonicZ (((3 : ℕ) : ℤ) - 1) (|(1 : ℤ)| - 1) ω =
      Real.sqrt (5 / (4 * π)) := by
    rw [show ((3 : ℕ) : ℤ) - 1 = (2 : ℕ) by rfl, show (|(1 : ℤ)| - 1 : ℤ) = 0 by norm_num,
      realSphereHarmonicZ_natCast, realSphereHarmonic_two_zero_north]
  have hc20 : rawTildeCoeffC (((3 : ℕ) : ℤ) - 1) (|(1 : ℤ)| - 1) =
      Real.sqrt 2 * Real.sqrt (12 / 35) := by
    rw [show ((3 : ℕ) : ℤ) - 1 = (2 : ℤ) by rfl, show (|(1 : ℤ)| - 1 : ℤ) = 0 by norm_num,
      rawTildeCoeffC]
    simp only [lt_irrefl, ↓reduceIte, rawRecCoeffC]
    congr 2; norm_num
  have hd20 : rawTildeCoeffD (((3 : ℕ) : ℤ) - 1) (|(1 : ℤ)| - 1) =
      Real.sqrt 2 * Real.sqrt (2 / 15) := by
    rw [show ((3 : ℕ) : ℤ) - 1 = (2 : ℤ) by rfl, show (|(1 : ℤ)| - 1 : ℤ) = 0 by norm_num,
      rawTildeCoeffD]
    simp only [lt_irrefl, ↓reduceIte, rawRecCoeffD]
    congr 2; norm_num
  have hrhs : printedRealRecRow0 3 1 ω =
      (1 / 2 : ℝ) * (Real.sqrt 2 * (Real.sqrt (12 / 35) - Real.sqrt (2 / 15))) *
        Real.sqrt (5 / (4 * π)) := by
    rw [printedRealRecRow0, harmonicSgn_apply]
    simp only [show (0 : ℤ) ≤ 1 by omega, ↓reduceIte, show (3 : ℕ) ≠ 1 by omega, one_mul]
    rw [hr22, hr20, hc20, hd20]
    ring
  rw [hlhs, hrhs] at hEq
  have hlt : Real.sqrt (2 / 15) < Real.sqrt (12 / 35) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiff : 0 < Real.sqrt (12 / 35) - Real.sqrt (2 / 15) := sub_pos.mpr hlt
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5 : 0 < Real.sqrt (5 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
  have hpos : 0 < (1 / 2 : ℝ) * (Real.sqrt 2 * (Real.sqrt (12 / 35) - Real.sqrt (2 / 15))) *
      Real.sqrt (5 / (4 * π)) := by positivity
  linarith

/-- Counterexample to `\label{eq:recursion_real}` row 1 at $(\ell, m) = (2, 2)$ and
$\bm{\Omega} = \mathbf{e}_0$: using the unguarded printed formulas (`rawTildeCoeffF 1 3 = 2`,
`rawTildeCoeffD 1 1 = 0`, `rawTildeCoeffE 1 3 = 0`) with $r_1^3 = 0$, the printed RHS evaluates to
$\sqrt{3/(20\pi)}$ whereas $\Omega^{(0)} r_2^2(\mathbf{e}_0) = \sqrt{15/(16\pi)}$. -/
theorem erratum_eq46_real_row0_deg2_counterexample :
    let ω : Sphere2 := colatSpherePoint (π / 2) 0
    ((ω : Space3) 0) * realSphereHarmonic 2 2 ω ≠ printedRealRecRow0 2 2 ω := by
  intro ω hEq
  have hθ : (π / 2 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hlhs : ((ω : Space3) 0) * realSphereHarmonic 2 2 ω = Real.sqrt (15 / (16 * π)) := by
    have hcoord : (ω : Space3) 0 = 1 := by
      simp [ω, coe_colatSpherePoint, polarPoint3D_zero]
    rw [hcoord, realSphereHarmonic_two_two_colat (π / 2) 0 hθ]
    simp
  have hrhs : printedRealRecRow0 2 2 ω = Real.sqrt (3 / (20 * π)) := by
    rw [printedRealRecRow0]
    simp only [harmonicSgn_apply, show (0 : ℤ) ≤ 2 by omega, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega,
      one_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2)]
    rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by rfl, show (2 - 1 : ℤ) = 1 by rfl,
      show (2 + 1 : ℤ) = 3 by rfl]
    have hr13 : realSphereHarmonicZ (1 : ℕ) 3 ω = 0 := by
      rw [realSphereHarmonicZ_natCast, realSphereHarmonic_eq_zero_of_abs_gt (by norm_num)]; rfl
    have hr11 : realSphereHarmonicZ (1 : ℕ) 1 ω = Real.sqrt (3 / (4 * π)) := by
      rw [realSphereHarmonicZ_natCast, realSphereHarmonic_one_one_colat (π / 2) 0 hθ]; simp
    have hc : rawTildeCoeffC (1 : ℕ) 1 = Real.sqrt (4 / 5) := by
      rw [Nat.cast_one, rawTildeCoeffC]
      simp only [show ¬((1 : ℤ) < 0) by omega, show (1 : ℤ) ≠ 0 by omega, ↓reduceIte, rawRecCoeffC]
      congr 1; norm_num
    have hd : rawTildeCoeffD (1 : ℕ) 1 = 0 := by
      rw [Nat.cast_one, rawTildeCoeffD]
      simp only [show ¬((1 : ℤ) < 0) by omega, show (1 : ℤ) ≠ 0 by omega, ↓reduceIte, rawRecCoeffD]
      norm_num
    rw [hr13, hr11, hc, hd]
    have hprod : (1 / 2 : ℝ) * (Real.sqrt (4 / 5) * Real.sqrt (3 / (4 * π))) =
        Real.sqrt (3 / (20 * π)) := by
      have h4 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← Real.sqrt_mul (by positivity), h4, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    linear_combination hprod
  rw [hlhs, hrhs] at hEq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hEq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  field_simp [Real.pi_ne_zero] at hsq
  norm_num at hsq

/-- Counterexample to `\label{eq:recursion_real}` row 2 at the strictly all-in-bounds mode
$(\ell, m) = (3, 1)$ and north pole $\bm{\Omega} = \mathbf{e}_2 = \mathrm{colatSpherePoint}(0, 0)$:
with the fourth term's magnetic order $-|m| + 1 = 0$, the first three degree-$2$ harmonic terms
$r_2^{-2}(\mathbf{e}_2)$ vanish while the fourth term equals
$\frac{1}{2}\tilde{f}_2^2 r_2^0(\mathbf{e}_2) = \frac{1}{2}\sqrt{4/5}\sqrt{5/(4\pi)} =
\frac{1}{2\sqrt{\pi}} > 0$, contradicting $\Omega^{(1)} r_3^1(\mathbf{e}_2) = 0$. -/
theorem erratum_eq46_real_row1_deg3_counterexample :
    let ω : Sphere2 := colatSpherePoint 0 0
    ((ω : Space3) 1) * realSphereHarmonic 3 1 ω ≠ printedRealRecRow1 3 1 ω := by
  intro ω hEq
  have hlhs : ((ω : Space3) 1) * realSphereHarmonic 3 1 ω = 0 := by
    have hcoord : (ω : Space3) 1 = 0 := by
      simp [ω, coe_colatSpherePoint, polarPoint3D_one, Real.sin_zero]
    rw [hcoord, zero_mul]
  have hr2m2 : realSphereHarmonicZ (((3 : ℕ) : ℤ) - 1) (-|(1 : ℤ)| - 1) ω = 0 := by
    rw [show ((3 : ℕ) : ℤ) - 1 = (2 : ℕ) by rfl, show (-|(1 : ℤ)| - 1 : ℤ) = -2 by norm_num,
      realSphereHarmonicZ_natCast, realSphereHarmonic_two_neg_two_north]
  have hr20 : realSphereHarmonicZ (((3 : ℕ) : ℤ) - 1) (-|(1 : ℤ)| + 1) ω =
      Real.sqrt (5 / (4 * π)) := by
    rw [show ((3 : ℕ) : ℤ) - 1 = (2 : ℕ) by rfl, show (-|(1 : ℤ)| + 1 : ℤ) = 0 by norm_num,
      realSphereHarmonicZ_natCast, realSphereHarmonic_two_zero_north]
  have hf22 : rawTildeCoeffF (((3 : ℕ) : ℤ) - 1) (|(1 : ℤ)| + 1) = Real.sqrt (4 / 5) := by
    rw [show ((3 : ℕ) : ℤ) - 1 = (2 : ℤ) by rfl, show (|(1 : ℤ)| + 1 : ℤ) = 2 by norm_num,
      rawTildeCoeffF]
    simp only [show ¬((2 : ℤ) < 1) by omega, show (2 : ℤ) ≠ 1 by omega, ↓reduceIte, rawRecCoeffF]
    congr 1; norm_num
  have hrhs : printedRealRecRow1 3 1 ω =
      (1 / 2 : ℝ) * Real.sqrt (4 / 5) * Real.sqrt (5 / (4 * π)) := by
    rw [printedRealRecRow1, harmonicSgn_apply]
    simp only [show (0 : ℤ) ≤ 1 by omega, ↓reduceIte, show (3 : ℕ) ≠ 1 by omega, one_mul]
    rw [hr2m2, hr20, hf22]
    ring
  rw [hlhs, hrhs] at hEq
  have h45 : 0 < Real.sqrt (4 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have h54 : 0 < Real.sqrt (5 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (4 / 5) * Real.sqrt (5 / (4 * π)) := by positivity
  linarith

/-- Counterexample to `\label{eq:recursion_real}` row 2 at $(\ell, m) = (2, 2)$ and
$\bm{\Omega} = \mathbf{e}_1$: with unguarded $\tilde{f}_1^3 = f_1^3 = \sqrt{12/3} = 2$ and the
fourth term's magnetic order $-|m| + 1 = -1$, the printed RHS evaluates to
$\frac{1}{2}\cdot 2 \cdot r_1^{-1}(\mathbf{e}_1) = \sqrt{3/(4\pi)} > 0$, whereas
$\Omega^{(1)} r_2^2(\mathbf{e}_1) = -\sqrt{15/(16\pi)} < 0$. -/
theorem erratum_eq46_real_row1_deg2_counterexample :
    let ω : Sphere2 := colatSpherePoint (π / 2) (π / 2)
    ((ω : Space3) 1) * realSphereHarmonic 2 2 ω ≠ printedRealRecRow1 2 2 ω := by
  intro ω hEq
  have hθ : (π / 2 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hlhs : ((ω : Space3) 1) * realSphereHarmonic 2 2 ω = -Real.sqrt (15 / (16 * π)) := by
    have hcoord : (ω : Space3) 1 = 1 := by
      simp [ω, coe_colatSpherePoint, polarPoint3D_one, Real.sin_pi_div_two]
    rw [hcoord, realSphereHarmonic_two_two_colat (π / 2) (π / 2) hθ]
    simp [show 2 * (π / 2) = π by ring, Real.cos_pi]
  have hr1m3 : realSphereHarmonicZ (((2 : ℕ) : ℤ) - 1) (-|(2 : ℤ)| - 1) ω = 0 := by
    rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by rfl, show (-|(2 : ℤ)| - 1 : ℤ) = -3 by norm_num,
      realSphereHarmonicZ_natCast, realSphereHarmonic_eq_zero_of_abs_gt (by norm_num)]
    rfl
  have hr1m1 : realSphereHarmonicZ (((2 : ℕ) : ℤ) - 1) (-|(2 : ℤ)| + 1) ω =
      Real.sqrt (3 / (4 * π)) := by
    rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℕ) by rfl, show (-|(2 : ℤ)| + 1 : ℤ) = -1 by norm_num,
      realSphereHarmonicZ_natCast, realSphereHarmonic_one_neg_one_colat (π / 2) (π / 2) hθ]
    simp
  have hf13 : rawTildeCoeffF (((2 : ℕ) : ℤ) - 1) (|(2 : ℤ)| + 1) = 2 := by
    rw [show ((2 : ℕ) : ℤ) - 1 = (1 : ℤ) by rfl, show (|(2 : ℤ)| + 1 : ℤ) = 3 by norm_num,
      rawTildeCoeffF]
    simp only [show ¬((3 : ℤ) < 1) by omega, show (3 : ℤ) ≠ 1 by omega, ↓reduceIte, rawRecCoeffF]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrhs : printedRealRecRow1 2 2 ω = Real.sqrt (3 / (4 * π)) := by
    rw [printedRealRecRow1, harmonicSgn_apply]
    simp only [show (0 : ℤ) ≤ 2 by omega, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, one_mul]
    rw [hr1m3, hr1m1, hf13]
    ring
  rw [hlhs, hrhs] at hEq
  have h15 : 0 < Real.sqrt (15 / (16 * π)) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < Real.sqrt (3 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Counterexample to `\label{eq:recursion_real}` row 3 for negative magnetic order at
$(\ell, m) = (2, -1)$ and $\bm{\Omega} = \mathrm{colatSpherePoint}(\pi/4, \pi/2)$: the spurious
overall factor $\mathrm{sgn}(-1) = -1$ negates the true identity `mul_realSphereHarmonic_two`,
forcing $\Omega^{(2)} r_2^{-1}(\bm{\Omega}) = 0$ contrary to
$\frac{1}{2}\sqrt{15/(4\pi)} \cdot \frac{\sqrt{2}}{2} \ne 0$. -/
theorem erratum_eq46_real_row2_neg_m_counterexample :
    let ω : Sphere2 := colatSpherePoint (π / 4) (π / 2)
    ((ω : Space3) 2) * realSphereHarmonic 2 (-1) ω ≠ printedRealRecRow2 2 (-1) ω := by
  intro ω hEq
  have hθ : (π / 4 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hrep := mul_realSphereHarmonic_two (ℓ := 2) (m := -1) (by norm_num) ω
  have hprint : printedRealRecRow2 2 (-1) ω =
      -(((ω : Space3) 2) * realSphereHarmonic 2 (-1) ω) := by
    rw [printedRealRecRow2, harmonicSgn_apply]
    simp only [show ¬((0 : ℤ) ≤ -1) by omega, ↓reduceIte]
    rw [← hrep]
    ring
  rw [hprint] at hEq
  have hzero : ((ω : Space3) 2) * realSphereHarmonic 2 (-1) ω = 0 := by linarith
  have hcoord : (ω : Space3) 2 = Real.sqrt 2 / 2 := by
    simp [ω, coe_colatSpherePoint, polarPoint3D_two, Real.cos_pi_div_four]
  rw [hcoord, realSphereHarmonic_two_neg_one_colat (π / 4) (π / 2) hθ,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_pi_div_two] at hzero
  have hpos : 0 < (Real.sqrt 2 / 2) *
      (Real.sqrt (15 / (4 * π)) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * 1) := by positivity
  linarith

/-! ### 4. Appendix B.1, body footnote 4 (`NN_FPN.tex`, line 1710): Legendre normalization -/

/-- Counterexample to Appendix B.1 body footnote 4 (`NN_FPN.tex`, line 1710): for every $\ell \in
\mathbb{N}$, $\int_{-1}^1 |P_\ell(\mu)|^2 \, d\mu = \frac{2}{2\ell + 1} \ne \frac{2\ell + 1}{2}$
(matching Section 2.2, line 227; at $\ell = 0$, $2 \ne \frac{1}{2}$). -/
theorem erratum_footnote5_legendre_norm_counterexample (ℓ : ℕ) :
    (∫ μ in (-1 : ℝ)..1, |(Polynomial.legendre ℓ).eval μ| ^ 2) = 2 / (2 * (ℓ : ℝ) + 1) ∧
      (∫ μ in (-1 : ℝ)..1, |(Polynomial.legendre ℓ).eval μ| ^ 2) ≠ (2 * (ℓ : ℝ) + 1) / 2 := by
  have hint : (∫ μ in (-1 : ℝ)..1, |(Polynomial.legendre ℓ).eval μ| ^ 2) =
      2 / (2 * (ℓ : ℝ) + 1) := by
    have hfun : (fun μ : ℝ ↦ |(Polynomial.legendre ℓ).eval μ| ^ 2) =
        fun μ : ℝ ↦ (Polynomial.legendre ℓ).eval μ * (Polynomial.legendre ℓ).eval μ := by
      ext μ; rw [sq_abs, sq]
    rw [hfun, Polynomial.integral_legendre_mul_legendre ℓ ℓ,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  refine ⟨hint, ?_⟩
  rw [hint]
  intro hEq
  have hd : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hsq : (2 * (ℓ : ℝ) + 1) ^ 2 = 4 := by
    field_simp [hd] at hEq
    linarith
  have hN : (2 * ℓ + 1) ^ 2 = 4 := by exact_mod_cast hsq
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · simp at hN
  · have h3 : 3 ≤ 2 * ℓ + 1 := by omega
    nlinarith

/-! ### 5. Appendix B.3, `\label{eq:Heun}`: Heun RK2 final convex combination -/

/-- Literal printed third subequation of `\label{eq:Heun}` (`NN_FPN.tex`, lines 1834–1839;
sequential Eq. (91c)): $\frac{1}{2}(\vec{\mathbf{v}}^{(1)} + \vec{\mathbf{v}}^{(2)})$ with
$\vec{\mathbf{v}}^{(1)}$ in place of $\vec{\mathbf{v}}^k$. -/
def printedHeunEq55cStep {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (L_op : V → V → W → V) (dt : ℝ) (s_k s_succ : V) (v_k : V) (w : W) : V :=
  (1 / 2 : ℝ) • (heunFPNStage1 L_op dt s_k w v_k + heunFPNStage2 L_op dt s_k s_succ w v_k)

/-- General discrepancy on any constant-source zero-operator step ($L_{\mathrm{op}} = 0$,
$\Delta t \ne 0$, $s_0 \ne 0$): `printedHeunEq55cStep` returns $\mathbf{v}_k + \frac{3}{2}\Delta t
\,\mathbf{s}_0$ rather than the exact ODE / Heun RK2 step `heunFPNStep` $= \mathbf{v}_k +
\Delta t \, \mathbf{s}_0$. -/
theorem erratum_eq55c_heun_general_counterexample {V W : Type*} [AddCommGroup V] [Module ℝ V]
    (s₀ v_k : V) (hs : s₀ ≠ 0) (dt : ℝ) (hdt : dt ≠ 0) (w : W) :
    printedHeunEq55cStep (fun _ _ _ ↦ (0 : V)) dt s₀ s₀ v_k w ≠
      heunFPNStep (fun _ _ _ ↦ (0 : V)) dt s₀ s₀ v_k w := by
  have h1 : heunFPNStage1 (fun _ _ _ ↦ (0 : V)) dt s₀ w v_k = v_k + dt • s₀ := by
    rw [heunFPNStage1_def]; simp
  have h2 : heunFPNStage2 (fun _ _ _ ↦ (0 : V)) dt s₀ s₀ w v_k = v_k + (2 * dt) • s₀ := by
    rw [heunFPNStage2_def, h1]; simp; module
  have hp : printedHeunEq55cStep (fun _ _ _ ↦ (0 : V)) dt s₀ s₀ v_k w =
      v_k + ((3 / 2 : ℝ) * dt) • s₀ := by
    rw [printedHeunEq55cStep, h1, h2]; module
  have hr : heunFPNStep (fun _ _ _ ↦ (0 : V)) dt s₀ s₀ v_k w = v_k + dt • s₀ := by
    rw [heunFPNStep_eq_predictor_corrector]; simp only [sub_zero]; module
  rw [hp, hr]
  intro hEq
  have hsmul : ((1 / 2 : ℝ) * dt) • s₀ = 0 := by
    calc ((1 / 2 : ℝ) * dt) • s₀
        = (v_k + ((3 / 2 : ℝ) * dt) • s₀) - (v_k + dt • s₀) := by module
      _ = 0 := sub_eq_zero.mpr hEq
  rcases smul_eq_zero.mp hsmul with hc | hvs
  · exact hdt (by linarith)
  · exact hs hvs

/-- Concrete finite-volume spherical-harmonics counterexample to `\label{eq:Heun}` (`NN_FPN.tex`,
line 1839; sequential Eq. (91c)) using `fvHeunStepHarmonic` on a $1 \times 1$ unit square grid
($N = 0$, $\sigma_a = \sigma_s = 0$, `constBiasFilter`, $\Delta t = 1$, $v_k = 0$,
$s_k = s_{k+1} = 1$): the repaired Heun RK2 step `fvHeunStepHarmonic` matches `heunStep` and exact
ODE integration with value $1$, whereas the printed formula produces $\frac{3}{2} \ne 1$. -/
theorem erratum_eq55c_heun_fv_counterexample :
    let G : RectGrid2D := ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩
    let σ₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let sOne : Fin 1 → Fin 1 → HarmonicIndex 0 → ℝ := fun _ _ _ ↦ 1
    let vZero : Fin 1 → Fin 1 → HarmonicIndex 0 → ℝ := fun _ _ _ ↦ 0
    let L_op := fvDataDrivenOp G (fluxMatrix 0 0) (isHermitian_fluxMatrix 0 0)
      (fluxMatrix 0 1) (isHermitian_fluxMatrix 0 1) (scatteringMatrix 0 isotropicKernel)
      (filterMatrix 0 (expFilter 4)) σ₀ σ₀ (fun Ξ s₀ w ↦ constBiasFilter 0 Ξ s₀ w)
    let printed := printedHeunEq55cStep L_op 1 sOne sOne vZero (0 : ℝ)
    let exact := fvHeunStepHarmonic G 0 isotropicKernel (expFilter 4) σ₀ σ₀
      (fun Ξ s₀ w ↦ constBiasFilter 0 Ξ s₀ w) 1 (fun _ ↦ sOne) 0 vZero (0 : ℝ)
    exact 0 0 (harmonicIndexZero 0) = 1 ∧
      printed 0 0 (harmonicIndexZero 0) = 3 / 2 ∧
      printed ≠ exact := by
  intro G σ₀ sOne vZero L_op printed exact
  have hF0 : filterMatrix 0 (expFilter 4) *ᵥ (fun _ : HarmonicIndex 0 ↦ (1 : ℝ)) = 0 := by
    ext idx
    have hidx : idx = harmonicIndexZero 0 := by
      rcases idx with ⟨ℓ, m⟩
      have hℓ : ℓ = (harmonicIndexZero 0).1 := (Fin.eq_zero ℓ).trans (Fin.eq_zero _).symm
      cases hℓ
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      let q : ℤ := (m : ℤ)
      have hmem : -(((harmonicIndexZero 0).1.1 : ℕ) : ℤ) ≤ q ∧
          q ≤ (((harmonicIndexZero 0).1.1 : ℕ) : ℤ) := Finset.mem_Icc.mp m.2
      rw [harmonicIndexZero_fst, Fin.val_zero, Nat.cast_zero, neg_zero] at hmem
      rw [harmonicIndexZero_snd_coe]
      change q = 0
      omega
    rw [hidx, Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_eq_single (harmonicIndexZero 0)]
    · rw [Matrix.transpose_apply, filterMatrix_apply]; simp [expFilter_apply]
    · intro j _ hj; rw [Matrix.transpose_apply, filterMatrix_apply]; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLv0 : L_op vZero sOne (0 : ℝ) = 0 := by
    ext i j idx
    dsimp only [L_op]
    rw [fvDataDrivenOp_def, fvSpatialOp_def]
    have hvz : vZero = fun _ _ ↦ (0 : HarmonicIndex 0 → ℝ) := rfl
    have hmz : vZero i j = (0 : HarmonicIndex 0 → ℝ) := rfl
    have hdiv : fvFluxDiv G (fluxMatrix 0 0) (isHermitian_fluxMatrix 0 0) (fluxMatrix 0 1)
        (isHermitian_fluxMatrix 0 1) vZero i j idx = 0 := by
      rw [hvz, fvFluxDiv_const]; rfl
    simp only [σ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Pi.zero_apply]
    rw [hdiv, hmz, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero]
  have hv1 : heunFPNStage1 L_op 1 sOne (0 : ℝ) vZero = sOne := by
    rw [heunFPNStage1_def, hLv0]; ext i j idx; simp [vZero]
  have hLv1 : L_op sOne sOne (0 : ℝ) = 0 := by
    ext i j idx
    dsimp only [L_op]
    rw [fvDataDrivenOp_def, fvSpatialOp_def]
    have hs1 : sOne = fun _ _ ↦ (fun _ : HarmonicIndex 0 ↦ (1 : ℝ)) := rfl
    have hdiv : fvFluxDiv G (fluxMatrix 0 0) (isHermitian_fluxMatrix 0 0) (fluxMatrix 0 1)
        (isHermitian_fluxMatrix 0 1) sOne i j idx = 0 := by
      rw [hs1, fvFluxDiv_const]; rfl
    have hf : (filterMatrix 0 (expFilter 4) *ᵥ sOne i j) idx = 0 := congrFun hF0 idx
    simp only [σ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Pi.zero_apply]
    rw [hdiv, hf, mul_zero, add_zero]
  have hv2 : heunFPNStage2 L_op 1 sOne sOne (0 : ℝ) vZero = (2 : ℝ) • sOne := by
    rw [heunFPNStage2_def, hv1, hLv1]; ext i j idx; simp [sOne]; ring
  have hex : exact 0 0 (harmonicIndexZero 0) = 1 := by
    have hex_eq : exact = heunFPNStep L_op 1 sOne sOne vZero (0 : ℝ) :=
      fvHeunStepHarmonic_eq_heunFPNStep G 0 isotropicKernel (expFilter 4) σ₀ σ₀
        (fun Ξ s₀ w ↦ constBiasFilter 0 Ξ s₀ w) 1 (fun _ ↦ sOne) 0 vZero (0 : ℝ)
        (isHermitian_fluxMatrix 0 0) (isHermitian_fluxMatrix 0 1)
    rw [hex_eq, heunFPNStep_def, hv2]
    simp [vZero, sOne]
  have hpr : printed 0 0 (harmonicIndexZero 0) = 3 / 2 := by
    rw [show printed = printedHeunEq55cStep L_op 1 sOne sOne vZero (0 : ℝ) from rfl,
      printedHeunEq55cStep, hv1, hv2]
    simp [sOne]; norm_num
  refine ⟨hex, hpr, fun hEq ↦ ?_⟩
  have h00 := congrFun (congrFun (congrFun hEq 0) 0) (harmonicIndexZero 0)
  rw [hpr, hex] at h00
  norm_num at h00

end Papers.arxiv_2510_05452
