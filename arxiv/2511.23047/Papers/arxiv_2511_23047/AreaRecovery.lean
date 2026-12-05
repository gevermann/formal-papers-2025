module

/- Source paper attribution (adapted work):
   Adapted from: Eldar Sultanow and Andreas Hatziiliou,
   "Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues",
   arXiv:2511.23047 (v2, 2025-12-19), https://arxiv.org/abs/2511.23047.
   Copyright (c) 2025 Eldar Sultanow, Andreas Hatziiliou. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.Spectral.DirichletMaxMin.WeylLaw
public import Papers.arxiv_2511_23047.PeriodicOrbits
public import Papers.arxiv_2511_23047.RectangleSpectrum

/-!
# Spectral Area Recovery, Offset-Agnostic Reconstruction, and Inverse Uniqueness

Formalizes the general $d$-dimensional, planar, and rectangular Dirichlet Weyl asymptotic laws,
continuous and offset-agnostic discrete spectral area recovery, exact eigenvalue benchmarks on the
working-example rectangle $\Omega_{1,3} = (0, 1) \times (0, 3)$ (including the degenerate cluster at
$\lambda_8 = \lambda_9 = 5\pi^2$), end-to-end index-free side-length reconstruction from an
arbitrarily offset eigenvalue tail combined with periodic-orbit data, direct inverse spectral
uniqueness of planar rectangles from the ordered Dirichlet spectrum, and three-dimensional
rectangular box volume recovery from Eldar Sultanow and Andreas Hatziiliou, *Hearing the Sides:
Recovering a Planar Rectangle from Eigenvalues* (`arXiv:2511.23047v2`).

## Main declarations

* `Papers.«arxiv-2511.23047».isEquivalent_dirichletCountingLe_chavel`,
  `Papers.«arxiv-2511.23047».unitBall_two_div_two_pi_sq`,
  `Papers.«arxiv-2511.23047».tendsto_dirichletCountingLe_planar_div`,
  `Papers.«arxiv-2511.23047».isEquivalent_dirichletCountingLe_planar`,
  `Papers.«arxiv-2511.23047».isLittleO_dirichletCountingLe_planar_weyl`,
  `Papers.«arxiv-2511.23047».isLittleO_dirichletCountingLe_planar_id`: general $d$-dimensional
  Chavel Weyl asymptotic law, planar Weyl constant $\omega_2 / (2\pi)^2 = 1 / (4\pi)$, and
  counting-function Weyl asymptotics on bounded Jordan-measurable open subsets
  $M \subseteq \mathbb{R}^2$.
* `Papers.«arxiv-2511.23047».isEquivalent_dirichletCountingLe_rectDomain`,
  `Papers.«arxiv-2511.23047».isLittleO_rectSpectralFluctuation_rectSmoothWeyl`,
  `Papers.«arxiv-2511.23047».tendsto_dirichletCountingLe_rectDomain_div`,
  `Papers.«arxiv-2511.23047».recoverAreaFromCounting`,
  `Papers.«arxiv-2511.23047».recoverAreaFromCounting_rectDomain`,
  `Papers.«arxiv-2511.23047».mul_eq_four_pi_mul_limUnder_rectCounting`,
  `Papers.«arxiv-2511.23047».volume_real_rectDomain_eq_recoverAreaFromCounting`,
  `Papers.«arxiv-2511.23047».tendsto_counting_div_sub_eq_zero_iff`,
  `Papers.«arxiv-2511.23047».tendsto_counting_div_weyl_eq_one_iff`: rectangular Weyl equivalence,
  continuous counting-slope area recovery $ab = 4\pi \lim_{\lambda \to \infty} N(\lambda) /
  \lambda$,
  and uniqueness of $ab$ as the unit-slope normalizer of $N(\lambda)$.
* `Papers.«arxiv-2511.23047».le_dirichletCountingLe_rectDomain_eigenvalue`,
  `Papers.«arxiv-2511.23047».dirichletCountingLe_rectDomain_eigenvalue_eq_iff`,
  `Papers.«arxiv-2511.23047».dirichletVariationalEigenvalue_rectDomain_one_three_one` through
  `Papers.«arxiv-2511.23047».dirichletVariationalEigenvalue_rectDomain_one_three_nine`,
  `Papers.«arxiv-2511.23047».dirichletCountingLe_rectDomain_one_three_five_pi_sq`,
  `Papers.«arxiv-2511.23047».dirichletCountingLe_rectDomain_one_three_eight_ne_eight`: spectral gap
  criterion for $N(\lambda_k) = k$, closed-form evaluations of the five skipped and first four
  retained Dirichlet eigenvalues on $\Omega_{1,3}$, and multiplicity witness
  $N(\lambda_8) = 9 \neq 8$.
* `Papers.«arxiv-2511.23047».recoverAreaFromEigenvalueTail`,
  `Papers.«arxiv-2511.23047».tendsto_div_dirichletVariationalEigenvalue_rectDomain_offset`,
  `Papers.«arxiv-2511.23047».tendsto_dirichletVariationalEigenvalue_rectDomain_div_offset`,
  `Papers.«arxiv-2511.23047».recoverAreaFromEigenvalueTail_rectDomain_offset`,
  `Papers.«arxiv-2511.23047».recoverAreaFromEigenvalueTail_rectDomain_one_three_offset_five`:
  offset-agnostic discrete area recovery $4\pi \lim_{k \to \infty} k / \lambda_{k + k_0} = ab$
  without simplicity assumptions and specialization to $\Omega_{1,3}$ with offset $k_0 = 5$.
* `Papers.«arxiv-2511.23047».recoverSides_of_offset_eigenvalueTail_and_primitiveOrbits`,
  `Papers.«arxiv-2511.23047».recoverSides_of_offset_eigenvalueTail_and_minOrbit`,
  `Papers.«arxiv-2511.23047».eq_of_dirichletVariationalEigenvalue_rectDomain_eq`,
  `Papers.«arxiv-2511.23047».tendsto_dirichletCountingLe_box3DDomain_div_rpow`,
  `Papers.«arxiv-2511.23047».tendsto_div_dirichletVariationalEigenvalue_box3DDomain_rpow_offset`,
  `Papers.«arxiv-2511.23047».volume_box3DDomain_eq_six_pi_sq_mul_limUnder_offset`,
  `Papers.«arxiv-2511.23047».nonvacuity_recoverSides_primitiveOrbits_one_three`,
  `Papers.«arxiv-2511.23047».nonvacuity_recoverSides_minOrbit_one_three`, and
  `nonvacuity_eq_of_dirichletVariationalEigenvalue_rectDomain_eq_one_three`: end-to-end
  offset-agnostic side-length recovery, direct inverse spectral uniqueness of planar rectangles,
  3D rectangular box Weyl asymptotics and volume recovery, and unconditional non-vacuity witnesses
  on $\Omega_{1,3}$.

## Source correspondence

- `main.tex`, Section 3 (lines 127–148, `\label{eq:rectangle-weyl}`,
  `\label{eq:area-limit}`) and Appendix A (lines 276–314, `\label{appx:weyls-law}`,
  `\label{eq:weyl-chavel}`): `isEquivalent_dirichletCountingLe_chavel`,
  `unitBall_two_div_two_pi_sq`, `tendsto_dirichletCountingLe_planar_div`,
  `isEquivalent_dirichletCountingLe_planar`, `isLittleO_dirichletCountingLe_planar_weyl`,
  `isLittleO_dirichletCountingLe_planar_id`, `isEquivalent_dirichletCountingLe_rectDomain`,
  `isLittleO_rectSpectralFluctuation_rectSmoothWeyl`, `tendsto_dirichletCountingLe_rectDomain_div`,
  `recoverAreaFromCounting`, `recoverAreaFromCounting_rectDomain`,
  `mul_eq_four_pi_mul_limUnder_rectCounting`, `volume_real_rectDomain_eq_recoverAreaFromCounting`,
  `tendsto_counting_div_sub_eq_zero_iff`, `tendsto_counting_div_weyl_eq_one_iff`.
- `main.tex`, Abstract (lines 81–83), Section 3 (line 136), and
  Section 5 (lines 168–206, Listing 1 and Listing 2):
  `le_dirichletCountingLe_rectDomain_eigenvalue`,
  `dirichletCountingLe_rectDomain_eigenvalue_eq_iff`,
  `dirichletVariationalEigenvalue_rectDomain_one_three_one` through
  `dirichletVariationalEigenvalue_rectDomain_one_three_nine`,
  `dirichletCountingLe_rectDomain_one_three_five_pi_sq`,
  `dirichletCountingLe_rectDomain_one_three_eight_ne_eight`,
  `recoverAreaFromEigenvalueTail`,
  `tendsto_div_dirichletVariationalEigenvalue_rectDomain_offset`,
  `tendsto_dirichletVariationalEigenvalue_rectDomain_div_offset`,
  `recoverAreaFromEigenvalueTail_rectDomain_offset`,
  `recoverAreaFromEigenvalueTail_rectDomain_one_three_offset_five`.
- `main.tex`, Section 1 (line 106), Section 3 (lines 142–148),
  Section 4 (lines 149–166), and Section 6 (lines 240–252):
  `recoverSides_of_offset_eigenvalueTail_and_primitiveOrbits`,
  `recoverSides_of_offset_eigenvalueTail_and_minOrbit`,
  `eq_of_dirichletVariationalEigenvalue_rectDomain_eq`,
  `tendsto_dirichletCountingLe_box3DDomain_div_rpow`,
  `tendsto_div_dirichletVariationalEigenvalue_box3DDomain_rpow_offset`,
  `volume_box3DDomain_eq_six_pi_sq_mul_limUnder_offset`,
  `nonvacuity_recoverSides_primitiveOrbits_one_three`,
  `nonvacuity_recoverSides_minOrbit_one_three`,
  `nonvacuity_eq_of_dirichletVariationalEigenvalue_rectDomain_eq_one_three`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_23047

open TauCeti.PDE
open Asymptotics Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Asymptotics ENNReal Real Topology

/-! ### Planar & Rectangular Weyl Asymptotics and Continuous Area Limit -/

section PlanarAndRectangularWeyl

/-- **General $d$-dimensional Dirichlet Weyl asymptotic law (Chavel's formula)**: for any
nonempty bounded open set $M \subseteq \mathbb{R}^d$ ($d \ge 1$) with Jordan-null boundary
$\mathrm{vol}(\partial M) = 0$,
$N_M(\lambda) \sim \frac{\omega_d \mathrm{vol}(M)}{(2\pi)^d} \lambda^{d/2}$ as
$\lambda \to \infty$, where $\omega_d = \mathrm{vol}(B_1(0))$ is the Euclidean unit-ball volume. -/
theorem isEquivalent_dirichletCountingLe_chavel {d : ℕ} [NeZero d]
    {M : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (M : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (M : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfront : volume (frontier (M : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    (fun lam : ℝ ↦ (dirichletCountingLe M lam : ℝ)) ~[atTop]
      (fun lam : ℝ ↦
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          (volume (M : Set (EuclideanSpace ℝ (Fin d)))).toReal /
          (2 * Real.pi) ^ d * lam ^ ((d : ℝ) / 2)) := by
  refine (isEquivalent_dirichletCountingLe_weyl hbd hne hfront).congr_right ?_
  exact Eventually.of_forall fun lam ↦ by
    rw [dirichletWeylCoeff_def d]
    ring

/-- Planar Weyl prefactor identity $\omega_2 / (2\pi)^2 = 1 / (4\pi)$, where $\omega_2 = \pi$ is
the Lebesgue area of the open Euclidean unit disk in $\mathbb{R}^2$. -/
theorem unitBall_two_div_two_pi_sq :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal / (2 * Real.pi) ^ 2 =
      1 / (4 * Real.pi) := by
  rw [← dirichletWeylCoeff_def 2, dirichletWeylCoeff_two]

/-- **Planar Dirichlet Weyl counting limit**: for any bounded open set $M \subseteq \mathbb{R}^2$
with Jordan-null boundary $\mathrm{vol}(\partial M) = 0$,
$N_M(\lambda) / \lambda \to \mathrm{Area}(M) / (4\pi)$ as $\lambda \to \infty$. -/
theorem tendsto_dirichletCountingLe_planar_div {M : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : IsBounded (M : Set (EuclideanSpace ℝ (Fin 2))))
    (hfront : volume (frontier (M : Set (EuclideanSpace ℝ (Fin 2)))) = 0) :
    Tendsto
      (fun lam : ℝ ↦ (dirichletCountingLe M lam : ℝ) / lam)
      atTop
      (𝓝 ((volume (M : Set (EuclideanSpace ℝ (Fin 2)))).toReal / (4 * Real.pi))) := by
  have h := tendsto_dirichletCountingLe_div_rpow hbd hfront
  rw [dirichletWeylCoeff_two, one_div_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
  rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

/-- **Asymptotic equivalence form of the planar Weyl law**: for any nonempty bounded open set
$M \subseteq \mathbb{R}^2$ with $\mathrm{vol}(\partial M) = 0$,
$N_M(\lambda) \sim \frac{\mathrm{Area}(M)}{4\pi}\lambda$ as $\lambda \to \infty$. -/
theorem isEquivalent_dirichletCountingLe_planar {M : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : IsBounded (M : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (M : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfront : volume (frontier (M : Set (EuclideanSpace ℝ (Fin 2)))) = 0) :
    (fun lam : ℝ ↦ (dirichletCountingLe M lam : ℝ)) ~[atTop]
      (fun lam : ℝ ↦
        (volume (M : Set (EuclideanSpace ℝ (Fin 2)))).toReal / (4 * Real.pi) * lam) := by
  refine (isEquivalent_dirichletCountingLe_weyl hbd hne hfront).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
  rw [dirichletWeylCoeff_two, one_div_mul_eq_div,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

/-- **Relative little-$o$ form of the planar Weyl law**: for any nonempty bounded open set
$M \subseteq \mathbb{R}^2$ with $\mathrm{vol}(\partial M) = 0$,
$N_M(\lambda) - \frac{\mathrm{Area}(M)}{4\pi}\lambda =
o\left(\frac{\mathrm{Area}(M)}{4\pi}\lambda\right)$ as $\lambda \to \infty$. -/
theorem isLittleO_dirichletCountingLe_planar_weyl {M : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : IsBounded (M : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : (M : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfront : volume (frontier (M : Set (EuclideanSpace ℝ (Fin 2)))) = 0) :
    (fun lam : ℝ ↦
      (dirichletCountingLe M lam : ℝ) -
        (volume (M : Set (EuclideanSpace ℝ (Fin 2)))).toReal / (4 * Real.pi) * lam) =o[atTop]
      (fun lam : ℝ ↦
        (volume (M : Set (EuclideanSpace ℝ (Fin 2)))).toReal / (4 * Real.pi) * lam) :=
  (isEquivalent_dirichletCountingLe_planar hbd hne hfront).isLittleO

/-- **Sublinear little-$o(\lambda)$ form of the planar Weyl law**: for any bounded open set
$M \subseteq \mathbb{R}^2$ with $\mathrm{vol}(\partial M) = 0$,
$N_M(\lambda) - \frac{\mathrm{Area}(M)}{4\pi}\lambda = o(\lambda)$ as $\lambda \to \infty$. -/
theorem isLittleO_dirichletCountingLe_planar_id {M : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : IsBounded (M : Set (EuclideanSpace ℝ (Fin 2))))
    (hfront : volume (frontier (M : Set (EuclideanSpace ℝ (Fin 2)))) = 0) :
    (fun lam : ℝ ↦
      (dirichletCountingLe M lam : ℝ) -
        (volume (M : Set (EuclideanSpace ℝ (Fin 2)))).toReal / (4 * Real.pi) * lam) =o[atTop]
      (fun lam : ℝ ↦ lam) := by
  refine ((isLittleO_dirichletCountingLe_sub_weyl hbd hfront).congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
    rw [dirichletWeylCoeff_two, one_div_mul_eq_div,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

/-- Asymptotic equivalence $N_{\Omega_{a,b}}(\lambda) \sim N_{\mathrm{smooth}}(\lambda) =
\frac{ab}{4\pi}\lambda$ on `rectDomain a b` for $0 < a$ and $0 < b$. -/
theorem isEquivalent_dirichletCountingLe_rectDomain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun lam : ℝ ↦ (dirichletCountingLe (rectDomain a b) lam : ℝ)) ~[atTop]
      rectSmoothWeyl a b := by
  refine (isEquivalent_dirichletCountingLe_planar (isBounded_rectDomain a b)
    (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩) (volume_frontier_rectDomain a b)).congr_right ?_
  exact Eventually.of_forall fun lam ↦ (rectSmoothWeyl_eq_volume_div ha.le hb.le lam).symm

/-- Relative little-$o$ bound $F(\lambda) = o(N_{\mathrm{smooth}}(\lambda))$ on the spectral
fluctuation remainder of `rectDomain a b` for $0 < a$ and $0 < b$. -/
theorem isLittleO_rectSpectralFluctuation_rectSmoothWeyl {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectSpectralFluctuation a b =o[atTop] rectSmoothWeyl a b := by
  refine (isEquivalent_dirichletCountingLe_rectDomain ha hb).isLittleO.congr_left ?_
  exact fun lam ↦ (rectSpectralFluctuation_def a b lam).symm

/-- High-frequency counting slope limit $N_{\Omega_{a,b}}(\lambda) / \lambda \to ab / (4\pi)$ as
$\lambda \to \infty$ for $0 < a$ and $0 < b$. -/
theorem tendsto_dirichletCountingLe_rectDomain_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto
      (fun lam : ℝ ↦ (dirichletCountingLe (rectDomain a b) lam : ℝ) / lam)
      atTop (𝓝 (a * b / (4 * Real.pi))) := by
  simpa only [volume_real_rectDomain ha.le hb.le] using
    tendsto_dirichletCountingLe_planar_div (isBounded_rectDomain a b)
      (volume_frontier_rectDomain a b)

/-- Continuous Weyl counting-slope area recovery functional
$4\pi \lim_{\lambda \to \infty} N(\lambda) / \lambda$. -/
def recoverAreaFromCounting (N : ℝ → ℕ) : ℝ :=
  4 * Real.pi * limUnder atTop (fun lam : ℝ ↦ (N lam : ℝ) / lam)

/-- Definitional expansion of `Papers.«arxiv-2511.23047».recoverAreaFromCounting`. -/
theorem recoverAreaFromCounting_def (N : ℝ → ℕ) :
    recoverAreaFromCounting N =
      4 * Real.pi * limUnder atTop (fun lam : ℝ ↦ (N lam : ℝ) / lam) := by rfl

/-- Zero-counting evaluation `recoverAreaFromCounting 0 = 0`. -/
@[simp, grind =]
theorem recoverAreaFromCounting_zero : recoverAreaFromCounting 0 = 0 := by
  rw [recoverAreaFromCounting_def]
  simp only [Pi.zero_apply, Nat.cast_zero, zero_div]
  rw [tendsto_const_nhds.limUnder_eq, mul_zero]

/-- `recoverAreaFromCounting` applied to `dirichletCountingLe (rectDomain a b)` recovers the exact
area $ab$ for $0 < a$ and $0 < b$. -/
theorem recoverAreaFromCounting_rectDomain {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    recoverAreaFromCounting (dirichletCountingLe (rectDomain a b)) = a * b := by
  rw [recoverAreaFromCounting_def, (tendsto_dirichletCountingLe_rectDomain_div ha hb).limUnder_eq]
  field_simp [Real.pi_ne_zero]

/-- Explicit Weyl area-limit identity
$ab = 4\pi \lim_{\lambda \to \infty} N_{\Omega_{a,b}}(\lambda) / \lambda$ for $0 < a$ and
$0 < b$. -/
theorem mul_eq_four_pi_mul_limUnder_rectCounting {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b =
      4 * Real.pi *
        limUnder atTop
          (fun lam : ℝ ↦ (dirichletCountingLe (rectDomain a b) lam : ℝ) / lam) := by
  rw [← recoverAreaFromCounting_def, recoverAreaFromCounting_rectDomain ha hb]

/-- The Lebesgue area of `rectDomain a b` equals `recoverAreaFromCounting` of its Dirichlet
counting function for $0 < a$ and $0 < b$. -/
theorem volume_real_rectDomain_eq_recoverAreaFromCounting {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (volume (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2)))).toReal =
      recoverAreaFromCounting (dirichletCountingLe (rectDomain a b)) := by
  rw [volume_real_rectDomain ha.le hb.le, recoverAreaFromCounting_rectDomain ha hb]

/-- Uniqueness of the asymptotic Weyl slope on `rectDomain a b` ($0 < a$, $0 < b$):
$N_{\Omega_{a,b}}(\lambda) / \lambda - A / (4\pi) \to 0$ as $\lambda \to \infty$ if and only if
$A = ab$. -/
theorem tendsto_counting_div_sub_eq_zero_iff {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto
      (fun lam : ℝ ↦
        (dirichletCountingLe (rectDomain a b) lam : ℝ) / lam - A / (4 * Real.pi))
      atTop (𝓝 0) ↔ A = a * b := by
  have hlim : Tendsto
      (fun lam : ℝ ↦
        (dirichletCountingLe (rectDomain a b) lam : ℝ) / lam - A / (4 * Real.pi))
      atTop (𝓝 (a * b / (4 * Real.pi) - A / (4 * Real.pi))) :=
    (tendsto_dirichletCountingLe_rectDomain_div ha hb).sub tendsto_const_nhds
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := (mul_pos four_pos Real.pi_pos).ne'
  refine ⟨fun h0 ↦ ?_, fun hA ↦ ?_⟩
  · have heq := tendsto_nhds_unique hlim h0
    rw [sub_eq_zero, div_left_inj₀ h4pi] at heq
    exact heq.symm
  · subst hA
    rwa [sub_self] at hlim

/-- Unit-slope normalization uniqueness on `rectDomain a b` ($0 < a$, $0 < b$, $A \neq 0$):
$N_{\Omega_{a,b}}(\lambda) / \bigl(\frac{A}{4\pi}\lambda\bigr) \to 1$ as $\lambda \to \infty$ if
and only if $A = ab$. -/
theorem tendsto_counting_div_weyl_eq_one_iff {a b A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : A ≠ 0) :
    Tendsto
      (fun lam : ℝ ↦
        (dirichletCountingLe (rectDomain a b) lam : ℝ) / (A / (4 * Real.pi) * lam))
      atTop (𝓝 1) ↔ A = a * b := by
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := (mul_pos four_pos Real.pi_pos).ne'
  have hlim : Tendsto
      (fun lam : ℝ ↦
        (dirichletCountingLe (rectDomain a b) lam : ℝ) / (A / (4 * Real.pi) * lam))
      atTop (𝓝 ((a * b) / A)) := by
    have hdiv := (tendsto_dirichletCountingLe_rectDomain_div ha hb).div_const (A / (4 * Real.pi))
    have hval : a * b / (4 * Real.pi) / (A / (4 * Real.pi)) = (a * b) / A := by
      field_simp [h4pi, hA]
    rw [hval] at hdiv
    exact hdiv.congr fun lam ↦ (div_mul_eq_div_div_swap _ _ _).symm
  refine ⟨fun h1 ↦ ?_, fun h_eq ↦ ?_⟩
  · have heq : (a * b) / A = 1 := tendsto_nhds_unique hlim h1
    exact ((div_eq_one_iff_eq hA).mp heq).symm
  · subst h_eq
    rwa [div_self hA] at hlim

end PlanarAndRectangularWeyl

/-! ### Eigenvalue Multiplicity, Working Example $\Omega_{1,3}$, and Offset-Agnostic Recovery -/

section WorkingExampleAndEigenvalueTail

/-- Cluster lower bound $k \le N_{\Omega_{a,b}}(\lambda_k(\Omega_{a,b}))$ for $0 < a$, $0 < b$,
and $1 \le k$. -/
theorem le_dirichletCountingLe_rectDomain_eigenvalue {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {k : ℕ} (hk : 1 ≤ k) :
    k ≤ dirichletCountingLe (rectDomain a b)
      (dirichletVariationalEigenvalue (rectDomain a b) k) :=
  le_dirichletCountingLe_self (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩) hk
    (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded (isBounded_rectDomain a b)
      (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩) _)

/-- Exact simplicity / spectral-gap criterion on `rectDomain a b` ($0 < a$, $0 < b$, $1 \le k$):
$N_{\Omega_{a,b}}(\lambda_k) = k$ if and only if $\lambda_k < \lambda_{k + 1}$. -/
theorem dirichletCountingLe_rectDomain_eigenvalue_eq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletCountingLe (rectDomain a b)
      (dirichletVariationalEigenvalue (rectDomain a b) k) = k ↔
      dirichletVariationalEigenvalue (rectDomain a b) k <
        dirichletVariationalEigenvalue (rectDomain a b) (k + 1) :=
  dirichletCountingLe_eigenvalue_eq_iff_lt_succ (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩) hk
    (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded (isBounded_rectDomain a b)
      (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩) _)

private def modesOneThreeUpTo45 (C : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 2 ×ˢ Finset.Icc 1 6).filter fun p ↦ 9 * p.1 ^ 2 + p.2 ^ 2 ≤ C

private lemma rectModalEigenvalue_one_three_eq (m n : ℕ) :
    rectModalEigenvalue 1 3 m n = ((9 * m ^ 2 + n ^ 2 : ℕ) : ℝ) / 9 * Real.pi ^ 2 := by
  rw [rectModalEigenvalue_def]
  push_cast
  ring

private lemma dirichletCountingLe_rectDomain_one_three_eq_card {C : ℕ} (hC : C ≤ 45) :
    dirichletCountingLe (rectDomain 1 3) ((C : ℝ) / 9 * Real.pi ^ 2) =
      (modesOneThreeUpTo45 C).card := by
  rw [dirichletCountingLe_rectDomain_eq_ncard zero_lt_one (by norm_num : (0 : ℝ) < 3)]
  have hpi9 : 0 < Real.pi ^ 2 / 9 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  have hset :
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        rectModalEigenvalue 1 3 p.1 p.2 ≤ (C : ℝ) / 9 * Real.pi ^ 2} =
      (modesOneThreeUpTo45 C : Set (ℕ × ℕ)) := by
    ext ⟨m, n⟩
    simp only [mem_ofPred_eq, modesOneThreeUpTo45, Finset.coe_filter, Finset.mem_product,
      Finset.mem_Icc, rectModalEigenvalue_one_three_eq]
    refine ⟨fun ⟨hm1, hn1, hle⟩ ↦ ?_, fun ⟨⟨⟨hm1, _⟩, ⟨hn1, _⟩⟩, hle⟩ ↦ ⟨hm1, hn1, ?_⟩⟩
    · have hle' : ((9 * m ^ 2 + n ^ 2 : ℕ) : ℝ) * (Real.pi ^ 2 / 9) ≤
          (C : ℝ) * (Real.pi ^ 2 / 9) := by linarith
      have hnat : 9 * m ^ 2 + n ^ 2 ≤ C := by
        exact_mod_cast le_of_mul_le_mul_right hle' hpi9
      have hm2 : m ≤ 2 := by nlinarith
      have hn6 : n ≤ 6 := by nlinarith
      exact ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn6⟩⟩, hnat⟩
    · have hcast : ((9 * m ^ 2 + n ^ 2 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hle
      have hmul := mul_le_mul_of_nonneg_right hcast hpi9.le
      linarith
  rw [hset, Set.ncard_coe_finset]

private lemma dirichletCountingLe_rectDomain_one_three_le_pred_card {C : ℕ} (hC : C ≤ 45)
    {lam : ℝ} (hlam : lam < (C : ℝ) / 9 * Real.pi ^ 2) :
    dirichletCountingLe (rectDomain 1 3) lam ≤ (modesOneThreeUpTo45 (C - 1)).card := by
  rw [dirichletCountingLe_rectDomain_eq_ncard zero_lt_one (by norm_num : (0 : ℝ) < 3)]
  have hpi9 : 0 ≤ Real.pi ^ 2 / 9 := (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)).le
  have hsub :
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ rectModalEigenvalue 1 3 p.1 p.2 ≤ lam} ⊆
      (modesOneThreeUpTo45 (C - 1) : Set (ℕ × ℕ)) := by
    rintro ⟨m, n⟩ ⟨hm1, hn1, hle⟩
    simp only [modesOneThreeUpTo45, Finset.coe_filter, mem_ofPred_eq, Finset.mem_product,
      Finset.mem_Icc]
    have hlt_real : rectModalEigenvalue 1 3 m n < (C : ℝ) / 9 * Real.pi ^ 2 := hle.trans_lt hlam
    rw [rectModalEigenvalue_one_three_eq] at hlt_real
    have hlt' : ((9 * m ^ 2 + n ^ 2 : ℕ) : ℝ) * (Real.pi ^ 2 / 9) <
        (C : ℝ) * (Real.pi ^ 2 / 9) := by linarith
    have hnat_lt : 9 * m ^ 2 + n ^ 2 < C := by
      exact_mod_cast lt_of_mul_lt_mul_right hlt' hpi9
    have hnat_le : 9 * m ^ 2 + n ^ 2 ≤ C - 1 := Nat.le_sub_one_of_lt hnat_lt
    have hm2 : m ≤ 2 := by nlinarith
    have hn6 : n ≤ 6 := by nlinarith
    exact ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn6⟩⟩, hnat_le⟩
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)

private lemma dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards {k C : ℕ}
    (hk : 1 ≤ k) (hC : C ≤ 45)
    (hlt : (modesOneThreeUpTo45 (C - 1)).card < k)
    (hle : k ≤ (modesOneThreeUpTo45 C).card) :
    dirichletVariationalEigenvalue (rectDomain 1 3) k = (C : ℝ) / 9 * Real.pi ^ 2 := by
  have hne : (rectDomain 1 3 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    nonempty_rectDomain_iff.mpr ⟨zero_lt_one, by norm_num⟩
  have hbd := isBounded_rectDomain 1 3
  refine le_antisymm ?_ ?_
  · rw [dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne
      (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne _) hk,
      dirichletCountingLe_rectDomain_one_three_eq_card hC]
    exact hle
  · by_contra hnot
    push Not at hnot
    have hcnt_lt : dirichletCountingLe (rectDomain 1 3)
        (dirichletVariationalEigenvalue (rectDomain 1 3) k) < k :=
      (dirichletCountingLe_rectDomain_one_three_le_pred_card hC hnot).trans_lt hlt
    have heig_lt :
        dirichletVariationalEigenvalue (rectDomain 1 3) k <
          dirichletVariationalEigenvalue (rectDomain 1 3) k :=
      (lt_dirichletVariationalEigenvalue_iff_dirichletCountingLe_lt hne
        (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne _) hk).mpr hcnt_lt
    exact lt_irrefl _ heig_lt

/-- First variational Dirichlet eigenvalue on $\Omega_{1,3}$: $\lambda_1 = \frac{10}{9}\pi^2$
(mode $(1, 1)$, first skipped eigenvalue in the working example). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_one :
    dirichletVariationalEigenvalue (rectDomain 1 3) 1 = 10 / 9 * Real.pi ^ 2 := by
  simpa only [Nat.cast_ofNat] using
    dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
      (k := 1) (C := 10) le_rfl (by decide) (by decide) (by decide)

/-- Second variational Dirichlet eigenvalue on $\Omega_{1,3}$: $\lambda_2 = \frac{13}{9}\pi^2$
(mode $(1, 2)$, second skipped eigenvalue in the working example). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_two :
    dirichletVariationalEigenvalue (rectDomain 1 3) 2 = 13 / 9 * Real.pi ^ 2 := by
  simpa only [Nat.cast_ofNat] using
    dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
      (k := 2) (C := 13) (by decide) (by decide) (by decide) (by decide)

/-- Third variational Dirichlet eigenvalue on $\Omega_{1,3}$: $\lambda_3 = 2\pi^2$
(mode $(1, 3)$, third skipped eigenvalue in the working example). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_three :
    dirichletVariationalEigenvalue (rectDomain 1 3) 3 = 2 * Real.pi ^ 2 := by
  have h := dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
    (k := 3) (C := 18) (by decide) (by decide) (by decide) (by decide)
  rw [h]
  norm_num

/-- Fourth variational Dirichlet eigenvalue on $\Omega_{1,3}$: $\lambda_4 = \frac{25}{9}\pi^2$
(mode $(1, 4)$, fourth skipped eigenvalue in the working example). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_four :
    dirichletVariationalEigenvalue (rectDomain 1 3) 4 = 25 / 9 * Real.pi ^ 2 := by
  simpa only [Nat.cast_ofNat] using
    dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
      (k := 4) (C := 25) (by decide) (by decide) (by decide) (by decide)

/-- Fifth variational Dirichlet eigenvalue on $\Omega_{1,3}$: $\lambda_5 = \frac{34}{9}\pi^2$
(mode $(1, 5)$, fifth skipped eigenvalue in the working example). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_five :
    dirichletVariationalEigenvalue (rectDomain 1 3) 5 = 34 / 9 * Real.pi ^ 2 := by
  simpa only [Nat.cast_ofNat] using
    dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
      (k := 5) (C := 34) (by decide) (by decide) (by decide) (by decide)

/-- Sixth variational Dirichlet eigenvalue on $\Omega_{1,3}$:
$\lambda_6 = \frac{37}{9}\pi^2 \approx 40.5750$ (mode $(2, 1)$, first retained eigenvalue after
skipping five). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_six :
    dirichletVariationalEigenvalue (rectDomain 1 3) 6 = 37 / 9 * Real.pi ^ 2 := by
  simpa only [Nat.cast_ofNat] using
    dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
      (k := 6) (C := 37) (by decide) (by decide) (by decide) (by decide)

/-- Seventh variational Dirichlet eigenvalue on $\Omega_{1,3}$:
$\lambda_7 = \frac{40}{9}\pi^2 \approx 43.8649$ (mode $(2, 2)$, second retained eigenvalue after
skipping five). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_seven :
    dirichletVariationalEigenvalue (rectDomain 1 3) 7 = 40 / 9 * Real.pi ^ 2 := by
  simpa only [Nat.cast_ofNat] using
    dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
      (k := 7) (C := 40) (by decide) (by decide) (by decide) (by decide)

/-- Eighth variational Dirichlet eigenvalue on $\Omega_{1,3}$:
$\lambda_8 = 5\pi^2 \approx 49.3480$ (first member of the double eigenvalue from modes $(1, 6)$
and $(2, 3)$, third retained eigenvalue after skipping five). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_eight :
    dirichletVariationalEigenvalue (rectDomain 1 3) 8 = 5 * Real.pi ^ 2 := by
  have h := dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
    (k := 8) (C := 45) (by decide) (by decide) (by decide) (by decide)
  rw [h]
  norm_num

/-- Ninth variational Dirichlet eigenvalue on $\Omega_{1,3}$:
$\lambda_9 = 5\pi^2 \approx 49.3480$ (second member of the double eigenvalue from modes $(1, 6)$
and $(2, 3)$, fourth retained eigenvalue after skipping five). -/
theorem dirichletVariationalEigenvalue_rectDomain_one_three_nine :
    dirichletVariationalEigenvalue (rectDomain 1 3) 9 = 5 * Real.pi ^ 2 := by
  have h := dirichletVariationalEigenvalue_rectDomain_one_three_eq_of_cards
    (k := 9) (C := 45) (by decide) (by decide) (by decide) (by decide)
  rw [h]
  norm_num

/-- Exact counting-function value $N_{\Omega_{1,3}}(5\pi^2) = 9$ on the working-example rectangle
$\Omega_{1,3}$. -/
theorem dirichletCountingLe_rectDomain_one_three_five_pi_sq :
    dirichletCountingLe (rectDomain 1 3) (5 * Real.pi ^ 2) = 9 := by
  have h := dirichletCountingLe_rectDomain_one_three_eq_card (C := 45) le_rfl
  have hrew : ((45 : ℕ) : ℝ) / 9 * Real.pi ^ 2 = 5 * Real.pi ^ 2 := by norm_num
  have hcard : (modesOneThreeUpTo45 45).card = 9 := by decide
  rw [← hrew, h, hcard]

/-- On the working-example rectangle $\Omega_{1,3}$, the degenerate pair
$\lambda_8 = \lambda_9 = 5\pi^2$ yields $N_{\Omega_{1,3}}(\lambda_8) = 9 \neq 8$, witnessing that
$N(\lambda_k) = k$ need not hold at repeated eigenvalues. -/
theorem dirichletCountingLe_rectDomain_one_three_eight_ne_eight :
    dirichletVariationalEigenvalue (rectDomain 1 3) 8 = 5 * Real.pi ^ 2 ∧
      dirichletVariationalEigenvalue (rectDomain 1 3) 9 = 5 * Real.pi ^ 2 ∧
      dirichletCountingLe (rectDomain 1 3)
        (dirichletVariationalEigenvalue (rectDomain 1 3) 8) = 9 ∧
      dirichletCountingLe (rectDomain 1 3)
        (dirichletVariationalEigenvalue (rectDomain 1 3) 8) ≠ 8 := by
  have hcnt : dirichletCountingLe (rectDomain 1 3)
      (dirichletVariationalEigenvalue (rectDomain 1 3) 8) = 9 := by
    rw [dirichletVariationalEigenvalue_rectDomain_one_three_eight,
      dirichletCountingLe_rectDomain_one_three_five_pi_sq]
  exact ⟨dirichletVariationalEigenvalue_rectDomain_one_three_eight,
    dirichletVariationalEigenvalue_rectDomain_one_three_nine,
    hcnt, by rw [hcnt]; decide⟩

/-- Discrete eigenvalue-tail area recovery functional
$4\pi \lim_{k \to \infty} k / \mathrm{eig}(k)$, applicable to an ordered spectral sequence
starting at an arbitrary unknown index offset. -/
def recoverAreaFromEigenvalueTail (eig : ℕ → ℝ) : ℝ :=
  4 * Real.pi * limUnder atTop (fun k : ℕ ↦ (k : ℝ) / eig k)

/-- Definitional expansion of `Papers.«arxiv-2511.23047».recoverAreaFromEigenvalueTail`. -/
theorem recoverAreaFromEigenvalueTail_def (eig : ℕ → ℝ) :
    recoverAreaFromEigenvalueTail eig =
      4 * Real.pi * limUnder atTop (fun k : ℕ ↦ (k : ℝ) / eig k) := by rfl

/-- Zero-sequence evaluation `recoverAreaFromEigenvalueTail 0 = 0`. -/
@[simp, grind =]
theorem recoverAreaFromEigenvalueTail_zero : recoverAreaFromEigenvalueTail 0 = 0 := by
  rw [recoverAreaFromEigenvalueTail_def]
  simp only [Pi.zero_apply, div_zero]
  rw [tendsto_const_nhds.limUnder_eq, mul_zero]

/-- **Offset-agnostic discrete Weyl ratio limit on `rectDomain a b`**: for $0 < a$, $0 < b$, and
every index offset $k_0 \in \mathbb{N}$ (without assuming $N(\lambda_k) = k$),
$k / \lambda_{k + k_0}(\Omega_{a,b}) \to ab / (4\pi)$ as $k \to \infty$. -/
theorem tendsto_div_dirichletVariationalEigenvalue_rectDomain_offset {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k₀ : ℕ) :
    Tendsto
      (fun k : ℕ ↦ (k : ℝ) / dirichletVariationalEigenvalue (rectDomain a b) (k + k₀))
      atTop (𝓝 (a * b / (4 * Real.pi))) := by
  have h := tendsto_div_dirichletVariationalEigenvalue_rpow_offset (isBounded_rectDomain a b)
    (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩) (volume_frontier_rectDomain a b) k₀
  rw [dirichletWeylCoeff_two, volume_real_rectDomain ha.le hb.le, one_div_mul_eq_div] at h
  exact h.congr fun k ↦ by rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

/-- **Offset-agnostic discrete eigenvalue growth limit on `rectDomain a b`**: for $0 < a$,
$0 < b$, and every index offset $k_0 \in \mathbb{N}$,
$\lambda_{k + k_0}(\Omega_{a,b}) / k \to 4\pi / (ab)$ as $k \to \infty$. -/
theorem tendsto_dirichletVariationalEigenvalue_rectDomain_div_offset {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k₀ : ℕ) :
    Tendsto
      (fun k : ℕ ↦ dirichletVariationalEigenvalue (rectDomain a b) (k + k₀) / (k : ℝ))
      atTop (𝓝 (4 * Real.pi / (a * b))) := by
  have hlim_ne : a * b / (4 * Real.pi) ≠ 0 :=
    (div_pos (mul_pos ha hb) (mul_pos four_pos Real.pi_pos)).ne'
  have h := (tendsto_div_dirichletVariationalEigenvalue_rectDomain_offset ha hb k₀).inv₀ hlim_ne
  rw [inv_div] at h
  exact h.congr fun k ↦ inv_div _ _

/-- **Offset-agnostic eigenvalue-tail area recovery**: for $0 < a$, $0 < b$, and every unknown
index offset $k_0 \in \mathbb{N}$, `recoverAreaFromEigenvalueTail` applied to
$k \mapsto \lambda_{k + k_0}(\Omega_{a,b})$ recovers the exact area $ab$. -/
theorem recoverAreaFromEigenvalueTail_rectDomain_offset {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k₀ : ℕ) :
    recoverAreaFromEigenvalueTail
      (fun k ↦ dirichletVariationalEigenvalue (rectDomain a b) (k + k₀)) = a * b := by
  rw [recoverAreaFromEigenvalueTail_def,
    (tendsto_div_dirichletVariationalEigenvalue_rectDomain_offset ha hb k₀).limUnder_eq]
  field_simp [Real.pi_ne_zero]

/-- Specialization of offset-agnostic eigenvalue-tail area recovery to the working example
$\Omega_{1,3}$ with offset $k_0 = 5$ (skipping the first five Dirichlet eigenvalues). -/
theorem recoverAreaFromEigenvalueTail_rectDomain_one_three_offset_five :
    recoverAreaFromEigenvalueTail
      (fun k ↦ dirichletVariationalEigenvalue (rectDomain 1 3) (k + 5)) = 3 := by
  simpa only [one_mul] using
    recoverAreaFromEigenvalueTail_rectDomain_offset zero_lt_one (by norm_num : (0 : ℝ) < 3) 5

end WorkingExampleAndEigenvalueTail

/-! ### End-to-End Side-Length Recovery, Inverse Spectral Uniqueness, and 3D Box Recovery -/

section EndToEndInverseAndBox3D

/-- **End-to-end offset-agnostic side-length recovery on primitive periodic orbits**: for
$0 < a \le b$ and any index offset $k_0 \in \mathbb{N}$, combining the area recovered by
`recoverAreaFromEigenvalueTail` from $\{\lambda_{k + k_0}(\Omega_{a,b})\}_{k \in \mathbb{N}}$ with
any area-compatible pair $(L_1, L_2)$ of primitive periodic-orbit lengths unconditionally recovers
$(\mathrm{recoverSideFromOrbit}(L_1), \mathrm{recoverSideFromOrbit}(L_2)) = (a, b)$. -/
theorem recoverSides_of_offset_eigenvalueTail_and_primitiveOrbits {a b L₁ L₂ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (k₀ : ℕ)
    (hL₁ : L₁ ∈ rectPrimitiveOrbitLengthSet a b)
    (hL₂ : L₂ ∈ rectPrimitiveOrbitLengthSet a b)
    (hcompat : IsAreaCompatibleOrbitPair
      (recoverAreaFromEigenvalueTail
        (fun k ↦ dirichletVariationalEigenvalue (rectDomain a b) (k + k₀)))
      L₁ L₂) :
    (recoverSideFromOrbit L₁, recoverSideFromOrbit L₂) = (a, b) := by
  have hb : 0 < b := ha.trans_le hab
  rw [recoverAreaFromEigenvalueTail_rectDomain_offset ha hb k₀] at hcompat
  obtain ⟨h₁, h₂⟩ :=
    recoverSideFromOrbit_eq_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible
      ha hab hL₁ hL₂ hcompat
  exact Prod.ext h₁ h₂

/-- **End-to-end offset-agnostic side-length recovery across all periodic orbits**: for
$0 < a \le b$ and any index offset $k_0 \in \mathbb{N}$, selecting an orbit pair $(L_1, L_2)$ in
`rectOrbitLengthSet a b` (including harmonics) that is area-compatible with the eigenvalue-tail
area and minimizes $L_1$ among all such area-compatible orbit pairs unconditionally recovers
$(\mathrm{recoverSideFromOrbit}(L_1), \mathrm{recoverSideFromOrbit}(L_2)) = (a, b)$. -/
theorem recoverSides_of_offset_eigenvalueTail_and_minOrbit {a b L₁ L₂ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (k₀ : ℕ)
    (hL₁ : L₁ ∈ rectOrbitLengthSet a b)
    (hL₂ : L₂ ∈ rectOrbitLengthSet a b)
    (hcompat : IsAreaCompatibleOrbitPair
      (recoverAreaFromEigenvalueTail
        (fun k ↦ dirichletVariationalEigenvalue (rectDomain a b) (k + k₀)))
      L₁ L₂)
    (hmin : ∀ L₁' ∈ rectOrbitLengthSet a b, ∀ L₂' ∈ rectOrbitLengthSet a b,
      IsAreaCompatibleOrbitPair
        (recoverAreaFromEigenvalueTail
          (fun k ↦ dirichletVariationalEigenvalue (rectDomain a b) (k + k₀)))
        L₁' L₂' → L₁ ≤ L₁') :
    (recoverSideFromOrbit L₁, recoverSideFromOrbit L₂) = (a, b) := by
  have hb : 0 < b := ha.trans_le hab
  have harea := recoverAreaFromEigenvalueTail_rectDomain_offset ha hb k₀
  rw [harea] at hcompat
  simp_rw [harea] at hmin
  exact (isLeast_fst_areaCompatibleOrbitPair ha hab hL₁ hL₂ hcompat hmin).2

/-- **Direct inverse spectral uniqueness for planar rectangles ("hearing a planar rectangle")**:
if two ordered planar rectangles $\Omega_{a_1, b_1}$ ($0 < a_1 \le b_1$) and $\Omega_{a_2, b_2}$
($0 < a_2 \le b_2$) have the same nondecreasing variational Dirichlet eigenvalue sequence
$\{\lambda_k\}_{k \ge 1}$ (without mode indices $(m, n)$), then $a_1 = a_2$ and $b_1 = b_2$. -/
theorem eq_of_dirichletVariationalEigenvalue_rectDomain_eq {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ ≤ b₂)
    (hspec : ∀ k : ℕ, 1 ≤ k →
      dirichletVariationalEigenvalue (rectDomain a₁ b₁) k =
        dirichletVariationalEigenvalue (rectDomain a₂ b₂) k) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb₁ : 0 < b₁ := ha₁.trans_le hab₁
  have hb₂ : 0 < b₂ := ha₂.trans_le hab₂
  have htail_eq :
      (fun k : ℕ ↦ dirichletVariationalEigenvalue (rectDomain a₁ b₁) (k + 1)) =
      (fun k : ℕ ↦ dirichletVariationalEigenvalue (rectDomain a₂ b₂) (k + 1)) := by
    ext k
    exact hspec (k + 1) (Nat.succ_pos k)
  have hab_eq : a₁ * b₁ = a₂ * b₂ := by
    rw [← recoverAreaFromEigenvalueTail_rectDomain_offset ha₁ hb₁ 1,
      ← recoverAreaFromEigenvalueTail_rectDomain_offset ha₂ hb₂ 1, htail_eq]
  have hlam₁ := hspec 1 le_rfl
  rw [dirichletVariationalEigenvalue_rectDomain_one ha₁ hb₁,
    dirichletVariationalEigenvalue_rectDomain_one ha₂ hb₂] at hlam₁
  have hsq_eq : a₁ ^ 2 + b₁ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := by
    have h₁ : ((Real.pi / a₁) ^ 2 + (Real.pi / b₁) ^ 2) * (a₁ * b₁) ^ 2 =
        Real.pi ^ 2 * (a₁ ^ 2 + b₁ ^ 2) := by
      field_simp [ha₁.ne', hb₁.ne']
      ring
    have h₂ : ((Real.pi / a₂) ^ 2 + (Real.pi / b₂) ^ 2) * (a₂ * b₂) ^ 2 =
        Real.pi ^ 2 * (a₂ ^ 2 + b₂ ^ 2) := by
      field_simp [ha₂.ne', hb₂.ne']
      ring
    have hprod : Real.pi ^ 2 * (a₁ ^ 2 + b₁ ^ 2) = Real.pi ^ 2 * (a₂ ^ 2 + b₂ ^ 2) := by
      rw [← h₁, hlam₁, hab_eq, h₂]
    exact mul_left_cancel₀ (sq_pos_of_pos Real.pi_pos).ne' hprod
  have hsum_sq : (a₁ + b₁) ^ 2 = (a₂ + b₂) ^ 2 := by linarith
  have hsum_eq : a₁ + b₁ = a₂ + b₂ := by nlinarith
  rcases mul_eq_zero.mp (show (a₁ - a₂) * (a₁ - b₂) = 0 by nlinarith) with ha_eq | hab_cross
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private lemma isBounded_box3DDomain (a b c : ℝ) :
    IsBounded (box3DDomain a b c : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [box3DDomain_def]
  exact isBounded_openBox ![0, 0, 0] ![a, b, c]

private lemma nonempty_box3DDomain_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (box3DDomain a b c : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
  rw [box3DDomain_def, nonempty_openBox_iff]
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- **Three-dimensional Weyl counting law on `box3DDomain a b c`**: for $0 < a$, $0 < b$, and
$0 < c$, $N_{\Omega_{a,b,c}}(\lambda) / \lambda^{3/2} \to abc / (6\pi^2)$ as
$\lambda \to \infty$. -/
theorem tendsto_dirichletCountingLe_box3DDomain_div_rpow {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto
      (fun lam : ℝ ↦
        (dirichletCountingLe (box3DDomain a b c) lam : ℝ) / lam ^ ((3 : ℝ) / 2))
      atTop (𝓝 (a * b * c / (6 * Real.pi ^ 2))) := by
  have h := tendsto_dirichletCountingLe_div_rpow (isBounded_box3DDomain a b c)
    (volume_frontier_box3DDomain a b c)
  rw [dirichletWeylCoeff_three, volume_real_box3DDomain ha.le hb.le hc.le, one_div_mul_eq_div] at h
  simpa only [Nat.cast_ofNat] using h

/-- **Three-dimensional offset-agnostic eigenvalue ratio limit on `box3DDomain a b c`**: for
$0 < a$, $0 < b$, $0 < c$, and every index offset $k_0 \in \mathbb{N}$,
$k / \lambda_{k + k_0}(\Omega_{a,b,c})^{3/2} \to abc / (6\pi^2)$ as $k \to \infty$. -/
theorem tendsto_div_dirichletVariationalEigenvalue_box3DDomain_rpow_offset {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k₀ : ℕ) :
    Tendsto
      (fun k : ℕ ↦
        (k : ℝ) /
          dirichletVariationalEigenvalue (box3DDomain a b c) (k + k₀) ^ ((3 : ℝ) / 2))
      atTop (𝓝 (a * b * c / (6 * Real.pi ^ 2))) := by
  have h := tendsto_div_dirichletVariationalEigenvalue_rpow_offset (isBounded_box3DDomain a b c)
    (nonempty_box3DDomain_of_pos ha hb hc) (volume_frontier_box3DDomain a b c) k₀
  rw [dirichletWeylCoeff_three, volume_real_box3DDomain ha.le hb.le hc.le, one_div_mul_eq_div] at h
  simpa only [Nat.cast_ofNat] using h

/-- **Offset-agnostic spectral volume recovery on `box3DDomain a b c`**: for $0 < a$, $0 < b$,
$0 < c$, and every index offset $k_0 \in \mathbb{N}$,
$6\pi^2 \lim_{k \to \infty} k / \lambda_{k + k_0}(\Omega_{a,b,c})^{3/2} = abc$. -/
theorem volume_box3DDomain_eq_six_pi_sq_mul_limUnder_offset {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k₀ : ℕ) :
    6 * Real.pi ^ 2 *
      limUnder atTop
        (fun k : ℕ ↦
          (k : ℝ) /
            dirichletVariationalEigenvalue (box3DDomain a b c) (k + k₀) ^ ((3 : ℝ) / 2)) =
      a * b * c := by
  rw [(tendsto_div_dirichletVariationalEigenvalue_box3DDomain_rpow_offset ha hb hc k₀).limUnder_eq]
  field_simp [Real.pi_ne_zero]

/-- Unconditional joint-hypothesis non-vacuity witness for
`recoverSides_of_offset_eigenvalueTail_and_primitiveOrbits` on the working-example rectangle
$\Omega_{1,3}$ ($a = 1 < b = 3$, offset $k_0 = 5$, primitive orbit lengths $L_1 = 2$,
$L_2 = 6$). -/
theorem nonvacuity_recoverSides_primitiveOrbits_one_three :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 ∧
      (2 : ℝ) ∈ rectPrimitiveOrbitLengthSet 1 3 ∧
      (6 : ℝ) ∈ rectPrimitiveOrbitLengthSet 1 3 ∧
      IsAreaCompatibleOrbitPair
        (recoverAreaFromEigenvalueTail
          (fun k ↦ dirichletVariationalEigenvalue (rectDomain 1 3) (k + 5)))
        2 6 ∧
      (recoverSideFromOrbit 2, recoverSideFromOrbit 6) = (1, 3) := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hlt : (1 : ℝ) < 3 := by norm_num
  have hL₁ : (2 : ℝ) ∈ rectPrimitiveOrbitLengthSet 1 3 := by
    simpa only [mul_one] using two_mul_left_mem_rectPrimitiveOrbitLengthSet zero_le_one (3 : ℝ)
  have hL₂ : (6 : ℝ) ∈ rectPrimitiveOrbitLengthSet 1 3 := by
    simpa only [show 2 * (3 : ℝ) = 6 by norm_num] using
      two_mul_right_mem_rectPrimitiveOrbitLengthSet (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 3)
  have hcompat :
      IsAreaCompatibleOrbitPair
        (recoverAreaFromEigenvalueTail
          (fun k ↦ dirichletVariationalEigenvalue (rectDomain 1 3) (k + 5)))
        2 6 := by
    rw [recoverAreaFromEigenvalueTail_rectDomain_one_three_offset_five]
    simpa only [one_mul, mul_one, show 2 * (3 : ℝ) = 6 by norm_num] using
      isAreaCompatibleOrbitPair_two_mul hlt.le
  exact ⟨ha, hlt, hL₁, hL₂, hcompat,
    recoverSides_of_offset_eigenvalueTail_and_primitiveOrbits ha hlt.le 5 hL₁ hL₂ hcompat⟩

/-- Unconditional joint-hypothesis non-vacuity witness for
`recoverSides_of_offset_eigenvalueTail_and_minOrbit` on the working-example rectangle
$\Omega_{1,3}$ ($a = 1 < b = 3$, offset $k_0 = 5$, orbit lengths $L_1 = 2$, $L_2 = 6$, with
global $L_1$-minimality across all nonzero periodic orbits). -/
theorem nonvacuity_recoverSides_minOrbit_one_three :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 ∧
      (2 : ℝ) ∈ rectOrbitLengthSet 1 3 ∧
      (6 : ℝ) ∈ rectOrbitLengthSet 1 3 ∧
      IsAreaCompatibleOrbitPair
        (recoverAreaFromEigenvalueTail
          (fun k ↦ dirichletVariationalEigenvalue (rectDomain 1 3) (k + 5)))
        2 6 ∧
      (∀ L₁' ∈ rectOrbitLengthSet 1 3, ∀ L₂' ∈ rectOrbitLengthSet 1 3,
        IsAreaCompatibleOrbitPair
          (recoverAreaFromEigenvalueTail
            (fun k ↦ dirichletVariationalEigenvalue (rectDomain 1 3) (k + 5)))
          L₁' L₂' → (2 : ℝ) ≤ L₁') ∧
      (recoverSideFromOrbit 2, recoverSideFromOrbit 6) = (1, 3) := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hb : (0 : ℝ) < 3 := by norm_num
  have hlt : (1 : ℝ) < 3 := by norm_num
  have hL₁ : (2 : ℝ) ∈ rectOrbitLengthSet 1 3 := by
    simpa only [mul_one] using two_mul_left_mem_rectOrbitLengthSet zero_le_one (3 : ℝ)
  have hL₂ : (6 : ℝ) ∈ rectOrbitLengthSet 1 3 := by
    simpa only [show 2 * (3 : ℝ) = 6 by norm_num] using
      two_mul_right_mem_rectOrbitLengthSet (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 3)
  have hcompat :
      IsAreaCompatibleOrbitPair
        (recoverAreaFromEigenvalueTail
          (fun k ↦ dirichletVariationalEigenvalue (rectDomain 1 3) (k + 5)))
        2 6 := by
    rw [recoverAreaFromEigenvalueTail_rectDomain_one_three_offset_five]
    simpa only [one_mul, mul_one, show 2 * (3 : ℝ) = 6 by norm_num] using
      isAreaCompatibleOrbitPair_two_mul hlt.le
  have hmin :
      ∀ L₁' ∈ rectOrbitLengthSet 1 3, ∀ L₂' ∈ rectOrbitLengthSet 1 3,
        IsAreaCompatibleOrbitPair
          (recoverAreaFromEigenvalueTail
            (fun k ↦ dirichletVariationalEigenvalue (rectDomain 1 3) (k + 5)))
          L₁' L₂' → (2 : ℝ) ≤ L₁' := by
    intro L₁' hL₁' _ _ _
    have hleast := (isLeast_rectOrbitLengthSet ha hb).2 hL₁'
    have hmin_val : 2 * min (1 : ℝ) 3 = 2 := by norm_num
    rwa [hmin_val] at hleast
  exact ⟨ha, hlt, hL₁, hL₂, hcompat, hmin,
    recoverSides_of_offset_eigenvalueTail_and_minOrbit ha hlt.le 5 hL₁ hL₂ hcompat hmin⟩

/-- Unconditional joint-hypothesis non-vacuity witness for
`eq_of_dirichletVariationalEigenvalue_rectDomain_eq` on the non-degenerate working-example
rectangle $\Omega_{1,3}$ ($a = 1 < b = 3$). -/
theorem nonvacuity_eq_of_dirichletVariationalEigenvalue_rectDomain_eq_one_three :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 ∧
      (∀ k : ℕ, 1 ≤ k →
        dirichletVariationalEigenvalue (rectDomain 1 3) k =
          dirichletVariationalEigenvalue (rectDomain 1 3) k) ∧
      ((1 : ℝ) = 1 ∧ (3 : ℝ) = 3) := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hlt : (1 : ℝ) < 3 := by norm_num
  have hspec : ∀ k : ℕ, 1 ≤ k →
      dirichletVariationalEigenvalue (rectDomain 1 3) k =
        dirichletVariationalEigenvalue (rectDomain 1 3) k := fun _ _ ↦ rfl
  exact ⟨ha, hlt, hspec,
    eq_of_dirichletVariationalEigenvalue_rectDomain_eq ha hlt.le ha hlt.le hspec⟩

end EndToEndInverseAndBox3D

end Papers.arxiv_2511_23047

end
