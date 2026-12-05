module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Singular Elliptic System Parameters, Domains, Radial Model, and PDE Predicates

This module defines the scaling exponents, punctured Euclidean domains, explicit radial singular
model profile, and weak/classical elliptic partial differential equation predicates used to analyze
positive singular solutions of the coupled gradient-power elliptic system on the punctured unit ball
in `EuclideanSpace ℝ (Fin N)`.

## Main declarations

- `Papers.arxiv_2503_09818.xiParam`, `Papers.arxiv_2503_09818.betaParam`,
  `Papers.arxiv_2503_09818.sigmaParam`, `Papers.arxiv_2503_09818.cBetaParam`: scaling
  exponents and asymptotic constant associated with dimension `N` and gradient exponent `p`,
  together with `Papers.arxiv_2503_09818.one_lt_p_of_div_lt` and positivity and algebraic
  identities.
- `Papers.arxiv_2503_09818.puncturedBall`, `Papers.arxiv_2503_09818.puncturedBallOpens`,
  `Papers.arxiv_2503_09818.puncturedClosedBall`, `Papers.arxiv_2503_09818.puncturedDomain`:
  punctured balls and extended-radius punctured open domains in `EuclideanSpace ℝ (Fin N)`.
- `Papers.arxiv_2503_09818.radialModelProfile`, `Papers.arxiv_2503_09818.radialModel`:
  the one-parameter family of radial singular profiles `w_t` on `EuclideanSpace ℝ (Fin N)`.
- `Papers.arxiv_2503_09818.solvesNegLaplacianOn`: `C¹` weak formulation of `-Δ u = g` on an open
  subset of `EuclideanSpace ℝ (Fin N)`, with equivalence to Laplacian test-function duality
  (`Papers.arxiv_2503_09818.solvesNegLaplacianOn_iff_laplacian_test`) and `C²` classical
  solutions (`Papers.arxiv_2503_09818.solvesNegLaplacianOn_iff_classical`).
- `Papers.arxiv_2503_09818.ltDriftTerm`, `Papers.arxiv_2503_09818.solvesLtOn`,
  `Papers.arxiv_2503_09818.solvesLt`: the linearized scalar radial-drift operators `L_t^κ` on
  extended punctured domains and on the punctured unit ball.
- `Papers.arxiv_2503_09818.solvesLinearSystem`, `Papers.arxiv_2503_09818.solvesMainSystem`:
  boundary-value weak solution predicates for the linearized coupled system and the nonlinear
  singular gradient-power system on the punctured unit ball.

## Source correspondence

Corresponds to `main.tex`:
- `\label{main equation of the thesis}`, `\label{eq_syst}`:
  `Papers.arxiv_2503_09818.solvesMainSystem`.
- `\label{example}`, `\label{eq_ball_scal}`:
  `Papers.arxiv_2503_09818.xiParam`, `Papers.arxiv_2503_09818.betaParam`,
  `Papers.arxiv_2503_09818.radialModelProfile`, `Papers.arxiv_2503_09818.radialModel`.
- `\label{asymp_1}`: `Papers.arxiv_2503_09818.sigmaParam`,
  `Papers.arxiv_2503_09818.cBetaParam`.
- `\label{linear_syst}`, `\label{linear_beg2}`:
  `Papers.arxiv_2503_09818.solvesLinearSystem`.
- `\label{scal_1}`,
  `\label{eq_equation}`: `Papers.arxiv_2503_09818.ltDriftTerm`,
  `Papers.arxiv_2503_09818.solvesLtOn`, `Papers.arxiv_2503_09818.solvesLt`.

## Formalization Notes

None.
-/

public section

open Laplacian MeasureTheory TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### Scaling Parameters & Algebraic Identities -/

/-- The radial scaling exponent `ξ = (p - 1) * (N - 1)` for dimension `N` and gradient power `p`. -/
noncomputable def xiParam (N : ℕ) (p : ℝ) : ℝ :=
  (p - 1) * ((N : ℝ) - 1)

/-- Definitional expansion of `xiParam`. -/
theorem xiParam_def (N : ℕ) (p : ℝ) :
    xiParam N p = (p - 1) * ((N : ℝ) - 1) := by
  rfl

/-- The linear radial coefficient `β = (p - 1) / (ξ - 1)` where `ξ = xiParam N p`. -/
noncomputable def betaParam (N : ℕ) (p : ℝ) : ℝ :=
  (p - 1) / (xiParam N p - 1)

/-- Definitional expansion of `betaParam`. -/
theorem betaParam_def (N : ℕ) (p : ℝ) :
    betaParam N p = (p - 1) / (xiParam N p - 1) := by
  rfl

/-- The singular blow-up exponent `σ = (2 - p) / (p - 1)`. -/
noncomputable def sigmaParam (p : ℝ) : ℝ :=
  (2 - p) / (p - 1)

/-- Definitional expansion of `sigmaParam`. -/
theorem sigmaParam_def (p : ℝ) :
    sigmaParam p = (2 - p) / (p - 1) := by
  rfl

/-- The asymptotic gradient prefactor `C_β = β ^ (-(1 / (p - 1)))` where `β = betaParam N p`. -/
noncomputable def cBetaParam (N : ℕ) (p : ℝ) : ℝ :=
  betaParam N p ^ (-(1 / (p - 1)))

/-- Definitional expansion of `cBetaParam`. -/
theorem cBetaParam_def (N : ℕ) (p : ℝ) :
    cBetaParam N p = betaParam N p ^ (-(1 / (p - 1))) := by
  rfl

/-- If `3 ≤ N` and `N / (N - 1) < p`, then `1 < p`. -/
theorem one_lt_p_of_div_lt {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : (N : ℝ) / ((N : ℝ) - 1) < p) :
    1 < p := by
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hdiv : 1 < (N : ℝ) / ((N : ℝ) - 1) := (one_lt_div hN_pos).mpr (by linarith)
  exact hdiv.trans hp

/-- If `3 ≤ N` and `N / (N - 1) < p`, then `1 < xiParam N p`. -/
theorem one_lt_xiParam {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : (N : ℝ) / ((N : ℝ) - 1) < p) :
    1 < xiParam N p := by
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hmul : (N : ℝ) < p * ((N : ℝ) - 1) := (div_lt_iff₀ hN_pos).mp hp
  rw [xiParam_def]
  linarith

/-- If `3 ≤ N` and `N / (N - 1) < p`, then `0 < xiParam N p - 1`. -/
theorem xiParam_sub_one_pos {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : (N : ℝ) / ((N : ℝ) - 1) < p) :
    0 < xiParam N p - 1 :=
  sub_pos.mpr (one_lt_xiParam hN hp)

/-- If `3 ≤ N` and `N / (N - 1) < p`, then `0 < betaParam N p`. -/
theorem betaParam_pos {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : (N : ℝ) / ((N : ℝ) - 1) < p) :
    0 < betaParam N p := by
  rw [betaParam_def]
  exact div_pos (sub_pos.mpr (one_lt_p_of_div_lt hN hp)) (xiParam_sub_one_pos hN hp)

/-- For `1 < p < 2`, the blow-up exponent `sigmaParam p` is strictly positive. -/
theorem sigmaParam_pos {p : ℝ} (hp_lo : 1 < p) (hp_hi : p < 2) :
    0 < sigmaParam p := by
  rw [sigmaParam_def]
  exact div_pos (sub_pos.mpr hp_hi) (sub_pos.mpr hp_lo)

/-- If `3 ≤ N` and `N / (N - 1) < p`, then `0 < cBetaParam N p`. -/
theorem cBetaParam_pos {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : (N : ℝ) / ((N : ℝ) - 1) < p) :
    0 < cBetaParam N p := by
  rw [cBetaParam_def]
  exact Real.rpow_pos_of_pos (betaParam_pos hN hp) _

/-- For `p ≠ 1`, `sigmaParam p + 1 = 1 / (p - 1)`. -/
theorem sigmaParam_add_one_eq {p : ℝ} (hp : p ≠ 1) :
    sigmaParam p + 1 = 1 / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [sigmaParam_def]
  field_simp [hp1]
  ring

/-- For `p ≠ 1`, `(sigmaParam p + 1) * (p - 1) = 1`. -/
theorem sigmaParam_add_one_mul_sub_one {p : ℝ} (hp : p ≠ 1) :
    (sigmaParam p + 1) * (p - 1) = 1 := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [sigmaParam_add_one_eq hp, one_div_mul_cancel hp1]

/-- For `p ≠ 1`, `(sigmaParam p + 1) * p = sigmaParam p + 2`. -/
theorem sigmaParam_add_one_mul_self {p : ℝ} (hp : p ≠ 1) :
    (sigmaParam p + 1) * p = sigmaParam p + 2 := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [sigmaParam_def]
  field_simp [hp1]
  ring

/-- If `3 ≤ N` and `N / (N - 1) < p`, then `(N : ℝ) - 2 - sigmaParam p = 1 / betaParam N p`. -/
theorem dim_sub_two_sub_sigmaParam {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp : (N : ℝ) / ((N : ℝ) - 1) < p) :
    (N : ℝ) - 2 - sigmaParam p = 1 / betaParam N p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr (one_lt_p_of_div_lt hN hp)).ne'
  have hxi1 : xiParam N p - 1 ≠ 0 := (xiParam_sub_one_pos hN hp).ne'
  rw [sigmaParam_def, betaParam_def]
  field_simp [hp1, hxi1]
  rw [xiParam_def]
  ring

/-- If `3 ≤ N` and `N / (N - 1) < p`, then `sigmaParam p + 2 - (N : ℝ) = -(1 / betaParam N p)`. -/
theorem sigmaParam_add_two_sub_dim {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp : (N : ℝ) / ((N : ℝ) - 1) < p) :
    sigmaParam p + 2 - (N : ℝ) = -(1 / betaParam N p) := by
  have h := dim_sub_two_sub_sigmaParam hN hp
  linarith

/-- If `3 ≤ N` and `N / (N - 1) < p`, then
`p * (xiParam N p - 1) / (p - 1) = p / betaParam N p`. -/
theorem mul_xiParam_sub_one_div_sub_one {N : ℕ} {p : ℝ} (hN : 3 ≤ N)
    (hp : (N : ℝ) / ((N : ℝ) - 1) < p) :
    p * (xiParam N p - 1) / (p - 1) = p / betaParam N p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr (one_lt_p_of_div_lt hN hp)).ne'
  have hxi1 : xiParam N p - 1 ≠ 0 := (xiParam_sub_one_pos hN hp).ne'
  rw [betaParam_def]
  field_simp [hp1, hxi1]

/-- For `p ≠ 1`, `((N : ℝ) - 1) * p - sigmaParam p - 2 = (xiParam N p - 1) * p / (p - 1)`. -/
theorem dim_sub_one_mul_p_sub_sigmaParam_sub_two {N : ℕ} {p : ℝ} (hp : p ≠ 1) :
    ((N : ℝ) - 1) * p - sigmaParam p - 2 = (xiParam N p - 1) * p / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [sigmaParam_def, xiParam_def]
  field_simp [hp1]
  ring

/-! ### Punctured Domains & Radial Model Definitions -/

/-- The punctured open ball `B_R \ {0}` of radius `R` centered at the origin in
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def puncturedBall (N : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball 0 R \ {0}

/-- Definitional expansion of `puncturedBall`. -/
theorem puncturedBall_def (N : ℕ) (R : ℝ) :
    puncturedBall N R = Metric.ball 0 R \ {0} := by
  rfl

/-- The punctured ball `puncturedBall N R` is an open set in `EuclideanSpace ℝ (Fin N)`. -/
theorem isOpen_puncturedBall (N : ℕ) (R : ℝ) :
    IsOpen (puncturedBall N R) :=
  Metric.isOpen_ball.sdiff isClosed_singleton

/-- A point belongs to `puncturedBall N R` if and only if its norm is strictly less than `R` and it
is nonzero. -/
@[simp, grind =]
theorem mem_puncturedBall_iff {N : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ puncturedBall N R ↔ ‖x‖ < R ∧ x ≠ 0 := by
  simp [puncturedBall]

/-- In dimension `1 ≤ N` and for radius `0 < R`, the punctured ball `puncturedBall N R` is
nonempty. -/
theorem puncturedBall_nonempty {N : ℕ} {R : ℝ} (hN : 1 ≤ N) (hR : 0 < R) :
    (puncturedBall N R).Nonempty := by
  let i₀ : Fin N := ⟨0, hN⟩
  let x : EuclideanSpace ℝ (Fin N) := (R / 2) • EuclideanSpace.single i₀ (1 : ℝ)
  have hx_norm : ‖x‖ = R / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  refine ⟨x, mem_puncturedBall_iff.mpr ⟨by linarith, ?_⟩⟩
  exact norm_ne_zero_iff.mp (by linarith)

/-- The punctured open ball `B_R \ {0}` bundled as an element of `TopologicalSpace.Opens`. -/
noncomputable def puncturedBallOpens (N : ℕ) (R : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨puncturedBall N R, isOpen_puncturedBall N R⟩

/-- Definitional expansion of `puncturedBallOpens`. -/
theorem puncturedBallOpens_def (N : ℕ) (R : ℝ) :
    puncturedBallOpens N R = ⟨puncturedBall N R, isOpen_puncturedBall N R⟩ := by
  rfl

/-- The underlying set of `puncturedBallOpens N R` is `puncturedBall N R`. -/
@[simp]
theorem coe_puncturedBallOpens (N : ℕ) (R : ℝ) :
    ((puncturedBallOpens N R : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))) :
      Set (EuclideanSpace ℝ (Fin N))) = puncturedBall N R := by
  rfl

/-- Membership in `puncturedBallOpens N R` is equivalent to `‖x‖ < R ∧ x ≠ 0`. -/
@[simp, grind =]
theorem mem_puncturedBallOpens_iff {N : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ puncturedBallOpens N R ↔ ‖x‖ < R ∧ x ≠ 0 :=
  mem_puncturedBall_iff

/-- The punctured closed ball `overline(B_R) \ {0}` of radius `R` centered at the origin in
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def puncturedClosedBall (N : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.closedBall 0 R \ {0}

/-- Definitional expansion of `puncturedClosedBall`. -/
theorem puncturedClosedBall_def (N : ℕ) (R : ℝ) :
    puncturedClosedBall N R = Metric.closedBall 0 R \ {0} := by
  rfl

/-- A point belongs to `puncturedClosedBall N R` if and only if `‖x‖ ≤ R` and `x ≠ 0`. -/
@[simp, grind =]
theorem mem_puncturedClosedBall_iff {N : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ puncturedClosedBall N R ↔ ‖x‖ ≤ R ∧ x ≠ 0 := by
  simp [puncturedClosedBall]

/-- The open punctured ball `puncturedBall N R` is contained in `puncturedClosedBall N R`. -/
theorem puncturedBall_subset_puncturedClosedBall (N : ℕ) (R : ℝ) :
    puncturedBall N R ⊆ puncturedClosedBall N R := by
  intro x hx
  rw [mem_puncturedBall_iff] at hx
  exact mem_puncturedClosedBall_iff.mpr ⟨hx.1.le, hx.2⟩

/-- For positive radius `0 < R`, the sphere `Metric.sphere 0 R` is contained in
`puncturedClosedBall N R`. -/
theorem sphere_subset_puncturedClosedBall {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Metric.sphere 0 R ⊆ puncturedClosedBall N R := by
  intro x hx
  have hx_norm : ‖x‖ = R := by simpa using hx
  refine mem_puncturedClosedBall_iff.mpr ⟨hx_norm.le, ?_⟩
  exact norm_ne_zero_iff.mp (by linarith)

/-- The extended-radius punctured open domain `Metric.eball 0 R \ {0}` in
`EuclideanSpace ℝ (Fin N)`, unifying finite punctured balls and `ℝ^N \ {0}` (`R = ⊤`). -/
noncomputable def puncturedDomain (N : ℕ) (R : ℝ≥0∞) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨Metric.eball 0 R \ {0}, Metric.isOpen_eball.sdiff isClosed_singleton⟩

/-- Definitional expansion of `puncturedDomain`. -/
theorem puncturedDomain_def (N : ℕ) (R : ℝ≥0∞) :
    puncturedDomain N R =
      ⟨Metric.eball 0 R \ {0}, Metric.isOpen_eball.sdiff isClosed_singleton⟩ := by
  rfl

/-- Membership in `puncturedDomain N R` is equivalent to `‖x‖ₑ < R ∧ x ≠ 0`. -/
@[simp, grind =]
theorem mem_puncturedDomain_iff {N : ℕ} {R : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ puncturedDomain N R ↔ ‖x‖ₑ < R ∧ x ≠ 0 := by
  simp [puncturedDomain]

/-- For `0 < R`, the extended punctured domain of radius `ENNReal.ofReal R` agrees with
`puncturedBallOpens N R`. -/
theorem puncturedDomain_ofReal {N : ℕ} {R : ℝ} (hR : 0 < R) :
    puncturedDomain N (ENNReal.ofReal R) = puncturedBallOpens N R := by
  ext x
  simp only [SetLike.mem_coe, mem_puncturedDomain_iff, mem_puncturedBallOpens_iff,
    ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR]

/-- At unit radius `R = 1`, `puncturedDomain N 1` agrees with `puncturedBallOpens N 1`. -/
@[simp]
theorem puncturedDomain_one (N : ℕ) :
    puncturedDomain N 1 = puncturedBallOpens N 1 := by
  simpa using puncturedDomain_ofReal (N := N) zero_lt_one

/-- The one-dimensional radial profile
`w_t(r) = ∫ y in r..1, ((t * y ^ ξ + β * y) ^ (1 / (p - 1)))⁻¹` for `ξ = xiParam N p` and
`β = betaParam N p`. -/
noncomputable def radialModelProfile (N : ℕ) (p t r : ℝ) : ℝ :=
  ∫ y in r..1, ((t * y ^ xiParam N p + betaParam N p * y) ^ (1 / (p - 1)))⁻¹

/-- Definitional expansion of `radialModelProfile`. -/
theorem radialModelProfile_def (N : ℕ) (p t r : ℝ) :
    radialModelProfile N p t r =
      ∫ y in r..1, ((t * y ^ xiParam N p + betaParam N p * y) ^ (1 / (p - 1)))⁻¹ := by
  rfl

/-- The radial profile `radialModelProfile N p t` vanishes at `r = 1`. -/
@[simp, grind =]
theorem radialModelProfile_one (N : ℕ) (p t : ℝ) :
    radialModelProfile N p t 1 = 0 := by
  simp [radialModelProfile]

/-- The radial singular model function `x ↦ radialModelProfile N p t ‖x‖` on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def radialModel (N : ℕ) (p t : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  radialModelProfile N p t ‖x‖

/-- Definitional expansion of `radialModel`. -/
theorem radialModel_def (N : ℕ) (p t : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialModel N p t x = radialModelProfile N p t ‖x‖ := by
  rfl

/-- The radial model function `radialModel N p t` vanishes on the unit sphere
`Metric.sphere 0 1`. -/
theorem radialModel_eq_zero_of_mem_sphere {N : ℕ} {p t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.sphere 0 1) :
    radialModel N p t x = 0 := by
  have hx1 : ‖x‖ = 1 := by simpa using hx
  rw [radialModel_def, hx1, radialModelProfile_one]

/-! ### Weak & Classical Elliptic PDE Predicates -/

/-- A function `u` is a `C¹` weak solution of `-Δ u = g` on an open set `Ω` in
`EuclideanSpace ℝ (Fin N)` if `u` is `C¹` on `Ω`, `g` is locally integrable on `Ω` with respect to
Lebesgue measure, and `∫ x, ⟪∇ η x, ∇ u x⟫_ℝ = ∫ x, η x * g x` for every test function
`η ∈ 𝓓(Ω, ℝ)`. -/
def solvesNegLaplacianOn {N : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)))
    (u g : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧ LocallyIntegrableOn g Ω volume ∧
    ∀ η : 𝓓(Ω, ℝ),
      ∫ x, ⟪∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) x, ∇ u x⟫_ℝ =
        ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g x

/-- Definitional characterization of `solvesNegLaplacianOn`. -/
theorem solvesNegLaplacianOn_def {N : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)))
    (u g : EuclideanSpace ℝ (Fin N) → ℝ) :
    solvesNegLaplacianOn Ω u g ↔
      ContDiffOn ℝ 1 u Ω ∧ LocallyIntegrableOn g Ω volume ∧
        ∀ η : 𝓓(Ω, ℝ),
          ∫ x, ⟪∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) x, ∇ u x⟫_ℝ =
            ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g x := by
  rfl

private lemma integral_neg_laplacian_mul_eq_integral_inner_gradient {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (η : 𝓓(Ω, ℝ)) :
    ∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u x =
      ∫ x, ⟪∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) x, ∇ u x⟫_ℝ := by
  have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hu
  have hlap := hw.integral_laplacian_smul_eq_neg_integral_inner η
  calc ∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u x
      = -∫ x, Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x • u x := by
        simp_rw [smul_eq_mul, neg_mul]
        exact integral_neg _
    _ = ∫ x, ⟪∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) x, ∇ u x⟫_ℝ := by
        rw [hlap, neg_neg]

/-- Under `ContDiffOn ℝ 1 u Ω` and `LocallyIntegrableOn g Ω volume`, `solvesNegLaplacianOn Ω u g`
is equivalent to the distributional identity `∫ x, -Δ η x * u x = ∫ x, η x * g x` against all test
functions `η ∈ 𝓓(Ω, ℝ)`. -/
theorem solvesNegLaplacianOn_iff_laplacian_test {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (hg : LocallyIntegrableOn g Ω volume) :
    solvesNegLaplacianOn Ω u g ↔
      ∀ η : 𝓓(Ω, ℝ),
        ∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u x =
          ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g x := by
  rw [solvesNegLaplacianOn_def]
  refine ⟨fun h η ↦ ?_, fun h ↦ ⟨hu, hg, fun η ↦ ?_⟩⟩
  · rw [integral_neg_laplacian_mul_eq_integral_inner_gradient hu η]
    exact h.2.2 η
  · rw [← integral_neg_laplacian_mul_eq_integral_inner_gradient hu η]
    exact h η

/-- For `u` of class `C²` on `Ω` and `g` continuous on `Ω`, `solvesNegLaplacianOn Ω u g` holds if
and only if `-Δ u x = g x` pointwise at every `x ∈ Ω`. -/
theorem solvesNegLaplacianOn_iff_classical {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hg : ContinuousOn g Ω) :
    solvesNegLaplacianOn Ω u g ↔ ∀ x ∈ Ω, -Δ u x = g x := by
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hg_loc : LocallyIntegrableOn g Ω volume := hg.locallyIntegrableOn Ω.isOpen.measurableSet
  rw [solvesNegLaplacianOn_iff_laplacian_test hu1 hg_loc]
  refine ⟨fun h x hx ↦ ?_, fun h η ↦ ?_⟩
  · have h_eqOn : Set.EqOn (Δ u) (-g) Ω :=
      hu.eqOn_laplacian_of_forall_integral_laplacian_smul_eq (μ := volume) hg.neg fun η ↦ by
        have hη := h η
        calc ∫ x, Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x • u x
            = -∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u x := by
              simp_rw [smul_eq_mul, neg_mul, integral_neg, neg_neg]
          _ = -∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g x := by rw [hη]
          _ = ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x • (-g) x := by
              simp_rw [Pi.neg_apply, smul_eq_mul, mul_neg, integral_neg]
    have hx_eq : Δ u x = -g x := h_eqOn hx
    linarith
  · have hgreen := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) η
    calc ∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u x
        = -∫ x, Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x • u x := by
          simp_rw [smul_eq_mul, neg_mul]
          exact integral_neg _
      _ = -∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x • Δ u x := by rw [hgreen]
      _ = ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * (-Δ u x) := by
          simp_rw [smul_eq_mul, mul_neg, integral_neg]
      _ = ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g x := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          beta_reduce
          by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))
          · rw [h x hx]
          · simp [η.zero_on_compl hx]

private lemma integrable_laplacian_testFunction_mul {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (η : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u x) volume := by
  have hu_loc : LocallyIntegrableOn u Ω volume :=
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have htsupp : tsupport (fun x ↦ -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x) ⊆ Ω := by
    change tsupport (-Δ (η : EuclideanSpace ℝ (Fin N) → ℝ)) ⊆ Ω
    rw [tsupport_neg]
    exact (TauCeti.tsupport_laplacian_subset _).trans η.tsupport_subset
  let ψ : 𝓓(Ω, ℝ) :=
    ⟨fun x ↦ -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x,
      (η.contDiff.laplacian (by simp)).neg,
      η.hasCompactSupport.laplacian.neg,
      htsupp⟩
  simpa [ψ, smul_eq_mul] using ψ.integrable_smul hu_loc

/-- The zero function solves `-Δ 0 = 0` weakly on any open domain `Ω`. -/
theorem solvesNegLaplacianOn_zero {N : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))) :
    solvesNegLaplacianOn Ω 0 0 := by
  refine ⟨contDiffOn_const, locallyIntegrableOn_zero, fun η ↦ ?_⟩
  have hgrad : ∇ (0 : EuclideanSpace ℝ (Fin N) → ℝ) = 0 := by
    ext x
    simp [gradient]
  simp [hgrad]

/-- Weak solutions of `-Δ u = g` on `Ω` are closed under addition. -/
theorem solvesNegLaplacianOn_add {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : solvesNegLaplacianOn Ω u₁ g₁) (h₂ : solvesNegLaplacianOn Ω u₂ g₂) :
    solvesNegLaplacianOn Ω (u₁ + u₂) (g₁ + g₂) := by
  have hu : ContDiffOn ℝ 1 (u₁ + u₂) Ω := h₁.1.add h₂.1
  have hg : LocallyIntegrableOn (g₁ + g₂) Ω volume := h₁.2.1.add h₂.2.1
  rw [solvesNegLaplacianOn_iff_laplacian_test hu hg]
  intro η
  have ht₁ := (solvesNegLaplacianOn_iff_laplacian_test h₁.1 h₁.2.1).mp h₁ η
  have ht₂ := (solvesNegLaplacianOn_iff_laplacian_test h₂.1 h₂.2.1).mp h₂ η
  have hi_u₁ := integrable_laplacian_testFunction_mul h₁.1 η
  have hi_u₂ := integrable_laplacian_testFunction_mul h₂.1 η
  have hi_g₁ : Integrable (fun x ↦ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g₁ x) volume := by
    simpa [smul_eq_mul] using η.integrable_smul h₁.2.1
  have hi_g₂ : Integrable (fun x ↦ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g₂ x) volume := by
    simpa [smul_eq_mul] using η.integrable_smul h₂.2.1
  simp only [Pi.add_apply, mul_add]
  rw [integral_add hi_u₁ hi_u₂, integral_add hi_g₁ hi_g₂, ht₁, ht₂]

/-- Weak solutions of `-Δ u = g` on `Ω` are closed under scalar multiplication. -/
theorem solvesNegLaplacianOn_smul {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} (c : ℝ)
    (h : solvesNegLaplacianOn Ω u g) :
    solvesNegLaplacianOn Ω (c • u) (c • g) := by
  have hu : ContDiffOn ℝ 1 (c • u) Ω := h.1.const_smul c
  have hg : LocallyIntegrableOn (c • g) Ω volume := h.2.1.smul c
  rw [solvesNegLaplacianOn_iff_laplacian_test hu hg]
  intro η
  have ht := (solvesNegLaplacianOn_iff_laplacian_test h.1 h.2.1).mp h η
  calc ∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * (c • u) x
      = c * ∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u x := by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
        exact integral_const_mul c _
    _ = c * ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g x := by rw [ht]
    _ = ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * (c • g) x := by
        rw [← integral_const_mul c]
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]

/-- Weak solutions of `-Δ u = g` on `Ω` are closed under negation. -/
theorem solvesNegLaplacianOn_neg {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : solvesNegLaplacianOn Ω u g) :
    solvesNegLaplacianOn Ω (-u) (-g) := by
  simpa only [neg_one_smul] using solvesNegLaplacianOn_smul (-1 : ℝ) h

/-- Weak solutions of `-Δ u = g` on `Ω` are closed under subtraction. -/
theorem solvesNegLaplacianOn_sub {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : solvesNegLaplacianOn Ω u₁ g₁) (h₂ : solvesNegLaplacianOn Ω u₂ g₂) :
    solvesNegLaplacianOn Ω (u₁ - u₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using solvesNegLaplacianOn_add h₁ (solvesNegLaplacianOn_neg h₂)

private lemma solvesNegLaplacianOn_of_eqOn {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : solvesNegLaplacianOn Ω u₁ g₁) (hu : Set.EqOn u₁ u₂ Ω) (hg : Set.EqOn g₁ g₂ Ω) :
    solvesNegLaplacianOn Ω u₂ g₂ := by
  have hu₂ : ContDiffOn ℝ 1 u₂ Ω := h.1.congr hu.symm
  have hg_ae : g₁ =ᵐ[volume.restrict Ω] g₂ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ hg hx
  have hg₂ : LocallyIntegrableOn g₂ Ω volume := h.2.1.congr hg_ae
  rw [solvesNegLaplacianOn_iff_laplacian_test hu₂ hg₂]
  intro η
  have ht := (solvesNegLaplacianOn_iff_laplacian_test h.1 h.2.1).mp h η
  calc ∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u₂ x
      = ∫ x, -Δ (η : EuclideanSpace ℝ (Fin N) → ℝ) x * u₁ x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        beta_reduce
        by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))
        · rw [hu hx]
        · have hx_supp : x ∉ tsupport (Δ (η : EuclideanSpace ℝ (Fin N) → ℝ)) := fun hmem ↦
            hx (η.tsupport_subset (TauCeti.tsupport_laplacian_subset _ hmem))
          simp [image_eq_zero_of_notMem_tsupport hx_supp]
    _ = ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g₁ x := ht
    _ = ∫ x, (η : EuclideanSpace ℝ (Fin N) → ℝ) x * g₂ x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        beta_reduce
        by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))
        · rw [hg hx]
        · simp [η.zero_on_compl hx]

/-- `solvesNegLaplacianOn Ω` depends only on the values of `u` and `g` on `Ω`. -/
theorem solvesNegLaplacianOn_congr {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : Set.EqOn u₁ u₂ Ω) (hg : Set.EqOn g₁ g₂ Ω) :
    solvesNegLaplacianOn Ω u₁ g₁ ↔ solvesNegLaplacianOn Ω u₂ g₂ :=
  ⟨fun h ↦ solvesNegLaplacianOn_of_eqOn h hu hg,
    fun h ↦ solvesNegLaplacianOn_of_eqOn h hu.symm hg.symm⟩

/-- Restricting a weak solution of `-Δ u = g` from `Ω` to a smaller open domain `Ω' ≤ Ω`
preserves the weak solution property. -/
theorem solvesNegLaplacianOn_mono {N : ℕ}
    {Ω' Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : solvesNegLaplacianOn Ω u g) (hΩ : Ω' ≤ Ω) :
    solvesNegLaplacianOn Ω' u g :=
  ⟨h.1.mono hΩ, h.2.1.mono_set hΩ, fun η ↦
    h.2.2 ⟨η, η.contDiff, η.hasCompactSupport, η.tsupport_subset.trans hΩ⟩⟩

/-- The radial drift term of the linearized scalar operator `L_t^κ` at extended parameter
`t ∈ ℝ≥0∞`, vanishing when `t = ⊤` and equal to
`(κ / (t.toReal * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) * (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2)`
otherwise. -/
noncomputable def ltDriftTerm (N : ℕ) (p : ℝ) (t : ℝ≥0∞) (κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if t = ⊤ then 0
  else (κ / (t.toReal * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) * (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2)

/-- Definitional expansion of `ltDriftTerm`. -/
theorem ltDriftTerm_def (N : ℕ) (p : ℝ) (t : ℝ≥0∞) (κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ltDriftTerm N p t κ φ x =
      if t = ⊤ then 0
      else (κ / (t.toReal * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
        (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2) := by
  rfl

/-- At `t = ⊤`, the drift term `ltDriftTerm N p ⊤ κ φ` vanishes identically. -/
@[simp, grind =]
theorem ltDriftTerm_top (N : ℕ) (p κ : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ltDriftTerm N p ⊤ κ φ x = 0 := by
  simp [ltDriftTerm]

/-- For a finite nonnegative parameter `0 ≤ t`, `ltDriftTerm N p (ENNReal.ofReal t) κ φ x`
evaluates to `(κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) * (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2)`. -/
theorem ltDriftTerm_ofReal {N : ℕ} {p t κ : ℝ} (ht : 0 ≤ t)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ltDriftTerm N p (ENNReal.ofReal t) κ φ x =
      (κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) * (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2) := by
  simp [ltDriftTerm, ENNReal.toReal_ofReal ht]

/-- Weak solution predicate for the scalar radial-drift equation `L_t^κ φ = f` on the extended
punctured domain `puncturedDomain N R` (`R, t ∈ ℝ≥0∞`). -/
def solvesLtOn (N : ℕ) (p : ℝ) (R t : ℝ≥0∞) (κ : ℝ)
    (φ f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  solvesNegLaplacianOn (puncturedDomain N R) φ (fun x ↦ f x - ltDriftTerm N p t κ φ x)

/-- Definitional characterization of `solvesLtOn`. -/
theorem solvesLtOn_def (N : ℕ) (p : ℝ) (R t : ℝ≥0∞) (κ : ℝ)
    (φ f : EuclideanSpace ℝ (Fin N) → ℝ) :
    solvesLtOn N p R t κ φ f ↔
      solvesNegLaplacianOn (puncturedDomain N R) φ (fun x ↦ f x - ltDriftTerm N p t κ φ x) := by
  rfl

/-- Weak solution predicate for the scalar radial-drift equation `L_t^κ φ = f` on the punctured
unit ball `puncturedBallOpens N 1` for real parameter `t`. -/
def solvesLt (N : ℕ) (p t κ : ℝ) (φ f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  solvesNegLaplacianOn (puncturedBallOpens N 1) φ
    (fun x ↦ f x - (κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
      (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2))

/-- Definitional characterization of `solvesLt`. -/
theorem solvesLt_def (N : ℕ) (p t κ : ℝ) (φ f : EuclideanSpace ℝ (Fin N) → ℝ) :
    solvesLt N p t κ φ f ↔
      solvesNegLaplacianOn (puncturedBallOpens N 1) φ
        (fun x ↦ f x - (κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) *
          (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2)) := by
  rfl

/-- For `0 ≤ t`, `solvesLtOn N p 1 (ENNReal.ofReal t) κ φ f` is equivalent to
`solvesLt N p t κ φ f`. -/
theorem solvesLtOn_one_ofReal_iff {N : ℕ} {p t κ : ℝ} (ht : 0 ≤ t)
    (φ f : EuclideanSpace ℝ (Fin N) → ℝ) :
    solvesLtOn N p 1 (ENNReal.ofReal t) κ φ f ↔ solvesLt N p t κ φ f := by
  simp only [solvesLtOn_def, puncturedDomain_one, ltDriftTerm_ofReal ht, solvesLt_def]

private lemma gradient_add_on_open {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : ContDiffOn ℝ 1 φ₁ Ω) (h₂ : ContDiffOn ℝ 1 φ₂ Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∇ (φ₁ + φ₂) x = ∇ φ₁ x + ∇ φ₂ x := by
  have hd₁ : DifferentiableAt ℝ φ₁ x :=
    (h₁.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hd₂ : DifferentiableAt ℝ φ₂ x :=
    (h₂.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  simp [gradient, fderiv_add hd₁ hd₂]

private lemma gradient_smul_on_open {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (c : ℝ) (h : ContDiffOn ℝ 1 φ Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∇ (c • φ) x = c • ∇ φ x := by
  have hd : DifferentiableAt ℝ φ x :=
    (h.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  simp [gradient, fderiv_const_smul hd]

/-- The zero function solves `L_t^κ 0 = 0` weakly on the punctured unit ball. -/
theorem solvesLt_zero (N : ℕ) (p t κ : ℝ) :
    solvesLt N p t κ 0 0 := by
  rw [solvesLt_def]
  refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) ?_).mp
    (solvesNegLaplacianOn_zero (puncturedBallOpens N 1))
  intro x _
  have hgrad : ∇ (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
    simp [gradient]
  simp [hgrad]

/-- Weak solutions of `L_t^κ φ = f` on the punctured unit ball are closed under addition. -/
theorem solvesLt_add {N : ℕ} {p t κ : ℝ} {φ₁ φ₂ f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : solvesLt N p t κ φ₁ f₁) (h₂ : solvesLt N p t κ φ₂ f₂) :
    solvesLt N p t κ (φ₁ + φ₂) (f₁ + f₂) := by
  rw [solvesLt_def] at h₁ h₂ ⊢
  refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) ?_).mp (solvesNegLaplacianOn_add h₁ h₂)
  intro x hx
  have hgrad := gradient_add_on_open h₁.1 h₂.1 (SetLike.mem_coe.mp hx)
  simp only [Pi.add_apply]
  rw [hgrad, inner_add_right]
  ring

/-- Weak solutions of `L_t^κ φ = f` on the punctured unit ball are closed under scalar
multiplication. -/
theorem solvesLt_smul {N : ℕ} {p t κ : ℝ} {φ f : EuclideanSpace ℝ (Fin N) → ℝ} (c : ℝ)
    (h : solvesLt N p t κ φ f) :
    solvesLt N p t κ (c • φ) (c • f) := by
  rw [solvesLt_def] at h ⊢
  refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) ?_).mp (solvesNegLaplacianOn_smul c h)
  intro x hx
  have hgrad := gradient_smul_on_open c h.1 (SetLike.mem_coe.mp hx)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hgrad, inner_smul_right]
  ring

/-- Weak solutions of `L_t^κ φ = f` on the punctured unit ball are closed under negation. -/
theorem solvesLt_neg {N : ℕ} {p t κ : ℝ} {φ f : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : solvesLt N p t κ φ f) :
    solvesLt N p t κ (-φ) (-f) := by
  simpa only [neg_one_smul] using solvesLt_smul (-1 : ℝ) h

/-- Weak solutions of `L_t^κ φ = f` on the punctured unit ball are closed under subtraction. -/
theorem solvesLt_sub {N : ℕ} {p t κ : ℝ} {φ₁ φ₂ f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : solvesLt N p t κ φ₁ f₁) (h₂ : solvesLt N p t κ φ₂ f₂) :
    solvesLt N p t κ (φ₁ - φ₂) (f₁ - f₂) :=
  by simpa only [sub_eq_add_neg] using solvesLt_add h₁ (solvesLt_neg h₂)

/-- Boundary-value weak solution predicate for the coupled linearized system around
`w_t = radialModel N p t` on the punctured unit ball, requiring `φ` and `ψ` to solve the coupled
weak elliptic equations on `B_1 \ {0}`, extend continuously to `overline(B_1) \ {0}`, and vanish on
the unit sphere `∂B_1`. -/
def solvesLinearSystem (N : ℕ) (p t : ℝ)
    (φ ψ f g : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  solvesNegLaplacianOn (puncturedBallOpens N 1) φ
    (fun x ↦ f x + p * ‖∇ (radialModel N p t) x‖ ^ (p - 2) *
      ⟪∇ (radialModel N p t) x, ∇ ψ x⟫_ℝ) ∧
  solvesNegLaplacianOn (puncturedBallOpens N 1) ψ
    (fun x ↦ g x + p * ‖∇ (radialModel N p t) x‖ ^ (p - 2) *
      ⟪∇ (radialModel N p t) x, ∇ φ x⟫_ℝ) ∧
  ContinuousOn φ (puncturedClosedBall N 1) ∧
  ContinuousOn ψ (puncturedClosedBall N 1) ∧
  (∀ x ∈ Metric.sphere 0 1, φ x = 0) ∧
  (∀ x ∈ Metric.sphere 0 1, ψ x = 0)

/-- Definitional characterization of `solvesLinearSystem`. -/
theorem solvesLinearSystem_def (N : ℕ) (p t : ℝ)
    (φ ψ f g : EuclideanSpace ℝ (Fin N) → ℝ) :
    solvesLinearSystem N p t φ ψ f g ↔
      solvesNegLaplacianOn (puncturedBallOpens N 1) φ
        (fun x ↦ f x + p * ‖∇ (radialModel N p t) x‖ ^ (p - 2) *
          ⟪∇ (radialModel N p t) x, ∇ ψ x⟫_ℝ) ∧
      solvesNegLaplacianOn (puncturedBallOpens N 1) ψ
        (fun x ↦ g x + p * ‖∇ (radialModel N p t) x‖ ^ (p - 2) *
          ⟪∇ (radialModel N p t) x, ∇ φ x⟫_ℝ) ∧
      ContinuousOn φ (puncturedClosedBall N 1) ∧
      ContinuousOn ψ (puncturedClosedBall N 1) ∧
      (∀ x ∈ Metric.sphere 0 1, φ x = 0) ∧
      (∀ x ∈ Metric.sphere 0 1, ψ x = 0) := by
  rfl

/-- Boundary-value weak solution predicate for the nonlinear singular elliptic system
`-Δ u = (1 + κ₁(x)) * ‖∇ v‖ ^ p`, `-Δ v = (1 + κ₂(x)) * ‖∇ u‖ ^ p` in `B_1 \ {0}` with
`u = v = 0` on `∂B_1` and continuity on `overline(B_1) \ {0}`. -/
def solvesMainSystem (N : ℕ) (p : ℝ)
    (κ₁ κ₂ u v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  solvesNegLaplacianOn (puncturedBallOpens N 1) u (fun x ↦ (1 + κ₁ x) * ‖∇ v x‖ ^ p) ∧
  solvesNegLaplacianOn (puncturedBallOpens N 1) v (fun x ↦ (1 + κ₂ x) * ‖∇ u x‖ ^ p) ∧
  ContinuousOn u (puncturedClosedBall N 1) ∧
  ContinuousOn v (puncturedClosedBall N 1) ∧
  (∀ x ∈ Metric.sphere 0 1, u x = 0) ∧
  (∀ x ∈ Metric.sphere 0 1, v x = 0)

/-- Definitional characterization of `solvesMainSystem`. -/
theorem solvesMainSystem_def (N : ℕ) (p : ℝ)
    (κ₁ κ₂ u v : EuclideanSpace ℝ (Fin N) → ℝ) :
    solvesMainSystem N p κ₁ κ₂ u v ↔
      solvesNegLaplacianOn (puncturedBallOpens N 1) u (fun x ↦ (1 + κ₁ x) * ‖∇ v x‖ ^ p) ∧
      solvesNegLaplacianOn (puncturedBallOpens N 1) v (fun x ↦ (1 + κ₂ x) * ‖∇ u x‖ ^ p) ∧
      ContinuousOn u (puncturedClosedBall N 1) ∧
      ContinuousOn v (puncturedClosedBall N 1) ∧
      (∀ x ∈ Metric.sphere 0 1, u x = 0) ∧
      (∀ x ∈ Metric.sphere 0 1, v x = 0) := by
  rfl

end Papers.arxiv_2503_09818
