module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2502_07318.HolographicMoments

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # High-Distance Asymptotic Expansions in the Holographic Regime

This module formalizes the small-aperture-ratio (`\varrho = L / D \to 0^+`) Taylor expansions
in the continuous-aperture holographic regime from `arXiv:2502.07318v1`, verified under
standard Lean axioms.

Starting from the interval integral representations of the dimensionless holographic moments
`D^k \chi_k` and `D^k \bar{\chi}_k` for elevation angles `\theta \in (-\pi/2, \pi/2)`, we
derive `O(\varrho^4)` (and sixth-order `O(\varrho^6)`) asymptotic expansions as `\varrho \to 0^+`
for:

- the inverse-distance and signed-offset moments `dimlessChi2`, `dimlessChi3`, `dimlessChi4`,
  `dimlessChi6`, and `dimlessChiBar` (`k = 2, 3, 5`);
- the repaired transverse curvature `dimlessGamma1` (`2 + (5 - \frac{16}{3}\cos^2\theta)\varrho^2
  + O(\varrho^4)`), together with counterexamples refuting the printed rational expression;
- the `2 \times 2` plane curvature matrix `dimlessPlaneMatrix` (`highDistPlaneMatrixApprox`,
  entrywise and in Euclidean operator norm);
- its extreme eigenvalues `maxEigenvalue` (`D^2 \gamma_2`) and `minEigenvalue` (`D^2 \gamma_3`),
  and the resulting high-distance beamfocusing feasibility inequality;
- the plane drift vector `dimlessDrift2` (`D \mathfrak{m}_2`) and ellipsoid level parameter
  `dimlessEllipsoidMu` (`\mu`);
- physical `D \to \infty` (`Filter.atTop`) corollaries at fixed aperture `L > 0` and `\lambda`.

## Main declarations

- `dimlessChi2_expansion`, `dimlessChi3_expansion`, `dimlessChi4_expansion`,
  `dimlessChi6_expansion`, `dimlessChiBar2_expansion`, `dimlessChiBar3_expansion`,
  `dimlessChiBar5_expansion`: `O(\varrho^4)` moment expansions as `\varrho \to 0^+` (with
  companion `*_order6` sixth-order expansions).
- `dimlessGamma1_expansion`, `not_tendsto_dimlessGamma1_paper_formula`,
  `not_isBigO_dimlessGamma1_paper_formula`: repaired `D^2 \gamma_1` expansion and erratum
  counterexamples at `\theta = \pi / 3`.
- `highDistPlaneMatrixApprox`, `dimlessPlaneMatrix_expansion`,
  `dimlessPlaneMatrix_opNorm_expansion`: `2 \times 2` plane curvature matrix approximation and
  entrywise / operator-norm `O(\varrho^4)` bounds.
- `highDistMaxEigenvalueApprox`, `highDistMinEigenvalueApprox`,
  `dimlessPlaneMaxEigenvalue_expansion`, `dimlessPlaneMinEigenvalue_expansion`,
  `highDist_feasibility_approx_iff`: asymptotic expansions of `D^2 \gamma_2` and `D^2 \gamma_3`
  and exact algebraic equivalence for the truncated feasibility condition.
- `highDistDrift2Approx`, `dimlessDrift2_expansion`, `highDistEllipsoidMuApprox`,
  `dimlessEllipsoidMu_expansion`: `O(\varrho^4)` expansions of `D \mathfrak{m}_2` and `\mu`.

## Source correspondence

- `arXiv:2502.07318v1`, Section III-B ("Approximation for high `D/L`"), Eqs. (24) and (25).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07318

open Asymptotics Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Private Asymptotic Calculus on `nhdsWithin 0 (Set.Ioi 0)` -/

private def IsOrder4 (f : ℝ → ℝ) (a₀ a₂ : ℝ) : Prop :=
  (fun ϱ ↦ f ϱ - (a₀ + a₂ * ϱ ^ 2)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4)

private def IsOrder6 (f : ℝ → ℝ) (a₀ a₂ a₄ : ℝ) : Prop :=
  (fun ϱ ↦ f ϱ - (a₀ + a₂ * ϱ ^ 2 + a₄ * ϱ ^ 4)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 6)

private lemma eventually_Ioc_nhdsWithin_zero {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ϱ ∈ Set.Ioc 0 δ := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hδ] with ϱ hlt hpos; exact ⟨hpos, hlt.le⟩

private lemma isBigO_pow6_pow4 :
    (fun ϱ : ℝ ↦ ϱ ^ 6) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ : ℝ ↦ ϱ ^ 4) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_Ioc_nhdsWithin_zero zero_lt_one] with ϱ ⟨h0, h1⟩
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg h0.le 6), Real.norm_of_nonneg (pow_nonneg h0.le 4)]
  exact pow_le_pow_of_le_one h0.le h1 (by decide)

private lemma IsOrder6.toOrder4 {f : ℝ → ℝ} {a₀ a₂ a₄ : ℝ} (hf : IsOrder6 f a₀ a₂ a₄) :
    IsOrder4 f a₀ a₂ :=
  ((hf.trans isBigO_pow6_pow4).add
    ((isBigO_refl (fun ϱ : ℝ ↦ ϱ ^ 4) _).const_mul_left a₄)).congr_left fun _ ↦ by ring

private lemma IsOrder6.congr_coeff {f : ℝ → ℝ} {a₀ a₂ a₄ b₀ b₂ b₄ : ℝ}
    (hf : IsOrder6 f a₀ a₂ a₄) (h₀ : a₀ = b₀) (h₂ : a₂ = b₂) (h₄ : a₄ = b₄) :
    IsOrder6 f b₀ b₂ b₄ := by subst h₀; subst h₂; subst h₄; exact hf

private lemma IsOrder4.congr_coeff {f : ℝ → ℝ} {a₀ a₂ b₀ b₂ : ℝ}
    (hf : IsOrder4 f a₀ a₂) (h₀ : a₀ = b₀) (h₂ : a₂ = b₂) :
    IsOrder4 f b₀ b₂ := by subst h₀; subst h₂; exact hf

private lemma IsOrder6.congr_fun {f g : ℝ → ℝ} {a₀ a₂ a₄ : ℝ}
    (hf : IsOrder6 f a₀ a₂ a₄) (hfg : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0), f ϱ = g ϱ) :
    IsOrder6 g a₀ a₂ a₄ := hf.congr' (hfg.mono fun _ h ↦ by dsimp only; rw [h]) EventuallyEq.rfl

private lemma IsOrder6.smul {f : ℝ → ℝ} {a₀ a₂ a₄ : ℝ} (c : ℝ) (hf : IsOrder6 f a₀ a₂ a₄) :
    IsOrder6 (fun ϱ ↦ c * f ϱ) (c * a₀) (c * a₂) (c * a₄) :=
  (hf.const_mul_left c).congr_left fun _ ↦ by ring

private lemma IsOrder4.smul {f : ℝ → ℝ} {a₀ a₂ : ℝ} (c : ℝ) (hf : IsOrder4 f a₀ a₂) :
    IsOrder4 (fun ϱ ↦ c * f ϱ) (c * a₀) (c * a₂) :=
  (hf.const_mul_left c).congr_left fun _ ↦ by ring

private lemma IsOrder4.add {f g : ℝ → ℝ} {a₀ a₂ b₀ b₂ : ℝ}
    (hf : IsOrder4 f a₀ a₂) (hg : IsOrder4 g b₀ b₂) :
    IsOrder4 (fun ϱ ↦ f ϱ + g ϱ) (a₀ + b₀) (a₂ + b₂) :=
  (IsBigO.add hf hg).congr_left fun _ ↦ by ring

private lemma IsOrder6.sub {f g : ℝ → ℝ} {a₀ a₂ a₄ b₀ b₂ b₄ : ℝ}
    (hf : IsOrder6 f a₀ a₂ a₄) (hg : IsOrder6 g b₀ b₂ b₄) :
    IsOrder6 (fun ϱ ↦ f ϱ - g ϱ) (a₀ - b₀) (a₂ - b₂) (a₄ - b₄) :=
  (IsBigO.sub hf hg).congr_left fun _ ↦ by ring

private lemma IsOrder4.sub {f g : ℝ → ℝ} {a₀ a₂ b₀ b₂ : ℝ}
    (hf : IsOrder4 f a₀ a₂) (hg : IsOrder4 g b₀ b₂) :
    IsOrder4 (fun ϱ ↦ f ϱ - g ϱ) (a₀ - b₀) (a₂ - b₂) :=
  (IsBigO.sub hf hg).congr_left fun _ ↦ by ring

private lemma isBigO_poly_mul {f g Pf Pg : ℝ → ℝ} {n : ℕ} {Bf Bg : ℝ}
    (hf : (fun ϱ ↦ f ϱ - Pf ϱ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ n))
    (hg : (fun ϱ ↦ g ϱ - Pg ϱ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ n))
    (hPf : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0), |Pf ϱ| ≤ Bf)
    (hPg : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0), |Pg ϱ| ≤ Bg) :
    (fun ϱ ↦ f ϱ * g ϱ - Pf ϱ * Pg ϱ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ n) := by
  obtain ⟨Cf, _, hCf⟩ := hf.exists_nonneg; obtain ⟨Cg, hCg0, hCg⟩ := hg.exists_nonneg
  rw [isBigOWith_iff] at hCf hCg
  refine IsBigO.of_bound (Bf * Cg + Bg * Cf + Cf * Cg) ?_
  filter_upwards [hCf, hCg, hPf, hPg, eventually_Ioc_nhdsWithin_zero zero_lt_one] with
    ϱ hrf hrg hpf hpg ⟨h0, h1⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg h0.le n)] at hrf hrg ⊢
  have hrg1 : |g ϱ - Pg ϱ| ≤ Cg := hrg.trans
    (by simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ h0.le h1) hCg0)
  have hid : f ϱ * g ϱ - Pf ϱ * Pg ϱ =
      Pf ϱ * (g ϱ - Pg ϱ) + Pg ϱ * (f ϱ - Pf ϱ) + (f ϱ - Pf ϱ) * (g ϱ - Pg ϱ) := by ring
  rw [hid]
  have htri : |Pf ϱ * (g ϱ - Pg ϱ) + Pg ϱ * (f ϱ - Pf ϱ) + (f ϱ - Pf ϱ) * (g ϱ - Pg ϱ)| ≤
      |Pf ϱ| * |g ϱ - Pg ϱ| + |Pg ϱ| * |f ϱ - Pf ϱ| + |f ϱ - Pf ϱ| * |g ϱ - Pg ϱ| := by
    simp only [← abs_mul]
    linarith [abs_add_le (Pf ϱ * (g ϱ - Pg ϱ) + Pg ϱ * (f ϱ - Pf ϱ)) ((f ϱ - Pf ϱ) * (g ϱ - Pg ϱ)),
      abs_add_le (Pf ϱ * (g ϱ - Pg ϱ)) (Pg ϱ * (f ϱ - Pf ϱ))]
  have hBf : 0 ≤ Bf := (abs_nonneg _).trans hpf; have hBg : 0 ≤ Bg := (abs_nonneg _).trans hpg
  calc _ ≤ |Pf ϱ| * |g ϱ - Pg ϱ| + |Pg ϱ| * |f ϱ - Pf ϱ| + |f ϱ - Pf ϱ| * |g ϱ - Pg ϱ| := htri
    _ ≤ Bf * (Cg * ϱ ^ n) + Bg * (Cf * ϱ ^ n) + (Cf * ϱ ^ n) * Cg := by gcongr
    _ = (Bf * Cg + Bg * Cf + Cf * Cg) * ϱ ^ n := by ring

private lemma abs_quad_le {a₀ a₂ ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) :
    |a₀ + a₂ * ϱ ^ 2| ≤ |a₀| + |a₂| := by
  have h2 : ϱ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  calc |a₀ + a₂ * ϱ ^ 2| ≤ |a₀| + |a₂ * ϱ ^ 2| := abs_add_le a₀ (a₂ * ϱ ^ 2)
    _ = |a₀| + |a₂| * ϱ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ϱ)]
    _ ≤ |a₀| + |a₂| * 1 := by gcongr
    _ = |a₀| + |a₂| := by ring

private lemma IsOrder4.mul {f g : ℝ → ℝ} {a₀ a₂ b₀ b₂ : ℝ}
    (hf : IsOrder4 f a₀ a₂) (hg : IsOrder4 g b₀ b₂) :
    IsOrder4 (fun ϱ ↦ f ϱ * g ϱ) (a₀ * b₀) (a₀ * b₂ + a₂ * b₀) := by
  have h1 := isBigO_poly_mul hf hg
    ((eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun _ ⟨h0, h1⟩ ↦ abs_quad_le h0.le h1)
    ((eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun _ ⟨h0, h1⟩ ↦ abs_quad_le h0.le h1)
  exact (h1.add ((isBigO_refl (fun ϱ : ℝ ↦ ϱ ^ 4) _).const_mul_left (a₂ * b₂))).congr_left
    fun _ ↦ by ring

private lemma IsOrder4.sq {f : ℝ → ℝ} {a₀ a₂ : ℝ} (hf : IsOrder4 f a₀ a₂) :
    IsOrder4 (fun ϱ ↦ f ϱ ^ 2) (a₀ ^ 2) (2 * a₀ * a₂) :=
  ((hf.mul hf).congr_coeff (b₀ := a₀ ^ 2) (b₂ := 2 * a₀ * a₂) (by ring) (by ring)).congr_left
    fun _ ↦ by ring

private lemma IsOrder6.mul {f g : ℝ → ℝ} {a₀ a₂ a₄ b₀ b₂ b₄ : ℝ}
    (hf : IsOrder6 f a₀ a₂ a₄) (hg : IsOrder6 g b₀ b₂ b₄) :
    IsOrder6 (fun ϱ ↦ f ϱ * g ϱ) (a₀ * b₀) (a₀ * b₂ + a₂ * b₀)
      (a₀ * b₄ + a₂ * b₂ + a₄ * b₀) := by
  have hbd : ∀ c₀ c₂ c₄ : ℝ, ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |c₀ + c₂ * ϱ ^ 2 + c₄ * ϱ ^ 4| ≤ |c₀| + |c₂| + |c₄| := fun c₀ c₂ c₄ ↦
    (eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun ϱ ⟨h0, h1⟩ ↦ by
      have h4 : ϱ ^ 4 ≤ 1 := pow_le_one₀ h0.le h1
      calc |c₀ + c₂ * ϱ ^ 2 + c₄ * ϱ ^ 4|
          ≤ |c₀ + c₂ * ϱ ^ 2| + |c₄ * ϱ ^ 4| := abs_add_le (c₀ + c₂ * ϱ ^ 2) (c₄ * ϱ ^ 4)
        _ = |c₀ + c₂ * ϱ ^ 2| + |c₄| * ϱ ^ 4 := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg h0.le 4)]
        _ ≤ (|c₀| + |c₂|) + |c₄| * 1 := add_le_add (abs_quad_le h0.le h1) (by gcongr)
        _ = |c₀| + |c₂| + |c₄| := by ring
  have h1 := isBigO_poly_mul hf hg (hbd a₀ a₂ a₄) (hbd b₀ b₂ b₄)
  have h2 : (fun ϱ : ℝ ↦ ((a₂ * b₄ + a₄ * b₂) + a₄ * b₄ * ϱ ^ 2) * ϱ ^ 6)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 6) := by
    refine IsBigO.of_bound (|a₂ * b₄ + a₄ * b₂| + |a₄ * b₄|) ?_
    filter_upwards [eventually_Ioc_nhdsWithin_zero zero_lt_one] with ϱ ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (pow_nonneg h0.le 6),
      abs_of_nonneg (pow_nonneg h0.le 6)]
    exact mul_le_mul_of_nonneg_right (abs_quad_le h0.le h1) (pow_nonneg h0.le 6)
  exact (h1.add h2).congr_left fun _ ↦ by ring

private lemma IsOrder6.sq {f : ℝ → ℝ} {a₀ a₂ a₄ : ℝ} (hf : IsOrder6 f a₀ a₂ a₄) :
    IsOrder6 (fun ϱ ↦ f ϱ ^ 2) (a₀ ^ 2) (2 * a₀ * a₂) (2 * a₀ * a₄ + a₂ ^ 2) :=
  ((hf.mul hf).congr_coeff (b₀ := a₀ ^ 2) (b₂ := 2 * a₀ * a₂) (b₄ := 2 * a₀ * a₄ + a₂ ^ 2)
    (by ring) (by ring) (by ring)).congr_left fun _ ↦ by ring

private lemma IsOrder6.div_sq_of_zero {f : ℝ → ℝ} {a₂ a₄ : ℝ} (hf : IsOrder6 f 0 a₂ a₄) :
    IsOrder4 (fun ϱ ↦ f ϱ / ϱ ^ 2) a₂ a₄ := by
  obtain ⟨c, _, hc⟩ := hf.exists_nonneg; rw [isBigOWith_iff] at hc
  refine IsBigO.of_bound c ?_
  filter_upwards [hc, eventually_Ioc_nhdsWithin_zero zero_lt_one] with ϱ hϱ ⟨h0, _⟩
  have h2 : 0 < ϱ ^ 2 := sq_pos_of_pos h0
  rw [show f ϱ / ϱ ^ 2 - (a₂ + a₄ * ϱ ^ 2) = (f ϱ - (0 + a₂ * ϱ ^ 2 + a₄ * ϱ ^ 4)) / ϱ ^ 2 by
      field_simp [h2.ne']; ring,
    Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg h0.le 4), abs_div, abs_of_pos h2,
    div_le_iff₀ h2]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg h0.le 6)] at hϱ
  linarith [show c * ϱ ^ 4 * ϱ ^ 2 = c * ϱ ^ 6 by ring]

private lemma tendsto_zero_of_isBigO_pow4 {r : ℝ → ℝ}
    (hr : r =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ : ℝ ↦ ϱ ^ 4)) :
    Tendsto r (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨c, _, hc⟩ := hr.exists_nonneg; rw [isBigOWith_iff] at hc
  have hbound : Tendsto (fun ϱ : ℝ ↦ c * ϱ ^ 4) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun ϱ : ℝ ↦ c * ϱ ^ 4) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hc, eventually_Ioc_nhdsWithin_zero zero_lt_one] with ϱ hϱ ⟨h0, _⟩
  simpa [Real.norm_of_nonneg (pow_nonneg h0.le 4)] using hϱ

private lemma IsOrder4.tendsto {f : ℝ → ℝ} {a₀ a₂ : ℝ} (hf : IsOrder4 f a₀ a₂) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds a₀) := by
  have hcont : Continuous (fun ϱ : ℝ ↦ a₀ + a₂ * ϱ ^ 2) := by fun_prop
  have hpoly : Tendsto (fun ϱ : ℝ ↦ a₀ + a₂ * ϱ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds a₀) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using hpoly.add (tendsto_zero_of_isBigO_pow4 hf)

private lemma isBigO_div_of_lower {num den : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hnum : num =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4))
    (hden : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ≤ |den ϱ|) :
    (fun ϱ ↦ num ϱ / den ϱ) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  obtain ⟨c, hc0, hc⟩ := hnum.exists_nonneg; rw [isBigOWith_iff] at hc
  refine IsBigO.of_bound (c / δ) ?_
  filter_upwards [hc, hden, eventually_Ioc_nhdsWithin_zero zero_lt_one] with ϱ hϱ hd ⟨h0, _⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg h0.le 4)] at hϱ ⊢
  rw [abs_div]
  calc |num ϱ| / |den ϱ| ≤ (c * ϱ ^ 4) / δ := div_le_div₀ (by positivity) hϱ hδ hd
    _ = (c / δ) * ϱ ^ 4 := by ring

private lemma IsOrder4.div_of_eq {f g : ℝ → ℝ} {a₀ a₂ b₀ b₂ q₀ q₂ : ℝ}
    (hf : IsOrder4 f a₀ a₂) (hg : IsOrder4 g b₀ b₂) (hb₀ : b₀ ≠ 0)
    (h₀ : a₀ = b₀ * q₀) (h₂ : a₂ = b₀ * q₂ + b₂ * q₀) :
    IsOrder4 (fun ϱ ↦ f ϱ / g ϱ) q₀ q₂ := by
  have hq : IsOrder4 (fun ϱ ↦ q₀ + q₂ * ϱ ^ 2) q₀ q₂ :=
    IsBigO.of_bound 0 (Eventually.of_forall fun _ ↦ by simp)
  have hnum :
      (fun ϱ ↦ f ϱ - g ϱ * (q₀ + q₂ * ϱ ^ 2)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) :=
    (hf.sub ((hg.mul hq).congr_coeff h₀.symm h₂.symm)).congr_left fun _ ↦ by ring
  have hge : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0), |b₀| / 2 ≤ |g ϱ| :=
    ((tendsto_order.mp hg.tendsto.abs).1 (|b₀| / 2) (half_lt_self (abs_pos.mpr hb₀))).mono
      fun _ h ↦ h.le
  refine (isBigO_div_of_lower (half_pos (abs_pos.mpr hb₀)) hnum hge).congr' ?_ EventuallyEq.rfl
  filter_upwards [hge] with ϱ hϱ
  have hne : g ϱ ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr hb₀)).trans_le hϱ)
  field_simp [hne]

private lemma IsOrder4.sqrt_of_eq {f : ℝ → ℝ} {a₀ a₂ q₀ q₂ : ℝ}
    (hf : IsOrder4 f a₀ a₂)
    (hf_nonneg : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ f ϱ)
    (hq₀ : 0 < q₀) (h₀ : a₀ = q₀ ^ 2) (h₂ : a₂ = 2 * q₀ * q₂) :
    IsOrder4 (fun ϱ ↦ Real.sqrt (f ϱ)) q₀ q₂ := by
  have hq : IsOrder4 (fun ϱ ↦ q₀ + q₂ * ϱ ^ 2) q₀ q₂ :=
    IsBigO.of_bound 0 (Eventually.of_forall fun _ ↦ by simp)
  have hdiff : (fun ϱ ↦ f ϱ - (q₀ + q₂ * ϱ ^ 2) ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) :=
    (hf.sub (hq.sq.congr_coeff h₀.symm h₂.symm)).congr_left fun _ ↦ by ring
  have hq_low : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0), q₀ / 2 ≤ q₀ + q₂ * ϱ ^ 2 :=
    ((tendsto_order.mp hq.tendsto).1 (q₀ / 2) (half_lt_self hq₀)).mono fun _ h ↦ h.le
  have hden : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      q₀ / 2 ≤ |Real.sqrt (f ϱ) + (q₀ + q₂ * ϱ ^ 2)| :=
    hq_low.mono fun ϱ h ↦ by
      have hp : q₀ / 2 ≤ Real.sqrt (f ϱ) + (q₀ + q₂ * ϱ ^ 2) := by
        linarith [Real.sqrt_nonneg (f ϱ)]
      rwa [abs_of_pos ((half_pos hq₀).trans_le hp)]
  refine (isBigO_div_of_lower (half_pos hq₀) hdiff hden).congr' ?_ EventuallyEq.rfl
  filter_upwards [hf_nonneg, hq_low] with ϱ hf0 hql
  have hpos : 0 < Real.sqrt (f ϱ) + (q₀ + q₂ * ϱ ^ 2) := by linarith [Real.sqrt_nonneg (f ϱ)]
  rw [div_eq_iff hpos.ne']; nlinarith [Real.sq_sqrt hf0]

/-! ### Integral Rescaling and Master Moment Expansion Lemmas -/

private lemma half_integral_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    (2 : ℝ)⁻¹ * (∫ t in (-1 : ℝ)..1,
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5) =
      c₀ + c₂ / 3 + c₄ / 5 := by
  let F : ℝ → ℝ := fun t ↦ c₀ * t + (c₁ / 2) * t ^ 2 + (c₂ / 3) * t ^ 3 +
    (c₃ / 4) * t ^ 4 + (c₄ / 5) * t ^ 5 + (c₅ / 6) * t ^ 6
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5) t := fun t _ ↦
    (((((((hasDerivAt_id t).const_mul c₀).add
      ((hasDerivAt_pow 2 t).const_mul (c₁ / 2))).add
      ((hasDerivAt_pow 3 t).const_mul (c₂ / 3))).add
      ((hasDerivAt_pow 4 t).const_mul (c₃ / 4))).add
      ((hasDerivAt_pow 5 t).const_mul (c₄ / 5))).add
      ((hasDerivAt_pow 6 t).const_mul (c₅ / 6))).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable (-1) 1)]
  dsimp [F]; ring

private lemma quad_offset_bound {s t ϱ : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hϱ0 : 0 ≤ ϱ) (hϱ : ϱ ≤ 1 / 12) :
    |-2 * s * (t * ϱ) + (t * ϱ) ^ 2| ≤ 3 * ϱ ∧ |-2 * s * (t * ϱ) + (t * ϱ) ^ 2| ≤ 1 / 4 := by
  have hst : |s| * |t| ≤ 1 := by nlinarith [abs_nonneg s, abs_nonneg t]
  have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have h1 : |-2 * s * (t * ϱ) + (t * ϱ) ^ 2| ≤ 3 * ϱ := by
    calc |-2 * s * (t * ϱ) + (t * ϱ) ^ 2|
        ≤ |-2 * s * (t * ϱ)| + |(t * ϱ) ^ 2| := abs_add_le _ _
      _ = 2 * (|s| * |t|) * ϱ + t ^ 2 * ϱ ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hϱ0, show |(-2 : ℝ)| = 2 by norm_num,
            abs_of_nonneg (sq_nonneg (t * ϱ)), mul_pow]; ring
      _ ≤ 2 * 1 * ϱ + 1 * (1 * ϱ) := by gcongr; nlinarith
      _ = 3 * ϱ := by ring
  exact ⟨h1, by linarith⟩

private lemma poly5_quad_split (a₀ a₁ a₂ a₃ a₄ a₅ s t ϱ : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) :
    let x := -2 * s * (t * ϱ) + (t * ϱ) ^ 2
    let Q := a₀ + (-2 * a₁ * s * ϱ) * t + ((a₁ + 4 * a₂ * s ^ 2) * ϱ ^ 2) * t ^ 2 +
      ((-4 * a₂ * s - 8 * a₃ * s ^ 3) * ϱ ^ 3) * t ^ 3 +
      ((a₂ + 12 * a₃ * s ^ 2 + 16 * a₄ * s ^ 4) * ϱ ^ 4) * t ^ 4 +
      ((-6 * a₃ * s - 32 * a₄ * s ^ 3 - 32 * a₅ * s ^ 5) * ϱ ^ 5) * t ^ 5
    |(a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) - Q| ≤
      (|a₃| + 33 * |a₄| + 211 * |a₅|) * ϱ ^ 6 := by
  intro x Q; let z : ℝ := -2 * s * t; let w : ℝ := t ^ 2
  have hz : |z| ≤ 2 := by
    dsimp [z]; rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    nlinarith [abs_nonneg s, abs_nonneg t]
  have hw0 : 0 ≤ w := sq_nonneg t
  have hw1 : w ≤ 1 := by dsimp [w]; rw [← sq_abs t]; nlinarith [abs_nonneg t]
  let R₄ : ℝ := 6 * z ^ 2 * w ^ 2 + 4 * z * w ^ 3 * ϱ + w ^ 4 * ϱ ^ 2
  let R₅ : ℝ := 5 * z ^ 4 * w + 10 * z ^ 3 * w ^ 2 * ϱ + 10 * z ^ 2 * w ^ 3 * ϱ ^ 2 +
    5 * z * w ^ 4 * ϱ ^ 3 + w ^ 5 * ϱ ^ 4
  have hid : (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5) - Q =
      (a₃ * w ^ 3 + a₄ * R₄ + a₅ * R₅) * ϱ ^ 6 := by dsimp [x, Q, R₄, R₅, z, w]; ring
  have hterm : ∀ (c : ℝ) (i j k : ℕ), 0 ≤ c → |c * z ^ i * w ^ j * ϱ ^ k| ≤ c * 2 ^ i := by
    intro c i j k hc
    have hzi : |z| ^ i ≤ 2 ^ i := pow_le_pow_left₀ (abs_nonneg z) hz i
    have hwj : |w| ^ j ≤ 1 := by rw [abs_of_nonneg hw0]; exact pow_le_one₀ hw0 hw1
    have hϱk : |ϱ| ^ k ≤ 1 := by rw [abs_of_nonneg hϱ0]; exact pow_le_one₀ hϱ0 hϱ1
    calc |c * z ^ i * w ^ j * ϱ ^ k| = c * |z| ^ i * |w| ^ j * |ϱ| ^ k := by
          simp only [abs_mul, abs_of_nonneg hc, abs_pow]
      _ ≤ c * 2 ^ i * 1 * 1 := by gcongr
      _ = c * 2 ^ i := by ring
  have hR₃ : |w ^ 3| ≤ 1 := by simpa using hterm 1 0 3 0 zero_le_one
  have hR₄ : |R₄| ≤ 33 := by
    have t1 := hterm 6 2 2 0 (by norm_num); have t2 := hterm 4 1 3 1 (by norm_num)
    have t3 := hterm 1 0 4 2 zero_le_one
    simp only [pow_zero, pow_one, one_mul, mul_one] at t1 t2 t3
    dsimp [R₄]; linarith [abs_add_le (6 * z ^ 2 * w ^ 2 + 4 * z * w ^ 3 * ϱ) (w ^ 4 * ϱ ^ 2),
      abs_add_le (6 * z ^ 2 * w ^ 2) (4 * z * w ^ 3 * ϱ)]
  have hR₅ : |R₅| ≤ 211 := by
    have t1 := hterm 5 4 1 0 (by norm_num); have t2 := hterm 10 3 2 1 (by norm_num)
    have t3 := hterm 10 2 3 2 (by norm_num); have t4 := hterm 5 1 4 3 (by norm_num)
    have t5 := hterm 1 0 5 4 zero_le_one
    simp only [pow_zero, pow_one, one_mul, mul_one] at t1 t2 t3 t4 t5
    dsimp [R₅]
    linarith [abs_add_le (5 * z ^ 4 * w + 10 * z ^ 3 * w ^ 2 * ϱ +
        10 * z ^ 2 * w ^ 3 * ϱ ^ 2 + 5 * z * w ^ 4 * ϱ ^ 3) (w ^ 5 * ϱ ^ 4),
      abs_add_le (5 * z ^ 4 * w + 10 * z ^ 3 * w ^ 2 * ϱ + 10 * z ^ 2 * w ^ 3 * ϱ ^ 2)
        (5 * z * w ^ 4 * ϱ ^ 3),
      abs_add_le (5 * z ^ 4 * w + 10 * z ^ 3 * w ^ 2 * ϱ) (10 * z ^ 2 * w ^ 3 * ϱ ^ 2),
      abs_add_le (5 * z ^ 4 * w) (10 * z ^ 3 * w ^ 2 * ϱ)]
  rw [hid, abs_mul, abs_of_nonneg (pow_nonneg hϱ0 6)]
  have htri : |a₃ * w ^ 3 + a₄ * R₄ + a₅ * R₅| ≤ |a₃| * |w ^ 3| + |a₄| * |R₄| + |a₅| * |R₅| := by
    simp only [← abs_mul]
    linarith [abs_add_le (a₃ * w ^ 3 + a₄ * R₄) (a₅ * R₅), abs_add_le (a₃ * w ^ 3) (a₄ * R₄)]
  exact mul_le_mul_of_nonneg_right
    (htri.trans (by calc _ ≤ |a₃| * 1 + |a₄| * 33 + |a₅| * 211 := by gcongr
      _ = |a₃| + 33 * |a₄| + 211 * |a₅| := by ring)) (pow_nonneg hϱ0 6)

private lemma pointwise_g_sub_Q {g : ℝ → ℝ} {a₀ a₁ a₂ a₃ a₄ a₅ C s t ϱ : ℝ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hϱ0 : 0 ≤ ϱ) (hϱ12 : ϱ ≤ 1 / 12) (hC : 0 ≤ C)
    (hg_taylor : ∀ x, |x| ≤ 1 / 4 →
      |g x - (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5)| ≤ C * x ^ 6) :
    let x := -2 * s * (t * ϱ) + (t * ϱ) ^ 2
    let Q := a₀ + (-2 * a₁ * s * ϱ) * t + ((a₁ + 4 * a₂ * s ^ 2) * ϱ ^ 2) * t ^ 2 +
      ((-4 * a₂ * s - 8 * a₃ * s ^ 3) * ϱ ^ 3) * t ^ 3 +
      ((a₂ + 12 * a₃ * s ^ 2 + 16 * a₄ * s ^ 4) * ϱ ^ 4) * t ^ 4 +
      ((-6 * a₃ * s - 32 * a₄ * s ^ 3 - 32 * a₅ * s ^ 5) * ϱ ^ 5) * t ^ 5
    |g x - Q| ≤ (729 * C + (|a₃| + 33 * |a₄| + 211 * |a₅|)) * ϱ ^ 6 := by
  intro x Q; obtain ⟨hx3, hx4⟩ := quad_offset_bound hs ht hϱ0 hϱ12
  let P := a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5
  have hx6 : x ^ 6 ≤ (3 * ϱ) ^ 6 := by
    rw [show x ^ 6 = |x| ^ 6 by rw [Even.pow_abs (by decide)]]
    exact pow_le_pow_left₀ (abs_nonneg x) hx3 6
  have h1 : |g x - P| ≤ 729 * C * ϱ ^ 6 := by
    calc |g x - P| ≤ C * x ^ 6 := hg_taylor x hx4
      _ ≤ C * (3 * ϱ) ^ 6 := mul_le_mul_of_nonneg_left hx6 hC
      _ = 729 * C * ϱ ^ 6 := by ring
  have h2 := poly5_quad_split a₀ a₁ a₂ a₃ a₄ a₅ s t ϱ hs ht hϱ0 (by linarith)
  calc |g x - Q| = |(g x - P) + (P - Q)| := by ring_nf
    _ ≤ |g x - P| + |P - Q| := abs_add_le _ _
    _ ≤ 729 * C * ϱ ^ 6 + (|a₃| + 33 * |a₄| + 211 * |a₅|) * ϱ ^ 6 := add_le_add h1 h2
    _ = (729 * C + (|a₃| + 33 * |a₄| + 211 * |a₅|)) * ϱ ^ 6 := by ring

private lemma avg_integral_order6 {F : ℝ → ℝ → ℝ} {c₀ c₂ c₄ B : ℝ}
    (hstep : ∀ ϱ ∈ Set.Ioc (0 : ℝ) (1 / 12), ∃ Q : ℝ → ℝ,
      IntervalIntegrable (fun t ↦ F ϱ (t * ϱ)) MeasureTheory.volume (-1) 1 ∧
      IntervalIntegrable Q MeasureTheory.volume (-1) 1 ∧
      (2 : ℝ)⁻¹ * (∫ t in (-1 : ℝ)..1, Q t) = c₀ + c₂ * ϱ ^ 2 + c₄ * ϱ ^ 4 ∧
      ∀ t ∈ Set.uIoc (-1 : ℝ) 1, |F ϱ (t * ϱ) - Q t| ≤ B * ϱ ^ 6) :
    IsOrder6 (fun ϱ ↦ (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ, F ϱ y) c₀ c₂ c₄ := by
  refine IsBigO.of_bound B ?_
  filter_upwards [eventually_Ioc_nhdsWithin_zero (by norm_num : (0 : ℝ) < 1 / 12)] with ϱ hϱ
  obtain ⟨Q, hF, hQ, hQint, herr⟩ := hstep ϱ hϱ
  have hres : (2 * ϱ)⁻¹ * (∫ y in -ϱ..ϱ, F ϱ y) =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, F ϱ (t * ϱ) := by
    rw [intervalIntegral.integral_comp_mul_right (F ϱ) hϱ.1.ne']
    simp only [neg_one_mul, one_mul, smul_eq_mul]; ring
  rw [hres, ← hQint, ← mul_sub, ← intervalIntegral.integral_sub hF hQ, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.norm_of_nonneg (pow_nonneg hϱ.1.le 6), ← Real.norm_eq_abs]
  have hint : ‖∫ t in (-1 : ℝ)..1, F ϱ (t * ϱ) - Q t‖ ≤ B * ϱ ^ 6 * |(1 : ℝ) - -1| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact herr t ht
  rw [show |(1 : ℝ) - -1| = 2 by norm_num] at hint; linarith

private lemma moment_order6_pair {g : ℝ → ℝ} {a₀ a₁ a₂ a₃ a₄ a₅ C θ : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (-1 / 4 : ℝ) (1 / 4))) (hC : 0 ≤ C)
    (hg_taylor : ∀ x, |x| ≤ 1 / 4 →
      |g x - (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5)| ≤ C * x ^ 6) :
    let s := Real.sin θ
    IsOrder6 (fun ϱ ↦ (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ, g (-2 * s * y + y ^ 2))
      a₀ ((a₁ + 4 * a₂ * s ^ 2) / 3) ((a₂ + 12 * a₃ * s ^ 2 + 16 * a₄ * s ^ 4) / 5) ∧
    IsOrder6 (fun ϱ ↦ (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ, (y - s) * g (-2 * s * y + y ^ 2))
      (-s * a₀) (-s * ((3 * a₁ + 4 * a₂ * s ^ 2) / 3))
      (-s * ((5 * a₂ + 20 * a₃ * s ^ 2 + 16 * a₄ * s ^ 4) / 5)) := by
  intro s; have hs : |s| ≤ 1 := Real.abs_sin_le_one θ
  let B₀ : ℝ := 729 * C + (|a₃| + 33 * |a₄| + 211 * |a₅|)
  let B₁ : ℝ := 6 * |a₃| + 32 * |a₄| + 32 * |a₅|
  have hx_mem : ∀ {ϱ : ℝ}, 0 < ϱ → ϱ ≤ 1 / 12 → ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      -2 * s * (t * ϱ) + (t * ϱ) ^ 2 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := fun h0 h12 t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hbd := (quad_offset_bound hs (abs_le.mpr ht) h0.le h12).2
    exact ⟨by linarith [(abs_le.mp hbd).1], (abs_le.mp hbd).2⟩
  refine ⟨avg_integral_order6 (B := B₀) fun ϱ ⟨h0, h12⟩ ↦ ?_,
    avg_integral_order6 (B := 2 * B₀ + B₁) fun ϱ ⟨h0, h12⟩ ↦ ?_⟩
  · let Q : ℝ → ℝ := fun t ↦ a₀ + (-2 * a₁ * s * ϱ) * t + ((a₁ + 4 * a₂ * s ^ 2) * ϱ ^ 2) * t ^ 2 +
      ((-4 * a₂ * s - 8 * a₃ * s ^ 3) * ϱ ^ 3) * t ^ 3 +
      ((a₂ + 12 * a₃ * s ^ 2 + 16 * a₄ * s ^ 4) * ϱ ^ 4) * t ^ 4 +
      ((-6 * a₃ * s - 32 * a₄ * s ^ 3 - 32 * a₅ * s ^ 5) * ϱ ^ 5) * t ^ 5
    have hint_g : IntervalIntegrable (fun t : ℝ ↦ g (-2 * s * (t * ϱ) + (t * ϱ) ^ 2))
        MeasureTheory.volume (-1) 1 :=
      (hg_cont.comp (by fun_prop : Continuous _).continuousOn (hx_mem h0 h12)).intervalIntegrable
    refine ⟨Q, hint_g, (by dsimp [Q]; fun_prop : Continuous Q).intervalIntegrable (-1) 1,
      by dsimp [Q]; rw [half_integral_poly5]; ring, fun t ht ↦ ?_⟩
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    exact pointwise_g_sub_Q hs (abs_le.mpr ⟨ht.1.le, ht.2⟩) h0.le h12 hC hg_taylor
  · let Q : ℝ → ℝ := fun t ↦ a₀ + (-2 * a₁ * s * ϱ) * t + ((a₁ + 4 * a₂ * s ^ 2) * ϱ ^ 2) * t ^ 2 +
      ((-4 * a₂ * s - 8 * a₃ * s ^ 3) * ϱ ^ 3) * t ^ 3 +
      ((a₂ + 12 * a₃ * s ^ 2 + 16 * a₄ * s ^ 4) * ϱ ^ 4) * t ^ 4 +
      ((-6 * a₃ * s - 32 * a₄ * s ^ 3 - 32 * a₅ * s ^ 5) * ϱ ^ 5) * t ^ 5
    let Qodd : ℝ → ℝ := fun t ↦ (-s * a₀) + ((a₀ + 2 * a₁ * s ^ 2) * ϱ) * t +
      (-s * (3 * a₁ + 4 * a₂ * s ^ 2) * ϱ ^ 2) * t ^ 2 +
      ((a₁ + 8 * a₂ * s ^ 2 + 8 * a₃ * s ^ 4) * ϱ ^ 3) * t ^ 3 +
      (-s * (5 * a₂ + 20 * a₃ * s ^ 2 + 16 * a₄ * s ^ 4) * ϱ ^ 4) * t ^ 4 +
      ((a₂ + 18 * a₃ * s ^ 2 + 48 * a₄ * s ^ 4 + 32 * a₅ * s ^ 6) * ϱ ^ 5) * t ^ 5
    have hint_g : IntervalIntegrable
        (fun t : ℝ ↦ (t * ϱ - s) * g (-2 * s * (t * ϱ) + (t * ϱ) ^ 2))
        MeasureTheory.volume (-1) 1 :=
      ((by fun_prop : Continuous (fun t : ℝ ↦ t * ϱ - s)).continuousOn.mul
        (hg_cont.comp (by fun_prop : Continuous _).continuousOn (hx_mem h0 h12))).intervalIntegrable
    refine ⟨Qodd, hint_g, (by dsimp [Qodd]; fun_prop : Continuous Qodd).intervalIntegrable (-1) 1,
      by dsimp [Qodd]; rw [half_integral_poly5]; ring, fun t ht ↦ ?_⟩
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hgQ := pointwise_g_sub_Q hs ht_abs h0.le h12 hC hg_taylor
    have hts : |t * ϱ - s| ≤ 2 := by
      calc |t * ϱ - s| ≤ |t| * ϱ + |s| := by
            simpa [abs_mul, abs_of_nonneg h0.le] using abs_sub (t * ϱ) s
        _ ≤ 1 * 1 + 1 := by gcongr; linarith
        _ = 2 := by norm_num
    have hQbound : |(t * ϱ - s) * Q t - Qodd t| ≤ B₁ * ϱ ^ 6 := by
      rw [show (t * ϱ - s) * Q t - Qodd t =
          ((-6 * a₃ * s - 32 * a₄ * s ^ 3 - 32 * a₅ * s ^ 5) * t ^ 6) * ϱ ^ 6 by
            dsimp [Q, Qodd]; ring, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0.le 6)]
      have ht6 : |t ^ 6| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht_abs
      have hs3 : |s ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs
      have hs5 : |s ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs
      have hcoeff : |-6 * a₃ * s - 32 * a₄ * s ^ 3 - 32 * a₅ * s ^ 5| ≤ B₁ := by
        have c1 : |-6 * a₃ * s| ≤ 6 * |a₃| := by
          rw [abs_mul, abs_mul, show |(-6 : ℝ)| = 6 by norm_num]; nlinarith [abs_nonneg a₃]
        have c2 : |-32 * a₄ * s ^ 3| ≤ 32 * |a₄| := by
          rw [abs_mul, abs_mul, show |(-32 : ℝ)| = 32 by norm_num]; nlinarith [abs_nonneg a₄]
        have c3 : |-32 * a₅ * s ^ 5| ≤ 32 * |a₅| := by
          rw [abs_mul, abs_mul, show |(-32 : ℝ)| = 32 by norm_num]; nlinarith [abs_nonneg a₅]
        rw [show -6 * a₃ * s - 32 * a₄ * s ^ 3 - 32 * a₅ * s ^ 5 =
            (-6 * a₃ * s) + (-32 * a₄ * s ^ 3) + (-32 * a₅ * s ^ 5) by ring]
        dsimp [B₁]
        linarith [abs_add_le ((-6 * a₃ * s) + (-32 * a₄ * s ^ 3)) (-32 * a₅ * s ^ 5),
          abs_add_le (-6 * a₃ * s) (-32 * a₄ * s ^ 3)]
      have hprod := mul_le_mul hcoeff ht6 (abs_nonneg _) (by dsimp [B₁]; positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0.le 6)
    calc |(t * ϱ - s) * g (-2 * s * (t * ϱ) + (t * ϱ) ^ 2) - Qodd t|
        = |(t * ϱ - s) * (g (-2 * s * (t * ϱ) + (t * ϱ) ^ 2) - Q t) +
            ((t * ϱ - s) * Q t - Qodd t)| := by ring_nf
      _ ≤ |t * ϱ - s| * |g (-2 * s * (t * ϱ) + (t * ϱ) ^ 2) - Q t| +
            |(t * ϱ - s) * Q t - Qodd t| := by
          simpa [abs_mul] using abs_add_le ((t * ϱ - s) *
            (g (-2 * s * (t * ϱ) + (t * ϱ) ^ 2) - Q t)) ((t * ϱ - s) * Q t - Qodd t)
      _ ≤ 2 * (B₀ * ϱ ^ 6) + B₁ * ϱ ^ 6 := add_le_add
            (mul_le_mul hts hgQ (abs_nonneg _) (by norm_num)) hQbound
      _ = (2 * B₀ + B₁) * ϱ ^ 6 := by ring

/-! ### Elementary 6th-Order Scalar Bounds for `(1 + x)^{-α}` on `[-1/4, 1/4]` -/

private lemma scalar_inv1_bound (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |(1 + x)⁻¹ - (1 + (-1) * x + 1 * x ^ 2 + (-1) * x ^ 3 + 1 * x ^ 4 + (-1) * x ^ 5)| ≤
      2 * x ^ 6 := by
  have h1x : 3 / 4 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hpos : 0 < 1 + x := by linarith
  have hx6 : 0 ≤ x ^ 6 := by positivity
  rw [show (1 + x)⁻¹ - (1 + (-1) * x + 1 * x ^ 2 + (-1) * x ^ 3 + 1 * x ^ 4 + (-1) * x ^ 5) =
      x ^ 6 / (1 + x) by field_simp [hpos.ne']; ring,
    abs_div, abs_of_nonneg hx6, abs_of_pos hpos, div_le_iff₀ hpos]; nlinarith

private lemma scalar_inv2_bound (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |((1 + x) ^ (-2 : ℤ)) -
      (1 + (-2) * x + 3 * x ^ 2 + (-4) * x ^ 3 + 5 * x ^ 4 + (-6) * x ^ 5)| ≤ 20 * x ^ 6 := by
  have h1x : 3 / 4 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hpos : 0 < 1 + x := by linarith
  have hnum : |7 + 6 * x| ≤ 9 := abs_le.mpr ⟨by linarith [(abs_le.mp hx).1],
    by linarith [(abs_le.mp hx).2]⟩
  have hden : 9 / 16 ≤ (1 + x) ^ 2 := by nlinarith
  have hx6 : 0 ≤ x ^ 6 := by positivity
  rw [show (1 + x) ^ (-2 : ℤ) -
        (1 + (-2) * x + 3 * x ^ 2 + (-4) * x ^ 3 + 5 * x ^ 4 + (-6) * x ^ 5) =
      (7 + 6 * x) * x ^ 6 / (1 + x) ^ 2 by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
        field_simp [hpos.ne']; ring,
    abs_div, abs_mul, abs_of_nonneg hx6, abs_of_pos (sq_pos_of_pos hpos),
    div_le_iff₀ (sq_pos_of_pos hpos)]; nlinarith

private lemma scalar_inv3_bound (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |((1 + x) ^ (-3 : ℤ)) -
      (1 + (-3) * x + 6 * x ^ 2 + (-10) * x ^ 3 + 15 * x ^ 4 + (-21) * x ^ 5)| ≤
      120 * x ^ 6 := by
  have h1x : 3 / 4 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hpos : 0 < 1 + x := by linarith
  have hx2 : x ^ 2 ≤ 1 / 16 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
  have hnum : |28 + 48 * x + 21 * x ^ 2| ≤ 45 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hx).1, sq_nonneg x], by linarith [(abs_le.mp hx).2]⟩
  have hden : 27 / 64 ≤ (1 + x) ^ 3 := by nlinarith
  have hx6 : 0 ≤ x ^ 6 := by positivity
  rw [show (1 + x) ^ (-3 : ℤ) -
        (1 + (-3) * x + 6 * x ^ 2 + (-10) * x ^ 3 + 15 * x ^ 4 + (-21) * x ^ 5) =
      (28 + 48 * x + 21 * x ^ 2) * x ^ 6 / (1 + x) ^ 3 by
        rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
        field_simp [hpos.ne']; ring,
    abs_div, abs_mul, abs_of_nonneg hx6, abs_of_pos (pow_pos hpos 3),
    div_le_iff₀ (pow_pos hpos 3)]; nlinarith

private lemma scalar_rpow_neg32_bound (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |((1 + x) ^ (-(3 / 2 : ℝ))) -
      (1 + (-(3 / 2 : ℝ)) * x + (15 / 8 : ℝ) * x ^ 2 + (-(35 / 16 : ℝ)) * x ^ 3 +
        (315 / 128 : ℝ) * x ^ 4 + (-(693 / 256 : ℝ)) * x ^ 5)| ≤ 25 * x ^ 6 := by
  have h1x : 3 / 4 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have h1x_pos : 0 < 1 + x := by linarith
  let P : ℝ := 1 + (-(3 / 2 : ℝ)) * x + (15 / 8 : ℝ) * x ^ 2 + (-(35 / 16 : ℝ)) * x ^ 3 +
    (315 / 128 : ℝ) * x ^ 4 + (-(693 / 256 : ℝ)) * x ^ 5
  have hterm : ∀ {a : ℝ} {k : ℕ} {B : ℝ}, |a| * (1 / 4 : ℝ) ^ k ≤ B → |a * x ^ k| ≤ B := by
    intro a k B hB; rw [abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx k) (abs_nonneg a)).trans hB
  have hP_pos : 1 / 2 ≤ P := by
    have h3 : |1 * x ^ 3| ≤ 1 / 64 := hterm (by norm_num)
    have h5 : |1 * x ^ 5| ≤ 1 / 1024 := hterm (by norm_num)
    simp only [one_mul] at h3 h5
    have h2 : 0 ≤ x ^ 2 := sq_nonneg x; have h4 : 0 ≤ x ^ 4 := by positivity
    dsimp [P]; linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, (abs_le.mp h3).2, (abs_le.mp h5).2]
  have hsq_rpow : ((1 + x) ^ (-(3 / 2 : ℝ))) ^ 2 = ((1 + x) ^ 3)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul h1x_pos.le,
      show -(3 / 2 : ℝ) * 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1x_pos.le,
      Real.rpow_natCast]
  let Q : ℝ := -(3003 / 512 : ℝ) + (-(1287 / 512 : ℝ)) * x + (9009 / 16384 : ℝ) * x ^ 2 +
    (-(1001 / 4096 : ℝ)) * x ^ 3 + (9009 / 65536 : ℝ) * x ^ 4 + (-(5733 / 65536 : ℝ)) * x ^ 5 +
    (567567 / 65536 : ℝ) * x ^ 6 + (480249 / 65536 : ℝ) * x ^ 7
  have hQ_bound : |Q| ≤ 10 := by
    have b1 : |(-(1287 / 512 : ℝ)) * x| ≤ 1 := by
      simpa [pow_one] using hterm (a := -(1287 / 512 : ℝ)) (k := 1) (B := 1) (by norm_num)
    have b2 : |(9009 / 16384 : ℝ) * x ^ 2| ≤ 1 / 2 := hterm (by norm_num)
    have b3 : |(-(1001 / 4096 : ℝ)) * x ^ 3| ≤ 1 / 2 := hterm (by norm_num)
    have b4 : |(9009 / 65536 : ℝ) * x ^ 4| ≤ 1 / 2 := hterm (by norm_num)
    have b5 : |(-(5733 / 65536 : ℝ)) * x ^ 5| ≤ 1 / 2 := hterm (by norm_num)
    have b6 : |(567567 / 65536 : ℝ) * x ^ 6| ≤ 1 / 10 := hterm (by norm_num)
    have b7 : |(480249 / 65536 : ℝ) * x ^ 7| ≤ 1 / 10 := hterm (by norm_num)
    rw [abs_le]; dsimp [Q]
    constructor <;>
      linarith [(abs_le.mp b1).1, (abs_le.mp b1).2, (abs_le.mp b2).1, (abs_le.mp b2).2,
        (abs_le.mp b3).1, (abs_le.mp b3).2, (abs_le.mp b4).1, (abs_le.mp b4).2,
        (abs_le.mp b5).1, (abs_le.mp b5).2, (abs_le.mp b6).1, (abs_le.mp b6).2,
        (abs_le.mp b7).1, (abs_le.mp b7).2]
  have hrpos : 0 < (1 + x) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos h1x_pos _
  have hsum_ge : (1 : ℝ) ≤ (1 + x) ^ (-(3 / 2 : ℝ)) + P := by
    have h1x_le : 1 + x ≤ 5 / 4 := by linarith [(abs_le.mp hx).2]
    have hcub : (1 + x) ^ 3 ≤ 125 / 64 :=
      (pow_le_pow_left₀ h1x_pos.le h1x_le 3).trans_eq (by norm_num)
    have hinv : (64 / 125 : ℝ) ≤ ((1 + x) ^ 3)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (pow_pos h1x_pos 3)]; linarith
    nlinarith
  have hcub_ge : (27 / 64 : ℝ) ≤ (1 + x) ^ 3 :=
    (by norm_num : (27 / 64 : ℝ) = (3 / 4 : ℝ) ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) h1x 3)
  have hden_ge : (27 / 64 : ℝ) ≤ (1 + x) ^ 3 * ((1 + x) ^ (-(3 / 2 : ℝ)) + P) :=
    (by ring : (27 / 64 : ℝ) = 27 / 64 * 1).trans_le
      (mul_le_mul hcub_ge hsum_ge zero_le_one (pow_nonneg h1x_pos.le 3))
  have hden_pos : 0 < (1 + x) ^ 3 * ((1 + x) ^ (-(3 / 2 : ℝ)) + P) :=
    lt_of_lt_of_le (by norm_num) hden_ge
  have hdiff_id : (1 + x) ^ (-(3 / 2 : ℝ)) - P =
      (-Q * x ^ 6) / ((1 + x) ^ 3 * ((1 + x) ^ (-(3 / 2 : ℝ)) + P)) := by
    rw [eq_div_iff hden_pos.ne']
    calc ((1 + x) ^ (-(3 / 2 : ℝ)) - P) * ((1 + x) ^ 3 * ((1 + x) ^ (-(3 / 2 : ℝ)) + P))
        = (1 + x) ^ 3 * (((1 + x) ^ (-(3 / 2 : ℝ))) ^ 2 - P ^ 2) := by ring
      _ = (1 + x) ^ 3 * ((1 + x) ^ 3)⁻¹ - (1 + x) ^ 3 * P ^ 2 := by rw [hsq_rpow]; ring
      _ = 1 - (1 + x) ^ 3 * P ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 3 h1x_pos.ne')]
      _ = -Q * x ^ 6 := by dsimp [P, Q]; ring
  have hx6 : 0 ≤ x ^ 6 := by positivity
  change |(1 + x) ^ (-(3 / 2 : ℝ)) - P| ≤ 25 * x ^ 6
  rw [hdiff_id, abs_div, abs_mul, abs_neg, abs_of_nonneg hx6, abs_of_pos hden_pos,
    div_le_iff₀ hden_pos]
  calc |Q| * x ^ 6 ≤ 10 * x ^ 6 := mul_le_mul_of_nonneg_right hQ_bound hx6
    _ ≤ (25 * (27 / 64)) * x ^ 6 := mul_le_mul_of_nonneg_right (by norm_num) hx6
    _ ≤ (25 * ((1 + x) ^ 3 * ((1 + x) ^ (-(3 / 2 : ℝ)) + P))) * x ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ge (by norm_num)) hx6
    _ = 25 * x ^ 6 * ((1 + x) ^ 3 * ((1 + x) ^ (-(3 / 2 : ℝ)) + P)) := by ring

/-! ### Integral Bridge and Moment Expansions as `\varrho \to 0^+` -/

private lemma quad_trig_id (y θ : ℝ) :
    (y - Real.sin θ) ^ 2 + Real.cos θ ^ 2 = 1 + (-2 * Real.sin θ * y + y ^ 2) := by
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma dimlessChi_integral_bridges {ϱ θ : ℝ} (hϱ : 0 < ϱ) (hc : Real.cos θ ≠ 0) :
    dimlessChi2 ϱ θ = (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ, (1 + (-2 * Real.sin θ * y + y ^ 2))⁻¹ ∧
    dimlessChi3 ϱ θ =
      (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ, (1 + (-2 * Real.sin θ * y + y ^ 2)) ^ (-(3 / 2 : ℝ)) ∧
    dimlessChi4 ϱ θ = (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ, (1 + (-2 * Real.sin θ * y + y ^ 2)) ^ (-2 : ℤ) ∧
    dimlessChi6 ϱ θ =
      (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ, (1 + (-2 * Real.sin θ * y + y ^ 2)) ^ (-3 : ℤ) := by
  have h1 : (ϱ - Real.sin θ) ^ 2 + Real.cos θ ^ 2 = ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1 := by
    linear_combination Real.sin_sq_add_cos_sq θ
  have h2 : (ϱ + Real.sin θ) ^ 2 + Real.cos θ ^ 2 = ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1 := by
    linear_combination Real.sin_sq_add_cos_sq θ
  have h4b : dimlessChi4 ϱ θ = holoInvDist4 ϱ (Real.sin θ) (Real.cos θ) := by
    rw [dimlessChi4_def, holoInvDist4_def, h1, h2]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change holoInvDist2 ϱ (Real.sin θ) (Real.cos θ) = _
    rw [holoInvDist2_eq_integral ϱ (Real.sin θ) (Real.cos θ) hϱ hc]
    congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by rw [quad_trig_id]
  · have h3b : dimlessChi3 ϱ θ = holoInvDist3 ϱ (Real.sin θ) (Real.cos θ) := by
      rw [dimlessChi3_def, holoInvDist3_def, h1, show Real.sin θ + ϱ = ϱ + Real.sin θ by ring, h2]
    rw [h3b, holoInvDist3_eq_integral ϱ (Real.sin θ) (Real.cos θ) hϱ hc]
    congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by rw [quad_trig_id]
  · rw [h4b, holoInvDist4_eq_integral ϱ (Real.sin θ) (Real.cos θ) hϱ hc]
    congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by rw [quad_trig_id]
  · have h6b : dimlessChi6 ϱ θ = holoInvDist6 ϱ (Real.sin θ) (Real.cos θ) := by
      rw [dimlessChi6_def, holoInvDist6_def, h1, h2, h4b]; rfl
    rw [h6b, holoInvDist6_eq_integral ϱ (Real.sin θ) (Real.cos θ) hϱ hc]
    congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by rw [quad_trig_id]

private lemma dimlessChiBar_eq_integral {ϱ θ : ℝ} {k : ℕ} (hϱ : 0 < ϱ) (hc : Real.cos θ ≠ 0)
    (hk : 2 ≤ k) :
    dimlessChiBar ϱ θ k =
      (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ,
        (y - Real.sin θ) * (1 + (-2 * Real.sin θ * y + y ^ 2)) ^ (-(((k : ℝ) + 1) / 2)) := by
  have hbridge : dimlessChiBar ϱ θ k = holoSignedOffset ϱ (Real.sin θ) (Real.cos θ) k := by
    rw [dimlessChiBar_def, holoSignedOffset_def,
      show (ϱ - Real.sin θ) ^ 2 + Real.cos θ ^ 2 = ϱ ^ 2 - 2 * ϱ * Real.sin θ + 1 by
        linear_combination Real.sin_sq_add_cos_sq θ,
      show (ϱ + Real.sin θ) ^ 2 + Real.cos θ ^ 2 = ϱ ^ 2 + 2 * ϱ * Real.sin θ + 1 by
        linear_combination Real.sin_sq_add_cos_sq θ]
  rw [hbridge, holoSignedOffset_eq_integral ϱ (Real.sin θ) (Real.cos θ) k hϱ hc hk]
  congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by rw [quad_trig_id]

private lemma contOn_one_add_zpow (n : ℤ) :
    ContinuousOn (fun x : ℝ ↦ (1 + x) ^ n) (Set.Icc (-1 / 4 : ℝ) (1 / 4)) :=
  (continuousOn_const.add continuousOn_id).zpow₀ n fun x hx ↦ Or.inl (by dsimp; linarith [hx.1])

private lemma contOn_one_add_rpow_neg32 :
    ContinuousOn (fun x : ℝ ↦ (1 + x) ^ (-(3 / 2 : ℝ))) (Set.Icc (-1 / 4 : ℝ) (1 / 4)) :=
  (continuousOn_const.add continuousOn_id).rpow continuousOn_const fun x hx ↦
    Or.inl (by dsimp; linarith [hx.1])

/-- Sixth-order expansion of `dimlessChi2` (`D^2 \chi_2`) as `\varrho \to 0^+` for
`\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChi2_order6 (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChi2 ϱ θ - (1 + (1 - 4 * Real.cos θ ^ 2 / 3) * ϱ ^ 2 +
      ((5 - 20 * Real.cos θ ^ 2 + 16 * Real.cos θ ^ 4) / 5) * ϱ ^ 4)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ϱ ↦ ϱ ^ 6) := by
  have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (Set.Icc (-1 / 4 : ℝ) (1 / 4)) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ by dsimp; linarith [hx.1]
  have hord := (moment_order6_pair (θ := θ) hcont (by norm_num) scalar_inv1_bound).1
  exact (hord.congr_fun ((eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun _ ⟨h0, _⟩ ↦
      (dimlessChi_integral_bridges h0 hc).1.symm)).congr_coeff rfl
    (by linear_combination (4 / 3 : ℝ) * Real.sin_sq_add_cos_sq θ)
    (by linear_combination (16 / 5 : ℝ) * (Real.sin θ ^ 2 - Real.cos θ ^ 2 + 1) *
      Real.sin_sq_add_cos_sq θ - (12 / 5 : ℝ) * Real.sin_sq_add_cos_sq θ)

/-- Fourth-order expansion of `dimlessChi2` (`D^2 \chi_2`) as `\varrho \to 0^+` for
`\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChi2_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChi2 ϱ θ - (1 + (1 - 4 * Real.cos θ ^ 2 / 3) * ϱ ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) :=
  IsOrder6.toOrder4 (dimlessChi2_order6 θ hθ)

/-- Sixth-order expansion of `dimlessChi3` (`D^3 \chi_3`) as `\varrho \to 0^+` for
`\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChi3_order6 (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChi3 ϱ θ - (1 + (2 - (5 / 2 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2 +
      ((3 / 8 : ℝ) * (8 - 28 * Real.cos θ ^ 2 + 21 * Real.cos θ ^ 4)) * ϱ ^ 4))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 6) := by
  have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hord := (moment_order6_pair (θ := θ) contOn_one_add_rpow_neg32 (by norm_num)
    scalar_rpow_neg32_bound).1
  exact (hord.congr_fun ((eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun _ ⟨h0, _⟩ ↦
      (dimlessChi_integral_bridges h0 hc).2.1.symm)).congr_coeff rfl
    (by linear_combination (5 / 2 : ℝ) * Real.sin_sq_add_cos_sq θ)
    (by linear_combination (63 / 8 : ℝ) * (Real.sin θ ^ 2 - Real.cos θ ^ 2 + 1) *
      Real.sin_sq_add_cos_sq θ - (21 / 4 : ℝ) * Real.sin_sq_add_cos_sq θ)

/-- Fourth-order expansion of `dimlessChi3` (`D^3 \chi_3`) as `\varrho \to 0^+` for
`\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChi3_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChi3 ϱ θ - (1 + (2 - (5 / 2 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) :=
  IsOrder6.toOrder4 (dimlessChi3_order6 θ hθ)

/-- Sixth-order expansion of `dimlessChi4` (`D^4 \chi_4`) as `\varrho \to 0^+` for
`\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChi4_order6 (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChi4 ϱ θ - (1 + ((10 / 3 : ℝ) - 4 * Real.cos θ ^ 2) * ϱ ^ 2 +
      (7 - (112 / 5 : ℝ) * Real.cos θ ^ 2 + 16 * Real.cos θ ^ 4) * ϱ ^ 4))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 6) := by
  have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hord := (moment_order6_pair (θ := θ) (contOn_one_add_zpow (-2)) (by norm_num)
    scalar_inv2_bound).1
  exact (hord.congr_fun ((eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun _ ⟨h0, _⟩ ↦
      (dimlessChi_integral_bridges h0 hc).2.2.1.symm)).congr_coeff rfl
    (by linear_combination 4 * Real.sin_sq_add_cos_sq θ)
    (by linear_combination 16 * (Real.sin θ ^ 2 - Real.cos θ ^ 2 + 1) *
      Real.sin_sq_add_cos_sq θ - (48 / 5 : ℝ) * Real.sin_sq_add_cos_sq θ)

/-- Fourth-order expansion of `dimlessChi4` (`D^4 \chi_4`) as `\varrho \to 0^+` for
`\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChi4_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChi4 ϱ θ - (1 + ((10 / 3 : ℝ) - 4 * Real.cos θ ^ 2) * ϱ ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) :=
  IsOrder6.toOrder4 (dimlessChi4_order6 θ hθ)

/-- Fourth-order expansion of `dimlessChi6` (`D^6 \chi_6`) as `\varrho \to 0^+` for
`\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChi6_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChi6 ϱ θ - (1 + (7 - 8 * Real.cos θ ^ 2) * ϱ ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hord := (moment_order6_pair (θ := θ) (contOn_one_add_zpow (-3)) (by norm_num)
    scalar_inv3_bound).1
  exact (IsOrder6.toOrder4 (hord.congr_fun ((eventually_Ioc_nhdsWithin_zero zero_lt_one).mono
      fun _ ⟨h0, _⟩ ↦ (dimlessChi_integral_bridges h0 hc).2.2.2.symm))).congr_coeff rfl
    (by linear_combination 8 * Real.sin_sq_add_cos_sq θ)

/-- Sixth-order expansion of `dimlessChiBar` at `k = 2` (`D^2 \bar{\chi}_2`) as `\varrho \to 0^+`
for `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChiBar2_order6 (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChiBar ϱ θ 2 -
      (-Real.sin θ + (-Real.sin θ * (1 - (5 / 2 : ℝ) * Real.cos θ ^ 2)) * ϱ ^ 2 +
        (-Real.sin θ * (1 - 7 * Real.cos θ ^ 2 + (63 / 8 : ℝ) * Real.cos θ ^ 4)) * ϱ ^ 4))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 6) := by
  have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hord := (moment_order6_pair (θ := θ) contOn_one_add_rpow_neg32 (by norm_num)
    scalar_rpow_neg32_bound).2
  have heq : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ,
        (y - Real.sin θ) * (1 + (-2 * Real.sin θ * y + y ^ 2)) ^ (-(3 / 2 : ℝ)) =
        dimlessChiBar ϱ θ 2 :=
    (eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun _ ⟨h0, _⟩ ↦ by
      rw [dimlessChiBar_eq_integral h0 hc (by decide)]; norm_num
  exact (hord.congr_fun heq).congr_coeff (by ring)
    (by linear_combination (-(5 / 2 : ℝ) * Real.sin θ) * Real.sin_sq_add_cos_sq θ)
    (by linear_combination (-(63 / 8 : ℝ) * Real.sin θ) *
      (Real.sin θ ^ 2 - Real.cos θ ^ 2 + 1) * Real.sin_sq_add_cos_sq θ +
      ((35 / 4 : ℝ) * Real.sin θ) * Real.sin_sq_add_cos_sq θ)

/-- Fourth-order expansion of `dimlessChiBar` at `k = 2` (`D^2 \bar{\chi}_2`) as `\varrho \to 0^+`
for `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChiBar2_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChiBar ϱ θ 2 -
      (-Real.sin θ * (1 + (1 - (5 / 2 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) :=
  (IsOrder6.toOrder4 (dimlessChiBar2_order6 θ hθ)).congr_left fun _ ↦ by ring

/-- Sixth-order expansion of `dimlessChiBar` at `k = 3` (`D^3 \bar{\chi}_3`) as `\varrho \to 0^+`
for `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChiBar3_order6 (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChiBar ϱ θ 3 -
      (-Real.sin θ + (-Real.sin θ * (2 - 4 * Real.cos θ ^ 2)) * ϱ ^ 2 +
        (-Real.sin θ * (3 - 16 * Real.cos θ ^ 2 + 16 * Real.cos θ ^ 4)) * ϱ ^ 4))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 6) := by
  have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hord := (moment_order6_pair (θ := θ) (contOn_one_add_zpow (-2)) (by norm_num)
    scalar_inv2_bound).2
  have heq : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ,
        (y - Real.sin θ) * (1 + (-2 * Real.sin θ * y + y ^ 2)) ^ (-2 : ℤ) =
        dimlessChiBar ϱ θ 3 :=
    (eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun _ ⟨h0, _⟩ ↦ by
      rw [dimlessChiBar_eq_integral h0 hc (by decide)]; congr 1
      refine intervalIntegral.integral_congr fun _ _ ↦ ?_
      rw [show -((((3 : ℕ) : ℝ) + 1) / 2) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  exact (hord.congr_fun heq).congr_coeff (by ring)
    (by linear_combination (-4 * Real.sin θ) * Real.sin_sq_add_cos_sq θ)
    (by linear_combination (-16 * Real.sin θ) *
      (Real.sin θ ^ 2 - Real.cos θ ^ 2 + 1) * Real.sin_sq_add_cos_sq θ +
      (16 * Real.sin θ) * Real.sin_sq_add_cos_sq θ)

/-- Fourth-order expansion of `dimlessChiBar` at `k = 3` (`D^3 \bar{\chi}_3`) as `\varrho \to 0^+`
for `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChiBar3_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChiBar ϱ θ 3 -
      (-Real.sin θ * (1 + (2 - 4 * Real.cos θ ^ 2) * ϱ ^ 2)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) :=
  (IsOrder6.toOrder4 (dimlessChiBar3_order6 θ hθ)).congr_left fun _ ↦ by ring

/-- Fourth-order expansion of `dimlessChiBar` at `k = 5` (`D^5 \bar{\chi}_5`) as `\varrho \to 0^+`
for `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessChiBar5_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessChiBar ϱ θ 5 -
      (-Real.sin θ * (1 + (5 - 8 * Real.cos θ ^ 2) * ϱ ^ 2)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hord := (moment_order6_pair (θ := θ) (contOn_one_add_zpow (-3)) (by norm_num)
    scalar_inv3_bound).2
  have heq : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (2 * ϱ)⁻¹ * ∫ y in -ϱ..ϱ,
        (y - Real.sin θ) * (1 + (-2 * Real.sin θ * y + y ^ 2)) ^ (-3 : ℤ) =
        dimlessChiBar ϱ θ 5 :=
    (eventually_Ioc_nhdsWithin_zero zero_lt_one).mono fun _ ⟨h0, _⟩ ↦ by
      rw [dimlessChiBar_eq_integral h0 hc (by decide)]; congr 1
      refine intervalIntegral.integral_congr fun _ _ ↦ ?_
      rw [show -((((5 : ℕ) : ℝ) + 1) / 2) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have h4 : IsOrder4 (fun ϱ ↦ dimlessChiBar ϱ θ 5) (-Real.sin θ)
      (-Real.sin θ * (5 - 8 * Real.cos θ ^ 2)) :=
    (IsOrder6.toOrder4 (hord.congr_fun heq)).congr_coeff (by ring)
      (by linear_combination (-8 * Real.sin θ) * Real.sin_sq_add_cos_sq θ)
  exact h4.congr_left fun _ ↦ by ring

/-! ### Repaired `D^2 \gamma_1` Expansion and Erratum Counterexamples -/

/-- Exact fourth-order asymptotic expansion of the dimensionless transverse curvature
`dimlessGamma1` (`D^2 \gamma_1`) as `\varrho \to 0^+` for `\theta \in (-\pi/2, \pi/2)`:
`D^2 \gamma_1 = 2 + (5 - \frac{16}{3} \cos^2\theta)\varrho^2 + O(\varrho^4)`. -/
theorem dimlessGamma1_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessGamma1 ϱ θ - (2 + (5 - 16 * Real.cos θ ^ 2 / 3) * ϱ ^ 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  have h2 : IsOrder4 (fun ϱ ↦ dimlessChi2 ϱ θ) 1 (1 - 4 * Real.cos θ ^ 2 / 3) :=
    dimlessChi2_expansion θ hθ
  have h4 : IsOrder4 (fun ϱ ↦ dimlessChi4 ϱ θ) 1 ((10 / 3 : ℝ) - 4 * Real.cos θ ^ 2) :=
    dimlessChi4_expansion θ hθ
  have hb3 : IsOrder4 (fun ϱ ↦ dimlessChiBar ϱ θ 3) (-Real.sin θ)
      (-Real.sin θ * (2 - 4 * Real.cos θ ^ 2)) :=
    IsOrder6.toOrder4 (dimlessChiBar3_order6 θ hθ)
  have hnum := (((h2.mul h4).smul 3).sub hb3.sq).sub (h4.sq.smul (Real.cos θ ^ 2))
  exact (hnum.div_of_eq h2.sq (by norm_num) (q₀ := 2) (q₂ := 5 - 16 * Real.cos θ ^ 2 / 3)
    (by linear_combination -Real.sin_sq_add_cos_sq θ)
    (by linear_combination (8 * Real.cos θ ^ 2 - 4) * Real.sin_sq_add_cos_sq θ)).congr_left
    fun _ ↦ by rw [dimlessGamma1_def]; ring

/-- Printed (erroneous) rational expression for `D^2 \gamma_1` from Section III-B of
`arXiv:2502.07318v1`, recorded for formal counterexample verification. -/
def paperPrintedGamma1Approx (ϱ θ : ℝ) : ℝ :=
  (5 * Real.cos θ ^ 2 - 1) * (Real.cos θ ^ 2 + 1) / (4 * Real.cos θ ^ 6) +
    (2 * Real.cos θ ^ 2 - 1) * (4 * Real.cos θ ^ 4 - 3 * Real.cos θ ^ 2 - 3) /
      (6 * Real.cos θ ^ 8) * ϱ ^ 2

theorem paperPrintedGamma1Approx_def (ϱ θ : ℝ) :
    paperPrintedGamma1Approx ϱ θ =
      (5 * Real.cos θ ^ 2 - 1) * (Real.cos θ ^ 2 + 1) / (4 * Real.cos θ ^ 6) +
        (2 * Real.cos θ ^ 2 - 1) * (4 * Real.cos θ ^ 4 - 3 * Real.cos θ ^ 2 - 3) /
          (6 * Real.cos θ ^ 8) * ϱ ^ 2 := by
  unfold paperPrintedGamma1Approx; rfl

/-- Counterexample to the printed `D^2 \gamma_1` expansion at `\theta = \pi / 3`:
`dimlessGamma1 ϱ (π/3)` converges to `2`, whereas `paperPrintedGamma1Approx ϱ (π/3)` converges to
`5 ≠ 2`, so their difference does not tend to `0` as `\varrho \to 0^+`. -/
theorem not_tendsto_dimlessGamma1_paper_formula :
    ¬ Tendsto (fun ϱ ↦ dimlessGamma1 ϱ (Real.pi / 3) - paperPrintedGamma1Approx ϱ (Real.pi / 3))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hθ : Real.pi / 3 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlim1 : Tendsto (fun ϱ ↦ dimlessGamma1 ϱ (Real.pi / 3))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
    IsOrder4.tendsto (dimlessGamma1_expansion (Real.pi / 3) hθ)
  have hlim2 : Tendsto (fun ϱ ↦ paperPrintedGamma1Approx ϱ (Real.pi / 3))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 5) := by
    have hcont : Continuous (fun ϱ ↦ paperPrintedGamma1Approx ϱ (Real.pi / 3)) := by
      unfold paperPrintedGamma1Approx; fun_prop
    have hval : paperPrintedGamma1Approx 0 (Real.pi / 3) = 5 := by
      rw [paperPrintedGamma1Approx_def, Real.cos_pi_div_three]; norm_num
    simpa [hval] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  intro h0
  have heq : (2 : ℝ) - 5 = 0 := tendsto_nhds_unique (hlim1.sub hlim2) h0
  norm_num at heq

/-- Consequently, the difference between `dimlessGamma1 ϱ (π/3)` and `paperPrintedGamma1Approx`
is not `O(\varrho^4)` as `\varrho \to 0^+`. -/
theorem not_isBigO_dimlessGamma1_paper_formula :
    ¬ ((fun ϱ ↦ dimlessGamma1 ϱ (Real.pi / 3) - paperPrintedGamma1Approx ϱ (Real.pi / 3))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4)) := fun hO ↦
  not_tendsto_dimlessGamma1_paper_formula (tendsto_zero_of_isBigO_pow4 hO)

/-! ### Plane Matrix `D^2 \mathcal{M}_2` Expansion -/

/-- High-distance `O(\varrho^4)` asymptotic approximation of the dimensionless `2 \times 2` plane
curvature matrix `D^2 \mathcal{M}_2` as a function of `\varrho = L / D`, elevation angle `\theta`,
and aperture-to-wavelength ratio `ratioLam = L / \lambda`. -/
def highDistPlaneMatrixApprox (ϱ θ ratioLam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := Real.cos θ; let s := Real.sin θ; let w := (2 * Real.pi * ratioLam) ^ 2
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3)) +
        (((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3) + w * (c ^ 4 * (61 - 74 * c ^ 2) / 45)) * ϱ ^ 2
      else (-4 * s * c + w * (-s * c ^ 3 / 3)) +
        ((-s * c * (46 - 76 * c ^ 2) / 3) + w * (-s * c ^ 3 * (45 - 74 * c ^ 2) / 45)) * ϱ ^ 2
    else
      if j = 0 then (-4 * s * c + w * (-s * c ^ 3 / 3)) +
        ((-s * c * (46 - 76 * c ^ 2) / 3) + w * (-s * c ^ 3 * (45 - 74 * c ^ 2) / 45)) * ϱ ^ 2
      else (1 - 4 * c ^ 2 + w * (c ^ 2 * s ^ 2 / 3)) +
        (((7 - 76 * c ^ 2 + 76 * c ^ 4) / 3) +
          w * (c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45)) * ϱ ^ 2

@[simp] theorem highDistPlaneMatrixApprox_apply (ϱ θ ratioLam : ℝ) (i j : Fin 2) :
    let c := Real.cos θ; let s := Real.sin θ; let w := (2 * Real.pi * ratioLam) ^ 2
    highDistPlaneMatrixApprox ϱ θ ratioLam i j =
      if i = 0 then
        if j = 0 then (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3)) +
          (((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3) + w * (c ^ 4 * (61 - 74 * c ^ 2) / 45)) * ϱ ^ 2
        else (-4 * s * c + w * (-s * c ^ 3 / 3)) +
          ((-s * c * (46 - 76 * c ^ 2) / 3) + w * (-s * c ^ 3 * (45 - 74 * c ^ 2) / 45)) * ϱ ^ 2
      else
        if j = 0 then (-4 * s * c + w * (-s * c ^ 3 / 3)) +
          ((-s * c * (46 - 76 * c ^ 2) / 3) + w * (-s * c ^ 3 * (45 - 74 * c ^ 2) / 45)) * ϱ ^ 2
        else (1 - 4 * c ^ 2 + w * (c ^ 2 * s ^ 2 / 3)) +
          (((7 - 76 * c ^ 2 + 76 * c ^ 4) / 3) +
            w * (c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45)) * ϱ ^ 2 := by
  unfold highDistPlaneMatrixApprox; rfl

theorem highDistPlaneMatrixApprox_isHermitian (ϱ θ ratioLam : ℝ) :
    (highDistPlaneMatrixApprox ϱ θ ratioLam).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [highDistPlaneMatrixApprox_apply]

private lemma dimlessPlaneMatrix_AB_order4 (θ : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let c := Real.cos θ; let s := Real.sin θ
    IsOrder4 (fun ϱ ↦ ((3 * dimlessChi6 ϱ θ * c ^ 2 - 2 * dimlessChi4 ϱ θ) * dimlessChi2 ϱ θ -
        dimlessChiBar ϱ θ 3 ^ 2) / dimlessChi2 ϱ θ ^ 2)
      (-3 + 4 * c ^ 2) ((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3) ∧
    IsOrder4 (fun ϱ ↦ ((3 * dimlessChi2 ϱ θ * dimlessChiBar ϱ θ 5 +
        dimlessChi4 ϱ θ * dimlessChiBar ϱ θ 3) * c) / dimlessChi2 ϱ θ ^ 2)
      (-4 * s * c) (-s * c * (46 - 76 * c ^ 2) / 3) ∧
    IsOrder4 (fun ϱ ↦ (dimlessChi2 ϱ θ * dimlessChi4 ϱ θ -
        c ^ 2 * (dimlessChi4 ϱ θ ^ 2 + 3 * dimlessChi2 ϱ θ * dimlessChi6 ϱ θ)) /
        dimlessChi2 ϱ θ ^ 2)
      (1 - 4 * c ^ 2) ((7 - 76 * c ^ 2 + 76 * c ^ 4) / 3) ∧
    IsOrder4 (fun ϱ ↦ ((dimlessChi2 ϱ θ ^ 2 - c ^ 2 * dimlessChi2 ϱ θ * dimlessChi4 ϱ θ -
        dimlessChiBar ϱ θ 2 ^ 2) / ϱ ^ 2) / dimlessChi2 ϱ θ ^ 2)
      (c ^ 4 / 3) (c ^ 4 * (61 - 74 * c ^ 2) / 45) ∧
    IsOrder4 (fun ϱ ↦ (((dimlessChiBar ϱ θ 2 * dimlessChi3 ϱ θ -
        dimlessChi2 ϱ θ * dimlessChiBar ϱ θ 3) * c) / ϱ ^ 2) / dimlessChi2 ϱ θ ^ 2)
      (-s * c ^ 3 / 3) (-s * c ^ 3 * (45 - 74 * c ^ 2) / 45) ∧
    IsOrder4 (fun ϱ ↦ (((dimlessChi2 ϱ θ * dimlessChi4 ϱ θ - dimlessChi3 ϱ θ ^ 2) * c ^ 2) /
        ϱ ^ 2) / dimlessChi2 ϱ θ ^ 2)
      (c ^ 2 * s ^ 2 / 3) (c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45) := by
  intro c s
  have h2₆ : IsOrder6 (fun ϱ ↦ dimlessChi2 ϱ θ) 1 (1 - 4 * c ^ 2 / 3)
      ((5 - 20 * c ^ 2 + 16 * c ^ 4) / 5) := dimlessChi2_order6 θ hθ
  have h3₆ : IsOrder6 (fun ϱ ↦ dimlessChi3 ϱ θ) 1 (2 - (5 / 2 : ℝ) * c ^ 2)
      ((3 / 8 : ℝ) * (8 - 28 * c ^ 2 + 21 * c ^ 4)) := dimlessChi3_order6 θ hθ
  have h4₆ : IsOrder6 (fun ϱ ↦ dimlessChi4 ϱ θ) 1 ((10 / 3 : ℝ) - 4 * c ^ 2)
      (7 - (112 / 5 : ℝ) * c ^ 2 + 16 * c ^ 4) := dimlessChi4_order6 θ hθ
  have hb2₆ : IsOrder6 (fun ϱ ↦ dimlessChiBar ϱ θ 2) (-s) (-s * (1 - (5 / 2 : ℝ) * c ^ 2))
      (-s * (1 - 7 * c ^ 2 + (63 / 8 : ℝ) * c ^ 4)) := dimlessChiBar2_order6 θ hθ
  have hb3₆ : IsOrder6 (fun ϱ ↦ dimlessChiBar ϱ θ 3) (-s) (-s * (2 - 4 * c ^ 2))
      (-s * (3 - 16 * c ^ 2 + 16 * c ^ 4)) := dimlessChiBar3_order6 θ hθ
  have h2 := h2₆.toOrder4; have h4 := h4₆.toOrder4; have hb3 := hb3₆.toOrder4
  have h6 : IsOrder4 (fun ϱ ↦ dimlessChi6 ϱ θ) 1 (7 - 8 * c ^ 2) := dimlessChi6_expansion θ hθ
  have hb5 : IsOrder4 (fun ϱ ↦ dimlessChiBar ϱ θ 5) (-s) (-s * (5 - 8 * c ^ 2)) :=
    (dimlessChiBar5_expansion θ hθ).congr_left fun _ ↦ by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((h6.smul (3 * c ^ 2)).sub (h4.smul 2)).mul h2).sub hb3.sq).div_of_eq h2.sq
      (by norm_num) (q₀ := -3 + 4 * c ^ 2) (q₂ := (-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3)
      (by linear_combination -Real.sin_sq_add_cos_sq θ)
      (by linear_combination (8 * c ^ 2 - 4) * Real.sin_sq_add_cos_sq θ)).congr_left
      fun _ ↦ by ring
  · exact (((((h2.mul hb5).smul 3).add (h4.mul hb3)).smul c).div_of_eq h2.sq (by norm_num)
      (q₀ := -4 * s * c) (q₂ := -s * c * (46 - 76 * c ^ 2) / 3) (by ring) (by ring)).congr_left
      fun _ ↦ by ring
  · exact (((h2.mul h4).sub ((h4.sq.add ((h2.mul h6).smul 3)).smul (c ^ 2))).div_of_eq h2.sq
      (by norm_num) (q₀ := 1 - 4 * c ^ 2) (q₂ := (7 - 76 * c ^ 2 + 76 * c ^ 4) / 3)
      (by ring) (by ring)).congr_left fun _ ↦ by ring
  · have hnum0 : IsOrder6 (fun ϱ ↦ dimlessChi2 ϱ θ ^ 2 - c ^ 2 * dimlessChi2 ϱ θ * dimlessChi4 ϱ θ -
        dimlessChiBar ϱ θ 2 ^ 2) 0 (c ^ 4 / 3) ((91 * c ^ 4 - 114 * c ^ 6) / 45) :=
      (((h2₆.sq.sub ((h2₆.mul h4₆).smul (c ^ 2))).sub hb2₆.sq).congr_coeff (b₀ := 0)
        (b₂ := c ^ 4 / 3) (b₄ := (91 * c ^ 4 - 114 * c ^ 6) / 45)
        (by linear_combination -Real.sin_sq_add_cos_sq θ)
        (by linear_combination (5 * c ^ 2 - 2) * Real.sin_sq_add_cos_sq θ)
        (by linear_combination (19 * c ^ 2 - 22 * c ^ 4 - 3) * Real.sin_sq_add_cos_sq θ)).congr_left
        fun _ ↦ by ring
    exact hnum0.div_sq_of_zero.div_of_eq h2.sq (by norm_num)
      (q₀ := c ^ 4 / 3) (q₂ := c ^ 4 * (61 - 74 * c ^ 2) / 45) (by ring) (by ring)
  · have hnum0 : IsOrder6 (fun ϱ ↦
        (dimlessChiBar ϱ θ 2 * dimlessChi3 ϱ θ - dimlessChi2 ϱ θ * dimlessChiBar ϱ θ 3) * c)
        0 (-s * c ^ 3 / 3) (-s * c ^ 3 * (75 - 114 * c ^ 2) / 45) :=
      ((((hb2₆.mul h3₆).sub (h2₆.mul hb3₆)).smul c).congr_coeff (b₀ := 0) (b₂ := -s * c ^ 3 / 3)
        (b₄ := -s * c ^ 3 * (75 - 114 * c ^ 2) / 45) (by ring) (by ring) (by ring)).congr_left
        fun _ ↦ by ring
    exact hnum0.div_sq_of_zero.div_of_eq h2.sq (by norm_num)
      (q₀ := -s * c ^ 3 / 3) (q₂ := -s * c ^ 3 * (45 - 74 * c ^ 2) / 45) (by ring) (by ring)
  · have hnum0 : IsOrder6 (fun ϱ ↦
        (dimlessChi2 ϱ θ * dimlessChi4 ϱ θ - dimlessChi3 ϱ θ ^ 2) * c ^ 2)
        0 (c ^ 2 * s ^ 2 / 3) (c ^ 2 * (60 - 173 * c ^ 2 + 114 * c ^ 4) / 45) :=
      ((((h2₆.mul h4₆).sub h3₆.sq).smul (c ^ 2)).congr_coeff (b₀ := 0) (b₂ := c ^ 2 * s ^ 2 / 3)
        (b₄ := c ^ 2 * (60 - 173 * c ^ 2 + 114 * c ^ 4) / 45) (by ring)
        (by linear_combination (-(1 / 3 : ℝ) * c ^ 2) * Real.sin_sq_add_cos_sq θ)
        (by ring)).congr_left fun _ ↦ by ring
    exact hnum0.div_sq_of_zero.div_of_eq h2.sq (by norm_num)
      (q₀ := c ^ 2 * s ^ 2 / 3) (q₂ := c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45) (by ring)
      (by linear_combination ((8 / 9 : ℝ) * c ^ 4 - (2 / 3 : ℝ) * c ^ 2) * Real.sin_sq_add_cos_sq θ)

/-- Entrywise `O(\varrho^4)` expansion of the dimensionless `2 \times 2` plane curvature matrix
`D^2 \mathcal{M}_2` as `\varrho \to 0^+` for `\theta \in (-\pi/2, \pi/2)` and any fixed
`ratioLam = L / \lambda`. -/
theorem dimlessPlaneMatrix_expansion (θ ratioLam : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (i j : Fin 2) :
    (fun ϱ ↦ dimlessPlaneMatrix ϱ θ ratioLam i j - highDistPlaneMatrixApprox ϱ θ ratioLam i j)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  let w : ℝ := (2 * Real.pi * ratioLam) ^ 2
  have hw_div : ∀ {ϱ num den : ℝ},
      (2 * Real.pi * ratioLam / ϱ) ^ 2 * (num / den) = w * ((num / ϱ ^ 2) / den) := by
    intro ϱ num den; dsimp [w]; rw [div_pow]; ring
  obtain ⟨hA00, hA01, hA11, hB00, hB01, hB11⟩ := dimlessPlaneMatrix_AB_order4 θ hθ
  fin_cases i <;> fin_cases j
  · refine (hA00.add (hB00.smul w)).congr_left fun ϱ ↦ ?_
    change _ = dimlessPlaneMatrix ϱ θ ratioLam 0 0 - highDistPlaneMatrixApprox ϱ θ ratioLam 0 0
    simp only [dimlessPlaneMatrix_apply, highDistPlaneMatrixApprox_apply, ↓reduceIte, hw_div]; ring
  · refine (hA01.add (hB01.smul w)).congr_left fun ϱ ↦ ?_
    change _ = dimlessPlaneMatrix ϱ θ ratioLam 0 1 - highDistPlaneMatrixApprox ϱ θ ratioLam 0 1
    simp only [dimlessPlaneMatrix_apply, highDistPlaneMatrixApprox_apply, ↓reduceIte,
      Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, hw_div]; ring
  · refine (hA01.add (hB01.smul w)).congr_left fun ϱ ↦ ?_
    change _ = dimlessPlaneMatrix ϱ θ ratioLam 1 0 - highDistPlaneMatrixApprox ϱ θ ratioLam 1 0
    simp only [dimlessPlaneMatrix_apply, highDistPlaneMatrixApprox_apply, ↓reduceIte,
      Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, hw_div]; ring
  · refine (hA11.add (hB11.smul w)).congr_left fun ϱ ↦ ?_
    change _ = dimlessPlaneMatrix ϱ θ ratioLam 1 1 - highDistPlaneMatrixApprox ϱ θ ratioLam 1 1
    simp only [dimlessPlaneMatrix_apply, highDistPlaneMatrixApprox_apply, ↓reduceIte,
      Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_ne_self, hw_div]; ring

/-- Euclidean operator-norm `O(\varrho^4)` expansion of the dimensionless `2 \times 2` plane
curvature matrix `D^2 \mathcal{M}_2` as `\varrho \to 0^+`. -/
theorem dimlessPlaneMatrix_opNorm_expansion (θ ratioLam : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessPlaneMatrix ϱ θ ratioLam - highDistPlaneMatrixApprox ϱ θ ratioLam)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  obtain ⟨c00, hc00, hb00⟩ := (dimlessPlaneMatrix_expansion θ ratioLam hθ 0 0).exists_nonneg
  obtain ⟨c01, _, hb01⟩ := (dimlessPlaneMatrix_expansion θ ratioLam hθ 0 1).exists_nonneg
  obtain ⟨c10, _, hb10⟩ := (dimlessPlaneMatrix_expansion θ ratioLam hθ 1 0).exists_nonneg
  obtain ⟨c11, _, hb11⟩ := (dimlessPlaneMatrix_expansion θ ratioLam hθ 1 1).exists_nonneg
  rw [isBigOWith_iff] at hb00 hb01 hb10 hb11
  let C : ℝ := max (max c00 c01) (max c10 c11)
  have hC : 0 ≤ C := le_trans hc00 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine IsBigO.of_bound (2 * C) ?_
  filter_upwards [hb00, hb01, hb10, hb11] with ϱ h00' h01' h10' h11'
  have hentry : ∀ i j : Fin 2,
      ‖(dimlessPlaneMatrix ϱ θ ratioLam - highDistPlaneMatrixApprox ϱ θ ratioLam) i j‖ ≤
        C * ‖ϱ ^ 4‖ := fun i j ↦ by
    have hnorm : 0 ≤ ‖ϱ ^ 4‖ := norm_nonneg _
    fin_cases i <;> fin_cases j
    · exact h00'.trans (by gcongr; exact le_trans (le_max_left _ _) (le_max_left _ _))
    · exact h01'.trans (by gcongr; exact le_trans (le_max_right _ _) (le_max_left _ _))
    · exact h10'.trans (by gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _))
    · exact h11'.trans (by gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _))
  simpa [Fintype.card_fin, mul_assoc] using
    Matrix.l2_opNorm_le_card_mul_of_entry_le (mul_nonneg hC (norm_nonneg (ϱ ^ 4))) hentry

/-! ### Eigenvalue Expansions (`D^2 \gamma_2`, `D^2 \gamma_3`) and Approximate Feasibility -/

/-- High-distance asymptotic approximation of the larger eigenvalue `D^2 \gamma_2` of
`D^2 \mathcal{M}_2`. -/
def highDistMaxEigenvalueApprox (ϱ θ ratioLam : ℝ) : ℝ :=
  1 + (Real.cos θ ^ 2 / 3) * (2 * Real.pi * ratioLam) ^ 2 +
    ((7 - 11 * Real.cos θ ^ 2) / 3 +
      (2 * Real.pi * ratioLam) ^ 2 * ((30 - 43 * Real.cos θ ^ 2) / 45) * Real.cos θ ^ 2) * ϱ ^ 2

theorem highDistMaxEigenvalueApprox_def (ϱ θ ratioLam : ℝ) :
    highDistMaxEigenvalueApprox ϱ θ ratioLam =
      1 + (Real.cos θ ^ 2 / 3) * (2 * Real.pi * ratioLam) ^ 2 +
        ((7 - 11 * Real.cos θ ^ 2) / 3 +
          (2 * Real.pi * ratioLam) ^ 2 *
            ((30 - 43 * Real.cos θ ^ 2) / 45) * Real.cos θ ^ 2) * ϱ ^ 2 := by
  unfold highDistMaxEigenvalueApprox; rfl

/-- High-distance asymptotic approximation of the smaller eigenvalue `D^2 \gamma_3` of
`D^2 \mathcal{M}_2`. -/
def highDistMinEigenvalueApprox (ϱ θ ratioLam : ℝ) : ℝ :=
  -3 + ((-20 + 27 * Real.cos θ ^ 2) / 3 +
    (2 * Real.pi * ratioLam) ^ 2 * (Real.cos θ ^ 4 / 45)) * ϱ ^ 2

theorem highDistMinEigenvalueApprox_def (ϱ θ ratioLam : ℝ) :
    highDistMinEigenvalueApprox ϱ θ ratioLam =
      -3 + ((-20 + 27 * Real.cos θ ^ 2) / 3 +
        (2 * Real.pi * ratioLam) ^ 2 * (Real.cos θ ^ 4 / 45)) * ϱ ^ 2 := by
  unfold highDistMinEigenvalueApprox; rfl

private lemma dimlessPlaneMatrix_entries_order4 (θ ratioLam : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let c := Real.cos θ; let s := Real.sin θ; let w := (2 * Real.pi * ratioLam) ^ 2
    IsOrder4 (fun ϱ ↦ dimlessPlaneMatrix ϱ θ ratioLam 0 0) (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3))
      (((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3) + w * (c ^ 4 * (61 - 74 * c ^ 2) / 45)) ∧
    IsOrder4 (fun ϱ ↦ dimlessPlaneMatrix ϱ θ ratioLam 0 1) (-4 * s * c + w * (-s * c ^ 3 / 3))
      ((-s * c * (46 - 76 * c ^ 2) / 3) + w * (-s * c ^ 3 * (45 - 74 * c ^ 2) / 45)) ∧
    IsOrder4 (fun ϱ ↦ dimlessPlaneMatrix ϱ θ ratioLam 1 1) (1 - 4 * c ^ 2 + w * (c ^ 2 * s ^ 2 / 3))
      (((7 - 76 * c ^ 2 + 76 * c ^ 4) / 3) + w * (c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45)) :=
  ⟨(dimlessPlaneMatrix_expansion θ ratioLam hθ 0 0).congr_left fun _ ↦ by
      simp only [highDistPlaneMatrixApprox_apply, ↓reduceIte],
   (dimlessPlaneMatrix_expansion θ ratioLam hθ 0 1).congr_left fun _ ↦ by
      simp only [highDistPlaneMatrixApprox_apply, ↓reduceIte, Fin.isValue,
        Fin.one_eq_zero_iff, Nat.succ_ne_self],
   (dimlessPlaneMatrix_expansion θ ratioLam hθ 1 1).congr_left fun _ ↦ by
      simp only [highDistPlaneMatrixApprox_apply, ↓reduceIte, Fin.isValue,
        Fin.one_eq_zero_iff, Nat.succ_ne_self]⟩

private lemma dimlessPlaneMatrix_trace_det_disc_order4 (θ ratioLam : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let c := Real.cos θ; let w := (2 * Real.pi * ratioLam) ^ 2
    IsOrder4 (fun ϱ ↦ (dimlessPlaneMatrix ϱ θ ratioLam).trace)
      (-2 + c ^ 2 * w / 3)
      ((-13 + 16 * c ^ 2) / 3 + (2 / 3 : ℝ) * c ^ 2 * w - (14 / 15 : ℝ) * c ^ 4 * w) ∧
    IsOrder4 (fun ϱ ↦ (dimlessPlaneMatrix ϱ θ ratioLam).det)
      (-3 - c ^ 2 * w)
      (-(41 / 3 : ℝ) + 20 * c ^ 2 - (38 / 9 : ℝ) * c ^ 2 * w + (53 / 9 : ℝ) * c ^ 4 * w +
        (1 / 135 : ℝ) * c ^ 6 * w ^ 2) ∧
    IsOrder4 (fun ϱ ↦ Real.sqrt ((dimlessPlaneMatrix ϱ θ ratioLam).trace ^ 2 -
        4 * (dimlessPlaneMatrix ϱ θ ratioLam).det))
      (4 + c ^ 2 * w / 3)
      ((27 - 38 * c ^ 2) / 3 + (2 / 3 : ℝ) * c ^ 2 * w - (44 / 45 : ℝ) * c ^ 4 * w) := by
  intro c w
  have hs2 : Real.sin θ ^ 2 = 1 - c ^ 2 := by dsimp [c]; linarith [Real.sin_sq_add_cos_sq θ]
  obtain ⟨h00, h01, h11⟩ := dimlessPlaneMatrix_entries_order4 θ ratioLam hθ
  have htr : IsOrder4 (fun ϱ ↦ (dimlessPlaneMatrix ϱ θ ratioLam).trace)
      (-2 + c ^ 2 * w / 3)
      ((-13 + 16 * c ^ 2) / 3 + (2 / 3 : ℝ) * c ^ 2 * w - (14 / 15 : ℝ) * c ^ 4 * w) :=
    ((h00.add h11).congr_coeff (b₀ := -2 + c ^ 2 * w / 3)
      (b₂ := (-13 + 16 * c ^ 2) / 3 + (2 / 3 : ℝ) * c ^ 2 * w - (14 / 15 : ℝ) * c ^ 4 * w)
      (by linear_combination ((1 / 3 : ℝ) * c ^ 2 * w) * Real.sin_sq_add_cos_sq θ)
      (by ring)).congr_left fun ϱ ↦ by dsimp only; rw [Matrix.trace_fin_two]
  have hdet0 : (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3)) *
      (1 - 4 * c ^ 2 + w * (c ^ 2 * Real.sin θ ^ 2 / 3)) -
      (-4 * Real.sin θ * c + w * (-Real.sin θ * c ^ 3 / 3)) ^ 2 = -3 - c ^ 2 * w := by
    calc _ = (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3)) * (1 - 4 * c ^ 2) +
          Real.sin θ ^ 2 * ((-3 + 4 * c ^ 2 + w * (c ^ 4 / 3)) * (w * c ^ 2 / 3) -
            (-4 * c + w * (-c ^ 3 / 3)) ^ 2) := by ring
      _ = -3 - c ^ 2 * w := by rw [hs2]; ring
  have hdet2 : (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3)) *
        ((7 - 76 * c ^ 2 + 76 * c ^ 4) / 3 + w * (c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45)) +
      ((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3 + w * (c ^ 4 * (61 - 74 * c ^ 2) / 45)) *
        (1 - 4 * c ^ 2 + w * (c ^ 2 * Real.sin θ ^ 2 / 3)) -
      2 * (-4 * Real.sin θ * c + w * (-Real.sin θ * c ^ 3 / 3)) *
        (-Real.sin θ * c * (46 - 76 * c ^ 2) / 3 +
          w * (-Real.sin θ * c ^ 3 * (45 - 74 * c ^ 2) / 45)) =
      -(41 / 3 : ℝ) + 20 * c ^ 2 - 38 / 9 * c ^ 2 * w + 53 / 9 * c ^ 4 * w +
        1 / 135 * c ^ 6 * w ^ 2 := by
    calc _ = (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3)) * ((7 - 76 * c ^ 2 + 76 * c ^ 4) / 3 +
            w * (c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45)) +
          ((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3 + w * (c ^ 4 * (61 - 74 * c ^ 2) / 45)) *
            (1 - 4 * c ^ 2) +
          Real.sin θ ^ 2 * (((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3 +
              w * (c ^ 4 * (61 - 74 * c ^ 2) / 45)) * (w * c ^ 2 / 3) -
            2 * (-4 * c + w * (-c ^ 3 / 3)) *
              (-c * (46 - 76 * c ^ 2) / 3 + w * (-c ^ 3 * (45 - 74 * c ^ 2) / 45))) := by ring
      _ = _ := by rw [hs2]; ring
  have hdet : IsOrder4 (fun ϱ ↦ (dimlessPlaneMatrix ϱ θ ratioLam).det)
      (-3 - c ^ 2 * w)
      (-(41 / 3 : ℝ) + 20 * c ^ 2 - (38 / 9 : ℝ) * c ^ 2 * w + (53 / 9 : ℝ) * c ^ 4 * w +
        (1 / 135 : ℝ) * c ^ 6 * w ^ 2) := by
    refine (((h00.mul h11).sub h01.sq).congr_coeff hdet0 hdet2).congr_left fun ϱ ↦ ?_
    have h10 : dimlessPlaneMatrix ϱ θ ratioLam 1 0 = dimlessPlaneMatrix ϱ θ ratioLam 0 1 := by
      simp [dimlessPlaneMatrix_apply]
    dsimp only; rw [Matrix.det_fin_two, h10]; ring
  have hdisc_nonneg : ∀ᶠ ϱ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ (dimlessPlaneMatrix ϱ θ ratioLam).trace ^ 2 -
        4 * (dimlessPlaneMatrix ϱ θ ratioLam).det :=
    Eventually.of_forall fun ϱ ↦ by
      have h4 := (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).four_mul_re_det_le_sq_re_trace
      simp only [RCLike.re_to_real] at h4; linarith
  have hq0_pos : 0 < 4 + c ^ 2 * w / 3 := by
    have : 0 ≤ c ^ 2 * w / 3 := by dsimp [w]; positivity
    linarith
  exact ⟨htr, hdet, (htr.sq.sub (hdet.smul 4)).sqrt_of_eq hdisc_nonneg hq0_pos
    (q₀ := 4 + c ^ 2 * w / 3)
    (q₂ := (27 - 38 * c ^ 2) / 3 + (2 / 3 : ℝ) * c ^ 2 * w - (44 / 45 : ℝ) * c ^ 4 * w)
    (by ring) (by ring)⟩

/-- Fourth-order expansion of the maximum eigenvalue `D^2 \gamma_2` of `D^2 \mathcal{M}_2` as
`\varrho \to 0^+` for `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessPlaneMaxEigenvalue_expansion (θ ratioLam : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).maxEigenvalue -
      highDistMaxEigenvalueApprox ϱ θ ratioLam)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  obtain ⟨htr, _, hsqrt⟩ := dimlessPlaneMatrix_trace_det_disc_order4 θ ratioLam hθ
  refine ((htr.add hsqrt).smul (1 / 2 : ℝ)).congr_left fun ϱ ↦ ?_
  have heig := (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).maxEigenvalue_fin_two
  simp only [RCLike.re_to_real] at heig; rw [heig, highDistMaxEigenvalueApprox_def]; ring

/-- Fourth-order expansion of the minimum eigenvalue `D^2 \gamma_3` of `D^2 \mathcal{M}_2` as
`\varrho \to 0^+` for `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessPlaneMinEigenvalue_expansion (θ ratioLam : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).minEigenvalue -
      highDistMinEigenvalueApprox ϱ θ ratioLam)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  obtain ⟨htr, _, hsqrt⟩ := dimlessPlaneMatrix_trace_det_disc_order4 θ ratioLam hθ
  refine ((htr.sub hsqrt).smul (1 / 2 : ℝ)).congr_left fun ϱ ↦ ?_
  have heig := (dimlessPlaneMatrix_isHermitian ϱ θ ratioLam).minEigenvalue_fin_two
  simp only [RCLike.re_to_real] at heig; rw [heig, highDistMinEigenvalueApprox_def]; ring

/-- Exact algebraic equivalence for the high-distance beamfocusing feasibility approximation:
for `0 < L` and `0 < D`, positivity of the truncated expansion `highDistMinEigenvalueApprox`
at `\varrho = L / D` and `ratioLam = L / \lambda` is equivalent to
`(D / L)^2 < \frac{1}{9}(-20 + 27 \cos^2\theta + \frac{\cos^4\theta}{15}(2\pi L / \lambda)^2)`. -/
theorem highDist_feasibility_approx_iff (L D lam θ : ℝ) (hL : 0 < L) (hD : 0 < D) :
    0 < highDistMinEigenvalueApprox (L / D) θ (L / lam) ↔
      (D / L) ^ 2 < (1 / 9 : ℝ) *
        (-20 + 27 * Real.cos θ ^ 2 +
          (Real.cos θ ^ 4 / 15) * (2 * Real.pi * L / lam) ^ 2) := by
  rw [highDistMinEigenvalueApprox_def]
  have hLD_pos : 0 < (L / D) ^ 2 := by positivity
  rw [show 2 * Real.pi * (L / lam) = 2 * Real.pi * L / lam by ring,
    show (D / L) ^ 2 = ((L / D) ^ 2)⁻¹ by rw [← inv_pow, inv_div]]
  set A : ℝ := (-20 + 27 * Real.cos θ ^ 2) / 3 +
    (2 * Real.pi * L / lam) ^ 2 * (Real.cos θ ^ 4 / 45)
  rw [show (1 / 9 : ℝ) * (-20 + 27 * Real.cos θ ^ 2 +
      (Real.cos θ ^ 4 / 15) * (2 * Real.pi * L / lam) ^ 2) = A / 3 by dsimp [A]; ring]
  constructor
  · intro hpos; rw [inv_lt_iff_one_lt_mul₀ hLD_pos]; linarith
  · intro hlt; rw [inv_lt_iff_one_lt_mul₀ hLD_pos] at hlt; linarith

/-! ### Drift `D \mathfrak{m}_2` and Ellipsoid Level Parameter `\mu` Expansions -/

/-- High-distance `O(\varrho^4)` approximation of the dimensionless `yz`-plane drift vector
`D \mathfrak{m}_2`. -/
def highDistDrift2Approx (ϱ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Fin.cases
    (Real.sin θ * (1 + (1 - (8 / 3 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2))
    (fun _ ↦ Real.cos θ * (1 + ((7 / 3 : ℝ) - (8 / 3 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2)))

theorem highDistDrift2Approx_def (ϱ θ : ℝ) :
    highDistDrift2Approx ϱ θ =
      WithLp.toLp 2 (Fin.cases
        (Real.sin θ * (1 + (1 - (8 / 3 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2))
        (fun _ ↦ Real.cos θ * (1 + ((7 / 3 : ℝ) - (8 / 3 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2))) := by
  unfold highDistDrift2Approx; rfl

@[simp] theorem highDistDrift2Approx_apply (ϱ θ : ℝ) (i : Fin 2) :
    highDistDrift2Approx ϱ θ i =
      if i = 0 then Real.sin θ * (1 + (1 - (8 / 3 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2)
      else Real.cos θ * (1 + ((7 / 3 : ℝ) - (8 / 3 : ℝ) * Real.cos θ ^ 2) * ϱ ^ 2) := by
  rw [highDistDrift2Approx_def]; fin_cases i <;> rfl

/-- Coordinatewise `O(\varrho^4)` expansion of the dimensionless plane drift vector
`D \mathfrak{m}_2` as `\varrho \to 0^+` for `\theta \in (-\pi/2, \pi/2)`. -/
theorem dimlessDrift2_expansion (θ : ℝ) (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (i : Fin 2) :
    (fun ϱ ↦ dimlessDrift2 ϱ θ i - highDistDrift2Approx ϱ θ i)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  have h2 : IsOrder4 (fun ϱ ↦ dimlessChi2 ϱ θ) 1 (1 - 4 * Real.cos θ ^ 2 / 3) :=
    dimlessChi2_expansion θ hθ
  fin_cases i
  · have hb3 : IsOrder4 (fun ϱ ↦ -dimlessChiBar ϱ θ 3) (Real.sin θ)
        (Real.sin θ * (2 - 4 * Real.cos θ ^ 2)) :=
      (((IsOrder6.toOrder4 (dimlessChiBar3_order6 θ hθ)).smul (-1)).congr_coeff
        (b₀ := Real.sin θ) (b₂ := Real.sin θ * (2 - 4 * Real.cos θ ^ 2))
        (by ring) (by ring)).congr_left fun _ ↦ by ring
    refine (hb3.div_of_eq h2 (by norm_num) (q₀ := Real.sin θ)
      (q₂ := Real.sin θ * (1 - (8 / 3 : ℝ) * Real.cos θ ^ 2)) (by ring) (by ring)).congr_left
      fun ϱ ↦ ?_
    change _ = dimlessDrift2 ϱ θ 0 - highDistDrift2Approx ϱ θ 0
    simp only [dimlessDrift2_apply, highDistDrift2Approx_apply, ↓reduceIte]; ring
  · have h4_ord : IsOrder4 (fun ϱ ↦ dimlessChi4 ϱ θ) 1 ((10 / 3 : ℝ) - 4 * Real.cos θ ^ 2) :=
      dimlessChi4_expansion θ hθ
    have h4 : IsOrder4 (fun ϱ ↦ dimlessChi4 ϱ θ * Real.cos θ) (Real.cos θ)
        (((10 / 3 : ℝ) - 4 * Real.cos θ ^ 2) * Real.cos θ) :=
      ((h4_ord.smul (Real.cos θ)).congr_coeff (b₀ := Real.cos θ)
        (b₂ := ((10 / 3 : ℝ) - 4 * Real.cos θ ^ 2) * Real.cos θ)
        (by ring) (by ring)).congr_left fun _ ↦ by ring
    refine (h4.div_of_eq h2 (by norm_num) (q₀ := Real.cos θ)
      (q₂ := Real.cos θ * ((7 / 3 : ℝ) - (8 / 3 : ℝ) * Real.cos θ ^ 2))
      (by ring) (by ring)).congr_left fun ϱ ↦ ?_
    change _ = dimlessDrift2 ϱ θ 1 - highDistDrift2Approx ϱ θ 1
    simp only [dimlessDrift2_apply, highDistDrift2Approx_apply, Fin.isValue,
      Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]; ring

/-- High-distance `O(\varrho^4)` approximation of the ellipsoid level parameter `\mu`. -/
def highDistEllipsoidMuApprox (ϱ θ ratioLam kappa : ℝ) : ℝ :=
  (2 / 3 - kappa) -
    (1 / 135 : ℝ) * (15 * Real.cos θ ^ 2 - 10 +
      (Real.cos θ ^ 4 / 3) * (2 * Real.pi * ratioLam) ^ 2) * ϱ ^ 2

theorem highDistEllipsoidMuApprox_def (ϱ θ ratioLam kappa : ℝ) :
    highDistEllipsoidMuApprox ϱ θ ratioLam kappa =
      (2 / 3 - kappa) -
        (1 / 135 : ℝ) * (15 * Real.cos θ ^ 2 - 10 +
          (Real.cos θ ^ 4 / 3) * (2 * Real.pi * ratioLam) ^ 2) * ϱ ^ 2 := by
  unfold highDistEllipsoidMuApprox; rfl

private lemma fin2_symm_quad_inv (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M 1 0 = M 0 1)
    (v : Fin 2 → ℝ) :
    dotProduct v (M⁻¹ *ᵥ v) =
      (v 0 ^ 2 * M 1 1 - 2 * v 0 * v 1 * M 0 1 + v 1 ^ 2 * M 0 0) / M.det := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Ring.inverse_eq_inv]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hM]; ring

/-- Fourth-order expansion of the dimensionless ellipsoid level parameter `\mu` as
`\varrho \to 0^+` for `\theta \in (-\pi/2, \pi/2)` and any fixed `ratioLam = L / \lambda` and
`\kappa`. -/
theorem dimlessEllipsoidMu_expansion (θ ratioLam kappa : ℝ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun ϱ ↦ dimlessEllipsoidMu ϱ θ ratioLam kappa -
      highDistEllipsoidMuApprox ϱ θ ratioLam kappa)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ϱ ↦ ϱ ^ 4) := by
  let c := Real.cos θ; let s := Real.sin θ; let w := (2 * Real.pi * ratioLam) ^ 2
  have hs2 : s ^ 2 = 1 - c ^ 2 := by dsimp [s, c]; linarith [Real.sin_sq_add_cos_sq θ]
  have hm0 : IsOrder4 (fun ϱ ↦ dimlessDrift2 ϱ θ 0) s (s * (1 - (8 / 3 : ℝ) * c ^ 2)) :=
    (dimlessDrift2_expansion θ hθ 0).congr_left fun _ ↦ by
      simp only [highDistDrift2Approx_apply, Fin.isValue, ↓reduceIte]; ring
  have hm1 : IsOrder4 (fun ϱ ↦ dimlessDrift2 ϱ θ 1) c (c * ((7 / 3 : ℝ) - (8 / 3 : ℝ) * c ^ 2)) :=
    (dimlessDrift2_expansion θ hθ 1).congr_left fun _ ↦ by
      simp only [highDistDrift2Approx_apply, Fin.isValue, Fin.one_eq_zero_iff,
        Nat.succ_ne_self, ↓reduceIte]; ring
  obtain ⟨h00, h01, h11⟩ := dimlessPlaneMatrix_entries_order4 θ ratioLam hθ
  obtain ⟨_, hdet, _⟩ := dimlessPlaneMatrix_trace_det_disc_order4 θ ratioLam hθ
  have hnum0 : s ^ 2 * (1 - 4 * c ^ 2 + w * (c ^ 2 * s ^ 2 / 3)) -
      2 * (s * c * (-4 * s * c + w * (-s * c ^ 3 / 3))) +
      c ^ 2 * (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3)) = 1 + c ^ 2 * w / 3 := by
    calc _ = s ^ 2 * (1 - 4 * c ^ 2 + w * c ^ 2 * s ^ 2 / 3) +
          s ^ 2 * (8 * c ^ 2 + (2 / 3 : ℝ) * w * c ^ 4) +
          c ^ 2 * (-3 + 4 * c ^ 2 + w * c ^ 4 / 3) := by ring
      _ = 1 + c ^ 2 * w / 3 := by rw [hs2]; ring
  have hnum2 : s ^ 2 * ((7 - 76 * c ^ 2 + 76 * c ^ 4) / 3 +
          w * (c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45)) +
        2 * s * (s * (1 - 8 / 3 * c ^ 2)) * (1 - 4 * c ^ 2 + w * (c ^ 2 * s ^ 2 / 3)) -
        2 * (s * c * (-s * c * (46 - 76 * c ^ 2) / 3 +
              w * (-s * c ^ 3 * (45 - 74 * c ^ 2) / 45)) +
            (s * (c * (7 / 3 - 8 / 3 * c ^ 2)) + s * (1 - 8 / 3 * c ^ 2) * c) *
              (-4 * s * c + w * (-s * c ^ 3 / 3))) +
        (c ^ 2 * ((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3 +
            w * (c ^ 4 * (61 - 74 * c ^ 2) / 45)) +
          2 * c * (c * (7 / 3 - 8 / 3 * c ^ 2)) * (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3))) =
      (13 - 19 * c ^ 2) / 3 + (4 / 3 : ℝ) * c ^ 2 * w - (83 / 45 : ℝ) * c ^ 4 * w := by
    calc _ = s ^ 2 * s ^ 2 * (2 / 3 * c ^ 2 * w * (1 - 8 / 3 * c ^ 2)) +
          s ^ 2 * (((7 - 76 * c ^ 2 + 76 * c ^ 4) / 3 +
              w * (c ^ 2 * (30 - 103 * c ^ 2 + 74 * c ^ 4) / 45)) +
            2 * (1 - 8 / 3 * c ^ 2) * (1 - 4 * c ^ 2) +
            2 * c ^ 2 * ((46 - 76 * c ^ 2) / 3 + w * (c ^ 2 * (45 - 74 * c ^ 2) / 45)) +
            2 * c ^ 2 * ((7 / 3 - 8 / 3 * c ^ 2) + (1 - 8 / 3 * c ^ 2)) * (4 + w * (c ^ 2 / 3))) +
          (c ^ 2 * ((-20 + 92 * c ^ 2 - 76 * c ^ 4) / 3 + w * (c ^ 4 * (61 - 74 * c ^ 2) / 45)) +
            2 * c ^ 2 * (7 / 3 - 8 / 3 * c ^ 2) * (-3 + 4 * c ^ 2 + w * (c ^ 4 / 3))) := by ring
      _ = _ := by rw [hs2]; ring
  have hnum : IsOrder4 (fun ϱ ↦
      dimlessDrift2 ϱ θ 0 ^ 2 * dimlessPlaneMatrix ϱ θ ratioLam 1 1 -
        2 * dimlessDrift2 ϱ θ 0 * dimlessDrift2 ϱ θ 1 * dimlessPlaneMatrix ϱ θ ratioLam 0 1 +
        dimlessDrift2 ϱ θ 1 ^ 2 * dimlessPlaneMatrix ϱ θ ratioLam 0 0)
      (1 + c ^ 2 * w / 3)
      ((13 - 19 * c ^ 2) / 3 + (4 / 3 : ℝ) * c ^ 2 * w - (83 / 45 : ℝ) * c ^ 4 * w) :=
    ((((hm0.sq.mul h11).sub (((hm0.mul hm1).mul h01).smul 2)).add (hm1.sq.mul h00)).congr_coeff
      hnum0 hnum2).congr_left fun _ ↦ by ring
  have hdet0_ne : -3 - c ^ 2 * w ≠ 0 := by
    have : 0 ≤ c ^ 2 * w := by dsimp [w]; positivity
    linarith
  refine (hnum.div_of_eq hdet hdet0_ne (q₀ := -(1 / 3 : ℝ))
    (q₂ := -(1 / 135 : ℝ) * (15 * c ^ 2 - 10 + (c ^ 4 / 3) * w)) (by ring) (by ring)).congr_left
    fun ϱ ↦ ?_
  have h10 : dimlessPlaneMatrix ϱ θ ratioLam 1 0 = dimlessPlaneMatrix ϱ θ ratioLam 0 1 := by
    simp [dimlessPlaneMatrix_apply]
  rw [dimlessEllipsoidMu_def, highDistEllipsoidMuApprox_def,
    fin2_symm_quad_inv (dimlessPlaneMatrix ϱ θ ratioLam) h10]
  dsimp [c, w]; ring

/-! ### Physical `D \to \infty` Corollaries at Fixed Aperture `L > 0` -/

private lemma tendsto_inv_dist (L : ℝ) (hL : 0 < L) :
    Tendsto (fun D : ℝ ↦ L / D) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa using (tendsto_const_nhds (x := L)).div_atTop tendsto_id, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  exact div_pos hL hD

/-- Physical high-distance (`D \to \infty`) expansion of `D^2 \gamma_1` at fixed aperture `L > 0`
and elevation angle `\theta \in (-\pi/2, \pi/2)`. -/
theorem holoTransverseCurvature_highDist_expansion (L θ : ℝ) (hL : 0 < L)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun D : ℝ ↦ D ^ 2 * holoTransverseCurvature L (D * Real.sin θ) (D * Real.cos θ) -
      (2 + (5 - 16 * Real.cos θ ^ 2 / 3) * (L / D) ^ 2))
      =O[atTop] (fun D : ℝ ↦ (L / D) ^ 4) := by
  refine ((dimlessGamma1_expansion θ hθ).comp_tendsto (tendsto_inv_dist L hL)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  dsimp [Function.comp]
  rw [dimlessGamma1_eq L D (D * Real.sin θ) (D * Real.cos θ) (L / D) θ hD rfl rfl rfl]

/-- Physical high-distance (`D \to \infty`) entrywise expansion of `D^2 \mathcal{M}_2` at fixed
aperture `L > 0`, wavelength `\lambda`, and elevation angle `\theta \in (-\pi/2, \pi/2)`. -/
theorem holoPlaneMatrix_highDist_expansion (L lam θ : ℝ) (hL : 0 < L)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (i j : Fin 2) :
    (fun D : ℝ ↦ D ^ 2 * holoPlaneMatrix L lam (D * Real.sin θ) (D * Real.cos θ) i j -
      highDistPlaneMatrixApprox (L / D) θ (L / lam) i j)
      =O[atTop] (fun D : ℝ ↦ (L / D) ^ 4) := by
  refine ((dimlessPlaneMatrix_expansion θ (L / lam) hθ i j).comp_tendsto
    (tendsto_inv_dist L hL)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  have hM : D ^ 2 * holoPlaneMatrix L lam (D * Real.sin θ) (D * Real.cos θ) i j =
      dimlessPlaneMatrix (L / D) θ (L / lam) i j := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j)
      (dimlessPlaneMatrix_eq L D lam (D * Real.sin θ) (D * Real.cos θ) (L / D) θ (L / lam)
        hL hD rfl rfl rfl rfl)
    simpa only [Matrix.smul_apply, smul_eq_mul] using h
  change dimlessPlaneMatrix (L / D) θ (L / lam) i j -
      highDistPlaneMatrixApprox (L / D) θ (L / lam) i j = _
  rw [hM]

/-- Physical high-distance (`D \to \infty`) expansion of the ellipsoid level parameter `\mu` at
fixed aperture `L > 0`, wavelength `\lambda`, elevation angle `\theta \in (-\pi/2, \pi/2)`, and
threshold `\kappa`. -/
theorem holoEllipsoidMu_highDist_expansion (L lam θ kappa : ℝ) (hL : 0 < L)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun D : ℝ ↦ holoEllipsoidMu L lam (D * Real.sin θ) (D * Real.cos θ) kappa -
      highDistEllipsoidMuApprox (L / D) θ (L / lam) kappa)
      =O[atTop] (fun D : ℝ ↦ (L / D) ^ 4) := by
  refine ((dimlessEllipsoidMu_expansion θ (L / lam) kappa hθ).comp_tendsto
    (tendsto_inv_dist L hL)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  dsimp [Function.comp]
  rw [dimlessEllipsoidMu_eq L D lam (D * Real.sin θ) (D * Real.cos θ) (L / D) θ (L / lam) kappa
    hL hD rfl rfl rfl rfl]

end Papers.arxiv_2502_07318
