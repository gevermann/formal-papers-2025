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

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2507_16554.Defs
public import Papers.arxiv_2507_16554.InverseProblem
public import Papers.arxiv_2507_16554.NsbfConvergence
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Analysis.Complex.Rectangle
public import TauCeti.Analysis.Contour.Curve.Rectangle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2507_16554.DirectProblem
import Papers.arxiv_2507_16554.LiouvilleTransform
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# TEP Characteristic Function Convergence, Rouché Approximation, and Inverse Residuals

This module proves the Section 4 convergence theorems for the direct and inverse spherically
symmetric transmission eigenvalue problems unconditionally under standard Lean axioms:

1. Hyperbolic-cosine strip bounds for `cos`, `sin`, and `complexSinc`.
2. Quantitative uniform horizontal-strip approximation of both `D₀(k)` by
   `n(0)^{-1/4} D_{0,N}(k)` (`tepApproxD0`) and `n(0)^{1/4} D₀(k)` by `D_{0,N}(k)`
   (`tepApproxScaledD0`) on `|Im k| ≤ C`.
3. Eventual zero-count equality on closed balls (`approxProp_ball_eventually_of_admissible`),
   along closed piecewise-`C¹` contours (`approxProp_contour_eventually_of_admissible`) in
   open convex subsets of `|Im k| < C`, and on closed rectangles
   (`approxProp_rect_eventually_of_admissible`) via Rouché's theorem (`approxProp`).
4. Convergence to `0` of the linear-system residuals (`deltaLinearEqResidual`,
   `reducedInverseEqResidual`, and uniformly on strips `interiorCoeffEqResidual`) evaluated at the
   true NSBF coefficients (`algo_delta`, `NewSystemReduced`, `eq:LAstSystem`).

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Section 4.1 (`approxProp`, `RemarkPrincipleAlg`, `RemarkSplines`) and
  Section 4.2 (`eq:MainApprox3`, `NewSystemReduced`, `eq:LAstSystem`).

## Formalization Notes

* Because `eq:NewCharEq` (line 290) omits `n(0)^{-1/4}`, `tepApproxScaledD0` (`truncCharFuncD0`
  at `(tepCosCoeff n, tepSinCoeff n)`) approximates `n(0)^{1/4} D₀(k)` rather than `D₀(k)`,
  whereas `tepApproxD0` approximates `D₀(k)` directly; both share the exact zeros and
  multiplicities of `charFuncD0 n`.
-/

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_16554

public section

/-! ### TEP Endpoint NSBF Approximations and Strip Bounds -/

/-- Endpoint cosine-type NSBF coefficient `g_m(δ)` for the transformed TEP potential `p(ζ)`. -/
noncomputable def tepCosCoeff (n : ℝ → ℝ) (m : ℕ) : ℂ :=
  slNsbfCosCoeff (liouvilleDelta n) (liouvillePotential n) (liouvilleDelta n) m

theorem tepCosCoeff_apply (n : ℝ → ℝ) (m : ℕ) :
    tepCosCoeff n m =
      slNsbfCosCoeff (liouvilleDelta n) (liouvillePotential n) (liouvilleDelta n) m := by
  simp [tepCosCoeff]

theorem tepCosCoeff_def (n : ℝ → ℝ) :
    tepCosCoeff n =
      slNsbfCosCoeff (liouvilleDelta n) (liouvillePotential n) (liouvilleDelta n) := by
  ext m; exact tepCosCoeff_apply n m

/-- Endpoint sine-type NSBF coefficient `s_m(δ)` for the transformed TEP potential `p(ζ)`. -/
noncomputable def tepSinCoeff (n : ℝ → ℝ) (m : ℕ) : ℂ :=
  slNsbfSinCoeff (liouvilleDelta n) (liouvillePotential n) (liouvilleDelta n) m

theorem tepSinCoeff_apply (n : ℝ → ℝ) (m : ℕ) :
    tepSinCoeff n m =
      slNsbfSinCoeff (liouvilleDelta n) (liouvillePotential n) (liouvilleDelta n) m := by
  simp [tepSinCoeff]

theorem tepSinCoeff_def (n : ℝ → ℝ) :
    tepSinCoeff n =
      slNsbfSinCoeff (liouvilleDelta n) (liouvillePotential n) (liouvilleDelta n) := by
  ext m; exact tepSinCoeff_apply n m

/-- Unscaled truncated TEP characteristic function `D_{0,N}(k)` evaluated at the true endpoint
NSBF coefficients `(tepCosCoeff n, tepSinCoeff n)`, approximating `n(0)^{1/4} D₀(k)`. -/
noncomputable def tepApproxScaledD0 (n : ℝ → ℝ) (N : ℕ) (k : ℂ) : ℂ :=
  truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) k

theorem tepApproxScaledD0_apply (n : ℝ → ℝ) (N : ℕ) (k : ℂ) :
    tepApproxScaledD0 n N k = truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) k := by
  simp [tepApproxScaledD0]

/-- Properly normalized truncated TEP characteristic function `n(0)^{-1/4} D_{0,N}(k)`
converging directly to `D₀(k)`. -/
noncomputable def tepApproxD0 (n : ℝ → ℝ) (N : ℕ) (k : ℂ) : ℂ :=
  ((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) * tepApproxScaledD0 n N k

theorem tepApproxD0_apply (n : ℝ → ℝ) (N : ℕ) (k : ℂ) :
    tepApproxD0 n N k =
      ((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ) * tepApproxScaledD0 n N k := by
  simp [tepApproxD0]

/-- Hyperbolic-cosine strip bound `‖cos z‖ ≤ cosh(Im z)`. -/
theorem norm_cos_le_cosh (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by simp [Complex.norm_exp]
  have h2 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by simp [Complex.norm_exp]
  calc ‖(Complex.exp (z * I) + Complex.exp (-z * I)) / 2‖
      = ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ / 2 := by simp
    _ ≤ (‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
    _ = Real.cosh z.im := by rw [h1, h2, Real.cosh_eq, add_comm]

/-- Hyperbolic-cosine strip bound `‖sin z‖ ≤ cosh(Im z)`. -/
theorem norm_sin_le_cosh (z : ℂ) : ‖Complex.sin z‖ ≤ Real.cosh z.im := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by simp [Complex.norm_exp]
  have h2 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by simp [Complex.norm_exp]
  calc ‖(Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2‖
      = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2 := by simp
    _ ≤ (‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
    _ = Real.cosh z.im := by rw [h1, h2, Real.cosh_eq]

private lemma real_cosh_le_cosh_of_abs_le {y C : ℝ} (hy : |y| ≤ C) :
    Real.cosh y ≤ Real.cosh C := by
  rw [← Real.cosh_abs y, Real.cosh_eq, Real.cosh_eq]
  have hprod : 0 ≤ (Real.exp C - Real.exp |y|) * (1 - Real.exp (-(|y| + C))) := by
    have h1 : 0 ≤ Real.exp C - Real.exp |y| := sub_nonneg.mpr (Real.exp_le_exp.mpr hy)
    have h2 : 0 ≤ 1 - Real.exp (-(|y| + C)) := by
      have : Real.exp (-(|y| + C)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by linarith [abs_nonneg y]))
      linarith
    exact mul_nonneg h1 h2
  have hexp : Real.exp (-|y|) - Real.exp (-C) =
      Real.exp (-(|y| + C)) * (Real.exp C - Real.exp |y|) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  nlinarith

/-- Hyperbolic-cosine strip bound `‖complexSinc z‖ ≤ cosh(max C 1)` for `|Im z| ≤ C`. -/
theorem norm_complexSinc_le_cosh {C : ℝ} {z : ℂ} (hz : |z.im| ≤ C) :
    ‖complexSinc z‖ ≤ Real.cosh (max C 1) := by
  refine norm_le_strip_of_mul_norm_le differentiable_complexSinc (fun w hw ↦ ?_) z hz
  rw [mul_complexSinc]
  exact (norm_sin_le_cosh w).trans (real_cosh_le_cosh_of_abs_le hw)

/-- Quantitative uniform horizontal-strip approximation of both `D₀(k)` by `tepApproxD0 n N k`
and `n(0)^{1/4} D₀(k)` by `tepApproxScaledD0 n N k`. -/
theorem charFuncD0_uniform_strip_approx {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℂ, |k.im| ≤ C →
      ‖charFuncD0 n k - tepApproxD0 n N k‖ < ε ∧
        ‖((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ) * charFuncD0 n k -
            tepApproxScaledD0 n N k‖ < ε := by
  intro C hC ε hε
  set δ := liouvilleDelta n
  set p := liouvillePotential n
  have hδ := liouvilleDelta_pos hn
  have hp := memLp_liouvillePotential hn
  have hδmem : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  obtain ⟨eps1, _, hlim1, hbd1⟩ := sl_uniform_strip_approx hδ.le hp
  obtain ⟨eps2, _, hlim2, hbd2⟩ := slS_uniform_strip_approx hδ.le hp
  let CA : ℝ := ‖((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ)‖ * Real.cosh (max C 1)
  let CB : ℝ := Real.cosh (max C 1) / ‖((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ)‖ +
    ‖((derivWithin n (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ)‖ * Real.cosh (max C 1) /
      (4 * ‖((Real.rpow (n 1) (5 / 4 : ℝ) : ℝ) : ℂ)‖)
  let K0 : ℝ := max ‖((Real.rpow (n 0) (-(1 / 4 : ℝ)) : ℝ) : ℂ)‖ 1
  let M1 : ℝ := Real.sinh (C * δ) / C
  let M2 : ℝ := Real.sinh (max C 1 * δ) / max C 1
  have hCA_nn : 0 ≤ CA := by positivity
  have hCB_nn : 0 ≤ CB := by positivity
  have hK0_pos : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM1_nn : 0 ≤ M1 := div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hC.le hδ.le)) hC.le
  have hM2_nn : 0 ≤ M2 :=
    div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (le_trans zero_le_one (le_max_right C 1))
      hδ.le)) (le_trans zero_le_one (le_max_right C 1))
  have hlim_tot : Tendsto
      (fun N : ℕ ↦ K0 * (CA * (eps1 N δ * M1) + CB * (eps2 N δ * M2))) atTop (nhds 0) := by
    have h1 := ((hlim1 δ hδmem).mul_const M1).const_mul CA
    have h2 := ((hlim2 δ hδmem).mul_const M2).const_mul CB
    simpa only [zero_mul, mul_zero, add_zero] using (h1.add h2).const_mul K0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim_tot.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun N hN k hk ↦ ?_⟩
  have hA_bd : ‖charCoeffA n k‖ ≤ CA := by
    rw [charCoeffA_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_complexSinc_le_cosh hk) (norm_nonneg _)
  have hB_bd : ‖charCoeffB n k‖ ≤ CB := by
    rw [charCoeffB_apply, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div]
      exact div_le_div_of_nonneg_right
        ((norm_cos_le_cosh k).trans (real_cosh_le_cosh_of_abs_le (hk.trans (le_max_left C 1))))
        (norm_nonneg _)
    · rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_complexSinc_le_cosh hk) (norm_nonneg _)) (by positivity)
  have hphi_bd : ‖slPhi δ p k δ - nsbfPartialPhi N (tepCosCoeff n) k δ‖ ≤ eps1 N δ * M1 := by
    dsimp only [δ, p, M1]
    rw [tepCosCoeff_def]
    simpa only [mul_div_assoc] using (hbd1 C hC δ hδmem N k hk).2
  have hS_bd : ‖slS δ p k δ - nsbfPartialS N (tepSinCoeff n) k δ‖ ≤ eps2 N δ * M2 := by
    dsimp only [δ, p, M2]
    rw [tepSinCoeff_def]
    simpa only [mul_div_assoc] using (hbd2 C hC δ hδmem N k hk)
  have hdiff_bd :
      ‖(charCoeffA n k * slPhi δ p k δ + charCoeffB n k * slS δ p k δ) -
        (charCoeffA n k * nsbfPartialPhi N (tepCosCoeff n) k δ +
          charCoeffB n k * nsbfPartialS N (tepSinCoeff n) k δ)‖ ≤
        CA * (eps1 N δ * M1) + CB * (eps2 N δ * M2) := by
    have hdiff_eq : (charCoeffA n k * slPhi δ p k δ + charCoeffB n k * slS δ p k δ) -
        (charCoeffA n k * nsbfPartialPhi N (tepCosCoeff n) k δ +
          charCoeffB n k * nsbfPartialS N (tepSinCoeff n) k δ) =
        charCoeffA n k * (slPhi δ p k δ - nsbfPartialPhi N (tepCosCoeff n) k δ) +
        charCoeffB n k * (slS δ p k δ - nsbfPartialS N (tepSinCoeff n) k δ) := by ring
    rw [hdiff_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hA_bd hphi_bd (norm_nonneg _) hCA_nn)
      (mul_le_mul hB_bd hS_bd (norm_nonneg _) hCB_nn)
  have hscaled_bd :
      ‖((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ) * charFuncD0 n k -
          tepApproxScaledD0 n N k‖ ≤
        CA * (eps1 N δ * M1) + CB * (eps2 N δ * M2) := by
    have hn0 : 0 < n 0 := hn.pos ⟨le_rfl, zero_le_one⟩
    have hcancel : Real.rpow (n 0) (1 / 4 : ℝ) * Real.rpow (n 0) (-(1 / 4 : ℝ)) = 1 := by
      rw [Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_add hn0]; norm_num
    have hmul_eq : ((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ) * charFuncD0 n k =
        charCoeffA n k * slPhi δ p k δ + charCoeffB n k * slS δ p k δ := by
      rw [charFuncD0_eq_fundamental hn k, ← mul_assoc, ← Complex.ofReal_mul, hcancel,
        Complex.ofReal_one, one_mul]
    rw [hmul_eq, tepApproxScaledD0_apply, truncCharFuncD0_apply]
    exact hdiff_bd
  have hlt := hN₀ N hN
  have h1_lt : ‖((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ) * charFuncD0 n k -
      tepApproxScaledD0 n N k‖ < ε := by
    have hle1 : CA * (eps1 N δ * M1) + CB * (eps2 N δ * M2) ≤
        K0 * (CA * (eps1 N δ * M1) + CB * (eps2 N δ * M2)) :=
      le_mul_of_one_le_left
        (add_nonneg (mul_nonneg hCA_nn ((norm_nonneg _).trans hphi_bd))
          (mul_nonneg hCB_nn ((norm_nonneg _).trans hS_bd))) (le_max_right _ _)
    exact hscaled_bd.trans_lt (hle1.trans_lt hlt)
  have h0_lt : ‖charFuncD0 n k - tepApproxD0 n N k‖ < ε := by
    rw [tepApproxD0_apply, charFuncD0_eq_fundamental hn k, tepApproxScaledD0_apply,
      truncCharFuncD0_apply, ← mul_sub, norm_mul]
    exact (mul_le_mul (le_max_left _ _) hdiff_bd (norm_nonneg _) hK0_pos.le).trans_lt hlt
  exact ⟨h0_lt, h1_lt⟩

/-! ### Rouché Zero-Counting Approximation for Admissible Indices (`approxProp`) -/

/-- Multiplying an analytic function by a nonzero constant preserves `analyticOrderNatAt`. -/
theorem analyticOrderNatAt_const_mul {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) :
    analyticOrderNatAt (fun z ↦ c * f z) z₀ = analyticOrderNatAt f z₀ := by
  have hord : analyticOrderAt ((fun _ : ℂ ↦ c) • f) z₀ = analyticOrderAt f z₀ := by
    rw [analyticOrderAt_smul analyticAt_const hf,
      (analyticAt_const.analyticOrderAt_eq_zero.mpr hc), zero_add]
  have hfun : (fun z ↦ c * f z) = (fun _ : ℂ ↦ c) • f := rfl
  simpa only [analyticOrderNatAt, hfun] using congrArg ENat.toNat hord

/-- Proposition `approxProp` applied to an admissible refractive index `n` on a closed ball
`Metric.closedBall c R ⊆ {k : ℂ | |k.im| < C}`, equating zero counts of `charFuncD0 n` and the
truncated approximation `tepApproxScaledD0 n N`. -/
theorem approxProp_ball_of_admissible {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {N : ℕ} {C ε : ℝ} {c : ℂ} {R : ℝ}
    (hsub : Metric.closedBall c R ⊆ {k : ℂ | |k.im| < C})
    (happrox : ∀ k : ℂ, |k.im| < C →
      ‖((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ) * charFuncD0 n k -
          tepApproxScaledD0 n N k‖ < ε)
    (hsphere : ∀ k ∈ Metric.sphere c R, ε < ‖tepApproxScaledD0 n N k‖) :
    (∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (charFuncD0 n) k) =
      ∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (tepApproxScaledD0 n N) k := by
  let sc : ℂ := ((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ)
  have hsc : sc ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hn.pos ⟨le_rfl, zero_le_one⟩) _).ne'
  have hD0_an : AnalyticOnNhd ℂ (fun k ↦ sc * charFuncD0 n k) (Metric.closedBall c R) :=
    fun k _ ↦ analyticAt_const.mul ((differentiable_charFuncD0 hn).analyticAt k)
  have happrox' : ∀ k : ℂ, |k.im| < C →
      ‖sc * charFuncD0 n k - truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) k‖ < ε := by
    simpa only [tepApproxScaledD0_apply] using happrox
  have hsphere' : ∀ k ∈ Metric.sphere c R,
      ε < ‖truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) k‖ := by
    simpa only [tepApproxScaledD0_apply] using hsphere
  have hcount := approxProp_ball hD0_an hsub happrox' hsphere'
  have hcongr : (∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (fun k ↦ sc * charFuncD0 n k) k) =
      ∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (charFuncD0 n) k := by
    refine finsum_congr fun k ↦ ?_
    by_cases hk : k ∈ Metric.ball c R
    · simp only [hk, finsum_true, analyticOrderNatAt_const_mul hsc
        ((differentiable_charFuncD0 hn).analyticAt k)]
    · simp [hk]
  have hcongrR :
      (∑ᶠ k ∈ Metric.ball c R,
        analyticOrderNatAt (truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n)) k) =
      ∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (tepApproxScaledD0 n N) k := by
    refine finsum_congr fun k ↦ ?_
    by_cases hk : k ∈ Metric.ball c R
    · simp only [hk, finsum_true, show tepApproxScaledD0 n N =
        truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) from
          funext (tepApproxScaledD0_apply n N)]
    · simp [hk]
  rw [← hcongr, hcount, hcongrR]

/-- Eventual zero-count equality between `charFuncD0 n` and `tepApproxScaledD0 n N` on any
ball `Metric.closedBall c R` whose boundary sphere is zero-free for `D₀`. -/
theorem approxProp_ball_eventually_of_admissible {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hnonzero : ∀ k ∈ Metric.sphere c R, charFuncD0 n k ≠ 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (charFuncD0 n) k) =
        ∑ᶠ k ∈ Metric.ball c R, analyticOrderNatAt (tepApproxScaledD0 n N) k := by
  let C : ℝ := |c.im| + R + 1
  have hC : 0 < C := by positivity
  have hsub : Metric.closedBall c R ⊆ {k : ℂ | |k.im| < C} := fun k hk ↦ by
    have hk_norm : ‖k - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hk
    have him : |k.im - c.im| ≤ R := (Complex.abs_im_le_norm (k - c)).trans hk_norm
    have htri : |k.im| ≤ |c.im| + |k.im - c.im| := by
      simpa [add_comm] using abs_add_le c.im (k.im - c.im)
    change |k.im| < |c.im| + R + 1
    linarith
  let sc : ℂ := ((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ)
  have hsc : sc ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hn.pos ⟨le_rfl, zero_le_one⟩) _).ne'
  have hcont : ContinuousOn (fun k ↦ ‖sc * charFuncD0 n k‖) (Metric.sphere c R) :=
    (continuous_const.mul (differentiable_charFuncD0 hn).continuous).norm.continuousOn
  have hne : (Metric.sphere c R).Nonempty := by
    refine ⟨c + (R : ℂ), ?_⟩
    simp [Real.norm_of_nonneg hR]
  obtain ⟨k₀, hk₀, hk₀_min⟩ := (isCompact_sphere c R).exists_isMinOn hne hcont
  let m : ℝ := ‖sc * charFuncD0 n k₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (mul_ne_zero hsc (hnonzero k₀ hk₀))
  obtain ⟨N₀, hN₀⟩ := charFuncD0_uniform_strip_approx hn C hC (m / 3) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  refine approxProp_ball_of_admissible hn hsub (ε := m / 3) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · exact (hN₀ N hN k hk.le).2
  · have hkStrip : |k.im| ≤ C := (hsub (Metric.sphere_subset_closedBall hk)).le
    have hdiff := (hN₀ N hN k hkStrip).2
    have hmin : m ≤ ‖sc * charFuncD0 n k‖ := hk₀_min hk
    have htri := norm_add_le (sc * charFuncD0 n k - tepApproxScaledD0 n N k)
      (tepApproxScaledD0 n N k)
    rw [sub_add_cancel] at htri
    linarith

/-- Eventual zero-count equality along any closed piecewise-`C¹` contour `γ` in an open convex
set `U ⊆ {k | |k.im| < C}` avoiding zeros of `D₀` (Proposition `approxProp`, Remarks
`RemarkPrincipleAlg` and `RemarkSplines`). -/
theorem approxProp_contour_eventually_of_admissible {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) {C : ℝ} (hC : 0 < C)
    {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U) (hUC : U ⊆ {k : ℂ | |k.im| < C})
    {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b)
    (hnonzero : ∀ t ∈ uIcc a b, charFuncD0 n (γ t) ≠ 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℂ,
      (∀ k ∈ U, charFuncD0 n k = 0 → k ∈ S) →
      (∀ k ∈ U, tepApproxScaledD0 n N k = 0 → k ∈ S) →
      (∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k *
          (analyticOrderNatAt (charFuncD0 n) k : ℂ)) =
        ∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k *
          (analyticOrderNatAt (tepApproxScaledD0 n N) k : ℂ) := by
  let sc : ℂ := ((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ)
  have hsc : sc ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hn.pos ⟨le_rfl, zero_le_one⟩) _).ne'
  have hcont : ContinuousOn (fun t ↦ ‖sc * charFuncD0 n (γ t)‖) (uIcc a b) :=
    ((continuous_const.mul (differentiable_charFuncD0 hn).continuous).norm.comp_continuousOn
      hγ.continuousOn)
  obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_uIcc.exists_isMinOn ⟨a, left_mem_uIcc⟩ hcont
  let m : ℝ := ‖sc * charFuncD0 n (γ t₀)‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (mul_ne_zero hsc (hnonzero t₀ ht₀))
  obtain ⟨N₀, hN₀⟩ := charFuncD0_uniform_strip_approx hn C hC (m / 3) (by positivity)
  refine ⟨N₀, fun N hN S hS0 hSN ↦ ?_⟩
  have hD0_an : AnalyticOnNhd ℂ (fun k ↦ sc * charFuncD0 n k) U :=
    fun k _ ↦ analyticAt_const.mul ((differentiable_charFuncD0 hn).analyticAt k)
  have hS0' : ∀ k ∈ U, sc * charFuncD0 n k = 0 → k ∈ S := by
    intro k hk hzero
    exact hS0 k hk ((mul_eq_zero.mp hzero).resolve_left hsc)
  have hSN' : ∀ k ∈ U,
      truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) k = 0 → k ∈ S := by
    simpa only [tepApproxScaledD0_apply] using hSN
  have happrox : ∀ k : ℂ, |k.im| < C →
      ‖sc * charFuncD0 n k - truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) k‖ < m / 3 := by
    intro k hk
    rw [← tepApproxScaledD0_apply]
    exact (hN₀ N hN k hk.le).2
  have hγBound : ∀ t ∈ uIcc a b,
      m / 3 < ‖truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) (γ t)‖ := fun t ht ↦ by
    rw [← tepApproxScaledD0_apply]
    have hdiff := (hN₀ N hN (γ t) (hUC (hγU t ht)).le).2
    have hmin : m ≤ ‖sc * charFuncD0 n (γ t)‖ := ht₀_min ht
    have htri := norm_add_le (sc * charFuncD0 n (γ t) - tepApproxScaledD0 n N (γ t))
      (tepApproxScaledD0 n N (γ t))
    rw [sub_add_cancel] at htri
    linarith
  have hcount := approxProp_contour hU hconv hUC hD0_an happrox hS0' hSN' hγ hγU hclosed hγBound
  have hcongr :
      (∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k *
          (analyticOrderNatAt (fun k ↦ sc * charFuncD0 n k) k : ℂ)) =
        ∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k *
          (analyticOrderNatAt (charFuncD0 n) k : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [analyticOrderNatAt_const_mul hsc ((differentiable_charFuncD0 hn).analyticAt k)]
  have hcongrR :
      (∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k *
          (analyticOrderNatAt (truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n)) k : ℂ)) =
        ∑ k ∈ S, TauCeti.Contour.windingNumber γ a b k *
          (analyticOrderNatAt (tepApproxScaledD0 n N) k : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) = tepApproxScaledD0 n N from
      (funext (tepApproxScaledD0_apply n N)).symm]
  rw [← hcongr, hcount, hcongrR]

/-- Eventual winding-weighted zero-count equality between `charFuncD0 n` and
`tepApproxScaledD0 n N` along the counterclockwise boundary `Complex.rectBoundary z w` of any
closed rectangle `Complex.Rectangle z w` whose frontier is zero-free for `D₀`. -/
theorem approxProp_rect_eventually_of_admissible {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) {z w : ℂ}
    (hnonzero : ∀ k ∈ frontier (Complex.Rectangle z w), charFuncD0 n k ≠ 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∑ᶠ k : ℂ, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (charFuncD0 n) k : ℂ)) =
        ∑ᶠ k : ℂ, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
          (analyticOrderNatAt (tepApproxScaledD0 n N) k : ℂ) := by
  let x₀ : ℝ := min z.re w.re
  let x₁ : ℝ := max z.re w.re
  let y₀ : ℝ := min z.im w.im
  let y₁ : ℝ := max z.im w.im
  let C : ℝ := max |y₀ - 1| |y₁ + 1| + 1
  have hC : 0 < C := by positivity
  let U : Set ℂ := Ioo (x₀ - 1) (x₁ + 1) ×ℂ Ioo (y₀ - 1) (y₁ + 1)
  let K : Set ℂ := Icc (x₀ - 1) (x₁ + 1) ×ℂ Icc (y₀ - 1) (y₁ + 1)
  have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hconv : Convex ℝ U := by
    intro a ha b hb s t hs ht hst
    simp only [U, mem_reProdIm, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im] at ha hb ⊢
    exact ⟨convex_Ioo (x₀ - 1) (x₁ + 1) ha.1 hb.1 hs ht hst,
      convex_Ioo (y₀ - 1) (y₁ + 1) ha.2 hb.2 hs ht hst⟩
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hUK : U ⊆ K := fun k hk ↦ ⟨Ioo_subset_Icc_self hk.1, Ioo_subset_Icc_self hk.2⟩
  have hUC : U ⊆ {k : ℂ | |k.im| < C} := fun k hk ↦ by
    have him : k.im ∈ Ioo (y₀ - 1) (y₁ + 1) := hk.2
    change |k.im| < max |y₀ - 1| |y₁ + 1| + 1
    exact abs_lt.mpr
      ⟨by linarith [him.1, neg_abs_le (y₀ - 1), le_max_left |y₀ - 1| |y₁ + 1|],
       by linarith [him.2, le_abs_self (y₁ + 1), le_max_right |y₀ - 1| |y₁ + 1|]⟩
  have hRectU : Complex.Rectangle z w ⊆ U := fun k hk ↦ by
    rcases Set.mem_uIcc.mp hk.1 with hrx | hrx
    · rcases Set.mem_uIcc.mp hk.2 with hry | hry
      · exact ⟨⟨by linarith [min_le_left z.re w.re, hrx.1],
            by linarith [le_max_right z.re w.re, hrx.2]⟩,
          ⟨by linarith [min_le_left z.im w.im, hry.1],
            by linarith [le_max_right z.im w.im, hry.2]⟩⟩
      · exact ⟨⟨by linarith [min_le_left z.re w.re, hrx.1],
            by linarith [le_max_right z.re w.re, hrx.2]⟩,
          ⟨by linarith [min_le_right z.im w.im, hry.1],
            by linarith [le_max_left z.im w.im, hry.2]⟩⟩
    · rcases Set.mem_uIcc.mp hk.2 with hry | hry
      · exact ⟨⟨by linarith [min_le_right z.re w.re, hrx.1],
            by linarith [le_max_left z.re w.re, hrx.2]⟩,
          ⟨by linarith [min_le_left z.im w.im, hry.1],
            by linarith [le_max_right z.im w.im, hry.2]⟩⟩
      · exact ⟨⟨by linarith [min_le_right z.re w.re, hrx.1],
            by linarith [le_max_left z.re w.re, hrx.2]⟩,
          ⟨by linarith [min_le_right z.im w.im, hry.1],
            by linarith [le_max_left z.im w.im, hry.2]⟩⟩
  have hγU : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ∈ U :=
    fun t _ ↦ hRectU (Complex.rectBoundary_mem_rectangle t)
  have hclosed : Complex.rectBoundary z w 0 = Complex.rectBoundary z w 4 := by
    rw [Complex.rectBoundary_zero, Complex.rectBoundary_four]
  have hγ_nz : ∀ t ∈ uIcc (0 : ℝ) 4, charFuncD0 n (Complex.rectBoundary z w t) ≠ 0 :=
    fun t _ ↦ hnonzero _ (Complex.rectBoundary_mem_frontier t)
  obtain ⟨N₀, hN₀⟩ := approxProp_contour_eventually_of_admissible hn hC hU hconv hUC
    (Complex.isPiecewiseC1On_rectBoundary z w) hγU hclosed hγ_nz
  have hz_fr : z ∈ frontier (Complex.Rectangle z w) := by
    rw [Complex.frontier_rectangle]
    exact Or.inl ⟨left_mem_uIcc, Set.mem_insert z.im {w.im}⟩
  have hz_ne : charFuncD0 n z ≠ 0 := hnonzero z hz_fr
  let sc : ℂ := ((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ)
  have hsc : sc ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hn.pos ⟨le_rfl, zero_le_one⟩) _).ne'
  have hz_sc : 0 < ‖sc * charFuncD0 n z‖ := norm_pos_iff.mpr (mul_ne_zero hsc hz_ne)
  obtain ⟨N₁, hN₁⟩ := charFuncD0_uniform_strip_approx hn C hC
    (‖sc * charFuncD0 n z‖ / 2) (by positivity)
  have hz_rect : z ∈ Complex.Rectangle z w := ⟨left_mem_uIcc, left_mem_uIcc⟩
  have hz_strip : |z.im| ≤ C := (hUC (hRectU hz_rect)).le
  refine ⟨max N₀ N₁, fun N hN ↦ ?_⟩
  have hNz : tepApproxScaledD0 n N z ≠ 0 := by
    intro h0
    have hdiff := (hN₁ N (le_trans (le_max_right _ _) hN) z hz_strip).2
    rw [h0, sub_zero] at hdiff
    linarith
  have hF0 : {k ∈ K | charFuncD0 n k = 0}.Finite :=
    (analyticOnNhd_charFuncD0 hn).finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (mem_univ z) hz_ne hK (subset_univ K)
  have hAN : AnalyticOnNhd ℂ (tepApproxScaledD0 n N) univ := fun k _ ↦ by
    rw [show tepApproxScaledD0 n N = truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n) from
      funext (tepApproxScaledD0_apply n N)]
    exact (differentiable_truncCharFuncD0 n N (tepCosCoeff n) (tepSinCoeff n)).analyticAt k
  have hFN : {k ∈ K | tepApproxScaledD0 n N k = 0}.Finite :=
    hAN.finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (mem_univ z) hNz hK (subset_univ K)
  classical
  let S : Finset ℂ := hF0.toFinset ∪ hFN.toFinset
  have hS0 : ∀ k ∈ U, charFuncD0 n k = 0 → k ∈ S := fun k hk hk0 ↦
    Finset.mem_union_left _ (hF0.mem_toFinset.mpr ⟨hUK hk, hk0⟩)
  have hSN : ∀ k ∈ U, tepApproxScaledD0 n N k = 0 → k ∈ S := fun k hk hk0 ↦
    Finset.mem_union_right _ (hFN.mem_toFinset.mpr ⟨hUK hk, hk0⟩)
  have hsum := hN₀ N (le_trans (le_max_left _ _) hN) S hS0 hSN
  have hsupp0 : Function.support (fun k : ℂ ↦
      TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
        (analyticOrderNatAt (charFuncD0 n) k : ℂ)) ⊆ S := by
    intro k hk
    by_contra hkS
    apply hk
    by_cases hkR : k ∈ Complex.Rectangle z w
    · have hk_ne : charFuncD0 n k ≠ 0 := fun hk0 ↦ hkS (hS0 k (hRectU hkR) hk0)
      have han : analyticOrderNatAt (charFuncD0 n) k = 0 := by
        rw [analyticOrderNatAt,
          ((differentiable_charFuncD0 hn).analyticAt k).analyticOrderAt_eq_zero.mpr hk_ne,
          ENat.toNat_zero]
      simp [han]
    · simp [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hkR]
  have hsuppN : Function.support (fun k : ℂ ↦
      TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 k *
        (analyticOrderNatAt (tepApproxScaledD0 n N) k : ℂ)) ⊆ S := by
    intro k hk
    by_contra hkS
    apply hk
    by_cases hkR : k ∈ Complex.Rectangle z w
    · have hk_ne : tepApproxScaledD0 n N k ≠ 0 := fun hk0 ↦ hkS (hSN k (hRectU hkR) hk0)
      have han : analyticOrderNatAt (tepApproxScaledD0 n N) k = 0 := by
        rw [analyticOrderNatAt, (hAN k (mem_univ k)).analyticOrderAt_eq_zero.mpr hk_ne,
          ENat.toNat_zero]
      simp [han]
    · simp [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hkR]
  rw [finsum_eq_sum_of_support_subset _ hsupp0, finsum_eq_sum_of_support_subset _ hsuppN]
  exact hsum

/-! ### Convergence of Inverse Linear-System Residuals (`algo_delta`, `algo_inv`) -/

/-- Norm residual of the `δ`-recovery linear equation `deltaLinearEq` evaluated at the true
NSBF coefficients `(tepCosCoeff n, tepSinCoeff n)`. -/
noncomputable def deltaLinearEqResidual (n : ℝ → ℝ) (N : ℕ) (k : ℂ) : ℂ :=
  tepApproxScaledD0 n N k

theorem deltaLinearEqResidual_apply (n : ℝ → ℝ) (N : ℕ) (k : ℂ) :
    deltaLinearEqResidual n N k = tepApproxScaledD0 n N k := by
  simp [deltaLinearEqResidual]

theorem deltaLinearEqResidual_eq_zero_iff (n : ℝ → ℝ) (N : ℕ) {k : ℂ} (hk : k ≠ 0) :
    deltaLinearEqResidual n N k = 0 ↔
      deltaLinearEq n N (liouvilleDelta n) (tepCosCoeff n) (tepSinCoeff n) k := by
  rw [deltaLinearEqResidual_apply, tepApproxScaledD0_apply,
    ← deltaLinearEq_iff_truncCharFuncD0_eq_zero rfl _ _ hk]

/-- Residual of the reduced inverse linear equation `reducedInverseEq` evaluated at the true
NSBF coefficients `(tepCosCoeff n, tepSinCoeff n)`. -/
noncomputable def reducedInverseEqResidual (n : ℝ → ℝ) (N : ℕ) (k : ℂ) : ℂ :=
  let δ : ℂ := (liouvilleDelta n : ℂ)
  let n0 : ℂ := (invInitN0 n : ℂ)
  let n1 : ℂ := (invInitN1 n : ℂ)
  tepSinCoeff n 0 * ((charCoeffB n k / k) * Complex.sphericalBesselJ 1 (k * δ) +
      charCoeffA n k * (δ * (1 - n0 * n1) / (3 * n0 ^ 2)) *
        Complex.sphericalBesselJ 0 (k * δ)) +
    charCoeffA n k *
      ∑ m ∈ Finset.Ico 1 N, tepCosCoeff n m * Complex.sphericalBesselJ (2 * m) (k * δ) +
    (charCoeffB n k / k) *
      ∑ m ∈ Finset.Ico 1 N, tepSinCoeff n m * Complex.sphericalBesselJ (2 * m + 1) (k * δ) +
    charCoeffA n k *
      (Complex.cos (k * δ) +
        (δ * (1 - n0 * n1) / n0 ^ 2 - 1) * Complex.sphericalBesselJ 0 (k * δ)) +
    charCoeffB n k * (Complex.sin (k * δ) / k)

theorem reducedInverseEqResidual_apply (n : ℝ → ℝ) (N : ℕ) (k : ℂ) :
    reducedInverseEqResidual n N k =
      let δ : ℂ := (liouvilleDelta n : ℂ)
      let n0 : ℂ := (invInitN0 n : ℂ)
      let n1 : ℂ := (invInitN1 n : ℂ)
      tepSinCoeff n 0 * ((charCoeffB n k / k) * Complex.sphericalBesselJ 1 (k * δ) +
          charCoeffA n k * (δ * (1 - n0 * n1) / (3 * n0 ^ 2)) *
            Complex.sphericalBesselJ 0 (k * δ)) +
        charCoeffA n k *
          ∑ m ∈ Finset.Ico 1 N, tepCosCoeff n m * Complex.sphericalBesselJ (2 * m) (k * δ) +
        (charCoeffB n k / k) *
          ∑ m ∈ Finset.Ico 1 N, tepSinCoeff n m * Complex.sphericalBesselJ (2 * m + 1) (k * δ) +
        charCoeffA n k *
          (Complex.cos (k * δ) +
            (δ * (1 - n0 * n1) / n0 ^ 2 - 1) * Complex.sphericalBesselJ 0 (k * δ)) +
        charCoeffB n k * (Complex.sin (k * δ) / k) := by
  simp [reducedInverseEqResidual]

theorem reducedInverseEqResidual_eq_zero_iff (n : ℝ → ℝ) (N : ℕ) (k : ℂ) :
    reducedInverseEqResidual n N k = 0 ↔
      reducedInverseEq n N (tepCosCoeff n) (tepSinCoeff n) k := by
  rw [reducedInverseEqResidual_apply, reducedInverseEq_iff, ← sub_eq_zero]
  dsimp only
  constructor <;> intro h <;> linear_combination h

/-- For any transmission eigenvalue `k`, the residual of `deltaLinearEq` at the true endpoint
NSBF coefficients tends to `0` as `N → ∞`. -/
theorem tendsto_deltaLinearEqResidual_zero {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} (hk : IsTransmissionEigenvalue n k) :
    Tendsto (fun N ↦ deltaLinearEqResidual n N k) atTop (nhds 0) := by
  have hC : 0 < |k.im| + 1 := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := charFuncD0_uniform_strip_approx hn (|k.im| + 1) hC ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hbd := (hN₀ N hN k (by linarith)).2
  rw [isTransmissionEigenvalue_iff.mp hk, mul_zero, zero_sub, norm_neg] at hbd
  simpa [deltaLinearEqResidual_apply, dist_zero_right] using hbd

/-- For any nonzero transmission eigenvalue `k ≠ 0`, the residual of `reducedInverseEq` at the
true endpoint NSBF coefficients tends to `0` as `N → ∞`. -/
theorem tendsto_reducedInverseEqResidual_zero {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} (hk : IsTransmissionEigenvalue n k) (hk0 : k ≠ 0) :
    Tendsto (fun N ↦ reducedInverseEqResidual n N k) atTop (nhds 0) := by
  have hδ := liouvilleDelta_pos hn
  have hrel := endpointRelCoefs_slCoeffs hn
  rw [← slNsbfCosCoeff_zero_eq hδ.le (memLp_liouvillePotential hn) ⟨hδ.le, le_rfl⟩,
    ← slNsbfSinCoeff_zero_eq hδ.le (memLp_liouvillePotential hn) ⟨hδ, le_rfl⟩] at hrel
  have heq : ∀ N ≥ 1, reducedInverseEqResidual n N k = deltaLinearEqResidual n N k := fun N hN ↦ by
    rw [deltaLinearEqResidual_apply, tepApproxScaledD0_apply, truncCharFuncD0_apply,
      nsbfPartialPhi_apply, nsbfPartialS_of_ne_zero N _ hk0 (liouvilleDelta n),
      Finset.sum_range_eq_add_Ico _ hN, Finset.sum_range_eq_add_Ico _ hN]
    rw [endpointRelCoefs_iff] at hrel
    rw [reducedInverseEqResidual_apply]
    dsimp only
    rw [tepCosCoeff_apply, hrel, tepSinCoeff_apply]
    simp only [Nat.mul_zero, zero_add]
    ring
  refine (tendsto_deltaLinearEqResidual_zero hn hk).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (heq N hN).symm

/-- Residual of the interior NSBF coefficient equation `eq:LAstSystem` evaluated at the true
NSBF coefficients for potential `q ∈ L²(0, L)` and interior point `ζ ∈ [0, L]`. -/
noncomputable def interiorCoeffEqResidual (L : ℝ) (q : ℝ → ℝ) (N : ℕ) (ζ : ℝ) (k : ℂ) : ℂ :=
  nsbfPartialT N L (slNsbfTCoeff L q ζ) k ζ -
    (nsbfPartialPhi N (slNsbfCosCoeff L q L) k L *
        nsbfPartialS N (slNsbfSinCoeff L q ζ) k ζ -
      nsbfPartialPhi N (slNsbfCosCoeff L q ζ) k ζ *
        nsbfPartialS N (slNsbfSinCoeff L q L) k L)

theorem interiorCoeffEqResidual_apply (L : ℝ) (q : ℝ → ℝ) (N : ℕ) (ζ : ℝ) (k : ℂ) :
    interiorCoeffEqResidual L q N ζ k =
      nsbfPartialT N L (slNsbfTCoeff L q ζ) k ζ -
        (nsbfPartialPhi N (slNsbfCosCoeff L q L) k L *
            nsbfPartialS N (slNsbfSinCoeff L q ζ) k ζ -
          nsbfPartialPhi N (slNsbfCosCoeff L q ζ) k ζ *
            nsbfPartialS N (slNsbfSinCoeff L q L) k L) := by
  simp [interiorCoeffEqResidual]

theorem interiorCoeffEqResidual_eq_zero_iff (L : ℝ) (q : ℝ → ℝ) (N : ℕ) (ζ : ℝ)
    {k : ℂ} (hk : k ≠ 0) :
    interiorCoeffEqResidual L q N ζ k = 0 ↔
      interiorCoeffEq N L ζ (slNsbfCosCoeff L q L) (slNsbfSinCoeff L q L)
        (slNsbfTCoeff L q ζ) (slNsbfCosCoeff L q ζ) (slNsbfSinCoeff L q ζ) k := by
  rw [interiorCoeffEqResidual_apply, interiorCoeffEq_iff N L ζ _ _ _ _ _ hk, sub_eq_zero]

/-- Uniform horizontal-strip convergence to `0` of the interior coefficient equation residual
`interiorCoeffEqResidual` (`eq:LAstSystem`) for every `q ∈ L²(0, L)`, `ζ ∈ [0, L]`, and strip
`|Im k| ≤ C`. -/
theorem tendsto_interiorCoeffEqResidual_zero {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {ζ : ℝ} (hζ : ζ ∈ Icc 0 L)
    {C : ℝ} (hC : 0 < C) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℂ, |k.im| ≤ C →
      ‖interiorCoeffEqResidual L q N ζ k‖ < ε := by
  intro ε hε
  obtain ⟨e1, _, hlim1, hbd1⟩ := sl_uniform_strip_approx hL hq
  obtain ⟨e2, _, hlim2, hbd2⟩ := slS_uniform_strip_approx hL hq
  obtain ⟨eT, _, hlimT, hbdT⟩ := slT_uniform_strip_approx hL hq
  have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  let M1L := Real.sinh (C * L) / C
  let M1ζ := Real.sinh (C * ζ) / C
  let M2L := Real.sinh (max C 1 * L) / max C 1
  let M2ζ := Real.sinh (max C 1 * ζ) / max C 1
  let MTζ := Real.sinh (max C 1 * (L - ζ)) / max C 1
  let KSL : ℝ := e2 0 L * M2L + L * Real.cosh (max (C * L) 1)
  let KSζ : ℝ := e2 0 ζ * M2ζ + ζ * Real.cosh (max (C * ζ) 1)
  let KφL : ℝ := e1 0 L * M1L + Real.cosh (C * L)
  let Kφζ : ℝ := e1 0 ζ * M1ζ + Real.cosh (C * ζ)
  have hsinc_mul_bd (x : ℝ) (hx0 : 0 ≤ x) {k : ℂ} (hk : |k.im| ≤ C) :
      ‖complexSinc (k * (x : ℂ))‖ ≤ Real.cosh (max (C * x) 1) := by
    refine norm_complexSinc_le_cosh ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      abs_mul, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right hk hx0
  have hSL_bd : ∀ k : ℂ, |k.im| ≤ C → ‖slS L q k L‖ ≤ KSL := fun k hk ↦ by
    have h0 := hbd2 C hC L hLmem 0 k hk
    have hbase : ‖nsbfPartialS 0 (slNsbfSinCoeff L q L) k L‖ ≤ L * Real.cosh (max (C * L) 1) := by
      rw [nsbfPartialS_apply, Finset.range_zero, Finset.sum_empty, add_zero, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hL]
      exact mul_le_mul_of_nonneg_left (hsinc_mul_bd L hL hk) hL
    have htri := norm_add_le (slS L q k L - nsbfPartialS 0 (slNsbfSinCoeff L q L) k L)
      (nsbfPartialS 0 (slNsbfSinCoeff L q L) k L)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add (by simpa [M2L, mul_div_assoc] using h0) hbase)
  have hSζ_bd : ∀ k : ℂ, |k.im| ≤ C → ‖slS L q k ζ‖ ≤ KSζ := fun k hk ↦ by
    have h0 := hbd2 C hC ζ hζ 0 k hk
    have hbase : ‖nsbfPartialS 0 (slNsbfSinCoeff L q ζ) k ζ‖ ≤ ζ * Real.cosh (max (C * ζ) 1) := by
      rw [nsbfPartialS_apply, Finset.range_zero, Finset.sum_empty, add_zero, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hζ.1]
      exact mul_le_mul_of_nonneg_left (hsinc_mul_bd ζ hζ.1 hk) hζ.1
    have htri := norm_add_le (slS L q k ζ - nsbfPartialS 0 (slNsbfSinCoeff L q ζ) k ζ)
      (nsbfPartialS 0 (slNsbfSinCoeff L q ζ) k ζ)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add (by simpa [M2ζ, mul_div_assoc] using h0) hbase)
  have hcos_mul_bd (x : ℝ) (hx0 : 0 ≤ x) {k : ℂ} (hk : |k.im| ≤ C) :
      ‖Complex.cos (k * (x : ℂ))‖ ≤ Real.cosh (C * x) := by
    have him : |(k * (x : ℂ)).im| ≤ C * x := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        abs_mul, abs_of_nonneg hx0]
      exact mul_le_mul_of_nonneg_right hk hx0
    exact (norm_cos_le_cosh _).trans (real_cosh_le_cosh_of_abs_le him)
  have hφL_bd : ∀ k : ℂ, |k.im| ≤ C → ‖slPhi L q k L‖ ≤ KφL := fun k hk ↦ by
    have h0 := (hbd1 C hC L hLmem 0 k hk).2
    have hbase : ‖nsbfPartialPhi 0 (slNsbfCosCoeff L q L) k L‖ ≤ Real.cosh (C * L) := by
      rw [nsbfPartialPhi_apply, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hcos_mul_bd L hL hk
    have htri := norm_add_le (slPhi L q k L - nsbfPartialPhi 0 (slNsbfCosCoeff L q L) k L)
      (nsbfPartialPhi 0 (slNsbfCosCoeff L q L) k L)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add (by simpa [M1L, mul_div_assoc] using h0) hbase)
  have hφζ_bd : ∀ k : ℂ, |k.im| ≤ C → ‖slPhi L q k ζ‖ ≤ Kφζ := fun k hk ↦ by
    have h0 := (hbd1 C hC ζ hζ 0 k hk).2
    have hbase : ‖nsbfPartialPhi 0 (slNsbfCosCoeff L q ζ) k ζ‖ ≤ Real.cosh (C * ζ) := by
      rw [nsbfPartialPhi_apply, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hcos_mul_bd ζ hζ.1 hk
    have htri := norm_add_le (slPhi L q k ζ - nsbfPartialPhi 0 (slNsbfCosCoeff L q ζ) k ζ)
      (nsbfPartialPhi 0 (slNsbfCosCoeff L q ζ) k ζ)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add (by simpa [M1ζ, mul_div_assoc] using h0) hbase)
  let B (N : ℕ) : ℝ :=
    eT N ζ * MTζ + e1 N L * M1L * KSζ + (KφL + e1 N L * M1L) * (e2 N ζ * M2ζ) +
      e1 N ζ * M1ζ * KSL + (Kφζ + e1 N ζ * M1ζ) * (e2 N L * M2L)
  have ht_T : Tendsto (fun N ↦ eT N ζ * MTζ) atTop (nhds 0) := by
    simpa only [zero_mul] using (hlimT ζ hζ).mul_const MTζ
  have ht_φL : Tendsto (fun N ↦ e1 N L * M1L) atTop (nhds 0) := by
    simpa only [zero_mul] using (hlim1 L hLmem).mul_const M1L
  have ht_φζ : Tendsto (fun N ↦ e1 N ζ * M1ζ) atTop (nhds 0) := by
    simpa only [zero_mul] using (hlim1 ζ hζ).mul_const M1ζ
  have ht_SL : Tendsto (fun N ↦ e2 N L * M2L) atTop (nhds 0) := by
    simpa only [zero_mul] using (hlim2 L hLmem).mul_const M2L
  have ht_Sζ : Tendsto (fun N ↦ e2 N ζ * M2ζ) atTop (nhds 0) := by
    simpa only [zero_mul] using (hlim2 ζ hζ).mul_const M2ζ
  have hB_lim : Tendsto B atTop (nhds 0) := by
    have h1 := ht_T.add (ht_φL.mul_const KSζ)
    have h2 := ((tendsto_const_nhds (x := KφL)).add ht_φL).mul ht_Sζ
    have h3 := ht_φζ.mul_const KSL
    have h4 := ((tendsto_const_nhds (x := Kφζ)).add ht_φζ).mul ht_SL
    simpa only [B, zero_add, add_zero, zero_mul, mul_zero] using (((h1.add h2).add h3).add h4)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hB_lim.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun N hN k hk ↦ ?_⟩
  let φL := slPhi L q k L; let φζ := slPhi L q k ζ
  let SL := slS L q k L; let Sζ := slS L q k ζ
  let φNL := nsbfPartialPhi N (slNsbfCosCoeff L q L) k L
  let φNζ := nsbfPartialPhi N (slNsbfCosCoeff L q ζ) k ζ
  let SNL := nsbfPartialS N (slNsbfSinCoeff L q L) k L
  let SNζ := nsbfPartialS N (slNsbfSinCoeff L q ζ) k ζ
  let TNζ := nsbfPartialT N L (slNsbfTCoeff L q ζ) k ζ
  have hsplit : interiorCoeffEqResidual L q N ζ k =
      (TNζ - slT L q k ζ) - (φNL - φL) * Sζ - φNL * (SNζ - Sζ) +
        (φNζ - φζ) * SL + φNζ * (SNL - SL) := by
    simp only [interiorCoeffEqResidual_apply, slT_def, φL, φζ, SL, Sζ, φNL, φNζ, SNL, SNζ, TNζ]
    ring
  have heT : ‖TNζ - slT L q k ζ‖ ≤ eT N ζ * MTζ := by
    rw [norm_sub_rev]
    simpa [TNζ, MTζ, mul_div_assoc] using hbdT C hC ζ hζ N k hk
  have heφL : ‖φNL - φL‖ ≤ e1 N L * M1L := by
    rw [norm_sub_rev]
    simpa [φNL, φL, M1L, mul_div_assoc] using (hbd1 C hC L hLmem N k hk).2
  have heφζ : ‖φNζ - φζ‖ ≤ e1 N ζ * M1ζ := by
    rw [norm_sub_rev]
    simpa [φNζ, φζ, M1ζ, mul_div_assoc] using (hbd1 C hC ζ hζ N k hk).2
  have heSL : ‖SNL - SL‖ ≤ e2 N L * M2L := by
    rw [norm_sub_rev]
    simpa [SNL, SL, M2L, mul_div_assoc] using hbd2 C hC L hLmem N k hk
  have heSζ : ‖SNζ - Sζ‖ ≤ e2 N ζ * M2ζ := by
    rw [norm_sub_rev]
    simpa [SNζ, Sζ, M2ζ, mul_div_assoc] using hbd2 C hC ζ hζ N k hk
  have hφNL_bd : ‖φNL‖ ≤ KφL + e1 N L * M1L := by
    have htri := norm_add_le (φNL - φL) φL
    rw [sub_add_cancel] at htri
    linarith [hφL_bd k hk]
  have hφNζ_bd : ‖φNζ‖ ≤ Kφζ + e1 N ζ * M1ζ := by
    have htri := norm_add_le (φNζ - φζ) φζ
    rw [sub_add_cancel] at htri
    linarith [hφζ_bd k hk]
  have hKφL_nn : 0 ≤ KφL + e1 N L * M1L := (norm_nonneg _).trans hφNL_bd
  have hKφζ_nn : 0 ≤ Kφζ + e1 N ζ * M1ζ := (norm_nonneg _).trans hφNζ_bd
  have ht1 : ‖(φNL - φL) * Sζ‖ ≤ e1 N L * M1L * KSζ := by
    rw [norm_mul]
    exact mul_le_mul heφL (hSζ_bd k hk) (norm_nonneg _) ((norm_nonneg _).trans heφL)
  have ht2 : ‖φNL * (SNζ - Sζ)‖ ≤ (KφL + e1 N L * M1L) * (e2 N ζ * M2ζ) := by
    rw [norm_mul]
    exact mul_le_mul hφNL_bd heSζ (norm_nonneg _) hKφL_nn
  have ht3 : ‖(φNζ - φζ) * SL‖ ≤ e1 N ζ * M1ζ * KSL := by
    rw [norm_mul]
    exact mul_le_mul heφζ (hSL_bd k hk) (norm_nonneg _) ((norm_nonneg _).trans heφζ)
  have ht4 : ‖φNζ * (SNL - SL)‖ ≤ (Kφζ + e1 N ζ * M1ζ) * (e2 N L * M2L) := by
    rw [norm_mul]
    exact mul_le_mul hφNζ_bd heSL (norm_nonneg _) hKφζ_nn
  have hle : ‖interiorCoeffEqResidual L q N ζ k‖ ≤ B N := by
    rw [hsplit]
    calc ‖(TNζ - slT L q k ζ) - (φNL - φL) * Sζ - φNL * (SNζ - Sζ) +
            (φNζ - φζ) * SL + φNζ * (SNL - SL)‖
        ≤ ‖(TNζ - slT L q k ζ) - (φNL - φL) * Sζ - φNL * (SNζ - Sζ) +
            (φNζ - φζ) * SL‖ + ‖φNζ * (SNL - SL)‖ := norm_add_le _ _
      _ ≤ (‖(TNζ - slT L q k ζ) - (φNL - φL) * Sζ - φNL * (SNζ - Sζ)‖ +
            ‖(φNζ - φζ) * SL‖) + ‖φNζ * (SNL - SL)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖(TNζ - slT L q k ζ) - (φNL - φL) * Sζ‖ + ‖φNL * (SNζ - Sζ)‖ +
            ‖(φNζ - φζ) * SL‖) + ‖φNζ * (SNL - SL)‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ ((‖TNζ - slT L q k ζ‖ + ‖(φNL - φL) * Sζ‖) + ‖φNL * (SNζ - Sζ)‖ +
            ‖(φNζ - φζ) * SL‖) + ‖φNζ * (SNL - SL)‖ :=
          add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ B N := by dsimp only [B]; linarith
  exact hle.trans_lt (hN₀ N hN)

end

end Papers.arxiv_2507_16554
