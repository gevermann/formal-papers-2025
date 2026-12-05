module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, "Anderson Acceleration For
   Perturbed Newton Methods", arXiv:2508.12513, https://arxiv.org/abs/2508.12513, DOI:
   https://doi.org/10.3934/acse.2025024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12513.LinearConvergence
public import Papers.arxiv_2508_12513.Superlinear
public import Papers.arxiv_2508_12513.LevenbergMarquardtErrorBound

import PaperLib.Analysis.Calculus.SecondOrderTaylor

/-!
# Anderson-Accelerated Levenberg–Marquardt Theory and Joint Witnesses

Formalizes Section 4.3 (Special Case: Levenberg–Marquardt) of Matt Dallas,
*Anderson Acceleration For Perturbed Newton Methods* (`arXiv:2508.12513`) under standard Lean
axioms, together with concrete 2D intended-domain non-vacuity witnesses exercising both the
singular $2$-regular $\gamma\mathrm{AALM}$ theory and the nonsingular / local-error-bound
$\gamma\mathrm{AALM}$ convergence theory. Local-error-bound trajectory convergence theorems
are proved in `Papers/arxiv_2508_12513/LevenbergMarquardtErrorBound.lean` and re-exported here;
Section 5 benchmark systems are formalized in `Papers/arxiv_2508_12513/Benchmarks.lean`.

## Main declarations

- `lm_localErrorBound_of_nonsingular`, `lm_quadratic_convergence_under_localErrorBound`,
  `lm_quadratic_convergence_nonsingular`, `gammaAALM_quadratic_preservation_nonsingular`:
  Section 4.3 local error bound, Kanzow–Yamashita–Fukushima quadratic convergence
  (`[KaYaFu04, Thm 2.6]`), and $\gamma$-safeguarded AALM order preservation (`lines 390–400`).
- `not_isLocalErrorBoundOn_of_twoRegular`, `not_isLocalErrorBoundOn_of_isolated_singular`:
  failure of the local error bound condition at a $2$-regular or isolated singular zero
  (`[IzKuSo18-1, Prop 1]`, lines 76 and 399).
- `lm_twoRegular_pnm_assumptions`, `theorem_gammaAALM_twoRegular_convergence`: verification of
  `PaperTwoRegularAssumptions` for Levenberg–Marquardt with damping $\mu(x) = \mu_0 \|f(x)\|^p$
  ($p \ge 2$) in the $2$-regular regime and the resulting $\gamma\mathrm{AALM}$ local linear
  convergence and acceleration theorem (`line 401`).
- `singular_gammaAALM_euclid2_witness`, `nonsingular_gammaAALM_euclid2_witness`: concrete 2D
  joint witnesses verifying all hypotheses of `theorem_gammaAALM_twoRegular_convergence` and
  `gammaAALM_quadratic_preservation_nonsingular` simultaneously.

## Source correspondence

- Section 1 (`line 76`) and Section 4.3 (`line 399`):
  `not_isLocalErrorBoundOn_of_twoRegular`, `not_isLocalErrorBoundOn_of_isolated_singular`.
- Section 4.3 (`lines 390–400`): `lm_localErrorBound_of_nonsingular`,
  `lm_quadratic_convergence_under_localErrorBound`, `lm_quadratic_convergence_nonsingular`,
  `gammaAALM_quadratic_preservation_nonsingular`.
- Section 4.3 (`line 401`): `lm_twoRegular_pnm_assumptions`,
  `theorem_gammaAALM_twoRegular_convergence`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Sections 4.1–4.2.
-/

public section

namespace Papers.arxiv_2508_12513

open Filter Topology FixedPoint PaperLib
open scoped Asymptotics InnerProductSpace

section Section4_3NonsingularAndErrorBound

variable {n : ℕ}

/-- Local error bound from a nonsingular Jacobian: if $f$ is $C^2$ on $B_R(x^*)$ with
$f(x^*) = 0$, $x^* \in X^*$, $f'(x^*)$ invertible, $m = \|f'(x^*)^{-1}\|^{-1}/2$, and
$\|f''(z)\| \le M$ on $B_R(x^*)$ with $M R / 2 < m$, then $f'(x)$ is invertible on $B_R(x^*)$ and
$\mathrm{dist}(x, X^*) \le (m - MR/2)^{-1} \|f(x)\|$ on $B_R(x^*)$. -/
theorem lm_localErrorBound_of_nonsingular
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {XStar : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {R m M : ℝ} (hxStar : xStar ∈ XStar) (hfxStar : f xStar = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (hinv : (fderiv ℝ f xStar).IsInvertible)
    (hm : ‖(fderiv ℝ f xStar).inverse‖⁻¹ / 2 = m)
    (hM : ∀ z ∈ Metric.ball xStar R, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    (hMR : M * R / 2 < m) :
    (∀ x ∈ Metric.ball xStar R, (fderiv ℝ f x).IsInvertible) ∧
      Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) (m - M * R / 2)⁻¹ :=
  ⟨fun _ hx ↦ Optimization.isInvertible_fderiv_on_ball hR hf hinv hm hM hMR hx,
    Optimization.isLocalErrorBoundOn_of_isInvertible_fderiv hxStar hfxStar hR hf hinv hm hM hMR⟩

/-- Kanzow–Yamashita–Fukushima quadratic convergence (`[KaYaFu04, Theorem 2.6]`) of
Levenberg–Marquardt under a local error bound: for closed $X^*$ with $x^* \in X^*$,
$f|_{X^*} = 0$, $C^2$ regularity and local error bound on $B_R(x^*)$, and
$\mu_k = \mu_0 \|f(x_k)\|^2$ ($\mu_0 > 0$), `lmIterPaper` converges locally quadratically to a
point $x^{\lim} \in X^* \cap B_R(x^*)$ and satisfies
$\mathrm{dist}(x_{k+1}, X^*) \le Q\,\mathrm{dist}(x_k, X^*)^2$. -/
theorem lm_quadratic_convergence_under_localErrorBound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {XStar : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {R c μ₀ : ℝ} (hxStar : xStar ∈ XStar) (hclosed : IsClosed XStar)
    (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c)
    (hμ₀ : 0 < μ₀) :
    ∃ r > 0, r ≤ R ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball xStar r,
      let x := Optimization.lmIter f (fun z ↦ μ₀ * ‖f z‖ ^ 2) x₀
      x = lmIterPaper f (fun k ↦ μ₀ * ‖f (x k)‖ ^ 2) x₀ ∧
      (∀ k : ℕ, x k ∈ Metric.ball xStar R) ∧
      ∃ xLim ∈ XStar ∩ Metric.ball xStar R,
        f xLim = 0 ∧
        Tendsto x atTop (𝓝 xLim) ∧
        (∀ k : ℕ, Metric.infDist (x (k + 1)) XStar ≤ Q * Metric.infDist (x k) XStar ^ 2) ∧
        (∀ k : ℕ, ‖x (k + 1) - xLim‖ ≤ Q * ‖x k - xLim‖ ^ 2) := by
  obtain ⟨r, hr, hrR, Q, hQ, hconv⟩ :=
    Optimization.exists_ball_lm_quadratic_convergence_of_isClosed
      hxStar hclosed hXStar hR hf heb hμ₀
  refine ⟨r, hr, hrR, Q, hQ, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hball, xLim, hxLim_mem, hfxLim, htend, hinf, hquad⟩ := hconv x₀ hx₀
  have hseq : Optimization.lmIter f (fun z ↦ μ₀ * ‖f z‖ ^ 2) x₀ =
      lmIterPaper f (fun k ↦ μ₀ * ‖f (Optimization.lmIter f (fun z ↦ μ₀ * ‖f z‖ ^ 2) x₀ k)‖ ^ 2)
        x₀ := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Optimization.lmIter_succ, lmIterPaper_succ, ← ih, lmStepPaper_def]
  exact ⟨hseq, hball, xLim, hxLim_mem, hfxLim, htend, hinf, hquad⟩

/-- Local quadratic convergence of Levenberg–Marquardt for nonsingular zeros, obtained by
combining `lm_localErrorBound_of_nonsingular` and
`lm_quadratic_convergence_under_localErrorBound` on $X^* = \{x^*\}$. -/
theorem lm_quadratic_convergence_nonsingular
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {R m M μ₀ : ℝ} (hfxStar : f xStar = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (hinv : (fderiv ℝ f xStar).IsInvertible)
    (hm : ‖(fderiv ℝ f xStar).inverse‖⁻¹ / 2 = m)
    (hM : ∀ z ∈ Metric.ball xStar R, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    (hMR : M * R / 2 < m) (hμ₀ : 0 < μ₀) :
    ∃ r > 0, r ≤ R ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball xStar r,
      let x := Optimization.lmIter f (fun z ↦ μ₀ * ‖f z‖ ^ 2) x₀
      x = lmIterPaper f (fun k ↦ μ₀ * ‖f (x k)‖ ^ 2) x₀ ∧
      (∀ k : ℕ, x k ∈ Metric.ball xStar R) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ Q * ‖x k - xStar‖ ^ 2) := by
  have heb := (lm_localErrorBound_of_nonsingular (XStar := {xStar}) (Set.mem_singleton xStar)
    hfxStar hR hf hinv hm hM hMR).2
  obtain ⟨r, hr, hrR, Q, hQ, hconv⟩ :=
    lm_quadratic_convergence_under_localErrorBound (XStar := {xStar}) (Set.mem_singleton xStar)
      isClosed_singleton (fun z hz ↦ by simp [Set.mem_singleton_iff.mp hz, hfxStar])
      hR hf heb hμ₀
  refine ⟨r, hr, hrR, Q, hQ, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hseq, hball, xLim, ⟨hxLim_mem, _⟩, _, htend, _, hquad⟩ := hconv x₀ hx₀
  rw [Set.mem_singleton_iff] at hxLim_mem
  subst hxLim_mem
  exact ⟨hseq, hball, htend, hquad⟩

/-- Adaptive $\gamma$-safeguarded AALM local quadratic convergence preservation for nonsingular
$C^2$ problems: combining `lm_quadratic_convergence_nonsingular` with
`theorem_generalized_nonsingular_case`, there exist $Q > 0$ and $\rho \in (0, 1)$ with $Q \rho < 1$
such that on $\overline{B}_\rho(x^*)$ the LM fixed-point step
$x \mapsto x + \mathrm{lmStep}(f, \mu_0 \|f(x)\|^2, x)$ contracts quadratically and any pair of
iterates satisfying $\|w_{k+1}\| \le r \|w_k\|$ yields quadratic preservation
$\|x_{k+1}^{\gamma AA} - x^*\| \le \hat{C} \|x_k - x^*\|^2$. -/
theorem gammaAALM_quadratic_preservation_nonsingular
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {R m M μ₀ r : ℝ}
    (hfxStar : f xStar = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (hinv : (fderiv ℝ f xStar).IsInvertible)
    (hm : ‖(fderiv ℝ f xStar).inverse‖⁻¹ / 2 = m)
    (hM : ∀ z ∈ Metric.ball xStar R, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    (hMR : M * R / 2 < m) (hμ₀ : 0 < μ₀) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_LM > 0, C_LM * ρ < 1 ∧
      ∀ xCurr xPrev : EuclideanSpace ℝ (Fin n),
        xCurr ∈ Metric.closedBall xStar ρ →
        xPrev ∈ Metric.closedBall xStar ρ →
        lmStepPaper f (μ₀ * ‖f xPrev‖ ^ 2) xPrev ≠ 0 →
        ‖lmStepPaper f (μ₀ * ‖f xCurr‖ ^ 2) xCurr‖ ≤
          r * ‖lmStepPaper f (μ₀ * ‖f xPrev‖ ^ 2) xPrev‖ →
        let wCurr := lmStepPaper f (μ₀ * ‖f xCurr‖ ^ 2) xCurr
        let wPrev := lmStepPaper f (μ₀ * ‖f xPrev‖ ^ 2) xPrev
        let C₁ := (1 + C_LM * ρ) / (1 - C_LM * ρ)
        let C_hat := C_LM * (1 + 2 * C₁ ^ 2 / (1 - r ^ 2))
        ‖gammaAApNMStep r xCurr xPrev wCurr wPrev - xStar‖ ≤ C_hat * ‖xCurr - xStar‖ ^ 2 := by
  obtain ⟨r₀, hr₀, -, C_LM, hC_LM, hconv⟩ :=
    lm_quadratic_convergence_nonsingular hfxStar hR hf hinv hm hM hMR hμ₀
  let ρ := min (r₀ / 2) (min (1 / 2 : ℝ) (1 / (2 * (C_LM + 1))))
  have hρ0 : 0 < ρ := lt_min (half_pos hr₀) (lt_min (by norm_num) (by positivity))
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hρ_lt_r₀ : ρ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hCρ : C_LM * ρ < 1 := by
    have h1 : ρ ≤ 1 / (2 * (C_LM + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < 2 * (C_LM + 1) := by positivity
    have h2 : ρ * (2 * (C_LM + 1)) ≤ 1 := (le_div_iff₀ hden).mp h1
    nlinarith [hρ0]
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ x + lmStepPaper f (μ₀ * ‖f x‖ ^ 2) x
  have hw_eq : ∀ x, g x - x = lmStepPaper f (μ₀ * ‖f x‖ ^ 2) x := fun x ↦ by
    dsimp only [g]; abel
  have hCρ' : C_LM * ρ ^ ((2 : ℝ) - 1) < 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hCρ
  have hgBound : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - xStar‖ ≤ ρ → ‖g x - xStar‖ ≤ C_LM * ‖x - xStar‖ ^ (2 : ℝ) := fun x hx ↦ by
    have hx_ball : x ∈ Metric.ball xStar r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hx.trans_lt hρ_lt_r₀
    have h0 := (hconv x hx_ball).2.2.2 0
    simpa only [g, Optimization.lmIter_succ, Optimization.lmIter_zero, lmStepPaper_def,
      Real.rpow_two] using h0
  refine ⟨ρ, ⟨hρ0, hρ1⟩, C_LM, hC_LM, hCρ,
    fun xCurr xPrev hxCurr hxPrev hwPrev hwRatio ↦ ?_⟩
  have hres := theorem_generalized_nonsingular_case hρ0 hC_LM.le (by norm_num) le_rfl hCρ'
    hr0 hr1 hgBound hxCurr hxPrev (by rw [hw_eq]; exact hwPrev)
    (by rw [hw_eq, hw_eq]; exact hwRatio)
  simpa only [hw_eq, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two] using hres

end Section4_3NonsingularAndErrorBound

section Section4_3TwoRegularLM

variable {n : ℕ}

private lemma lm_adjoint_inverse_pert_norm_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {p : ℝ} (hp : 2 ≤ p) {μ₀ C₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hC₀ : 0 ≤ C₀)
    {x : EuclideanSpace ℝ (Fin n)} (he_le : ‖x - xStar‖ ≤ 1)
    (hf_bd : ‖f x‖ ≤ C₀ * (‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2))
    (hadj_bd : ‖(fderiv ℝ f x).adjoint.inverse‖ ≤ C₀ * ‖x - xStar‖⁻¹) :
    let e := x - xStar
    let R := rangeSpace f xStar
    let Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun z ↦ (μ₀ * ‖f z‖ ^ p) • (fderiv ℝ f z).adjoint.inverse
    ‖Ω x‖ ≤ μ₀ * (2 * C₀) ^ p * C₀ * ‖e‖ ^ (p - 1) ∧
    (0 < ‖e‖ →
      ‖Ω x‖ ≤ (μ₀ * (2 * C₀) ^ p * C₀) * (‖e‖⁻¹ * (‖R.starProjection e‖ + ‖e‖ ^ 2) ^ p)) := by
  intro e R Ω
  have hR_le : ‖R.starProjection e‖ ≤ ‖e‖ := R.norm_starProjection_apply_le e
  have he_sq_le : ‖e‖ ^ 2 ≤ ‖e‖ := by
    dsimp only [e]; rw [sq]
    exact (mul_le_mul_of_nonneg_right he_le (norm_nonneg (x - xStar))).trans_eq (one_mul _)
  have hsum_le : ‖R.starProjection e‖ + ‖e‖ ^ 2 ≤ 2 * ‖e‖ := by linarith
  have hsum_nn : 0 ≤ ‖R.starProjection e‖ + ‖e‖ ^ 2 := by positivity
  have hf_lin : ‖f x‖ ≤ (2 * C₀) * ‖e‖ := by
    calc ‖f x‖ ≤ C₀ * (‖R.starProjection e‖ + ‖e‖ ^ 2) := hf_bd
      _ ≤ C₀ * (2 * ‖e‖) := mul_le_mul_of_nonneg_left hsum_le hC₀
      _ = (2 * C₀) * ‖e‖ := by ring
  have hΩ_norm : ‖Ω x‖ = (μ₀ * ‖f x‖ ^ p) * ‖(fderiv ℝ f x).adjoint.inverse‖ := by
    dsimp only [Ω]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hμ₀ (Real.rpow_nonneg (norm_nonneg _) _))]
  have hp0 : 0 ≤ p := by linarith
  have hpow_lin : ‖f x‖ ^ p ≤ (2 * C₀) ^ p * ‖e‖ ^ p := by
    have h1 := Real.rpow_le_rpow (norm_nonneg (f x)) hf_lin hp0
    rwa [Real.mul_rpow (by positivity) (norm_nonneg e)] at h1
  have hpow_sum : ‖f x‖ ^ p ≤ C₀ ^ p * (‖R.starProjection e‖ + ‖e‖ ^ 2) ^ p := by
    have h1 := Real.rpow_le_rpow (norm_nonneg (f x)) hf_bd hp0
    rwa [Real.mul_rpow hC₀ hsum_nn] at h1
  have hpow_1 : ‖f x‖ ^ p ≤ (2 * C₀) ^ p * (‖R.starProjection e‖ + ‖e‖ ^ 2) ^ p := by
    refine hpow_sum.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsum_nn _))
    exact Real.rpow_le_rpow hC₀ (by linarith) hp0
  constructor
  · by_cases he0 : ‖e‖ = 0
    · have hex : e = 0 := norm_eq_zero.mp he0
      have hfx0 : ‖f x‖ = 0 := le_antisymm (by simpa [e, hex] using hf_lin) (norm_nonneg _)
      have hp_ne : p ≠ 0 := by linarith
      rw [hΩ_norm, hfx0, Real.zero_rpow hp_ne, mul_zero, zero_mul, he0,
        Real.zero_rpow (by linarith)]
      norm_num
    · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
      have hp1 : ‖e‖ ^ p * ‖e‖⁻¹ = ‖e‖ ^ (p - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add he_pos, sub_eq_add_neg]
      calc ‖Ω x‖ ≤ (μ₀ * ((2 * C₀) ^ p * ‖e‖ ^ p)) * (C₀ * ‖e‖⁻¹) := by
            rw [hΩ_norm]; gcongr
        _ = μ₀ * (2 * C₀) ^ p * C₀ * (‖e‖ ^ p * ‖e‖⁻¹) := by ring
        _ = μ₀ * (2 * C₀) ^ p * C₀ * ‖e‖ ^ (p - 1) := by rw [hp1]
  · intro he_pos
    calc ‖Ω x‖ ≤ (μ₀ * ((2 * C₀) ^ p * (‖R.starProjection e‖ + ‖e‖ ^ 2) ^ p)) * (C₀ * ‖e‖⁻¹) := by
          rw [hΩ_norm]; gcongr
      _ = (μ₀ * (2 * C₀) ^ p * C₀) * (‖e‖⁻¹ * (‖R.starProjection e‖ + ‖e‖ ^ 2) ^ p) := by ring

private lemma rpow_sum_two_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 2 ≤ p)
    (hle : a + b ≤ 1) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ 2 + b ^ 2) := by
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hpow : (a + b) ^ p ≤ (a + b) ^ 2 := by
    calc (a + b) ^ p = (a + b) ^ (2 + (p - 2)) := by ring_nf
      _ = (a + b) ^ 2 * (a + b) ^ (p - 2) := by
          by_cases hab : a + b = 0
          · rw [hab, Real.zero_rpow (by linarith), zero_pow two_ne_zero, zero_mul]
          · rw [Real.rpow_add (lt_of_le_of_ne (by linarith) (Ne.symm hab)), Real.rpow_two]
      _ ≤ (a + b) ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one (by linarith) hle hp2)
            (sq_nonneg _)
      _ = (a + b) ^ 2 := mul_one _
  have h2_ge : (4 : ℝ) ≤ 2 ^ p := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  calc (a + b) ^ p ≤ (a + b) ^ 2 := hpow
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    _ ≤ 2 ^ p * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg a, sq_nonneg b]

/-- Perturbed Newton equivalence and `PaperTwoRegularAssumptions` for Levenberg–Marquardt in
the $2$-regular regime: for any $p \ge 2$ and $\mu_0 > 0$, letting
$\Omega(x) = \mu_0 \|f(x)\|^p f'(x)^{-T}$ and $\omega = 0$, the standing
`PaperTwoRegularAssumptions` hold whenever $f$ satisfies the $C^2$, Hessian-Lipschitz, and
$2$-regularity conditions, and on the starlike sector $\hat{W}_0$, $f'(x)^T$ is invertible and
`lmStepPaper f (μ₀ * ‖f x‖ ^ p) x = pnmUpdateStep f (Ω x) 0 x`. -/
theorem lm_twoRegular_pnm_assumptions
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    (hf0 : f xStar = 0) (hf2 : ContDiff ℝ 2 f)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hfin : Module.finrank ℝ (nullSpace f xStar) = 1)
    (hv : vStar ∈ nullSpace f xStar) (hv1 : ‖vStar‖ = 1)
    (hRN : rangeSpace f xStar = orthComplement (nullSpace f xStar))
    (htwo : TwoRegularity.IsTwoRegularAt f xStar vStar)
    {p μ₀ : ℝ} (hp : 2 ≤ p) (hμ₀ : 0 < μ₀) :
    let Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun x ↦ (μ₀ * ‖f x‖ ^ p) • (fderiv ℝ f x).adjoint.inverse
    PaperTwoRegularAssumptions f xStar vStar Ω 0 ∧
    ∃ ε₀ > 0, ∃ δ₀ > 0, ∀ x ∈ starlikeDomain xStar vStar ε₀ δ₀,
      (fderiv ℝ f x).IsInvertible ∧
      (fderiv ℝ f x).adjoint.IsInvertible ∧
      lmStepPaper f (μ₀ * ‖f x‖ ^ p) x = pnmUpdateStep f (Ω x) 0 x := by
  intro Ω
  have hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ := by
    simpa only [rangeSpace_def, orthComplement_def, nullSpace_def] using hRN
  obtain ⟨ε₀, hε₀, δ₀, hδ₀, C₀, hC₀, hEst⟩ :=
    TwoRegularity.exists_starlikeSector_isInvertible_fderiv_and_adjoint_inverse_bounds
      hf0 hf2.contDiffAt hf'' hRN' hv1 htwo
  let ε₁ := min ε₀ (1 / 2 : ℝ)
  have hε₁ : 0 < ε₁ := lt_min hε₀ (by norm_num)
  let M_Ω : ℝ := μ₀ * (2 * C₀) ^ p * C₀
  have hM_Ω : 0 ≤ M_Ω := by positivity
  have hΩ_sector :
      Ω =O[𝓝[starlikeDomain xStar vStar ε₁ δ₀] xStar] fun x ↦ x - xStar := by
    refine Asymptotics.IsBigO.of_bound M_Ω (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    have hx₀ : x ∈ starlikeDomain xStar vStar ε₀ δ₀ :=
      TwoRegularity.starlikeSector_mono (min_le_left _ _) le_rfl hx
    obtain ⟨_, _, _, _, hadj_bd, hf_bd⟩ := hEst x hx₀
    have he_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
    have he_le_half : ‖x - xStar‖ ≤ 1 / 2 := hx.2.1.le.trans (min_le_right _ _)
    have he_le : ‖x - xStar‖ ≤ 1 := he_le_half.trans (by norm_num)
    have hpow := (lm_adjoint_inverse_pert_norm_le hp hμ₀.le hC₀.le he_le
      (by simpa only [rangeSpace_def] using hf_bd) hadj_bd).1
    have hrpow_le : ‖x - xStar‖ ^ (p - 1) ≤ ‖x - xStar‖ := by
      have hsplit : p - 1 = 1 + (p - 2) := by ring
      rw [hsplit, Real.rpow_add he_pos, Real.rpow_one]
      exact mul_le_of_le_one_right he_pos.le (Real.rpow_le_one he_pos.le he_le (by linarith))
    exact hpow.trans (mul_le_mul_of_nonneg_left hrpow_le hM_Ω)
  have hΩN_sector :
      (fun x ↦ (nullSpace f xStar).starProjection ∘L Ω x) =O[𝓝[starlikeDomain xStar vStar ε₁ δ₀]
        xStar] fun x ↦ ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (M_Ω * 2 ^ p)
      (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    have hx₀ : x ∈ starlikeDomain xStar vStar ε₀ δ₀ :=
      TwoRegularity.starlikeSector_mono (min_le_left _ _) le_rfl hx
    obtain ⟨_, _, _, _, hadj_bd, hf_bd⟩ := hEst x hx₀
    have he_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
    have he_le_half : ‖x - xStar‖ ≤ 1 / 2 := hx.2.1.le.trans (min_le_right _ _)
    have he_le : ‖x - xStar‖ ≤ 1 := he_le_half.trans (by norm_num)
    let R := rangeSpace f xStar
    let N := nullSpace f xStar
    let e := x - xStar
    have hΩ_bd := (lm_adjoint_inverse_pert_norm_le hp hμ₀.le hC₀.le he_le
      (by simpa only [rangeSpace_def] using hf_bd) hadj_bd).2 he_pos
    have hR_le : ‖R.starProjection e‖ ≤ ‖e‖ := R.norm_starProjection_apply_le e
    have hsum_le1 : ‖R.starProjection e‖ + ‖e‖ ^ 2 ≤ 1 := by
      have hsq_le : ‖e‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg e]
      linarith
    have hpow := rpow_sum_two_le (norm_nonneg _) (sq_nonneg _) hp hsum_le1
    have hterm1 : ‖e‖⁻¹ * ‖R.starProjection e‖ ^ 2 ≤ ‖R.starProjection e‖ := by
      have h1 : ‖e‖⁻¹ * ‖R.starProjection e‖ ≤ 1 := by
        calc ‖e‖⁻¹ * ‖R.starProjection e‖
            ≤ ‖e‖⁻¹ * ‖e‖ := mul_le_mul_of_nonneg_left hR_le (inv_nonneg.mpr (norm_nonneg _))
          _ = 1 := inv_mul_cancel₀ he_pos.ne'
      calc ‖e‖⁻¹ * ‖R.starProjection e‖ ^ 2 =
            (‖e‖⁻¹ * ‖R.starProjection e‖) * ‖R.starProjection e‖ := by ring
        _ ≤ 1 * ‖R.starProjection e‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖R.starProjection e‖ := one_mul _
    have hterm2 : ‖e‖⁻¹ * (‖e‖ ^ 2) ^ 2 ≤ ‖e‖ ^ 2 := by
      have h1 : ‖e‖⁻¹ * ‖e‖ ^ 2 = ‖e‖ := by field_simp [he_pos.ne']
      calc ‖e‖⁻¹ * (‖e‖ ^ 2) ^ 2 = (‖e‖⁻¹ * ‖e‖ ^ 2) * ‖e‖ ^ 2 := by ring
        _ = ‖e‖ * ‖e‖ ^ 2 := by rw [h1]
        _ ≤ 1 * ‖e‖ ^ 2 := mul_le_mul_of_nonneg_right he_le (sq_nonneg _)
        _ = ‖e‖ ^ 2 := one_mul _
    have hinv_pow : ‖e‖⁻¹ * (‖R.starProjection e‖ + ‖e‖ ^ 2) ^ p ≤
        2 ^ p * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by
      calc ‖e‖⁻¹ * (‖R.starProjection e‖ + ‖e‖ ^ 2) ^ p
          ≤ ‖e‖⁻¹ * (2 ^ p * (‖R.starProjection e‖ ^ 2 + (‖e‖ ^ 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (norm_nonneg _))
        _ = 2 ^ p * (‖e‖⁻¹ * ‖R.starProjection e‖ ^ 2 + ‖e‖⁻¹ * (‖e‖ ^ 2) ^ 2) := by ring
        _ ≤ 2 ^ p * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by gcongr
    have hcomp_le : ‖N.starProjection ∘L Ω x‖ ≤ ‖Ω x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Ω x)) fun y ↦
        (N.norm_starProjection_apply_le (Ω x y)).trans ((Ω x).le_opNorm y)
    have hRHS_nn : 0 ≤ ‖R.starProjection e‖ + ‖e‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hRHS_nn]
    calc ‖N.starProjection ∘L Ω x‖ ≤ ‖Ω x‖ := hcomp_le
      _ ≤ M_Ω * (‖e‖⁻¹ * (‖R.starProjection e‖ + ‖e‖ ^ 2) ^ p) := hΩ_bd
      _ ≤ M_Ω * (2 ^ p * (‖R.starProjection e‖ + ‖e‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv_pow hM_Ω
      _ = (M_Ω * 2 ^ p) * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by ring
  have hωN_sector :
      (fun x ↦ (nullSpace f xStar).starProjection
        ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x))
        =O[𝓝[starlikeDomain xStar vStar 1 1] xStar]
        fun x ↦ ‖x - xStar‖ * ‖(rangeSpace f xStar).starProjection (x - xStar)‖ +
          ‖x - xStar‖ ^ 3 := by
    simpa only [Pi.zero_apply, map_zero] using Asymptotics.isBigO_zero _ _
  refine ⟨PaperTwoRegularAssumptions.of_null_bigO_within hf0 hf2 hf'' hfin hv hv1 hRN htwo
    ⟨ε₁, hε₁, δ₀, hδ₀, hΩ_sector⟩
    ⟨1, one_pos, 1, one_pos, Asymptotics.isBigO_zero _ _⟩
    ⟨ε₁, hε₁, δ₀, hδ₀, hΩN_sector⟩
    ⟨1, one_pos, 1, one_pos, hωN_sector⟩,
    ε₀, hε₀, δ₀, hδ₀, fun x hx ↦ ?_⟩
  obtain ⟨hinv, hadj, -, -, -, -⟩ := hEst x hx
  refine ⟨hinv, hadj, ?_⟩
  by_cases hfx : f x = 0
  · simp only [lmStepPaper_def, Optimization.levenbergMarquardtStep_of_eq_zero hfx,
      pnmUpdateStep_apply, hfx, sub_zero, map_zero, neg_zero]
  · have hnorm_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    exact (pnmStep_levenbergMarquardt hinv (mul_pos hμ₀ (Real.rpow_pos_of_pos hnorm_pos p))).symm

/-- Failure of the local error bound condition at a $2$-regular zero
(`[IzKuSo18-1, Prop 1]`): if $x^* \in X^*$, $f = 0$ on $X^* \cap B_R(x^*)$, $f$ is $C^2$ on
$B_R(x^*)$, and $f$ is $2$-regular at $x^*$ along a unit null vector $v^*$, then
`Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c` fails for every $c > 0$. -/
theorem not_isLocalErrorBoundOn_of_twoRegular
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {XStar : Set (EuclideanSpace ℝ (Fin n))} {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {R c : ℝ} (hxStar : xStar ∈ XStar)
    (hXStar : ∀ z ∈ XStar ∩ Metric.ball xStar R, f z = 0)
    (hR : 0 < R) (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (hv : vStar ∈ nullSpace f xStar) (hv1 : ‖vStar‖ = 1)
    (htwo : TwoRegularity.IsTwoRegularAt f xStar vStar) (hc : 0 < c) :
    ¬ Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c := by
  intro heb
  have hf0 : f xStar = 0 := hXStar xStar ⟨hxStar, Metric.mem_ball_self hR⟩
  have hfv : fderiv ℝ f xStar vStar = 0 := LinearMap.mem_ker.mp hv
  let R₀ := (fderiv ℝ f xStar).range
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := R₀ᗮ.starProjection
  have hL_range : ∀ u : EuclideanSpace ℝ (Fin n), L (fderiv ℝ f xStar u) = 0 := fun u ↦ by
    exact (R₀ᗮ.starProjection_apply_eq_zero_iff).mpr
      (Submodule.le_orthogonal_orthogonal R₀ (LinearMap.mem_range_self _ u))
  let w₂ : EuclideanSpace ℝ (Fin n) := L (fderiv ℝ (fderiv ℝ f) xStar vStar vStar)
  have hw₂_eq : TwoRegularity.twoRegularOp f xStar vStar vStar = w₂ := by
    rw [TwoRegularity.twoRegularOp_apply, hfv, zero_add]
  have hv_ne : vStar ≠ 0 := by intro h0; simp [h0] at hv1
  have hw₂_ne : w₂ ≠ 0 := by
    rw [← hw₂_eq]; exact fun h0 ↦ hv_ne (htwo.injective (by simpa using h0))
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  have hfAt : ContDiffAt ℝ 2 f xStar := hf.contDiffAt (Metric.ball_mem_nhds xStar hR)
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) xStar :=
    ((hfAt.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  let ε : ℝ := min 1 (‖w₂‖ / 16)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.continuousAt_iff.mp hcont2 ε hε
  have hrem_bd : ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ < min r₁ R →
      ‖ContDiff.taylorRemainder2 f xStar h‖ ≤ (1 / 2 : ℝ) * ε * ‖h‖ ^ 2 := fun h hh ↦ by
    have hseg : segment ℝ xStar (xStar + h) ⊆ Metric.ball xStar R := fun z hz ↦ by
      obtain ⟨a, b, ha0, hb0, hab, rfl⟩ := hz
      have hb1 : b ≤ 1 := by linarith
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : a • xStar + b • (xStar + h) - xStar = b • h := by
        calc a • xStar + b • (xStar + h) - xStar
            = (a + b - 1) • xStar + b • h := by module
          _ = b • h := by rw [hab, sub_self, zero_smul, zero_add]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
      exact (mul_le_of_le_one_left (norm_nonneg h) hb1).trans_lt (hh.trans_le (min_le_right _ _))
    refine ContDiff.norm_taylorRemainder2_le_of_contDiffOn Metric.isOpen_ball hf hseg
      fun s hs ↦ ?_
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have hdist : dist (xStar + s • h) xStar < r₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs1).trans_lt (hh.trans_le (min_le_left _ _))
    have hlt := hr₁_ball hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  let M₀ : ℝ := ‖fderiv ℝ (fderiv ℝ f) xStar‖
  let K_f : ℝ := (1 / 2 : ℝ) * (M₀ + 1)
  have hK_f : 0 < K_f := by positivity
  let C_y : ℝ := c * K_f + 1
  have hC_y : 0 < C_y := by positivity
  let den : ℝ := M₀ * C_y + (1 / 2 : ℝ) * M₀ * C_y ^ 2 + 1
  have hden : 0 < den := by positivity
  let t : ℝ := min (min (r₁ / 4) (R / 4)) (min (min 1 (1 / (2 * C_y))) (‖w₂‖ / (8 * den)))
  have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min one_pos (by positivity)) (by positivity))
  have ht_r₁ : t ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have ht_R : t ≤ R / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have ht_1 : t ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht_Cy : t ≤ 1 / (2 * C_y) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hCy_t : C_y * t ≤ 1 / 2 := by
    have h2 : 0 < 2 * C_y := by positivity
    have h1 := (le_div_iff₀ h2).mp ht_Cy
    linarith
  have ht_den : t * den ≤ ‖w₂‖ / 8 := by
    have h1 : t ≤ ‖w₂‖ / (8 * den) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < 8 * den := by positivity
    have h3 := (le_div_iff₀ h2).mp h1
    linarith
  let x : EuclideanSpace ℝ (Fin n) := xStar + t • vStar
  have hx_norm : ‖x - xStar‖ = t := by
    rw [show x - xStar = t • vStar by simp [x], norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      hv1, mul_one]
  have hx_lt_min : ‖t • vStar‖ < min r₁ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv1, mul_one]
    exact lt_min (by linarith) (by linarith)
  have hfx_bd : ‖f x‖ ≤ K_f * t ^ 2 := by
    have hexp := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 f xStar (t • vStar)
    have hfv_smul : fderiv ℝ f xStar (t • vStar) = 0 := by rw [map_smul, hfv, smul_zero]
    have h2_smul : fderiv ℝ (fderiv ℝ f) xStar (t • vStar) (t • vStar) =
        (t ^ 2) • fderiv ℝ (fderiv ℝ f) xStar vStar vStar := by
      simp only [map_smul, smul_apply, smul_smul]; ring_nf
    have hx_eq : f x = (1 / 2 : ℝ) • ((t ^ 2) • fderiv ℝ (fderiv ℝ f) xStar vStar vStar) +
        ContDiff.taylorRemainder2 f xStar (t • vStar) := by
      dsimp only [x]; rw [hexp, hf0, zero_add, hfv_smul, zero_add, h2_smul]
    have hrem := hrem_bd (t • vStar) hx_lt_min
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv1, mul_one] at hrem
    have hε1 : ε ≤ 1 := min_le_left _ _
    have h2_norm : ‖(1 / 2 : ℝ) • ((t ^ 2) • fderiv ℝ (fderiv ℝ f) xStar vStar vStar)‖ ≤
        (1 / 2 : ℝ) * M₀ * t ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg t)]
      have hvv : ‖fderiv ℝ (fderiv ℝ f) xStar vStar vStar‖ ≤ M₀ := by
        calc ‖fderiv ℝ (fderiv ℝ f) xStar vStar vStar‖
            ≤ ‖fderiv ℝ (fderiv ℝ f) xStar vStar‖ * ‖vStar‖ :=
              (fderiv ℝ (fderiv ℝ f) xStar vStar).le_opNorm vStar
          _ ≤ (M₀ * ‖vStar‖) * ‖vStar‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) xStar).le_opNorm vStar)
                (norm_nonneg vStar)
          _ = M₀ := by rw [hv1, mul_one, mul_one]
      calc (1 / 2 : ℝ) * (t ^ 2 * ‖fderiv ℝ (fderiv ℝ f) xStar vStar vStar‖)
          ≤ (1 / 2 : ℝ) * (t ^ 2 * M₀) := by gcongr
        _ = (1 / 2 : ℝ) * M₀ * t ^ 2 := by ring
    calc ‖f x‖ ≤ ‖(1 / 2 : ℝ) • ((t ^ 2) • fderiv ℝ (fderiv ℝ f) xStar vStar vStar)‖ +
          ‖ContDiff.taylorRemainder2 f xStar (t • vStar)‖ := by rw [hx_eq]; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * M₀ * t ^ 2 + (1 / 2 : ℝ) * ε * t ^ 2 := add_le_add h2_norm hrem
      _ ≤ (1 / 2 : ℝ) * M₀ * t ^ 2 + (1 / 2 : ℝ) * 1 * t ^ 2 := by gcongr
      _ = K_f * t ^ 2 := by dsimp only [K_f]; ring
  have hx_ball : x ∈ Metric.ball xStar R := by
    rw [Metric.mem_ball, dist_eq_norm, hx_norm]; linarith
  have hinf_lt : Metric.infDist x XStar < C_y * t ^ 2 := by
    have hle := (heb.infDist_le hx_ball).trans (mul_le_mul_of_nonneg_left hfx_bd hc.le)
    have hadd : c * (K_f * t ^ 2) < C_y * t ^ 2 := by
      dsimp only [C_y]; nlinarith [sq_pos_of_pos ht_pos]
    exact hle.trans_lt hadd
  obtain ⟨y, hy_mem, hy_dist⟩ := (Metric.infDist_lt_iff ⟨xStar, hxStar⟩).mp hinf_lt
  let d : EuclideanSpace ℝ (Fin n) := y - x
  have hd_lt : ‖d‖ < C_y * t ^ 2 := by
    rw [dist_eq_norm, norm_sub_rev] at hy_dist
    exact hy_dist
  have hd_le_half : ‖d‖ ≤ t / 2 := by
    calc ‖d‖ ≤ C_y * t ^ 2 := hd_lt.le
      _ = (C_y * t) * t := by ring
      _ ≤ (1 / 2 : ℝ) * t := mul_le_mul_of_nonneg_right hCy_t ht_pos.le
      _ = t / 2 := by ring
  let h : EuclideanSpace ℝ (Fin n) := y - xStar
  have hh_eq : h = t • vStar + d := by dsimp only [h, d, x]; abel
  have hh_norm : ‖h‖ ≤ (3 / 2 : ℝ) * t := by
    calc ‖h‖ ≤ ‖t • vStar‖ + ‖d‖ := by rw [hh_eq]; exact norm_add_le _ _
      _ = t + ‖d‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv1, mul_one]
      _ ≤ t + t / 2 := add_le_add le_rfl hd_le_half
      _ = (3 / 2 : ℝ) * t := by ring
  have hh_lt_min : ‖h‖ < min r₁ R := by
    exact hh_norm.trans_lt (lt_min (by linarith) (by linarith))
  have hy_ball : y ∈ Metric.ball xStar R := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hh_lt_min.trans_le (min_le_right _ _)
  have hfy : f y = 0 := hXStar y ⟨hy_mem, hy_ball⟩
  have hLfy : L (f (xStar + h)) = 0 := by
    rw [show xStar + h = y by dsimp only [h]; abel, hfy, map_zero]
  have hL_id : (1 / 2 : ℝ) • (t ^ 2 • w₂) =
      -((1 / 2 : ℝ) • L (t • fderiv ℝ (fderiv ℝ f) xStar vStar d +
        t • fderiv ℝ (fderiv ℝ f) xStar d vStar + fderiv ℝ (fderiv ℝ f) xStar d d) +
        L (ContDiff.taylorRemainder2 f xStar h)) := by
    have hexp := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 f xStar h
    rw [hexp, hf0, zero_add, map_add, map_add, hL_range, zero_add, map_smul] at hLfy
    have hbilin : fderiv ℝ (fderiv ℝ f) xStar h h =
        (t ^ 2) • fderiv ℝ (fderiv ℝ f) xStar vStar vStar +
        (t • fderiv ℝ (fderiv ℝ f) xStar vStar d +
          t • fderiv ℝ (fderiv ℝ f) xStar d vStar + fderiv ℝ (fderiv ℝ f) xStar d d) := by
      conv_lhs => rw [hh_eq]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
      rw [show t * t = t ^ 2 by ring]
      abel
    rw [hbilin, map_add, smul_add, map_smul] at hLfy
    dsimp only [w₂]
    exact eq_neg_of_add_eq_zero_left (by convert hLfy using 1; abel)
  have hLHS_norm : ‖(1 / 2 : ℝ) • (t ^ 2 • w₂)‖ = ((1 / 2 : ℝ) * ‖w₂‖) * t ^ 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
      abs_of_nonneg (sq_nonneg t)]
    ring
  have hbilin_le : ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fderiv ℝ f) xStar u v‖ ≤ M₀ * ‖u‖ * ‖v‖ := fun u v ↦
    ((fderiv ℝ (fderiv ℝ f) xStar u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) xStar).le_opNorm u) (norm_nonneg v))
  have hcross_bd : ‖(1 / 2 : ℝ) • L (t • fderiv ℝ (fderiv ℝ f) xStar vStar d +
      t • fderiv ℝ (fderiv ℝ f) xStar d vStar + fderiv ℝ (fderiv ℝ f) xStar d d)‖ ≤
      (M₀ * C_y * t + (1 / 2 : ℝ) * M₀ * C_y ^ 2 * t ^ 2) * t ^ 2 := by
    have hL1 : ∀ z, ‖L z‖ ≤ ‖z‖ := R₀ᗮ.norm_starProjection_apply_le
    have hvd : ‖t • fderiv ℝ (fderiv ℝ f) xStar vStar d‖ ≤ M₀ * C_y * t * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      calc t * ‖fderiv ℝ (fderiv ℝ f) xStar vStar d‖
          ≤ t * (M₀ * ‖vStar‖ * ‖d‖) := mul_le_mul_of_nonneg_left (hbilin_le _ _) ht_pos.le
        _ ≤ t * (M₀ * 1 * (C_y * t ^ 2)) := by rw [hv1]; gcongr
        _ = M₀ * C_y * t * t ^ 2 := by ring
    have hdv : ‖t • fderiv ℝ (fderiv ℝ f) xStar d vStar‖ ≤ M₀ * C_y * t * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      calc t * ‖fderiv ℝ (fderiv ℝ f) xStar d vStar‖
          ≤ t * (M₀ * ‖d‖ * ‖vStar‖) := mul_le_mul_of_nonneg_left (hbilin_le _ _) ht_pos.le
        _ ≤ t * (M₀ * (C_y * t ^ 2) * 1) := by rw [hv1]; gcongr
        _ = M₀ * C_y * t * t ^ 2 := by ring
    have hdd : ‖fderiv ℝ (fderiv ℝ f) xStar d d‖ ≤ M₀ * C_y ^ 2 * t ^ 2 * t ^ 2 := by
      calc ‖fderiv ℝ (fderiv ℝ f) xStar d d‖ ≤ M₀ * ‖d‖ * ‖d‖ := hbilin_le _ _
        _ ≤ M₀ * (C_y * t ^ 2) * (C_y * t ^ 2) := by gcongr
        _ = M₀ * C_y ^ 2 * t ^ 2 * t ^ 2 := by ring
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖L _‖ ≤ (1 / 2 : ℝ) * ‖t • fderiv ℝ (fderiv ℝ f) xStar vStar d +
          t • fderiv ℝ (fderiv ℝ f) xStar d vStar + fderiv ℝ (fderiv ℝ f) xStar d d‖ :=
          mul_le_mul_of_nonneg_left (hL1 _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (M₀ * C_y * t * t ^ 2 + M₀ * C_y * t * t ^ 2 +
            M₀ * C_y ^ 2 * t ^ 2 * t ^ 2) := by
          gcongr
          exact (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add hvd hdv)) hdd)
      _ = (M₀ * C_y * t + (1 / 2 : ℝ) * M₀ * C_y ^ 2 * t ^ 2) * t ^ 2 := by ring
  have hrem_h_bd : ‖L (ContDiff.taylorRemainder2 f xStar h)‖ ≤ ((9 / 128 : ℝ) * ‖w₂‖) * t ^ 2 := by
    have h1 := (R₀ᗮ.norm_starProjection_apply_le _).trans (hrem_bd h hh_lt_min)
    have hε2 : ε ≤ ‖w₂‖ / 16 := min_le_right _ _
    have hh2 : ‖h‖ ^ 2 ≤ ((3 / 2 : ℝ) * t) ^ 2 :=
      sq_le_sq' (by linarith only [norm_nonneg h, hh_norm]) hh_norm
    calc ‖L (ContDiff.taylorRemainder2 f xStar h)‖ ≤ (1 / 2 : ℝ) * ε * ‖h‖ ^ 2 := h1
      _ ≤ (1 / 2 : ℝ) * (‖w₂‖ / 16) * ((3 / 2 : ℝ) * t) ^ 2 := by gcongr
      _ = ((9 / 128 : ℝ) * ‖w₂‖) * t ^ 2 := by ring
  have hcross_lt : M₀ * C_y * t + (1 / 2 : ℝ) * M₀ * C_y ^ 2 * t ^ 2 ≤ ‖w₂‖ / 8 := by
    have ht2_le : t ^ 2 ≤ t := by nlinarith only [ht_pos, ht_1]
    have hle : M₀ * C_y * t + (1 / 2 : ℝ) * M₀ * C_y ^ 2 * t ^ 2 ≤ t * den := by
      have hM0 : 0 ≤ M₀ := norm_nonneg _
      calc M₀ * C_y * t + (1 / 2 : ℝ) * M₀ * C_y ^ 2 * t ^ 2
          ≤ M₀ * C_y * t + (1 / 2 : ℝ) * M₀ * C_y ^ 2 * t := by gcongr
        _ ≤ M₀ * C_y * t + (1 / 2 : ℝ) * M₀ * C_y ^ 2 * t + t := le_add_of_nonneg_right ht_pos.le
        _ = t * den := by dsimp only [den]; ring
    exact hle.trans ht_den
  have hRHS_norm : ‖(1 / 2 : ℝ) • (t ^ 2 • w₂)‖ ≤
      ((1 / 8 : ℝ) * ‖w₂‖ + (9 / 128 : ℝ) * ‖w₂‖) * t ^ 2 := by
    rw [hL_id, norm_neg]
    calc ‖_‖ ≤ ‖(1 / 2 : ℝ) • L (t • fderiv ℝ (fderiv ℝ f) xStar vStar d +
            t • fderiv ℝ (fderiv ℝ f) xStar d vStar + fderiv ℝ (fderiv ℝ f) xStar d d)‖ +
          ‖L (ContDiff.taylorRemainder2 f xStar h)‖ := norm_add_le _ _
      _ ≤ (M₀ * C_y * t + (1 / 2 : ℝ) * M₀ * C_y ^ 2 * t ^ 2) * t ^ 2 +
            ((9 / 128 : ℝ) * ‖w₂‖) * t ^ 2 := add_le_add hcross_bd hrem_h_bd
      _ ≤ ((1 / 8 : ℝ) * ‖w₂‖) * t ^ 2 + ((9 / 128 : ℝ) * ‖w₂‖) * t ^ 2 := by
          gcongr; linarith only [hcross_lt]
      _ = ((1 / 8 : ℝ) * ‖w₂‖ + (9 / 128 : ℝ) * ‖w₂‖) * t ^ 2 := by ring
  rw [hLHS_norm] at hRHS_norm
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hcoeff := le_of_mul_le_mul_right hRHS_norm ht2_pos
  linarith only [hcoeff, hw₂_pos]

/-- Failure of the local error bound condition at an isolated singular zero
(`[IzKuSo18-1, Prop 1]`): if $x^* \in X^*$ is isolated in $X^*$ and $f'(x^*) v^* = 0$ for some
unit vector $v^*$, then `Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c`
fails for every $c > 0$. -/
theorem not_isLocalErrorBoundOn_of_isolated_singular
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {XStar : Set (EuclideanSpace ℝ (Fin n))} {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {R c : ℝ} (hxStar : xStar ∈ XStar) (hf0 : f xStar = 0)
    (hf_diff : DifferentiableAt ℝ f xStar)
    (hv : vStar ∈ nullSpace f xStar) (hv1 : ‖vStar‖ = 1)
    (hiso : ∃ r₀ > 0, XStar ∩ Metric.ball xStar r₀ = {xStar})
    (hR : 0 < R) (hc : 0 < c) :
    ¬ Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c := by
  intro heb
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := hiso
  have hfv : fderiv ℝ f xStar vStar = 0 := LinearMap.mem_ker.mp hv
  have hlo : (fun x ↦ f x - f xStar - fderiv ℝ f xStar (x - xStar)) =o[𝓝 xStar]
      fun x ↦ x - xStar :=
    hf_diff.hasFDerivAt.isLittleO
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.mem_nhds_iff.mp (hlo.bound (by positivity : 0 < 1 / (2 * c)))
  let t : ℝ := min (r₀ / 4) (min (R / 2) (δ / 2))
  have ht_pos : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let x : EuclideanSpace ℝ (Fin n) := xStar + t • vStar
  have hx_norm : ‖x - xStar‖ = t := by
    rw [show x - xStar = t • vStar by simp [x], norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      hv1, mul_one]
  have hx_ball_R : x ∈ Metric.ball xStar R := by
    rw [Metric.mem_ball, dist_eq_norm, hx_norm]
    have ht_R : t ≤ R / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hx_ball_δ : x ∈ Metric.ball xStar δ := by
    rw [Metric.mem_ball, dist_eq_norm, hx_norm]
    have ht_δ : t ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hfx_le : ‖f x‖ ≤ (1 / (2 * c)) * t := by
    have hb := hδ_spec hx_ball_δ
    have hfv_smul : fderiv ℝ f xStar (x - xStar) = 0 := by
      rw [show x - xStar = t • vStar by simp [x], map_smul, hfv, smul_zero]
    rw [Set.mem_ofPred_eq, hf0, sub_zero, hfv_smul, sub_zero, hx_norm] at hb
    exact hb
  have hinf_le : Metric.infDist x XStar ≤ t / 2 := by
    calc Metric.infDist x XStar ≤ c * ‖f x‖ := heb.infDist_le hx_ball_R
      _ ≤ c * ((1 / (2 * c)) * t) := mul_le_mul_of_nonneg_left hfx_le hc.le
      _ = t / 2 := by field_simp [hc.ne']
  have hinf_ge : t ≤ Metric.infDist x XStar := by
    refine (Metric.le_infDist ⟨xStar, hxStar⟩).mpr fun y hy ↦ ?_
    by_cases hyx : y = xStar
    · subst hyx; rw [dist_eq_norm, hx_norm]
    · have hy_out : y ∉ Metric.ball xStar r₀ := fun hy_in ↦
        hyx (Set.mem_singleton_iff.mp (hr₀_eq ▸ ⟨hy, hy_in⟩))
      rw [Metric.mem_ball, not_lt] at hy_out
      have htri : r₀ ≤ dist x y + dist x xStar := by
        calc r₀ ≤ dist y xStar := hy_out
          _ ≤ dist y x + dist x xStar := dist_triangle y x xStar
          _ = dist x y + dist x xStar := by rw [dist_comm]
      have ht_r₀ : t ≤ r₀ / 4 := min_le_left _ _
      rw [dist_eq_norm x xStar, hx_norm] at htri
      linarith
  linarith

/-- Local linear convergence and safeguarded null-space acceleration of $\gamma\mathrm{AALM}(m=1,
r)$ with $\mu_k = \mu_0 \|f(x_k)\|^p$ ($p \ge 2$, $\mu_0 > 0$) in the $2$-regular singular regime,
combining `lm_twoRegular_pnm_assumptions` with `theorem_main_linear_convergence_within`. -/
theorem theorem_gammaAALM_twoRegular_convergence
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    (hf0 : f xStar = 0) (hf2 : ContDiff ℝ 2 f)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hfin : Module.finrank ℝ (nullSpace f xStar) = 1)
    (hv : vStar ∈ nullSpace f xStar) (hv1 : ‖vStar‖ = 1)
    (hRN : rangeSpace f xStar = orthComplement (nullSpace f xStar))
    (htwo : TwoRegularity.IsTwoRegularAt f xStar vStar)
    {p μ₀ r : ℝ} (hp : 2 ≤ p) (hμ₀ : 0 < μ₀) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      (starlikeDomain xStar vStar ε δ).Nonempty ∧
      ∀ x₀ ∈ starlikeDomain xStar vStar ε δ,
        let xSeq := gammaAALMIter f μ₀ p r x₀
        let R := rangeSpace f xStar
        let N := nullSpace f xStar
        let e : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ errorVec xStar (xSeq k)
        let w : ℕ → EuclideanSpace ℝ (Fin n) :=
          fun k ↦ lmStepPaper f (μ₀ * ‖f (xSeq k)‖ ^ p) (xSeq k)
        (∀ k, xSeq k ∈ starlikeDomain xStar vStar ε δ) ∧
        (∀ k, (fderiv ℝ f (xSeq k)).IsInvertible ∧ (fderiv ℝ f (xSeq k)).adjoint.IsInvertible) ∧
        (∀ k, ‖R.starProjection (e (k + 2))‖ ≤ C * max (‖e (k + 1)‖ ^ 2) (‖e k‖ ^ 2)) ∧
        (∀ k, ‖N.starProjection (e (k + 2))‖ ≤
          κ * safeguardedStepGain r (w (k + 1)) (w k) * ‖N.starProjection (e (k + 1))‖) ∧
        (∀ k, ‖N.starProjection (e (k + 1))‖ ≤ κ * ‖N.starProjection (e k)‖) ∧
        Tendsto xSeq atTop (𝓝 xStar) := by
  let Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (μ₀ * ‖f x‖ ^ p) • (fderiv ℝ f x).adjoint.inverse
  obtain ⟨hassump, ε₀, hε₀, δ₀, hδ₀, hLM⟩ :=
    lm_twoRegular_pnm_assumptions hf0 hf2 hf'' hfin hv hv1 hRN htwo hp hμ₀
  obtain ⟨ε, hε, δ, hδ, hε_le, hδ_le, C, hC, κ, hκ, hne, hmain⟩ :=
    theorem_main_linear_convergence_within hassump hr0 hr1 hε₀ hδ₀
  refine ⟨ε, hε, δ, hδ, C, hC, κ, hκ, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨-, hmem, -, hR, hNθ, hNκ, htend⟩ := hmain x₀ hx₀
  have hmem₀ : ∀ k, stateGammaAApNMIter f Ω 0 r x₀ k ∈ starlikeDomain xStar vStar ε₀ δ₀ :=
    fun k ↦ TwoRegularity.starlikeSector_mono hε_le hδ_le (hmem k)
  have hstep_eq : ∀ k,
      lmStepPaper f (μ₀ * ‖f (stateGammaAApNMIter f Ω 0 r x₀ k)‖ ^ p)
        (stateGammaAApNMIter f Ω 0 r x₀ k) =
      pnmUpdateStep f (Ω (stateGammaAApNMIter f Ω 0 r x₀ k)) 0
        (stateGammaAApNMIter f Ω 0 r x₀ k) := fun k ↦
    (hLM _ (hmem₀ k)).2.2
  have hseq_eq : gammaAALMIter f μ₀ p r x₀ = stateGammaAApNMIter f Ω 0 r x₀ := by
    funext k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        rcases k with _ | _ | k
        · rw [gammaAALMIter_zero, stateGammaAApNMIter_zero]
        · rw [gammaAALMIter_one, stateGammaAApNMIter_one,
            (stateGammaAApNMIter_zero f Ω 0 r x₀).symm, hstep_eq 0, Pi.zero_apply]
        · rw [gammaAALMIter_succ_succ, stateGammaAApNMIter_succ_succ,
            ih k (by omega), ih (k + 1) (by omega), hstep_eq k, hstep_eq (k + 1)]
          simp only [Pi.zero_apply]
  rw [hseq_eq]
  refine ⟨hmem, fun k ↦ ⟨(hLM _ (hmem₀ k)).1, (hLM _ (hmem₀ k)).2.1⟩, ?_, ?_, ?_, htend⟩
  · intro k; simpa only [errorVec_def] using hR k
  · intro k; simpa only [errorVec_def, Pi.zero_apply, hstep_eq] using hNθ k
  · intro k; simpa only [errorVec_def] using hNκ k

/-- **Joint intended-domain non-vacuity witness for singular $2$-regular $\gamma\mathrm{AALM}$**:
on $f(x_1, x_2) = (x_1 + x_2^2,\, x_1 x_2 + x_2^2 / 2)$ (`TwoRegularity.twoRegWitnessPos`) at
$x^* = 0$ along $v^* = e_2$, the Jacobian $f'(0)$ is singular, `IsLocalErrorBoundOn` fails on
every ball $B_R(0)$ relative to the zero set $\{z \mid f(z) = 0\}$, `PaperTwoRegularAssumptions`
holds for $\Omega(x) = \|f(x)\|^2 f'(x)^{-T}$, and there is an explicit initial point $x_0$ in
the starlike sector whose `gammaAALMIter` sequence converges to $0$ with quadratic range control
and safeguarded null-space acceleration. -/
theorem singular_gammaAALM_euclid2_witness :
    let f := TwoRegularity.twoRegWitnessPos
    let vStar := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let XStar : Set (EuclideanSpace ℝ (Fin 2)) := {z | f z = 0}
    let Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (1 * ‖f x‖ ^ (2 : ℝ)) • (fderiv ℝ f x).adjoint.inverse
    f 0 = 0 ∧
    ¬ (fderiv ℝ f 0).IsInvertible ∧
    (∀ R > 0, ∀ c > 0, ¬ Optimization.IsLocalErrorBoundOn f XStar (Metric.ball 0 R) c) ∧
    PaperTwoRegularAssumptions f 0 vStar Ω 0 ∧
    ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x₀ ∈ starlikeDomain 0 vStar ε δ,
        let xSeq := gammaAALMIter f 1 2 (1 / 2) x₀
        let R := rangeSpace f 0
        let N := nullSpace f 0
        let e : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ errorVec 0 (xSeq k)
        let w : ℕ → EuclideanSpace ℝ (Fin 2) :=
          fun k ↦ lmStepPaper f (1 * ‖f (xSeq k)‖ ^ (2 : ℝ)) (xSeq k)
        (∀ k, xSeq k ∈ starlikeDomain 0 vStar ε δ) ∧
        (∀ k, (fderiv ℝ f (xSeq k)).IsInvertible) ∧
        (∀ k, ‖R.starProjection (e (k + 2))‖ ≤ C * max (‖e (k + 1)‖ ^ 2) (‖e k‖ ^ 2)) ∧
        (∀ k, ‖N.starProjection (e (k + 2))‖ ≤
          κ * safeguardedStepGain (1 / 2) (w (k + 1)) (w k) * ‖N.starProjection (e (k + 1))‖) ∧
        (∀ k, ‖N.starProjection (e (k + 1))‖ ≤ κ * ‖N.starProjection (e k)‖) ∧
        Tendsto xSeq atTop (𝓝 0) := by
  intro f vStar XStar Ω
  obtain ⟨hf0, hcd, hRN, hfin, hv_mem, hv1, htwo, -⟩ :=
    TwoRegularity.twoRegWitnessPos_pnm_witness
  have hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) 0) =O[𝓝 0]
      fun x ↦ x - 0 := by
    have hcd1 : ContDiff ℝ ⊤ (fderiv ℝ f) := hcd.fderiv_right (m := ⊤) (by simp)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) 0 :=
      ((hcd1.contDiffAt (x := 0)).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    exact DifferentiableAt.isBigO_sub hdiff
  have hsing : ¬ (fderiv ℝ f 0).IsInvertible := fun hinv ↦ by
    have hv_ne : vStar ≠ 0 := by intro h0; simp [vStar] at h0
    exact hv_ne (hinv.injective (by simpa using LinearMap.mem_ker.mp hv_mem))
  have hno_eb : ∀ R > 0, ∀ c > 0,
      ¬ Optimization.IsLocalErrorBoundOn f XStar (Metric.ball 0 R) c := fun R hR c hc ↦
    not_isLocalErrorBoundOn_of_twoRegular (XStar := XStar) hf0
      (fun _ hz ↦ hz.1) hR (hcd.of_le (by norm_num)).contDiffOn hv_mem hv1 htwo hc
  have hassump := (lm_twoRegular_pnm_assumptions hf0 (hcd.of_le (by norm_num)) hf''
    hfin hv_mem hv1 hRN htwo (p := 2) (μ₀ := 1) le_rfl one_pos).1
  obtain ⟨ε, hε, δ, hδ, C, hC, κ, hκ, hne, hconv⟩ :=
    theorem_gammaAALM_twoRegular_convergence hf0 (hcd.of_le (by norm_num)) hf''
      hfin hv_mem hv1 hRN htwo (p := 2) (μ₀ := 1) (r := 1 / 2) le_rfl one_pos
      (by norm_num) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hmem, hinv, hR_bd, hNθ, hNκ, htend⟩ := hconv x₀ hx₀
  exact ⟨hf0, hsing, hno_eb, hassump, ε, hε, δ, hδ, C, hC, κ, hκ, x₀, hx₀,
    hmem, fun k ↦ (hinv k).1, hR_bd, hNθ, hNκ, htend⟩

/-- **Joint intended-domain non-vacuity witness for nonsingular $\gamma\mathrm{AALM}$**: on
$f(x_1, x_2) = (x_1 + x_2^2,\, x_2)$ near $x^* = 0$ (whose Jacobian $f'(0) = I$ is invertible and
which satisfies `IsLocalErrorBoundOn f {0} (B_{1/4}(0)) 4`),
`gammaAALM_quadratic_preservation_nonsingular` applies and yields an explicit pair
$x_{\mathrm{curr}} = (\rho / 8) e_1$, $x_{\mathrm{prev}} = (\rho / 2) e_1$ in $\overline{B}_\rho(0)$
with $w_{\mathrm{prev}} \ne 0$, $\|w_{\mathrm{curr}}\| \le \frac{1}{2} \|w_{\mathrm{prev}}\|$,
and quadratic preservation $\|x_{k+1}^{\gamma AA} - 0\| \le \hat{C} \|x_{\mathrm{curr}} - 0\|^2$. -/
theorem nonsingular_gammaAALM_euclid2_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      f 0 = 0 ∧
      (fderiv ℝ f 0).IsInvertible ∧
      Optimization.IsLocalErrorBoundOn f {0} (Metric.ball 0 (1 / 4)) 4 ∧
      ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C_LM > 0, C_LM * ρ < 1 ∧
        ∃ xCurr xPrev : EuclideanSpace ℝ (Fin 2),
          xCurr ∈ Metric.closedBall 0 ρ ∧
          xPrev ∈ Metric.closedBall 0 ρ ∧
          let wCurr := lmStepPaper f (1 * ‖f xCurr‖ ^ 2) xCurr
          let wPrev := lmStepPaper f (1 * ‖f xPrev‖ ^ 2) xPrev
          let C₁ := (1 + C_LM * ρ) / (1 - C_LM * ρ)
          let C_hat := C_LM * (1 + 2 * C₁ ^ 2 / (1 - (1 / 2 : ℝ) ^ 2))
          wPrev ≠ 0 ∧
          ‖wCurr‖ ≤ (1 / 2 : ℝ) * ‖wPrev‖ ∧
          ‖gammaAApNMStep (1 / 2) xCurr xPrev wCurr wPrev - 0‖ ≤ C_hat * ‖xCurr - 0‖ ^ 2 := by
  obtain ⟨f, hcoord, hf0, hf'0, hinv0, heb, -⟩ :=
    Optimization.exists_nonsingular_finTwo_localErrorBound_and_lm_quadratic_convergence
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hf_eq : f = fun x ↦ x + (p₁ x ^ 2) • e₀ := by
    ext x i; fin_cases i <;> simp [hcoord x, e₀, p₁]
  have hcd : ContDiff ℝ 2 f := by
    rw [hf_eq]; exact contDiff_id.add ((p₁.contDiff.pow 2).smul contDiff_const)
  have hfderiv_eq : fderiv ℝ f = fun x ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + (2 * p₁ x) • (p₁.smulRight e₀) := by
    rw [hf_eq]; ext1 x
    have hp :
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p₁ z ^ 2) ((2 * p₁ x) • p₁) x := by
      convert p₁.hasFDerivAt.mul p₁.hasFDerivAt using 1
      · funext z; simp [sq]
      · ext v; simp [two_mul, add_mul]
    have hsmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (p₁ z ^ 2) • e₀)
        ((2 * p₁ x) • (p₁.smulRight e₀)) x := by
      convert hp.smul_const e₀ using 1; ext v; simp [ContinuousLinearMap.smulRight_apply, smul_smul]
    exact ((hasFDerivAt_id x).add hsmul).fderiv
  have hm : ‖(fderiv ℝ f 0).inverse‖⁻¹ / 2 = (1 / 2 : ℝ) := by
    rw [hf'0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.norm_id]; norm_num
  have hM : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ 2 := fun z _ ↦ by
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((2 : ℝ) • p₁).smulRight (p₁.smulRight e₀)
    have hderiv2 : HasFDerivAt (fderiv ℝ f) B z := by
      rw [show fderiv ℝ f = fun x ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + B x from
        by ext x u v; simp [hfderiv_eq, B, ContinuousLinearMap.smulRight_apply, smul_smul]]
      exact B.hasFDerivAt.const_add _
    rw [hderiv2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [show B u v = (2 * p₁ u * p₁ v) • e₀ by
      simp [B, ContinuousLinearMap.smulRight_apply, smul_smul, mul_assoc],
      norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hu : |p₁ u| ≤ ‖u‖ := by simpa [Real.norm_eq_abs, p₁] using PiLp.norm_apply_le u 1
    have hv : |p₁ v| ≤ ‖v‖ := by simpa [Real.norm_eq_abs, p₁] using PiLp.norm_apply_le v 1
    gcongr
  obtain ⟨ρ, hρ_mem, C_LM, hC_LM, hCρ, hpres⟩ :=
    gammaAALM_quadratic_preservation_nonsingular hf0 (by norm_num) hcd.contDiffOn hinv0 hm hM
      (by norm_num) one_pos (r := 1 / 2) (by norm_num) (by norm_num)
  have hρ0 : 0 < ρ := hρ_mem.1
  have hρ1 : ρ < 1 := hρ_mem.2
  have hline_step : ∀ {t : ℝ}, 0 < t →
      lmStepPaper f (1 * ‖f (t • e₀)‖ ^ 2) (t • e₀) = -(t / (1 + t ^ 2)) • e₀ := fun {t} ht ↦ by
    have hp1t : p₁ (t • e₀) = 0 := by simp [p₁, e₀]
    have hf_line : f (t • e₀) = t • e₀ := by
      rw [hf_eq]; dsimp only; rw [hp1t]; simp
    have hfd_line : fderiv ℝ f (t • e₀) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [hfderiv_eq]; dsimp only; rw [hp1t]; simp
    have hinv_line : (fderiv ℝ f (t • e₀)).IsInvertible := by
      rw [hfd_line]; exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), rfl⟩
    have hμ_eq : 1 * ‖f (t • e₀)‖ ^ 2 = t ^ 2 := by
      rw [hf_line, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he₀_norm, mul_one, one_mul]
    have hμ_pos : 0 < 1 * ‖f (t • e₀)‖ ^ 2 := by rw [hμ_eq]; positivity
    rw [lmStepPaper_def, ← pnmStep_levenbergMarquardt hinv_line hμ_pos, pnmUpdateStep_apply,
      sub_zero, hfd_line, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.inverse_id,
      hμ_eq, hf_line]
    have hadd : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (t ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) =
        (1 + t ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      ext u; simp [add_smul]
    rw [hadd, ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id,
      smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← neg_smul]
    congr 1; ring
  let xCurr : EuclideanSpace ℝ (Fin 2) := (ρ / 8) • e₀
  let xPrev : EuclideanSpace ℝ (Fin 2) := (ρ / 2) • e₀
  have hxCurr_mem : xCurr ∈ Metric.closedBall 0 ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), he₀_norm, mul_one]
    linarith
  have hxPrev_mem : xPrev ∈ Metric.closedBall 0 ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), he₀_norm, mul_one]
    linarith
  have hwCurr_eq : lmStepPaper f (1 * ‖f xCurr‖ ^ 2) xCurr =
      -((ρ / 8) / (1 + (ρ / 8) ^ 2)) • e₀ := hline_step (by positivity)
  have hwPrev_eq : lmStepPaper f (1 * ‖f xPrev‖ ^ 2) xPrev =
      -((ρ / 2) / (1 + (ρ / 2) ^ 2)) • e₀ := hline_step (by positivity)
  have hwPrev_ne : lmStepPaper f (1 * ‖f xPrev‖ ^ 2) xPrev ≠ 0 := by
    rw [hwPrev_eq]
    intro h0
    have hc0 : -((ρ / 2) / (1 + (ρ / 2) ^ 2)) = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      simpa [e₀] using this
    have hpos : 0 < (ρ / 2) / (1 + (ρ / 2) ^ 2) := by positivity
    linarith
  have hwRatio : ‖lmStepPaper f (1 * ‖f xCurr‖ ^ 2) xCurr‖ ≤
      (1 / 2 : ℝ) * ‖lmStepPaper f (1 * ‖f xPrev‖ ^ 2) xPrev‖ := by
    rw [hwCurr_eq, hwPrev_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity), he₀_norm, mul_one,
      mul_one]
    have hc1 : (ρ / 8) / (1 + (ρ / 8) ^ 2) ≤ ρ / 8 :=
      div_le_self (by positivity) (by linarith [sq_nonneg (ρ / 8)])
    have hp1 : ρ / 5 ≤ (1 / 2 : ℝ) * ((ρ / 2) / (1 + (ρ / 2) ^ 2)) := by
      have hden1 : 0 < 1 + (ρ / 2) ^ 2 := by positivity
      have hden_le : 1 + (ρ / 2) ^ 2 ≤ 5 / 4 := by nlinarith
      rw [show (1 / 2 : ℝ) * ((ρ / 2) / (1 + (ρ / 2) ^ 2)) =
        (ρ / 4) / (1 + (ρ / 2) ^ 2) by ring, le_div_iff₀ hden1]
      nlinarith
    linarith
  exact ⟨f, hf0, hinv0, heb, ρ, hρ_mem, C_LM, hC_LM, hCρ, xCurr, xPrev,
    hxCurr_mem, hxPrev_mem, hwPrev_ne, hwRatio,
    hpres xCurr xPrev hxCurr_mem hxPrev_mem hwPrev_ne hwRatio⟩

end Section4_3TwoRegularLM

end Papers.arxiv_2508_12513

end
