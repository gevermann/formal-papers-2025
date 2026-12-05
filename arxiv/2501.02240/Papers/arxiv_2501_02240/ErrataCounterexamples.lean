module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02240.BallisticAsymptotics
public import Papers.arxiv_2501_02240.BallisticOneDim
public import Papers.arxiv_2501_02240.DiffusionAsymptotics
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Formalization Counterexamples (`arXiv:2501.02240v1`)

Constructs compiling counterexamples on genuine carriers under all standing and local assumptions
of `main.tex` (`arXiv:2501.02240v1`) disproving three literal
compiled statements:

1. Dimension-`d \ge 2` diffusion coefficient `C = (15 + 7\sqrt{5}) / 30` (`\S4.3.1`, line 1370)
   and `C = 2 / 3` (`\S4.3.2`, line 1594), evaluated at `d = 2` where the spherical second moment
   equals `1 / 2 \ne 1 / 3` (`integral_inner_sq_velocityMeasure`).
2. Unscaled shift `t^{-d} \int \rho_{\mathrm{in}}(y) F(x / t - y) \, dy` in Theorem 3.1(a)
   `\eqref{thmselfsimilar}` (lines 691, 1114--1115) vs the true convolution
   `rhoBallistic rhoIn t x = \int \rho_{\mathrm{in}}(x - t y) \, d\mu_F(y)`, which fails even to
   recover `\rho(t, x) \to \rho_{\mathrm{in}}(x)` as `t \to 0^+`.
3. Pure `t^2` scaling `\int \|x\|^2 \rho(t, x)\,dx = C_0 t^2` without initial second moment
   `M_2(\rho_{\mathrm{in}})` in Theorem 3.1(a) `\eqref{MSDgamma1/2}` (lines 695, 1118--1125),
   refuted on the normalized `d = 1` Gaussian initial datum `\pi^{-1/2} \exp(-\|x\|^2)`.

## Main declarations

- `Papers.«arxiv-2501.02240».gaussianDensity`: normalized Gaussian initial datum
  `\pi^{-d/2} \exp(-\|x\|^2)` on `\mathbb{R}^d` (`\int = 1`, `M_2 = d / 2`).
- `Papers.«arxiv-2501.02240».erratum_diffusionCoeff_gamma_zero_dim_two`,
  `Papers.«arxiv-2501.02240».erratum_diffusionCoeff_gamma_neg_dim_two`,
  `Papers.«arxiv-2501.02240».erratum_tildeHatRhoEps_limit_dim_two`: `d = 2` diffusion coefficient
  counterexamples (`\S4.3.1`, `\S4.3.2`).
- `Papers.«arxiv-2501.02240».erratum_thmselfsimilar_shift_dim_one`,
  `Papers.«arxiv-2501.02240».erratum_msd_pure_t_sq_gaussian`: Theorem 3.1(a) shift and MSD
  counterexamples (`\eqref{thmselfsimilar}`, `\eqref{MSDgamma1/2}`).

## Source correspondence

In `main.tex` (`arXiv:2501.02240v1`):
- `\S4.3.1` (line 1370): `erratum_diffusionCoeff_gamma_zero_dim_two`
- `\S4.3.2` (line 1594): `erratum_diffusionCoeff_gamma_neg_dim_two`
- Theorem 3.1(a), `\eqref{thmselfsimilar}` (lines 691, 1114--1115):
  `erratum_thmselfsimilar_shift_dim_one`
- Theorem 3.1(a), `\eqref{MSDgamma1/2}` (lines 695, 1118--1125): `erratum_msd_pure_t_sq_gaussian`
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory ProbabilityTheory Complex Real Filter Topology Set
open scoped FourierTransform RealInnerProductSpace InnerProductSpace

noncomputable section

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Normalized Gaussian initial datum (`\int \rho_{\mathrm{in}} = 1`, `M_2 = d / 2`) -/

/-- Normalized Gaussian initial density `\rho_{\mathrm{in}}(x) = \pi^{-d/2} \exp(-\|x\|^2)` on
`\mathbb{R}^d`, satisfying `0 < \rho_{\mathrm{in}}(x) \le 1`, `\int \rho_{\mathrm{in}} = 1`,
and finite second moment `M_2 = d / 2`. -/
def gaussianDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2)

/-- Unfolding lemma for `gaussianDensity`. -/
lemma gaussianDensity_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d x = Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2) := by
  rfl

lemma gaussianDensity_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 < gaussianDensity d x := by
  rw [gaussianDensity_def]; positivity

lemma continuous_gaussianDensity (d : ℕ) : Continuous (gaussianDensity d) := by
  unfold gaussianDensity; fun_prop

lemma norm_gaussianDensity_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianDensity d x‖ ≤ Real.pi ^ (-(d : ℝ) / 2) := by
  rw [Real.norm_of_nonneg (gaussianDensity_pos d x).le, gaussianDensity_def]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

lemma integrable_gaussianDensity (d : ℕ) : Integrable (gaussianDensity d) volume := by
  have hint : Integrable (fun x : Vec d ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    have hce := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Vec d) (b := (1 : ℂ)) (by simp) 0 0).norm
    refine hce.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [zero_mul, add_zero, neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      Complex.norm_exp, Complex.ofReal_re]
  refine (hint.const_mul (Real.pi ^ (-(d : ℝ) / 2))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [gaussianDensity_def]

lemma integral_gaussianDensity (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), gaussianDensity d x = 1 := by
  simp_rw [gaussianDensity_def, integral_const_mul,
    show ∀ x : Vec d, -‖x‖ ^ 2 = -(1 : ℝ) * ‖x‖ ^ 2 from fun _ ↦ by ring,
    GaussianFourier.integral_rexp_neg_mul_sq_norm zero_lt_one, div_one, finrank_euclideanSpace_fin]
  rw [← Real.rpow_add Real.pi_pos, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]

lemma integrable_norm_sq_mul_gaussianDensity (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * |gaussianDensity d z|) volume := by
  have hdom : Integrable (fun z : Vec d ↦ 2 * Real.pi ^ (-(d : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) volume := by
    have hce := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Vec d) (b := ((1 / 2 : ℝ) : ℂ)) (by simp) 0 0).norm
    refine (hce.const_mul (2 * Real.pi ^ (-(d : ℝ) / 2))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [zero_mul, add_zero, neg_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re, neg_mul]
  have hc : Continuous fun z : Vec d ↦ ‖z‖ ^ 2 * |gaussianDensity d z| :=
    (continuous_norm.pow 2).mul (continuous_gaussianDensity d).abs
  refine hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)),
    abs_of_pos (gaussianDensity_pos d z), gaussianDensity_def]
  have hexp : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * ‖z‖ ^ 2)]
  have hmul : ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    calc ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
        = 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) := by ring
      _ ≤ 2 * Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) := by gcongr
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  calc ‖z‖ ^ 2 * (Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2))
      = Real.pi ^ (-(d : ℝ) / 2) * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) := by ring
    _ ≤ Real.pi ^ (-(d : ℝ) / 2) * (2 * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by gcongr
    _ = 2 * Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by ring

lemma integral_norm_sq_mul_gaussianDensity_one :
    ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 * gaussianDensity 1 z = 1 / 2 := by
  have h1d : ∫ z : Vec 1, ‖z‖ ^ 2 * gaussianDensity 1 z =
      Real.pi ^ (-(1 : ℝ) / 2) * ∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2) := by
    let e1 : (Fin 1 → ℝ) ≃ᵐ Vec 1 := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
    let e2 : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have hmp1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_toLp (Fin 1)
    have hmp2 : MeasurePreserving e2 volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have hmp : MeasurePreserving (e2.trans e1) volume volume := hmp1.comp hmp2
    rw [← hmp.integral_comp', ← integral_const_mul]
    congr 1 with u
    have hnu : ‖(e2.trans e1) u‖ ^ 2 = u ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [e1, e2]
    rw [gaussianDensity_def, hnu]; push_cast; ring
  have hibp : ∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    let F : ℝ → ℝ := fun u ↦ -(1 / 2 : ℝ) * u * Real.exp (-u ^ 2)
    have hF_deriv : ∀ u : ℝ,
        HasDerivAt F (u ^ 2 * Real.exp (-u ^ 2) - (1 / 2 : ℝ) * Real.exp (-u ^ 2)) u := by
      intro u
      have hu : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) u := by
        simpa using (hasDerivAt_id u).const_mul (-(1 / 2 : ℝ))
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) ((-2 * u) * Real.exp (-u ^ 2)) u := by
        have hpow : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * u)) u :=
          ((hasDerivAt_pow 2 u).neg).congr_deriv (by ring)
        simpa [mul_comm, mul_assoc, mul_left_comm] using hpow.exp
      convert hu.mul he using 1; ring
    have h1 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) volume :=
      (integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (s := 2) (by norm_num)).congr
        (Filter.Eventually.of_forall fun u ↦ by simp only [Real.rpow_two, neg_one_mul])
    have h2 : Integrable (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-u ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (1 / 2)).congr
        (Filter.Eventually.of_forall fun _ ↦ by ring_nf)
    have hF_top : Tendsto F atTop (𝓝 0) := by
      have ho : (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) =o[atTop]
          fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u) := by
        simpa [Real.rpow_one] using rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) zero_lt_one 1
      have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      simpa [F, mul_assoc] using (ho.tendsto_zero_of_tendsto hexp0).const_mul (-(1 / 2 : ℝ))
    have hF_bot : Tendsto F atBot (𝓝 0) := by
      have hneg : (fun u : ℝ ↦ -F (-u)) = F := funext fun u ↦ by
        dsimp [F]; rw [neg_sq]; ring
      simpa [hneg, neg_zero] using (hF_top.comp tendsto_neg_atBot_atTop).neg
    have h0 := integral_of_hasDerivAt_of_tendsto (fun u ↦ hF_deriv u) (h1.sub h2) hF_bot hF_top
    rw [sub_self, integral_sub h1 h2, integral_const_mul,
      show (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi by
        simpa using integral_gaussian (1 : ℝ)] at h0
    linarith
  rw [h1d, hibp, Real.sqrt_eq_rpow, ← mul_assoc, mul_comm (Real.pi ^ (-(1 : ℝ) / 2)) (1 / 2),
    mul_assoc, ← Real.rpow_add Real.pi_pos, show -(1 : ℝ) / 2 + 1 / 2 = 0 by norm_num,
    Real.rpow_zero, mul_one]

lemma physFourier_gaussianDensity_pos (d : ℕ) (xi : EuclideanSpace ℝ (Fin d)) :
    0 < (physFourier (gaussianDensity d) xi).re := by
  have hfour : physFourier (gaussianDensity d) xi = ((Real.exp (-‖xi‖ ^ 2 / 4) : ℝ) : ℂ) := by
    have hlin : physFourier (gaussianDensity d) xi =
        ((Real.pi ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          𝓕 (fun x : Vec d ↦ Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2)) ((2 * Real.pi)⁻¹ • xi) := by
      rw [physFourier_eq_fourier]
      have hfn : (fun x : Vec d ↦ ((gaussianDensity d x : ℝ) : ℂ)) =
          fun x : Vec d ↦ ((Real.pi ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
            Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2) := funext fun x ↦ by
        simp [gaussianDensity_def, Complex.ofReal_exp]
      rw [hfn, Real.fourier_eq, Real.fourier_eq]
      simp_rw [smul_comm (Real.fourierChar _) ((Real.pi ^ (-(d : ℝ) / 2) : ℝ) : ℂ),
        integral_smul, smul_eq_mul]
    rw [hlin, fourier_gaussian_innerProductSpace (by simp : 0 < (1 : ℂ).re),
      finrank_euclideanSpace_fin]
    have hnorm : ‖(2 * Real.pi)⁻¹ • xi‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖xi‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    have hpow : ((Real.pi ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.pi : ℂ) / 1) ^ ((d : ℂ) / 2) = 1 := by
      rw [div_one, show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow Real.pi_pos.le, ← Complex.ofReal_mul,
        ← Real.rpow_add Real.pi_pos, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, Complex.ofReal_one]
    have hexp : Complex.exp (-((Real.pi : ℂ) ^ 2) * (‖(2 * Real.pi)⁻¹ • xi‖ : ℂ) ^ 2 / 1) =
        ((Real.exp (-‖xi‖ ^ 2 / 4) : ℝ) : ℂ) := by
      rw [div_one, Complex.ofReal_exp]; congr 1
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hnorm]; push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp [hpi]; ring
    rw [← mul_assoc, hpow, one_mul, hexp]
  rw [hfour, Complex.ofReal_re]; positivity

/-! ### Counterexamples to `arXiv:2501.02240v1` Errata -/

/-- Counterexample to `\S4.3.1` (line 1370 of `arXiv:2501.02240v1`): in dimension `d = 2` at
`\gamma = 0`, the true diffusion coefficient `(15 + 7\sqrt{5})/20` strictly exceeds the paper's
formula `(15 + 7\sqrt{5})/30`. -/
theorem erratum_diffusionCoeff_gamma_zero_dim_two :
    diffusionCoeff 0 2 = (15 + 7 * Real.sqrt 5) / 20 ∧
    diffusionCoeff 0 2 ≠ (15 + 7 * Real.sqrt 5) / 30 := by
  have hval : diffusionCoeff 0 2 = (15 + 7 * Real.sqrt 5) / 20 := by
    rw [diffusionCoeff_zero]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpos : 0 < 15 + 7 * Real.sqrt 5 := by positivity
  intro h; linarith

/-- Counterexample to `\S4.3.2` (line 1594 of `arXiv:2501.02240v1`): in dimension `d = 2` at
`\gamma = -1 < 0`, the true diffusion coefficient is `1`, whereas the paper claims `2 / 3`. -/
theorem erratum_diffusionCoeff_gamma_neg_dim_two :
    diffusionCoeff (-1) 2 = 1 ∧ diffusionCoeff (-1) 2 ≠ 2 / 3 := by
  have hval : diffusionCoeff (-1) 2 = 1 := by
    rw [diffusionCoeff_neg (by norm_num)]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Laplace–Fourier manifestation of the `d = 2` diffusion coefficient erratum on the normalized
Gaussian initial datum `gaussianDensity 2` at `s = 1`, `\xi = e_0`: the true limit of
`tildeHatRhoEps` differs from the paper's `d = 3`-hardcoded resolvent formula. -/
theorem erratum_tildeHatRhoEps_limit_dim_two :
    let xi : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let hat0 : EuclideanSpace ℝ (Fin 2) → ℂ := physFourier (gaussianDensity 2)
    Tendsto (fun eps ↦ tildeHatRhoEps eps 0 1 1 hat0 xi) (𝓝[>] 0)
      (𝓝 (hat0 xi / (1 + ((15 + 7 * Real.sqrt 5 : ℝ) / 20 : ℂ)))) ∧
    hat0 xi / (1 + ((15 + 7 * Real.sqrt 5 : ℝ) / 20 : ℂ)) ≠
      hat0 xi / (1 + ((15 + 7 * Real.sqrt 5 : ℝ) / 30 : ℂ)) := by
  intro xi hat0
  have hxi : ‖xi‖ = 1 := by simp [xi]
  have hlim := tendsto_tildeHatRhoEps_gamma_zero (d := 2) zero_lt_one hat0 xi
  rw [diffusionCoeff_zero, hxi, one_pow, mul_one] at hlim
  rw [show ((((15 + 7 * Real.sqrt 5) / (10 * (2 : ℕ)) : ℝ) : ℂ)) =
      (((15 + 7 * Real.sqrt 5) / 20 : ℝ) : ℂ) by push_cast; norm_num] at hlim
  have hlim' : Tendsto (fun eps ↦ tildeHatRhoEps eps 0 1 1 hat0 xi) (𝓝[>] 0)
      (𝓝 (hat0 xi / (1 + ((15 + 7 * Real.sqrt 5 : ℝ) / 20 : ℂ)))) := by
    simpa [one_div] using hlim
  refine ⟨hlim', ?_⟩
  have hhat_ne : hat0 xi ≠ 0 := by
    intro h0; have := physFourier_gaussianDensity_pos 2 xi
    change (hat0 xi).re > 0 at this; rw [h0, Complex.zero_re] at this; linarith
  have h1 : (1 : ℂ) + ((15 + 7 * Real.sqrt 5 : ℝ) / 20 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp only [Complex.add_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  have h2 : (1 : ℂ) + ((15 + 7 * Real.sqrt 5 : ℝ) / 30 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp only [Complex.add_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  intro heq
  have hinv := (div_eq_div_iff h1 h2).mp heq
  have hd : ((1 : ℂ) + ((15 + 7 * Real.sqrt 5 : ℝ) / 20 : ℂ)) =
      1 + ((15 + 7 * Real.sqrt 5 : ℝ) / 30 : ℂ) :=
    mul_left_cancel₀ hhat_ne (by linear_combination -hinv)
  have hre := congrArg Complex.re hd
  simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.ofReal_re] at hre
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]

/-- Counterexample to `\eqref{thmselfsimilar}` (lines 691, 1114--1115 of `arXiv:2501.02240v1`) in
dimension `d = 1`: using the normalized tent density `rhoIn` supported in `[4, 6]` with
`rhoIn (e_0 * 5) = 1`, the true solution satisfies `rhoBallistic rhoIn 2 (5 e_0) > 0` and
`rhoBallistic rhoIn t (5 e_0) \to 1` as `t \to 0^+`, whereas the literal formula
`t^{-1} \int \rho_{\mathrm{in}}(t^{-1} x - z) \, d\mu_F(z)` equals `0` at `(t = 2, x = 5 e_0)` and
also vanishes for all small `t \in (0, 5 / 7)`. -/
theorem erratum_thmselfsimilar_shift_dim_one :
    let rhoIn : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ max 0 (1 - |y 0 - 5|)
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 5
    Continuous rhoIn ∧ (∀ y, 0 ≤ rhoIn y) ∧ Integrable rhoIn volume ∧
    rhoIn x₀ = 1 ∧ 0 < rhoBallistic rhoIn 2 x₀ ∧
    ((2 : ℝ) ^ (-1 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin 1),
      rhoIn ((2 : ℝ)⁻¹ • x₀ - z) ∂(ballisticMeasure 1 : Measure _) = 0) ∧
    (∀ t : ℝ, 0 < t → t < 5 / 7 →
      t ^ (-1 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin 1),
        rhoIn (t⁻¹ • x₀ - z) ∂(ballisticMeasure 1 : Measure _) = 0) := by
  intro rhoIn x₀
  have hcont : Continuous rhoIn :=
    continuous_const.max (continuous_const.sub (((EuclideanSpace.proj (0 : Fin 1)).continuous.sub
      continuous_const).abs))
  have hnn : ∀ y, 0 ≤ rhoIn y := fun _ ↦ le_max_left 0 _
  have hsupp : Function.support rhoIn ⊆ Metric.closedBall x₀ 1 := by
    intro y hy
    simp only [Function.mem_support, ne_eq, rhoIn, max_eq_left_iff, not_le] at hy
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    have h1 : |y 0 - 5| < 1 := by linarith
    have hsq : ∑ i : Fin 1, ‖(y - x₀) i‖ ^ 2 = (y 0 - 5) ^ 2 := by
      simp [x₀, Real.norm_eq_abs, sq_abs]
    rw [hsq, Real.sqrt_sq_eq_abs]; exact h1.le
  have hint : Integrable rhoIn volume :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ 1) hsupp)
  have hx0 : rhoIn x₀ = 1 := by simp [rhoIn, x₀]
  have htrue_pos : 0 < rhoBallistic rhoIn 2 x₀ := by
    rw [rhoBallistic_one_eq_intervalIntegral hcont 2 x₀,
      ← ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_intervalIntegral,
      ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_integral_cos]
    have hsingle : Continuous fun u : ℝ ↦ (EuclideanSpace.single 0 u : Vec 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi_iff.mpr fun i ↦ by fin_cases i; exact continuous_id)
    have hcont_cos : Continuous fun θ : ℝ ↦
        rhoIn (x₀ - (2 : ℝ) • EuclideanSpace.single 0 (Real.cos θ)) :=
      hcont.comp (continuous_const.sub
        (Continuous.smul (continuous_const (y := (2 : ℝ))) (hsingle.comp Real.continuous_cos)))
    have hpos_cos : 0 < ∫ θ in (0 : ℝ)..Real.pi,
        rhoIn (x₀ - (2 : ℝ) • EuclideanSpace.single 0 (Real.cos θ)) :=
      intervalIntegral.integral_pos Real.pi_pos hcont_cos.continuousOn
        (fun θ _ ↦ hnn _) ⟨Real.pi / 2, Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩,
          by simp [rhoIn, x₀]⟩
    exact mul_pos (inv_pos.mpr Real.pi_pos) hpos_cos
  have hcoord_bd : ∀ z : Vec 1, ‖z‖ ≤ 1 → |z 0| ≤ 1 := fun z hz ↦ by
    have hsq : |z 0| ^ 2 ≤ 1 ^ 2 := by
      have h0 : |z 0| ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg (z 0), norm_nonneg z]
    nlinarith [abs_nonneg (z 0)]
  have hvanish : ∀ t : ℝ, 0 < t → t < 5 / 7 →
      t ^ (-1 : ℝ) * ∫ z : Vec 1, rhoIn (t⁻¹ • x₀ - z) ∂(ballisticMeasure 1 : Measure _) = 0 := by
    intro t ht ht57
    have hae : ∀ᵐ z ∂(ballisticMeasure 1 : Measure (Vec 1)), ‖z‖ ≤ 1 := by
      filter_upwards [ae_iff.mpr (ballisticMeasure_compl_closedBall 1)] with z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hint0 : ∫ z : Vec 1, rhoIn (t⁻¹ • x₀ - z) ∂(ballisticMeasure 1 : Measure _) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      have hz0 := hcoord_bd z hz
      have hcoord : 7 < t⁻¹ * 5 := by
        have h7 : (7 / 5 : ℝ) < t⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) ht]; linarith
        linarith
      have harg : 1 < |(t⁻¹ • x₀ - z) 0 - 5| := by
        have hsub : (t⁻¹ • x₀ - z) 0 = t⁻¹ * 5 - z 0 := by simp [x₀]
        rw [hsub]
        have hge : t⁻¹ * 5 - z 0 - 5 > 1 := by linarith [(abs_le.mp hz0).2]
        exact hge.trans_le (le_abs_self _)
      exact max_eq_left (by linarith)
    rw [hint0, mul_zero]
  have h2 : (2 : ℝ) ^ (-1 : ℝ) * ∫ z : Vec 1,
      rhoIn ((2 : ℝ)⁻¹ • x₀ - z) ∂(ballisticMeasure 1 : Measure _) = 0 := by
    have hae : ∀ᵐ z ∂(ballisticMeasure 1 : Measure (Vec 1)), ‖z‖ ≤ 1 := by
      filter_upwards [ae_iff.mpr (ballisticMeasure_compl_closedBall 1)] with z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hint0 : ∫ z : Vec 1, rhoIn ((2 : ℝ)⁻¹ • x₀ - z) ∂(ballisticMeasure 1 : Measure _) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      have hz0 := hcoord_bd z hz
      have harg : 1 < |((2 : ℝ)⁻¹ • x₀ - z) 0 - 5| := by
        have hsub : ((2 : ℝ)⁻¹ • x₀ - z) 0 = (2 : ℝ)⁻¹ * 5 - z 0 := by simp [x₀]
        rw [hsub]
        have hle : (2 : ℝ)⁻¹ * 5 - z 0 - 5 < -1 := by linarith [(abs_le.mp hz0).1]
        exact (by linarith : 1 < -((2 : ℝ)⁻¹ * 5 - z 0 - 5)).trans_le (neg_le_abs _)
      exact max_eq_left (by linarith)
    rw [hint0, mul_zero]
  exact ⟨hcont, hnn, hint, hx0, htrue_pos, h2, hvanish⟩

/-- Counterexample to `\eqref{MSDgamma1/2}` (lines 695, 1118--1125 of `arXiv:2501.02240v1`): on
the normalized `d = 1` Gaussian initial datum `gaussianDensity 1` (`\int \rho_{\mathrm{in}} = 1`,
`M_2 = 1 / 2 > 0`), `MSD(t) = 1 / 2 + 1 / 2 * t^2`, which cannot equal `C_0 * t^2` for all `t > 0`.
-/
theorem erratum_msd_pure_t_sq_gaussian :
    let rhoIn := gaussianDensity 1
    Integrable rhoIn volume ∧
    (∫ x : EuclideanSpace ℝ (Fin 1), rhoIn x = 1) ∧
    (∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 * rhoIn z = 1 / 2) ∧
    (∀ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 * rhoBallistic rhoIn t x =
      1 / 2 + (1 / 2 : ℝ) * t ^ 2) ∧
    ¬ ∃ C₀ : ℝ, ∀ t > 0,
      ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 * rhoBallistic rhoIn t x = C₀ * t ^ 2 := by
  intro rhoIn
  have hri : Integrable rhoIn volume := integrable_gaussianDensity 1
  have hm2 : Integrable (fun z : Vec 1 ↦ ‖z‖ ^ 2 * |rhoIn z|) volume :=
    integrable_norm_sq_mul_gaussianDensity 1
  have hint1 : ∫ x : Vec 1, rhoIn x = 1 := integral_gaussianDensity 1
  have hm2_val : ∫ z : Vec 1, ‖z‖ ^ 2 * rhoIn z = 1 / 2 := integral_norm_sq_mul_gaussianDensity_one
  have hmsd : ∀ t : ℝ, ∫ x : Vec 1, ‖x‖ ^ 2 * rhoBallistic rhoIn t x =
      1 / 2 + (1 / 2 : ℝ) * t ^ 2 := fun t ↦ by
    have h := (integral_norm_sq_mul_rhoBallistic hri hm2 t).2
    rwa [hm2_val, hint1, mul_one] at h
  refine ⟨hri, hint1, hm2_val, hmsd, ?_⟩
  rintro ⟨C₀, hC⟩
  have h1 := hC 1 zero_lt_one
  have h2 := hC 2 (by norm_num)
  rw [hmsd 1] at h1
  rw [hmsd 2] at h2
  linarith

end

end Papers.arxiv_2501_02240
