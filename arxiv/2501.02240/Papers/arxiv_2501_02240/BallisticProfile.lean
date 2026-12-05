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

public import Papers.arxiv_2501_02240.BallisticMeasure
public import Papers.arxiv_2501_02240.FourierLaplace
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion

/-!
# Macroscopic Self-Similar Ballistic Density, Transforms, and MSD

Defines the macroscopic self-similar ballistic profile `rhoBallistic`, establishes continuity,
initial-time convergence `t \to 0`, `L^1` integrability, its exact spatial Fourier and
Laplace–Fourier transforms, Lerch–Fourier uniqueness, and the universal mean-squared
displacement identity `M_2(\rho_{\mathrm{in}}) + \frac{1}{2} t^2 \int \rho_{\mathrm{in}}`
(`\eqref{MSDgamma1/2}`).

## Main declarations

- `Papers.«arxiv-2501.02240».rhoBallistic`, `Papers.«arxiv-2501.02240».rhoBallistic_zero`,
  `Papers.«arxiv-2501.02240».continuous_rhoBallistic`,
  `Papers.«arxiv-2501.02240».tendsto_rhoBallistic_zero`,
  `Papers.«arxiv-2501.02240».integrable_rhoBallistic`: macroscopic ballistic profile and API.
- `Papers.«arxiv-2501.02240».fourier_rhoBallistic`,
  `Papers.«arxiv-2501.02240».laplace_fourier_rhoBallistic`,
  `Papers.«arxiv-2501.02240».eq_rhoBallistic_of_laplace_fourier_eq`: transforms and uniqueness.
- `Papers.«arxiv-2501.02240».integral_norm_sq_mul_rhoBallistic`: universal ballistic MSD
  formula (`\eqref{MSDgamma1/2}`).

## Source correspondence

In `main.tex`:
- Theorem 3.1(a), `\S4.2.1`, `\eqref{thmselfsimilar}`: `rhoBallistic`,
  `laplace_fourier_rhoBallistic`, `eq_rhoBallistic_of_laplace_fourier_eq`
- `\S4.2.1` (`\eqref{MSDgamma1/2}`): `integral_norm_sq_mul_rhoBallistic`
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory ProbabilityTheory Complex Real Filter Topology Set
open scoped FourierTransform RealInnerProductSpace InnerProductSpace

noncomputable section

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Limiting self-similar ballistic density `\rho(t, x) = \int \rho_{\mathrm{in}}(x - t y) \,`
`d\mu_F(y)`, where `\mu_F = \mathrm{ballisticMeasure}\ d` is the normalized unit-mass ballistic
measure (`2 F` in the paper's normalization). -/
def rhoBallistic {d : ℕ} [NeZero d] (rhoIn : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin d), rhoIn (x - t • y) ∂(ballisticMeasure d : Measure _)

/-- Unfolding lemma for `rhoBallistic`. -/
lemma rhoBallistic_def {d : ℕ} [NeZero d] (rhoIn : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rhoBallistic rhoIn t x =
      ∫ y : EuclideanSpace ℝ (Fin d), rhoIn (x - t • y) ∂(ballisticMeasure d : Measure _) := by
  rfl

/-- Initial datum `\rho(0, x) = \rho_{\mathrm{in}}(x)` for `rhoBallistic`. -/
@[simp, grind =]
lemma rhoBallistic_zero {d : ℕ} [NeZero d] (rhoIn : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rhoBallistic rhoIn 0 x = rhoIn x := by
  simp [rhoBallistic_def]

/-- Continuity in `x` of `rhoBallistic` for bounded continuous initial data. -/
theorem continuous_rhoBallistic {d : ℕ} [NeZero d] {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous rhoIn) {M : ℝ} (hM : ∀ x, |rhoIn x| ≤ M) (t : ℝ) :
    Continuous (rhoBallistic rhoIn t) := by
  rw [show rhoBallistic rhoIn t =
      fun x ↦ ∫ y : Vec d, rhoIn (x - t • y) ∂(ballisticMeasure d : Measure _) from
    funext fun x ↦ rhoBallistic_def rhoIn t x]
  exact continuous_of_dominated (bound := fun _ ↦ M)
    (fun x ↦ (hc.comp (by fun_prop : Continuous fun y : Vec d ↦ x - t • y)).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM _)
    (integrable_const M)
    (Filter.Eventually.of_forall fun y ↦ hc.comp (continuous_id.sub continuous_const))

/-- Convergence `\rho(t, x) \to \rho_{\mathrm{in}}(x)` as `t \to 0` for bounded continuous data. -/
theorem tendsto_rhoBallistic_zero {d : ℕ} [NeZero d] {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous rhoIn) {M : ℝ} (hM : ∀ x, |rhoIn x| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ rhoBallistic rhoIn t x) (𝓝 0) (𝓝 (rhoIn x)) := by
  have hlim : Tendsto
      (fun t : ℝ ↦ ∫ y : Vec d, rhoIn (x - t • y) ∂(ballisticMeasure d : Measure _))
      (𝓝 0) (𝓝 (∫ _y : Vec d, rhoIn x ∂(ballisticMeasure d : Measure _))) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Filter.Eventually.of_forall fun t ↦
        (hc.comp (by fun_prop : Continuous fun y : Vec d ↦ x - t • y)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs] using hM _)
      (integrable_const M) (Filter.Eventually.of_forall fun y ↦ by
        have ht0 : Tendsto (fun t : ℝ ↦ x - t • y) (𝓝 0) (𝓝 (x - (0 : ℝ) • y)) :=
          tendsto_const_nhds.sub (tendsto_id.smul tendsto_const_nhds)
        change Tendsto (rhoIn ∘ fun t : ℝ ↦ x - t • y) (𝓝 0) (𝓝 (rhoIn x))
        simpa using (hc.tendsto (x - (0 : ℝ) • y)).comp ht0)
  simpa [rhoBallistic_def] using hlim

private lemma measurePreserving_shear_sub {d : ℕ} [NeZero d] (t : ℝ) :
    MeasurePreserving (fun p : Vec d × Vec d ↦ (p.1 - t • p.2, p.2))
      (volume.prod (ballisticMeasure d : Measure _))
      (volume.prod (ballisticMeasure d : Measure _)) := by
  have hmeas : Measurable (Function.uncurry fun y x : Vec d ↦ x - t • y) :=
    (by fun_prop : Continuous fun p : Vec d × Vec d ↦ p.2 - t • p.1).measurable
  have hskew : MeasurePreserving (fun q : Vec d × Vec d ↦ (q.1, q.2 - t • q.1))
      ((ballisticMeasure d : Measure _).prod volume)
      ((ballisticMeasure d : Measure _).prod volume) :=
    (MeasurePreserving.id (ballisticMeasure d : Measure _)).skew_product hmeas
      (Filter.Eventually.of_forall fun y ↦ (measurePreserving_sub_right volume (t • y)).map_eq)
  exact (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap

private lemma integrable_rhoIn_sub_prod {d : ℕ} [NeZero d] {rhoIn : Vec d → ℝ}
    (hrho : Integrable rhoIn volume) (t : ℝ) :
    Integrable (fun p : Vec d × Vec d ↦ rhoIn (p.1 - t • p.2))
      (volume.prod (ballisticMeasure d : Measure _)) := by
  have hcomp : MeasurePreserving (fun p : Vec d × Vec d ↦ p.1 - t • p.2)
      (volume.prod (ballisticMeasure d : Measure _)) volume :=
    (measurePreserving_fst (μ := (volume : Measure (Vec d)))
      (ν := (ballisticMeasure d : Measure (Vec d)))).comp (measurePreserving_shear_sub (d := d) t)
  exact hcomp.integrable_comp_of_integrable hrho

/-- Spatial `L^1` integrability of `rhoBallistic rhoIn t` whenever `rhoIn` is integrable. -/
theorem integrable_rhoBallistic {d : ℕ} [NeZero d] {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : Integrable rhoIn volume) (t : ℝ) :
    Integrable (rhoBallistic rhoIn t) volume :=
  (integrable_rhoIn_sub_prod hrho t).integral_prod_left

/-- Uniform `L^1` contraction `\int |rhoBallistic rhoIn t x| dx \le \int |rhoIn x| dx`. -/
theorem integral_abs_rhoBallistic_le {d : ℕ} [NeZero d] {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : Integrable rhoIn volume) (t : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), |rhoBallistic rhoIn t x| ≤
      ∫ x : EuclideanSpace ℝ (Fin d), |rhoIn x| := by
  have hprod := integrable_rhoIn_sub_prod hrho.abs t
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |rhoBallistic rhoIn t x| ≤
        ∫ y : EuclideanSpace ℝ (Fin d), |rhoIn (x - t • y)| ∂(ballisticMeasure d : Measure _) :=
    fun x ↦ by
      rw [rhoBallistic_def, ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y : Vec d ↦ rhoIn (x - t • y))
  calc ∫ x : EuclideanSpace ℝ (Fin d), |rhoBallistic rhoIn t x|
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          ∫ y : EuclideanSpace ℝ (Fin d), |rhoIn (x - t • y)| ∂(ballisticMeasure d : Measure _) :=
        integral_mono (integrable_rhoBallistic hrho t).abs hprod.integral_prod_left hpt
    _ = ∫ y : EuclideanSpace ℝ (Fin d),
          (∫ x : EuclideanSpace ℝ (Fin d), |rhoIn (x - t • y)|)
            ∂(ballisticMeasure d : Measure _) :=
        MeasureTheory.integral_integral_swap (f := fun x y : Vec d ↦ |rhoIn (x - t • y)|) hprod
    _ = ∫ _y : EuclideanSpace ℝ (Fin d),
          (∫ x : EuclideanSpace ℝ (Fin d), |rhoIn x|) ∂(ballisticMeasure d : Measure _) := by
        congr 1 with y; exact integral_sub_right_eq_self (fun z : Vec d ↦ |rhoIn z|) (t • y)
    _ = ∫ x : EuclideanSpace ℝ (Fin d), |rhoIn x| := by
        rw [integral_const (μ := (ballisticMeasure d : Measure (Vec d))), probReal_univ, one_smul]

/-- Spatial Fourier transform of `rhoBallistic rhoIn t`:
`\widehat{\rho(t)}(\xi) = \hat{\rho}_{\mathrm{in}}(\xi) \int e^{-i t \langle \xi, y \rangle}`
`d\mu_F(y)`. -/
theorem fourier_rhoBallistic {d : ℕ} [NeZero d] {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : Integrable rhoIn volume) (t : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (rhoBallistic rhoIn t) xi =
      physFourier rhoIn xi * ∫ y : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((t : ℂ) * Complex.I * ⟪xi, y⟫)) ∂(ballisticMeasure d : Measure _) := by
  let e : Vec d → ℂ := fun x ↦ Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I))
  have hprod_c := integrable_cexp_inner_smul_prod (integrable_rhoIn_sub_prod hrho t) xi
  have hsmul : (∫ x : Vec d, e x • ((rhoBallistic rhoIn t x : ℝ) : ℂ)) =
      ∫ x : Vec d, ∫ y : Vec d, e x • ((rhoIn (x - t • y) : ℝ) : ℂ)
        ∂(ballisticMeasure d : Measure _) := by
    congr 1 with x; rw [rhoBallistic_def]
    rw [← integral_complex_ofReal (μ := (ballisticMeasure d : Measure _))
      (f := fun y ↦ rhoIn (x - t • y)), ← integral_smul]
  rw [physFourier_def, hsmul, MeasureTheory.integral_integral_swap hprod_c]
  have hinner : ∀ y : Vec d, (∫ x : Vec d, e x • ((rhoIn (x - t • y) : ℝ) : ℂ)) =
      physFourier rhoIn xi * Complex.exp (-((t : ℂ) * Complex.I * ⟪xi, y⟫)) := fun y ↦ by
    have hsub := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun x : Vec d ↦ e x • ((rhoIn (x - t • y) : ℝ) : ℂ)) (t • y)
    rw [← hsub, physFourier_def, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [e]
    rw [smul_eq_mul, smul_eq_mul, add_sub_cancel_right, mul_right_comm, ← Complex.exp_add]
    congr 2; rw [inner_add_left, real_inner_smul_left, real_inner_comm xi y]; push_cast; ring
  simp_rw [hinner, integral_const_mul]

/-- Joint continuity in `(t, \xi)` of the spatial Fourier transform of `rhoBallistic rhoIn`. -/
theorem continuous_fourier_rhoBallistic_joint {d : ℕ} [NeZero d]
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      physFourier (rhoBallistic rhoIn p.1) p.2) := by
  have hfn : (fun p : ℝ × Vec d ↦ physFourier (rhoBallistic rhoIn p.1) p.2) =
      fun p : ℝ × Vec d ↦ physFourier rhoIn p.2 *
        ∫ y : Vec d, Complex.exp (-((p.1 : ℂ) * Complex.I * ⟪p.2, y⟫))
          ∂(ballisticMeasure d : Measure _) :=
    funext fun p ↦ fourier_rhoBallistic hrho p.1 p.2
  rw [hfn]
  have hf_cont : Continuous (fun xi : Vec d ↦ physFourier rhoIn xi) := by
    have heq : (fun xi : Vec d ↦ physFourier rhoIn xi) =
        fun xi ↦ 𝓕 (fun x : Vec d ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) :=
      funext fun xi ↦ physFourier_eq_fourier rhoIn xi
    rw [heq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (Complex.ofRealCLM.integrable_comp hrho)).comp
      (continuous_const_smul _)
  refine (hf_cont.comp continuous_snd).mul ?_
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun _ ↦ by fun_prop) (fun p ↦ Filter.Eventually.of_forall fun y ↦ by
      have hre : (-((p.1 : ℂ) * Complex.I * ⟪p.2, y⟫)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero])
    (integrable_const 1) (Filter.Eventually.of_forall fun _ ↦ by fun_prop)

/-- Continuity in `t \in \mathbb{R}` of the spatial Fourier transform of `rhoBallistic rhoIn t`. -/
theorem continuous_fourier_rhoBallistic {d : ℕ} [NeZero d]
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume)
    (xi : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦ physFourier (rhoBallistic rhoIn t) xi) :=
  (continuous_fourier_rhoBallistic_joint hrho).comp (continuous_id.prodMk continuous_const)

/-- Exact Laplace–Fourier transform of `rhoBallistic` on `(0, \infty)` for `s > 0`, matching
`tendsto_tildeHatRhoEps_ballistic`. -/
theorem laplace_fourier_rhoBallistic {d : ℕ} [NeZero d] {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : Integrable rhoIn volume) {s : ℝ} (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    timeLaplace (fun t ↦ physFourier (rhoBallistic rhoIn t) xi) s =
      2 * physFourier rhoIn xi * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi) := by
  let F : ℝ × Vec d → ℂ := fun ty ↦
    Complex.exp (-(s : ℂ) * (ty.1 : ℂ)) * Complex.exp (-((ty.1 : ℂ) * Complex.I * ⟪xi, ty.2⟫))
  have hFi : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod (ballisticMeasure d : Measure _)) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_prod (integrable_const (1 : ℝ))).mono'
      (by fun_prop : Continuous F).aestronglyMeasurable (Filter.Eventually.of_forall fun ty ↦ by
        dsimp [F]
        have hre1 : (-(s : ℂ) * (ty.1 : ℂ)).re = -s * ty.1 := by simp
        have hre2 : (-((ty.1 : ℂ) * Complex.I * ⟪xi, ty.2⟫)).re = 0 := by simp
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp, hre1, hre2, Real.exp_zero, mul_one])
  have hlhs : ∀ t : ℝ,
      Complex.exp (-(s : ℂ) * (t : ℂ)) * (physFourier rhoIn xi * ∫ y : Vec d,
        Complex.exp (-((t : ℂ) * Complex.I * ⟪xi, y⟫)) ∂(ballisticMeasure d : Measure _)) =
      physFourier rhoIn xi * ∫ y : Vec d, F (t, y) ∂(ballisticMeasure d : Measure _) :=
    fun t ↦ by dsimp [F]; rw [mul_left_comm, ← integral_const_mul]
  rw [timeLaplace_def]
  simp_rw [fourier_rhoBallistic hrho _ xi, hlhs]
  rw [integral_const_mul, MeasureTheory.integral_integral_swap hFi]
  have hiy : ∀ y : Vec d, ∫ t in Ioi (0 : ℝ), F (t, y) = ((s : ℂ) + Complex.I * ⟪xi, y⟫)⁻¹ :=
    fun y ↦ by
      set a : ℂ := -((s : ℂ) + Complex.I * ⟪xi, y⟫)
      have har : a.re < 0 := by dsimp [a]; simp [hs]
      simp_rw [show ∀ t : ℝ, F (t, y) = Complex.exp (a * (t : ℂ)) from fun t ↦ by
        dsimp [F, a]; rw [← Complex.exp_add]; congr 1; ring, integral_exp_mul_complex_Ioi har 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; dsimp [a]
      field_simp [add_I_mul_ne_zero hs _]
  simp_rw [hiy, integral_inv_add_inner_ballisticMeasure d hs xi]; ring

/-- Lerch–Fourier uniqueness for the ballistic limit: any continuous, spatially integrable family
`\rho(t, x)` whose Laplace–Fourier transform matches `2 \hat{\rho}_{\mathrm{in}}(\xi) s^{-1}`
`H(s^{-1} \xi)` for `s \ge s_0 > 0` equals `rhoBallistic` everywhere for `t > 0`. -/
theorem eq_rhoBallistic_of_laplace_fourier_eq {d : ℕ} [NeZero d]
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrhoIn : Integrable rhoIn volume)
    (hrhoIn_cont : Continuous rhoIn) {M : ℝ} (hM : ∀ x, |rhoIn x| ≤ M)
    {rho : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho_cont : ∀ {t : ℝ}, 0 < t → Continuous (rho t))
    (hrho_int : ∀ {t : ℝ}, 0 < t → Integrable (rho t) volume)
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hlap_cont : ∀ xi : EuclideanSpace ℝ (Fin d),
      ContinuousOn (fun t ↦ physFourier (rho t) xi) (Ioi 0))
    (hlap_int : ∀ xi : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun t : ℝ ↦
        Complex.exp (-(s₀ : ℂ) * (t : ℂ)) * physFourier (rho t) xi) (Ioi 0))
    (hlap_eq : ∀ (xi : EuclideanSpace ℝ (Fin d)) {s : ℝ}, s₀ ≤ s →
      timeLaplace (fun t ↦ physFourier (rho t) xi) s =
        2 * physFourier rhoIn xi * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi)) :
    ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d), rho t x = rhoBallistic rhoIn t x := by
  have hfourier_eq : ∀ {t : ℝ}, 0 < t → ∀ xi : Vec d,
      physFourier (rho t) xi = physFourier (rhoBallistic rhoIn t) xi := by
    intro t ht xi
    set F : ℝ → ℂ := fun τ ↦ physFourier (rho τ) xi
    set G : ℝ → ℂ := fun τ ↦ physFourier (rhoBallistic rhoIn τ) xi
    have hG_cont : Continuous G := by
      simp_rw [G, fourier_rhoBallistic hrhoIn _ xi]
      refine continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
        (fun _ ↦ by fun_prop) (fun (τ : ℝ) ↦ Filter.Eventually.of_forall fun y ↦ by
          have hre : (-((τ : ℂ) * Complex.I * ⟪xi, y⟫)).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero])
        (integrable_const 1) (Filter.Eventually.of_forall fun _ ↦ by fun_prop))
    have hiF : ∀ {s : ℝ}, s₀ ≤ s →
        IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * F τ) (Ioi 0) := fun {s} hs ↦ by
      have hmeas : AEStronglyMeasurable (fun τ ↦ ((Real.exp (-s * τ) : ℝ) : ℂ) * F τ)
          (volume.restrict (Ioi 0)) := (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
        ((hlap_cont xi).aestronglyMeasurable measurableSet_Ioi)
      refine (hlap_int xi).norm.mono' ?_ ?_
      · refine hmeas.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_)
        dsimp only; rw [neg_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp,
          show (-(s₀ : ℂ) * (τ : ℂ)).re = -s₀ * τ by simp,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    have hiG : ∀ {s : ℝ}, 0 < s →
        IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * G τ) (Ioi 0) := fun {s} hs ↦ by
      have hdom : IntegrableOn (fun τ ↦ ‖physFourier rhoIn xi‖ * Real.exp (-s * τ)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul _
      have hmeas : AEStronglyMeasurable (fun τ ↦ ((Real.exp (-s * τ) : ℝ) : ℂ) * G τ)
          (volume.restrict (Ioi 0)) := ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      ).mul hG_cont).aestronglyMeasurable
      refine hdom.mono' ?_ ?_
      · refine hmeas.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_)
        dsimp only; rw [neg_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
        dsimp [G]; rw [fourier_rhoBallistic hrhoIn τ xi, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hbi : ‖∫ y : Vec d, Complex.exp (-((τ : ℂ) * Complex.I * ⟪xi, y⟫))
            ∂(ballisticMeasure d : Measure _)‖ ≤ 1 := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have hi1 : Integrable (fun y : Vec d ↦ ‖Complex.exp (-((τ : ℂ) * Complex.I * ⟪xi, y⟫))‖)
              (ballisticMeasure d : Measure _) :=
            (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ by
              have hre : (-((τ : ℂ) * Complex.I * ⟪xi, y⟫)).re = 0 := by simp
              rw [norm_norm, Complex.norm_exp, hre, Real.exp_zero])
          refine (integral_mono hi1 (integrable_const (1 : ℝ)) fun y ↦ ?_).trans_eq (by
            rw [integral_const (μ := (ballisticMeasure d : Measure (Vec d))), probReal_univ,
              one_smul])
          have hre : (-((τ : ℂ) * Complex.I * ⟪xi, y⟫)).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero]
        calc Real.exp (-(s * τ)) * (‖physFourier rhoIn xi‖ * ‖∫ y : Vec d, _ ∂_‖)
            ≤ Real.exp (-(s * τ)) * (‖physFourier rhoIn xi‖ * 1) := by gcongr
          _ = ‖physFourier rhoIn xi‖ * Real.exp (-s * τ) := by rw [neg_mul]; ring
    have hFG_lap : ∀ s ≥ s₀, ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * F τ =
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * G τ := fun s hs ↦ by
      have hsl := hlap_eq xi hs
      rw [← laplace_fourier_rhoBallistic hrhoIn (lt_of_lt_of_le hs₀ hs) xi,
        timeLaplace_def, timeLaplace_def] at hsl
      have hF_eq : (∫ τ : ℝ in Ioi 0, ((Real.exp (-(s * τ)) : ℝ) : ℂ) * F τ) =
          ∫ t : ℝ in Ioi 0, Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (rho t) xi :=
        setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
          dsimp only [F]; congr 2; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have hG_eq : (∫ τ : ℝ in Ioi 0, ((Real.exp (-(s * τ)) : ℝ) : ℂ) * G τ) =
          ∫ t : ℝ in Ioi 0,
            Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (rhoBallistic rhoIn t) xi :=
        setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
          dsimp only [G]; congr 2; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      exact hF_eq.trans (hsl.trans hG_eq.symm)
    have hre_eq : (F t).re = (G t).re := by
      refine eq_of_laplace_eq_of_continuousOn (f := fun τ ↦ (F τ).re) (g := fun τ ↦ (G τ).re)
        (Complex.continuous_re.comp_continuousOn (hlap_cont xi))
        (Complex.continuous_re.comp hG_cont).continuousOn
        (by simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero] using (hiF le_rfl).re)
        (by simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero] using (hiG hs₀).re) ?_ ht
      intro s hs; have h := congrArg RCLike.re (hFG_lap s hs)
      rw [← integral_re (hiF hs), ← integral_re (hiG (lt_of_lt_of_le hs₀ hs))] at h
      simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] using h
    have him_eq : (F t).im = (G t).im := by
      refine eq_of_laplace_eq_of_continuousOn (f := fun τ ↦ (F τ).im) (g := fun τ ↦ (G τ).im)
        (Complex.continuous_im.comp_continuousOn (hlap_cont xi))
        (Complex.continuous_im.comp hG_cont).continuousOn
        (by simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero] using (hiF le_rfl).im)
        (by simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero] using (hiG hs₀).im) ?_ ht
      intro s hs; have h := congrArg RCLike.im (hFG_lap s hs)
      rw [← integral_im (hiF hs), ← integral_im (hiG (lt_of_lt_of_le hs₀ hs))] at h
      simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] using h
    exact Complex.ext hre_eq him_eq
  intro t ht x
  have hbc : Continuous (rhoBallistic rhoIn t) := continuous_rhoBallistic hrhoIn_cont hM t
  have hbi : Integrable (rhoBallistic rhoIn t) volume := integrable_rhoBallistic hrhoIn t
  set diff : Vec d → ℂ := fun y ↦ ((rho t y - rhoBallistic rhoIn t y : ℝ) : ℂ)
  have hF_zero : 𝓕 diff = 0 := by
    ext η
    have hη : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • η) = η := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hlin : diff = (fun y ↦ (rho t y : ℂ)) - (fun y ↦ (rhoBallistic rhoIn t y : ℂ)) := by
      ext y; simp [diff]
    have hi_char : ∀ {f : Vec d → ℝ}, Integrable f volume →
        Integrable (fun y ↦ 𝐞 (-⟪y, (2 * Real.pi)⁻¹ • ((2 * Real.pi) • η)⟫) • (f y : ℂ))
          volume := fun hf ↦ by
      refine (Complex.ofRealCLM.integrable_comp hf).norm.mono'
        ((Real.continuous_fourierChar.comp ((continuous_inner.comp
          (continuous_id.prodMk continuous_const)).neg)).aestronglyMeasurable.smul
          (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable) ?_
      filter_upwards with y; simp [Circle.norm_smul]
    rw [Pi.zero_apply, ← hη, hlin, Real.fourier_eq]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hi_char (hrho_int ht)) (hi_char hbi), ← Real.fourier_eq, ← Real.fourier_eq,
      ← physFourier_eq_fourier, ← physFourier_eq_fourier, hfourier_eq ht ((2 * Real.pi) • η),
      sub_self]
  have hzero := congrFun ((Complex.continuous_ofReal.comp ((hrho_cont ht).sub hbc)
    ).eq_zero_of_fourier_eq_zero (Complex.ofRealCLM.integrable_comp ((hrho_int ht).sub hbi))
      hF_zero) x
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hzero)

/-- Universal ballistic MSD identity: for any integrable `\rho_{\mathrm{in}}` with finite second
moment, `\int \|x\|^2 \rho(t, x)\,dx = \int \|z\|^2 \rho_{\mathrm{in}}(z)\,dz +`
`\frac{1}{2} t^2 \int \rho_{\mathrm{in}}(z)\,dz` (`\eqref{MSDgamma1/2}`). -/
theorem integral_norm_sq_mul_rhoBallistic {d : ℕ} [NeZero d]
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume)
    (hm2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 * |rhoIn z|) volume) (t : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * rhoBallistic rhoIn t x) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * rhoBallistic rhoIn t x =
      (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * rhoIn z) +
        (1 / 2 : ℝ) * t ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d), rhoIn z := by
  let μ : Measure (Vec d) := (ballisticMeasure d : Measure _)
  have hae : ∀ᵐ y ∂μ, ‖y‖ ≤ 1 := by
    filter_upwards [ae_iff.mpr (ballisticMeasure_compl_closedBall d)] with y hy
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hae_prod : ∀ᵐ p : Vec d × Vec d ∂(volume.prod μ), ‖p.2‖ ≤ 1 :=
    Measure.quasiMeasurePreserving_snd.ae hae
  have hint_prod_z : Integrable (fun p : Vec d × Vec d ↦ ‖p.1 + t • p.2‖ ^ 2 * rhoIn p.1)
      (volume.prod μ) := by
    have hdom : Integrable (fun p : Vec d × Vec d ↦
        (2 * ‖p.1‖ ^ 2 + 2 * t ^ 2) * |rhoIn p.1|) (volume.prod μ) :=
      (((hm2.const_mul 2).add (hrho.abs.const_mul (2 * t ^ 2))).mul_prod
        (integrable_const (1 : ℝ))).congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Pi.add_apply]; ring)
    refine hdom.mono' (((by fun_prop : Continuous fun p : Vec d × Vec d ↦
        ‖p.1 + t • p.2‖ ^ 2).aestronglyMeasurable).mul
      (hrho.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)) ?_
    filter_upwards [hae_prod] with p hy
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have htri : ‖p.1 + t • p.2‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * t ^ 2 := by
      have h1 : ‖p.1 + t • p.2‖ ≤ ‖p.1‖ + |t| * 1 :=
        (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr)
      nlinarith [sq_nonneg (‖p.1‖ - |t|), sq_abs t, norm_nonneg (p.1 + t • p.2), norm_nonneg p.1,
        abs_nonneg t]
    exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)
  have hint_prod_x : Integrable (fun p : Vec d × Vec d ↦ ‖p.1‖ ^ 2 * rhoIn (p.1 - t • p.2))
      (volume.prod μ) := by
    have h := (measurePreserving_shear_sub t).integrable_comp_of_integrable hint_prod_z
    refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_); simp [Function.comp]
  have hint_x : Integrable (fun x : Vec d ↦ ‖x‖ ^ 2 * rhoBallistic rhoIn t x) volume :=
    (hint_prod_x.integral_prod_left).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [rhoBallistic_def, ← integral_const_mul])
  refine ⟨hint_x, ?_⟩
  have h1 : ∫ x : Vec d, ‖x‖ ^ 2 * rhoBallistic rhoIn t x =
      ∫ p : Vec d × Vec d, ‖p.1‖ ^ 2 * rhoIn (p.1 - t • p.2) ∂(volume.prod μ) := by
    rw [MeasureTheory.integral_prod _ hint_prod_x]; congr 1 with x
    rw [rhoBallistic_def, ← integral_const_mul]
  have h2 : ∫ p : Vec d × Vec d, ‖p.1‖ ^ 2 * rhoIn (p.1 - t • p.2) ∂(volume.prod μ) =
      ∫ p : Vec d × Vec d, ‖p.1 + t • p.2‖ ^ 2 * rhoIn p.1 ∂(volume.prod μ) := by
    rw [MeasureTheory.integral_prod_symm _ hint_prod_x,
      MeasureTheory.integral_prod_symm _ hint_prod_z]
    congr 1 with y
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun z : Vec d ↦ ‖z‖ ^ 2 * rhoIn (z - t • y)) (t • y)]
    congr 1 with z; simp
  have hm1_z : Integrable (fun z : Vec d ↦ ‖z‖ * |rhoIn z|) volume :=
    ((hrho.abs).add hm2).mono'
      ((by fun_prop : Continuous fun z : Vec d ↦ ‖z‖).aestronglyMeasurable.mul
        hrho.abs.aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖z‖ - 1), abs_nonneg (rhoIn z)])
  have hz_prod : Integrable (fun p : Vec d × Vec d ↦ ‖p.1‖ ^ 2 * rhoIn p.1) (volume.prod μ) :=
    ((hm2.mono' ((by fun_prop : Continuous fun z : Vec d ↦ ‖z‖ ^ 2).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ by
        simp)).mul_prod (integrable_const (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun p ↦ by simp)
  have hcross_prod : Integrable (fun p : Vec d × Vec d ↦ 2 * t * ⟪p.1, p.2⟫ * rhoIn p.1)
      (volume.prod μ) := by
    have hdom : Integrable (fun p : Vec d × Vec d ↦ (2 * |t|) * (‖p.1‖ * |rhoIn p.1|))
        (volume.prod μ) :=
      ((hm1_z.const_mul (2 * |t|)).mul_prod (integrable_const (1 : ℝ))).congr
        (Filter.Eventually.of_forall fun p ↦ by simp)
    refine hdom.mono' (((by fun_prop : Continuous fun p : Vec d × Vec d ↦
        2 * t * ⟪p.1, p.2⟫).aestronglyMeasurable).mul
      (hrho.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)) ?_
    filter_upwards [hae_prod] with p hy
    rw [norm_mul, norm_mul, norm_mul, Real.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hle : |⟪p.1, p.2⟫| ≤ ‖p.1‖ := by
      calc |⟪p.1, p.2⟫| ≤ ‖p.1‖ * ‖p.2‖ := abs_real_inner_le_norm p.1 p.2
        _ ≤ ‖p.1‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ = ‖p.1‖ := mul_one _
    calc 2 * |t| * |⟪p.1, p.2⟫| * |rhoIn p.1|
        ≤ 2 * |t| * ‖p.1‖ * |rhoIn p.1| := by gcongr
      _ = 2 * |t| * (‖p.1‖ * |rhoIn p.1|) := by ring
  have hy_prod : Integrable (fun p : Vec d × Vec d ↦ t ^ 2 * ‖p.2‖ ^ 2 * rhoIn p.1)
      (volume.prod μ) :=
    ((hrho.const_mul (t ^ 2)).mul_prod
      ((integrable_const (1 : ℝ)).mono'
        (by fun_prop : Continuous fun y : Vec d ↦ ‖y‖ ^ 2).aestronglyMeasurable
        (by filter_upwards [hae] with y hy; rw [Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [norm_nonneg y]))).congr (Filter.Eventually.of_forall fun p ↦ by ring)
  have hexp : (fun p : Vec d × Vec d ↦ ‖p.1 + t • p.2‖ ^ 2 * rhoIn p.1) =
      fun p : Vec d × Vec d ↦ ‖p.1‖ ^ 2 * rhoIn p.1 +
        2 * t * ⟪p.1, p.2⟫ * rhoIn p.1 + t ^ 2 * ‖p.2‖ ^ 2 * rhoIn p.1 := by
    ext p
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hadd1 := integral_add (hz_prod.add hcross_prod) hy_prod
  have hadd2 := integral_add hz_prod hcross_prod
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [h1, h2, hexp, hadd1, hadd2]
  have hi1 : ∫ p : Vec d × Vec d, ‖p.1‖ ^ 2 * rhoIn p.1 ∂(volume.prod μ) =
      ∫ z : Vec d, ‖z‖ ^ 2 * rhoIn z := by
    rw [MeasureTheory.integral_prod _ hz_prod]; simp [integral_const]
  have hi2 : ∫ p : Vec d × Vec d, 2 * t * ⟪p.1, p.2⟫ * rhoIn p.1 ∂(volume.prod μ) = 0 := by
    rw [MeasureTheory.integral_prod _ hcross_prod]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hint_y : Integrable (fun y : Vec d ↦ y) μ :=
      (integrable_const (1 : ℝ)).mono' continuous_id.aestronglyMeasurable hae
    have hlin : ∫ y : Vec d, 2 * t * ⟪z, y⟫ * rhoIn z ∂μ =
        (2 * t * rhoIn z) * ⟪z, ∫ y : Vec d, y ∂μ⟫ := by
      have hfun : (fun y : Vec d ↦ 2 * t * ⟪z, y⟫ * rhoIn z) =
          fun y ↦ (2 * t * rhoIn z) * innerSL ℝ z y := funext fun y ↦ by simp; ring
      rw [hfun, integral_const_mul, (innerSL ℝ z).integral_comp_comm hint_y]
      simp
    rw [hlin, integral_id_ballisticMeasure, inner_zero_right, mul_zero]
  have hi3 : ∫ p : Vec d × Vec d, t ^ 2 * ‖p.2‖ ^ 2 * rhoIn p.1 ∂(volume.prod μ) =
      (1 / 2 : ℝ) * t ^ 2 * ∫ z : Vec d, rhoIn z := by
    rw [MeasureTheory.integral_prod_symm _ hy_prod]
    dsimp only [μ]
    simp_rw [integral_const_mul, integral_mul_const, integral_const_mul,
      integral_norm_sq_ballisticMeasure]; ring
  rw [hi1, hi2, hi3, add_zero]

end

end Papers.arxiv_2501_02240
