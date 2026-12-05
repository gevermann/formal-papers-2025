module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07566.Defs
public import PaperLib.Probability.Moments.SpatialMixing

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Support
import Papers.arxiv_2505_07566.HomogenizationMixing
import Papers.arxiv_2505_07566.WeakHelmholtz
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Stochastic Homogenization and Moment Decay Bounds

Formalizes Appendix A and Appendix B of Garnier--Giovangigli--Goepfert--Millien
(`arXiv:2505.07566`, under
standard Lean axioms).

## Main declarations

* `lem_appendix_integrable`, `lem_appendix_tail`, `lem_appendix_tail_eps`: radial $L^1$ and
  square-root $L^1$ integrability of the mixing majorant $\Phi$, and quantitative exterior-ball
  covariance tail bounds of order $R^{d - 1 - p}$ and $\varepsilon$.
* `firstBornTerm3D`, `secondBornTerm3D`, `thirdBornRemainder3D`: first-order, second-order, and
  third-order remainder terms in the twice-iterated 3D Lippmann--Schwinger Born expansion.
* `lippmann_schwinger_eq_3D_of_indicator`, `lippmann_schwinger_eq_3D_of_piecewiseIndex`,
  `born_series_decomposition_3D`, `lippmann_schwinger_born_series_3D`: Lippmann--Schwinger
  integral representation and exact second-order Born decomposition in $\mathbb{R}^3$.
* `prop_homo_large_domain_3D_general`, `prop_homo_large_domain_3D`,
  `prop_homo_large_domain_3D_of_rpow_moment`: 3D large-domain stochastic homogenization
  $L^2(\Omega)$ error estimate
  $\|(u - u^i - \mathcal{U}^s)(x_e, x_r, \omega)\|_{L^2(\Omega)} \le
  C (\omega^4 + \omega^6 C_{\mathrm{stab}}) \varepsilon^{3 / p'}$ for $p = 2 + \beta \in (2, 3)$
  and $p' = (2 + \beta) / (1 + \beta)$.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`):
* Appendix A (`\label{appendix:random}`, L1276--1285).
* Appendix B (`\label{prop:homolargedomain}`, L1296--1355).

## Formalization notes

In `prop:homolargedomain` (L1303), the paper writes $\omega^6 \|u^i\|_{H^1(D)} + \omega^4$,
omitting $\|u^i\|_{L^\infty(D)}$ next to $\omega^4$ from L1337; for point-source illumination
$u^i(x) = \Gamma^{\omega/c^\star}(x, x_e)$ with $x_e$ bounded away from $D$,
$\|u^i\|_{L^\infty(D)}$ and $\|u^i\|_{L^2(D)}$ are bounded uniformly in $\omega, x_e$.
-/

public section
noncomputable section
namespace Papers.arxiv_2505_07566
open Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Pointwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
local notation "hg3" => HelmholtzPDE.helmholtzGreen3D

/-! ### 1. Appendix A: Radial Moment Decay and Covariance Tail Bounds -/
section AppendixA

/-- **Appendix A, Lemma (`lem:appendix` (a))**: If $d \ge 2$, $p > 2(d - 1)$, $\Phi \ge 0$ is
antitone on $[0, \infty)$, and $\int_{\mathbb{R}^d} \Phi(\|x\|) \|x\|^p\,\mathrm{d}x < \infty$,
then both $x \mapsto \Phi(\|x\|)$ and $x \mapsto \sqrt{\Phi(\|x\|)}$ are integrable on
$\mathbb{R}^d$. -/
theorem lem_appendix_integrable {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : 2 * ((d : ℝ) - 1) < p) {Φ : ℝ → ℝ} (hΦ_nn : ∀ r ≥ 0, 0 ≤ Φ r)
    (hΦ_anti : AntitoneOn Φ (Ici 0))
    (hmom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖) volume ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (Φ ‖x‖)) volume := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdp : (d : ℝ) < p := by linarith
  have hp0 : 0 ≤ p := by linarith
  exact ⟨integrable_comp_norm_of_rpow_moment hp0 hΦ_nn hΦ_anti hmom,
    integrable_sqrt_comp_norm_of_rpow_moment hd hdp hΦ_nn hΦ_anti hmom⟩

/-- **Appendix A, Lemma (`lem:appendix` (b), radius form)**: For $d \ge 1$, $p \ge 0$, $R \ge 1$,
and an integrable covariance $C(x) = \mathrm{Cov}(n(x), n(0))$ dominated by $\Phi(\|x\|)$ with
$\int_{\mathbb{R}^d} \Phi(\|x\|) \|x\|^p\,\mathrm{d}x < \infty$, the exterior-ball tail is bounded
by $R^{d - 1 - p} \int_{\mathbb{R}^d} \Phi(\|x\|) \|x\|^p\,\mathrm{d}x$. -/
theorem lem_appendix_tail {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    {Φ : ℝ → ℝ} {p R : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ R)
    (hC_int : Integrable (fieldCovariance P n) volume)
    (hC_le : ∀ x, |fieldCovariance P n x| ≤ Φ ‖x‖)
    (hmom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) :
    |(∫ x, fieldCovariance P n x) -
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, fieldCovariance P n x| ≤
      R ^ ((d : ℝ) - 1 - p) * ∫ x : EuclideanSpace ℝ (Fin d), Φ ‖x‖ * ‖x‖ ^ p := by
  simpa only [Real.norm_eq_abs] using
    norm_integral_compl_ball_le_rpow_dim hd hp hR hC_int
      (fun x ↦ by simpa only [Real.norm_eq_abs] using hC_le x) hmom

/-- **Appendix A, Lemma (`lem:appendix` (b), $\varepsilon$-scale form)**: For $d \ge 1$,
$p > d - 1$, and $0 < \varepsilon \le 1$, choosing $R = \varepsilon^{(d - 1 - p)^{-1}}$ gives a
covariance truncation error of order $\varepsilon$. -/
theorem lem_appendix_tail_eps {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    {Φ : ℝ → ℝ} {p ε : ℝ} (hp : (d : ℝ) - 1 < p) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hC_int : Integrable (fieldCovariance P n) volume)
    (hC_le : ∀ x, |fieldCovariance P n x| ≤ Φ ‖x‖)
    (hmom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) :
    |(∫ x, fieldCovariance P n x) -
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (ε ^ (((d : ℝ) - 1 - p)⁻¹)),
          fieldCovariance P n x| ≤
      (∫ x : EuclideanSpace ℝ (Fin d), Φ ‖x‖ * ‖x‖ ^ p) * ε := by
  simpa only [Real.norm_eq_abs] using
    norm_integral_compl_ball_le_eps hd hp hε0 hε1 hC_int
      (fun x ↦ by simpa only [Real.norm_eq_abs] using hC_le x) hmom

/-- If $z \mapsto \sqrt{\Phi(\|z\|)}$ lies in $L^q(\mathbb{R}^d)$ and $\varphi \le \Phi$ with
$\varphi$ antitone, then $z \mapsto \sqrt{\varphi(\|z\| / 2)}$ also lies in $L^q(\mathbb{R}^d)$. -/
theorem memLp_sqrt_half_of_memLp {d : ℕ} {Φ φ : ℝ → ℝ} {q : ℝ≥0∞}
    (hΦ_lp : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (Φ ‖z‖)) q volume)
    (hφ_anti : Antitone φ) (hφ_le : ∀ r ≥ 0, φ r ≤ Φ r) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖z‖ / 2))) q volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : E → ℝ := fun z ↦ Real.sqrt (Φ ‖z‖)
  let g : E → ℝ := fun z ↦ Real.sqrt (φ (‖z‖ / 2))
  have hg_meas : Measurable g := by
    have h1 : Antitone (fun r : ℝ ↦ Real.sqrt (φ (r / 2))) := fun a b hab ↦
      Real.sqrt_le_sqrt (hφ_anti (div_le_div_of_nonneg_right hab (by positivity)))
    exact h1.measurable.comp continuous_norm.measurable
  have hdil_eq : ∀ z : E, f ((2 : ℝ)⁻¹ • z) = Real.sqrt (Φ (‖z‖ / 2)) := fun z ↦ by
    simp only [f, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹), inv_mul_eq_div]
  have heLp_lt : eLpNorm (fun z : E ↦ f ((2 : ℝ)⁻¹ • z)) q volume < ∞ := by
    rw [Measure.eLpNorm_comp_inv_smul volume f two_ne_zero q]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΦ_lp.eLpNorm_lt_top
  have hf_dil : MemLp (fun z : E ↦ f ((2 : ℝ)⁻¹ • z)) q volume := heLp_lt
  refine hf_dil.mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [hdil_eq z, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hφ_le (‖z‖ / 2) (by positivity))

/-- Under the Appendix A decay hypothesis ($d \ge 2$, $p > d$,
$\int \Phi(\|x\|)\|x\|^p\,\mathrm{d}x < \infty$) and $\varphi \le \Phi$ antitone,
$z \mapsto \sqrt{\varphi(\|z\|/2)}$ lies in $L^q(\mathbb{R}^d)$ for every $1 \le q \le \infty$. -/
theorem memLp_sqrt_half_of_rpow_moment {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {Φ φ : ℝ → ℝ} (hΦ_nn : ∀ r ≥ 0, 0 ≤ Φ r) (hΦ_anti : AntitoneOn Φ (Ici 0))
    (hmom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume)
    (hφ_anti : Antitone φ) (hφ_le : ∀ r ≥ 0, φ r ≤ Φ r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖z‖ / 2))) q volume :=
  memLp_sqrt_half_of_memLp
    (memLp_sqrt_comp_norm_of_rpow_moment hd hp hΦ_nn hΦ_anti hmom hq) hφ_anti hφ_le

end AppendixA

/-! ### 2. Lippmann--Schwinger Integral Equation and Born Series Decomposition in 3D -/
section BornSeries

/-- First-order Born scattered field for a general incident field $u^i$. -/
def firstBornTerm3D (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (ui : EuclideanSpace ℝ (Fin 3) → ℂ) (xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) : ℂ :=
  ((w ^ 2 : ℝ) : ℂ) * ∫ x in D, ((nEps x - nStar : ℝ) : ℂ) *
    hg3 (w / cStar) xr x * ui x

/-- Unfolding identity for `firstBornTerm3D`. -/
theorem firstBornTerm3D_def (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ) :
    firstBornTerm3D D cStar nEps nStar = fun ui xr w ↦ ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
      ((nEps x - nStar : ℝ) : ℂ) * hg3 (w / cStar) xr x * ui x := by
  ext ui xr w; rw [firstBornTerm3D]

/-- Pointwise unfolding identity for `firstBornTerm3D`. -/
@[simp, grind =] theorem firstBornTerm3D_apply (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (ui : EuclideanSpace ℝ (Fin 3) → ℂ) (xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) :
    firstBornTerm3D D cStar nEps nStar ui xr w = ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
      ((nEps x - nStar : ℝ) : ℂ) * hg3 (w / cStar) xr x * ui x := by
  rw [firstBornTerm3D]

/-- When $u^i(x) = \Gamma^{\omega / c^\star}(x, x_e)$, `firstBornTerm3D` equals
`bornScatteredField3D`. -/
theorem firstBornTerm3D_helmholtzGreen3D (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (xe xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) :
    firstBornTerm3D D cStar nEps nStar (fun x ↦ hg3 (w / cStar) x xe) xr w =
      bornScatteredField3D D cStar nEps nStar xe xr w := by
  rw [firstBornTerm3D_apply, bornScatteredField3D_apply]
  congr 1
  refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; ring

/-- Second-order Born scattering term $\mathcal{U}^{s,2}(x_r)$ for incident field $u^i$. -/
def secondBornTerm3D (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (ui : EuclideanSpace ℝ (Fin 3) → ℂ) (xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) : ℂ :=
  ((w ^ 4 : ℝ) : ℂ) * ∫ z in D ×ˢ D,
    ((nEps z.1 - nStar : ℝ) : ℂ) * ((nEps z.2 - nStar : ℝ) : ℂ) *
      hg3 (w / cStar) z.1 z.2 * hg3 (w / cStar) z.1 xr * ui z.2

/-- Unfolding identity for `secondBornTerm3D`. -/
theorem secondBornTerm3D_def (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ) :
    secondBornTerm3D D cStar nEps nStar = fun ui xr w ↦ ((w ^ 4 : ℝ) : ℂ) * ∫ z in D ×ˢ D,
      ((nEps z.1 - nStar : ℝ) : ℂ) * ((nEps z.2 - nStar : ℝ) : ℂ) *
        hg3 (w / cStar) z.1 z.2 * hg3 (w / cStar) z.1 xr * ui z.2 := by
  ext ui xr w; rw [secondBornTerm3D]

/-- Pointwise unfolding identity for `secondBornTerm3D`. -/
@[simp, grind =] theorem secondBornTerm3D_apply (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (ui : EuclideanSpace ℝ (Fin 3) → ℂ) (xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) :
    secondBornTerm3D D cStar nEps nStar ui xr w = ((w ^ 4 : ℝ) : ℂ) * ∫ z in D ×ˢ D,
      ((nEps z.1 - nStar : ℝ) : ℂ) * ((nEps z.2 - nStar : ℝ) : ℂ) *
        hg3 (w / cStar) z.1 z.2 * hg3 (w / cStar) z.1 xr * ui z.2 := by
  rw [secondBornTerm3D]

/-- Third-order Born remainder $\mathcal{U}^{s,3}(x_r)$ for total field $u$. -/
def thirdBornRemainder3D (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) : ℂ :=
  ((w ^ 6 : ℝ) : ℂ) * ∫ x₁ in D, ∫ x₂ in D, ∫ x₃ in D,
    ((nEps x₁ - nStar : ℝ) : ℂ) * ((nEps x₂ - nStar : ℝ) : ℂ) *
      ((nEps x₃ - nStar : ℝ) : ℂ) *
      hg3 (w / cStar) x₃ x₂ * hg3 (w / cStar) x₂ x₁ * hg3 (w / cStar) x₁ xr * u x₃

/-- Unfolding identity for `thirdBornRemainder3D`. -/
theorem thirdBornRemainder3D_def (D : Set (EuclideanSpace ℝ (Fin 3))) (cStar : ℝ)
    (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ) :
    thirdBornRemainder3D D cStar nEps nStar = fun u xr w ↦ ((w ^ 6 : ℝ) : ℂ) *
      ∫ x₁ in D, ∫ x₂ in D, ∫ x₃ in D,
        ((nEps x₁ - nStar : ℝ) : ℂ) * ((nEps x₂ - nStar : ℝ) : ℂ) *
          ((nEps x₃ - nStar : ℝ) : ℂ) *
          hg3 (w / cStar) x₃ x₂ * hg3 (w / cStar) x₂ x₁ * hg3 (w / cStar) x₁ xr * u x₃ := by
  ext u xr w; rw [thirdBornRemainder3D]

/-- Pointwise unfolding identity for `thirdBornRemainder3D`. -/
@[simp, grind =] theorem thirdBornRemainder3D_apply (D : Set (EuclideanSpace ℝ (Fin 3)))
    (cStar : ℝ) (nEps : EuclideanSpace ℝ (Fin 3) → ℝ) (nStar : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℂ) (xr : EuclideanSpace ℝ (Fin 3)) (w : ℝ) :
    thirdBornRemainder3D D cStar nEps nStar u xr w = ((w ^ 6 : ℝ) : ℂ) *
      ∫ x₁ in D, ∫ x₂ in D, ∫ x₃ in D,
        ((nEps x₁ - nStar : ℝ) : ℂ) * ((nEps x₂ - nStar : ℝ) : ℂ) *
          ((nEps x₃ - nStar : ℝ) : ℂ) *
          hg3 (w / cStar) x₃ x₂ * hg3 (w / cStar) x₂ x₁ * hg3 (w / cStar) x₁ xr * u x₃ := by
  rw [thirdBornRemainder3D]

private lemma hg3_eq_div (k : ℝ) (x y : E3) : hg3 k x y =
    Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) /
      (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  by_cases hxy : x = y
  · subst hxy; simp [HelmholtzPDE.helmholtzGreen3D_self]
  · exact HelmholtzPDE.helmholtzGreen3D_eq_of_ne k hxy

private lemma measurable_hg3_pair (k : ℝ) : Measurable (fun p : E3 × E3 ↦ hg3 k p.1 p.2) := by
  rw [show (fun p : E3 × E3 ↦ hg3 k p.1 p.2) = fun p ↦
      Complex.exp (Complex.I * (k : ℂ) * (‖p.1 - p.2‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖p.1 - p.2‖ : ℂ)) from funext fun p ↦ hg3_eq_div k p.1 p.2]
  fun_prop

private lemma measurable_hg3_left (k : ℝ) (y : E3) : Measurable (fun x : E3 ↦ hg3 k x y) :=
  (measurable_hg3_pair k).comp (measurable_id.prodMk measurable_const)

private lemma measurable_hg3_right (k : ℝ) (x : E3) : Measurable (fun y : E3 ↦ hg3 k x y) :=
  (measurable_hg3_pair k).comp (measurable_const.prodMk measurable_id)

/-- Any point outside `closure D` stays at a positive uniform distance from `D`. -/
theorem exists_pos_dist_le_of_notMem_closure {D : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ closure D) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ D, r ≤ dist x y := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hball (by simpa [mem_ball, dist_comm] using hlt) (subset_closure hy)

/-- **3D Lippmann--Schwinger integral representation (indicator contrast)**: if $D$ is bounded
and measurable, $v = u - u^i \in C^2(\mathbb{R}^3)$ is Sommerfeld outgoing at wavenumber
$\omega / c^\star$, and $(\Delta + (\omega/c^\star)^2)(u - u^i) =
-\omega^2 \mathbf{1}_D (n_D - n^\star) u$, then $u - u^i$ satisfies the Lippmann--Schwinger
integral equation on $D$. -/
theorem lippmann_schwinger_eq_3D_of_indicator {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {w cStar nStar : ℝ} {nD : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ui u : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hv : ContDiff ℝ 2 (u - ui))
    (hout : HelmholtzPDE.IsSommerfeldOutgoing3D (w / cStar) (u - ui))
    (hpde : ∀ x, Δ (u - ui) x + ((w / cStar : ℝ) : ℂ) ^ 2 * (u - ui) x =
      -(((w ^ 2 * D.indicator (fun y ↦ nD y - nStar) x : ℝ) : ℂ) * u x)) :
    ∀ y, u y - ui y = ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
      ((nD x - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u x := by
  let f : E3 → ℂ := fun x ↦ ((w ^ 2 * D.indicator (fun y ↦ nD y - nStar) x : ℝ) : ℂ) * u x
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact hD_bdd.isCompact_closure fun x hx ↦ ?_
    by_contra hxD
    have hxnD : x ∉ D := fun h ↦ hxD (subset_closure h)
    exact hx (by simp [f, indicator_of_notMem hxnD])
  have hls := HelmholtzPDE.lippmannSchwinger_eq_integral_helmholtzGreen3D_of_hasCompactSupport
    (w / cStar) hv hout hfc hpde
  intro y
  have heq : (fun x ↦ hg3 (w / cStar) y x * f x) =
      D.indicator (fun x ↦ ((w ^ 2 : ℝ) : ℂ) *
        (((nD x - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u x)) := by
    ext x
    by_cases hx : x ∈ D
    · simp only [f, indicator_of_mem hx]; push_cast; ring
    · simp [f, indicator_of_notMem hx]
  have hy := hls y
  rw [Pi.sub_apply] at hy
  rw [hy, heq, MeasureTheory.integral_indicator hD_meas, MeasureTheory.integral_const_mul]

/-- **3D Lippmann--Schwinger integral representation (`piecewiseIndex` contrast, weak PDE)**: for a
bounded measurable scatterer $D \subset \mathbb{R}^3$ with $\mathrm{vol}(\overline{D} \setminus
D) = 0$, bounded measurable $n_D$ on $D$, locally integrable $u$, and an outgoing
$H^2_{\mathrm{loc}}(\mathbb{R}^3) \cap C^2(\overline{D}^c)$ scattered field $u - u^i$ solving
the weak Helmholtz equation with contrast `piecewiseIndex D nStar nD - nStar`, the
Lippmann--Schwinger representation holds pointwise outside $\overline{D}$ and $\mathrm{vol}$-almost
everywhere on $\mathbb{R}^3$. -/
theorem lippmann_schwinger_eq_3D_of_piecewiseIndex {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    (hD_null : volume (closure D \ D) = 0)
    {w cStar nStar : ℝ} {nD : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ui u : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hn_meas : AEStronglyMeasurable nD (volume.restrict D))
    {M : ℝ} (hn_bdd : ∀ x ∈ D, |nD x - nStar| ≤ M)
    (hv_h2 : @HigherOrderElliptic.MemComplexWkpLoc 3 ⊤ 2 ⟨one_le_two⟩ 2 (u - ui))
    (hv_out : ContDiffOn ℝ 2 (u - ui) (closure D)ᶜ)
    (hu_loc : LocallyIntegrable u volume)
    (hout : HelmholtzPDE.IsSommerfeldOutgoing3D (w / cStar) (u - ui))
    (hpde : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ x, (u x - ui x) * (Δ ψ x + ((w / cStar : ℝ) : ℂ) ^ 2 * ψ x) =
        -∫ x, ((w ^ 2 * (piecewiseIndex D nStar nD x - nStar) : ℝ) : ℂ) * u x * ψ x) :
    (∀ y ∉ closure D, u y - ui y = ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
      ((nD x - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u x) ∧
    (∀ᵐ y ∂volume, u y - ui y = ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
      ((nD x - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u x) := by
  let f : E3 → ℂ := fun x ↦ ((w ^ 2 * (piecewiseIndex D nStar nD x - nStar) : ℝ) : ℂ) * u x
  let g : E3 → ℂ := D.indicator fun x ↦ ((w ^ 2 * (nD x - nStar) : ℝ) : ℂ) * u x
  have hae_fg : f =ᵐ[volume] g := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hD_null] with x hx
    by_cases hxD : x ∈ D
    · simp only [f, g, piecewiseIndex_of_mem hxD, indicator_of_mem hxD]
    · have hxcl : x ∉ closure D := fun hcl ↦ hx ⟨hcl, hxD⟩
      simp only [f, g, piecewiseIndex_of_not_mem_closure hxcl, indicator_of_notMem hxD,
        sub_self, mul_zero, Complex.ofReal_zero, zero_mul]
  have hu_D : IntegrableOn u D volume :=
    (hu_loc.integrableOn_isCompact hD_bdd.isCompact_closure).mono_set subset_closure
  have hc_meas : AEStronglyMeasurable
      (fun x ↦ ((w ^ 2 * (nD x - nStar) : ℝ) : ℂ)) (volume.restrict D) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hn_meas.sub aestronglyMeasurable_const).const_mul (w ^ 2))
  have hc_bdd : ∀ᵐ x ∂volume.restrict D,
      ‖((w ^ 2 * (nD x - nStar) : ℝ) : ℂ)‖ ≤ w ^ 2 * max M 0 := by
    filter_upwards [ae_restrict_mem hD_meas] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg w)]
    exact mul_le_mul_of_nonneg_left ((hn_bdd x hx).trans (le_max_left M 0)) (sq_nonneg w)
  have hg_D : IntegrableOn (fun x ↦ ((w ^ 2 * (nD x - nStar) : ℝ) : ℂ) * u x) D volume :=
    hu_D.bdd_mul (c := w ^ 2 * max M 0) hc_meas hc_bdd
  have hg_int : Integrable g volume := hg_D.integrable_indicator hD_meas
  have hf_int : Integrable f volume := hg_int.congr hae_fg.symm
  have hf_ae : f =ᵐ[volume.restrict (closure D)ᶜ] 0 := by
    refine ae_restrict_of_forall_mem isClosed_closure.isOpen_compl.measurableSet fun x hx ↦ ?_
    simp only [f, piecewiseIndex_of_not_mem_closure hx, sub_self, mul_zero,
      Complex.ofReal_zero, zero_mul, Pi.zero_apply]
  have hv_loc : LocallyIntegrable (u - ui) volume :=
    locallyIntegrableOn_univ.mp (hv_h2.memComplexLpLoc.locallyIntegrableOn one_le_two)
  have hls := lippmann_schwinger_3D_ae_of_weakPDE hD_bdd.isCompact_closure hv_loc hv_out hout
    hf_int hf_ae (fun ψ hψ_cd hψ_cs ↦ by simpa only [Pi.sub_apply] using hpde ψ hψ_cd hψ_cs)
  have heq_int : ∀ y : E3, ∫ x, hg3 (w / cStar) y x * f x =
      ((w ^ 2 : ℝ) : ℂ) * ∫ x in D, ((nD x - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u x :=
    fun y ↦ by
      have hae_y : (fun x ↦ hg3 (w / cStar) y x * f x) =ᵐ[volume] D.indicator fun x ↦
          ((w ^ 2 : ℝ) : ℂ) * (((nD x - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u x) := by
        filter_upwards [hae_fg] with x hx
        by_cases hxD : x ∈ D
        · simp only [hx, g, indicator_of_mem hxD]; push_cast; ring
        · simp only [hx, g, indicator_of_notMem hxD, mul_zero]
      rw [MeasureTheory.integral_congr_ae hae_y, MeasureTheory.integral_indicator hD_meas,
        MeasureTheory.integral_const_mul]
  refine ⟨fun y hy ↦ (hls.1 y hy).trans (heq_int y), ?_⟩
  filter_upwards [hls.2] with y hy
  exact hy.trans (heq_int y)

private lemma hg3_eq_sub_zero (k : ℝ) (x y : E3) : hg3 k x y = hg3 k (x - y) 0 := by
  rw [hg3_eq_div, hg3_eq_div, sub_zero]

private lemma integrable_hg3_left {D : Set E3} (hD_bdd : Bornology.IsBounded D) (k : ℝ)
    (y : E3) : Integrable (fun x ↦ hg3 k x y) (volume.restrict D) := by
  have hint := HelmholtzPDE.integrableOn_norm_rpow_helmholtzGreen3D k y (p := 1) (by norm_num)
    hD_bdd
  have hnorm : Integrable (fun x ↦ ‖hg3 k x y‖) (volume.restrict D) := by
    refine hint.integrable.congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.rpow_one, HelmholtzPDE.helmholtzGreen3D_comm]
  exact (integrable_norm_iff (measurable_hg3_left k y).aestronglyMeasurable).mp hnorm

private lemma exists_hg3_L1_bound {D : Set E3} (hD_bdd : Bornology.IsBounded D) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E3, ∫ x in D, ‖hg3 k x y‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := HelmholtzPDE.exists_bound_integral_norm_rpow_helmholtzGreen3D
    0 zero_le_one (by norm_num) hD_bdd
  refine ⟨C, hC0, fun y ↦ ?_⟩
  have heq : (fun x : E3 ↦ ‖hg3 k x y‖) = fun x : E3 ↦ ‖hg3 0 y x‖ ^ (1 : ℝ) := by
    ext x
    rw [Real.rpow_one, HelmholtzPDE.norm_helmholtzGreen3D, HelmholtzPDE.norm_helmholtzGreen3D,
      norm_sub_rev]
  rw [heq]; exact hC y

private lemma integrable_kernel_mul_prod {D : Set E3} (hD_bdd : Bornology.IsBounded D)
    (k : ℝ) {v : E3 → ℂ} (hv : Integrable v (volume.restrict D)) :
    Integrable (fun z : E3 × E3 ↦ hg3 k z.1 z.2 * v z.2)
      ((volume.restrict D).prod (volume.restrict D)) := by
  let μD : Measure E3 := volume.restrict D
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  obtain ⟨C, hC0, hC⟩ := exists_hg3_L1_bound hD_bdd k
  have haesm : AEStronglyMeasurable (fun z : E3 × E3 ↦ hg3 k z.1 z.2 * v z.2) (μD.prod μD) :=
    (measurable_hg3_pair k).aestronglyMeasurable.mul hv.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' haesm).mpr ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
  · exact (integrable_hg3_left hD_bdd k y).mul_const (v y)
  · have hmeas : AEStronglyMeasurable (fun y : E3 ↦ ∫ x : E3, ‖hg3 k x y * v y‖ ∂μD) μD := by
      have ha : AEStronglyMeasurable (fun p : E3 × E3 ↦ ‖hg3 k p.2 p.1 * v p.1‖) (μD.prod μD) :=
        ((measurable_hg3_pair k).comp measurable_swap).aestronglyMeasurable.mul
          hv.aestronglyMeasurable.comp_fst |>.norm
      exact ha.integral_prod_right'
    refine (hv.norm.const_mul C).mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ ∫ x : E3, ‖hg3 k x y * v y‖ ∂μD := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    calc ∫ x : E3, ‖hg3 k x y * v y‖ ∂μD
        = (∫ x : E3, ‖hg3 k x y‖ ∂μD) * ‖v y‖ := by
          simp_rw [norm_mul]; exact MeasureTheory.integral_mul_const _ _
      _ ≤ C * ‖v y‖ := mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)

private lemma integrable_kernel_kernel_mul_prod {D : Set E3} (hD_bdd : Bornology.IsBounded D)
    (k : ℝ) {v : E3 → ℂ} (hv : Integrable v (volume.restrict D)) :
    Integrable (fun p : (E3 × E3) × E3 ↦ hg3 k p.1.1 p.1.2 * hg3 k p.1.2 p.2 * v p.2)
      (((volume.restrict D).prod (volume.restrict D)).prod (volume.restrict D)) := by
  let μD : Measure E3 := volume.restrict D
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  obtain ⟨C, hC0, hC⟩ := exists_hg3_L1_bound hD_bdd k
  have haesm : AEStronglyMeasurable
      (fun p : (E3 × E3) × E3 ↦ hg3 k p.1.1 p.1.2 * hg3 k p.1.2 p.2 * v p.2)
      ((μD.prod μD).prod μD) :=
    (((measurable_hg3_pair k).comp measurable_fst).aestronglyMeasurable.mul
      ((measurable_hg3_pair k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable).mul
      hv.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' haesm).mpr ⟨Filter.Eventually.of_forall fun x₃ ↦ ?_, ?_⟩
  · have hslice : Integrable (fun x₂ ↦ hg3 k x₂ x₃ * v x₃) μD :=
      (integrable_hg3_left hD_bdd k x₃).mul_const (v x₃)
    simpa only [mul_assoc] using integrable_kernel_mul_prod hD_bdd k hslice
  · have hmeas : AEStronglyMeasurable (fun x₃ : E3 ↦
        ∫ p : E3 × E3, ‖hg3 k p.1 p.2 * hg3 k p.2 x₃ * v x₃‖ ∂(μD.prod μD)) μD := by
      have ha : AEStronglyMeasurable
          (fun q : E3 × (E3 × E3) ↦ ‖hg3 k q.2.1 q.2.2 * hg3 k q.2.2 q.1 * v q.1‖)
          (μD.prod (μD.prod μD)) :=
        (((measurable_hg3_pair k).comp measurable_snd).aestronglyMeasurable.mul
          ((measurable_hg3_pair k).comp
            ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).aestronglyMeasurable).mul
          hv.aestronglyMeasurable.comp_fst |>.norm
      exact ha.integral_prod_right'
    refine (hv.norm.const_mul (C ^ 2)).mono' hmeas (Filter.Eventually.of_forall fun x₃ ↦ ?_)
    have hnn : 0 ≤ ∫ p : E3 × E3, ‖hg3 k p.1 p.2 * hg3 k p.2 x₃ * v x₃‖ ∂(μD.prod μD) :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hprod_int : Integrable (fun p : E3 × E3 ↦ ‖hg3 k p.1 p.2 * hg3 k p.2 x₃ * v x₃‖)
        (μD.prod μD) := by
      have hslice : Integrable (fun x₂ ↦ hg3 k x₂ x₃ * v x₃) μD :=
        (integrable_hg3_left hD_bdd k x₃).mul_const (v x₃)
      simpa only [mul_assoc] using (integrable_kernel_mul_prod hD_bdd k hslice).norm
    rw [MeasureTheory.integral_prod_symm _ hprod_int]
    have hstep1 : ∀ x₂ : E3,
        (∫ x₁ : E3, ‖hg3 k x₁ x₂ * hg3 k x₂ x₃ * v x₃‖ ∂μD) ≤
          C * (‖hg3 k x₂ x₃‖ * ‖v x₃‖) := fun x₂ ↦ by
      rw [show (fun x₁ : E3 ↦ ‖hg3 k x₁ x₂ * hg3 k x₂ x₃ * v x₃‖) =
          fun x₁ ↦ ‖hg3 k x₁ x₂‖ * (‖hg3 k x₂ x₃‖ * ‖v x₃‖) from
        funext fun _ ↦ by simp only [norm_mul, mul_assoc], MeasureTheory.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hC x₂) (by positivity)
    calc ∫ x₂ : E3, ∫ x₁ : E3, ‖hg3 k x₁ x₂ * hg3 k x₂ x₃ * v x₃‖ ∂μD ∂μD
        ≤ ∫ x₂ : E3, C * (‖hg3 k x₂ x₃‖ * ‖v x₃‖) ∂μD :=
          integral_mono hprod_int.integral_prod_right
            (((integrable_hg3_left hD_bdd k x₃).norm.mul_const ‖v x₃‖).const_mul C) hstep1
      _ = C * ((∫ x₂ : E3, ‖hg3 k x₂ x₃‖ ∂μD) * ‖v x₃‖) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
      _ ≤ C * (C * ‖v x₃‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hC x₃) (norm_nonneg _)) hC0
      _ = C ^ 2 * ‖v x₃‖ := by ring

private lemma integrable_thirdBorn_integrand {D : Set E3} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) (k nStar : ℝ) {nEps : E3 → ℝ} {u : E3 → ℂ} {xr : E3}
    (hxr : xr ∉ closure D) (hn_meas : AEStronglyMeasurable nEps (volume.restrict D))
    {M : ℝ} (hn_bdd : ∀ x ∈ D, |nEps x - nStar| ≤ M)
    (hu : Integrable u (volume.restrict D)) :
    Integrable (fun p : (E3 × E3) × E3 ↦
        ((nEps p.1.1 - nStar : ℝ) : ℂ) * ((nEps p.1.2 - nStar : ℝ) : ℂ) *
          ((nEps p.2 - nStar : ℝ) : ℂ) *
          hg3 k p.2 p.1.2 * hg3 k p.1.2 p.1.1 * hg3 k p.1.1 xr * u p.2)
      (((volume.restrict D).prod (volume.restrict D)).prod (volume.restrict D)) := by
  let μD : Measure E3 := volume.restrict D
  obtain ⟨r, hr, hdist⟩ := exists_pos_dist_le_of_notMem_closure hxr
  let C₁ : ℝ := (4 * Real.pi * r)⁻¹
  let M' : ℝ := max M 0
  let q : E3 → ℂ := fun x ↦ ((nEps x - nStar : ℝ) : ℂ)
  have hq_meas : AEStronglyMeasurable q μD :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hn_meas.sub aestronglyMeasurable_const)
  let B : (E3 × E3) × E3 → ℂ := fun p ↦ q p.1.1 * q p.1.2 * q p.2 * hg3 k p.1.1 xr
  have hB_meas : AEStronglyMeasurable B ((μD.prod μD).prod μD) :=
    ((hq_meas.comp_fst.comp_fst.mul hq_meas.comp_snd.comp_fst).mul hq_meas.comp_snd).mul
      ((measurable_hg3_left k xr).aestronglyMeasurable.comp_fst.comp_fst)
  have hae_D : ∀ᵐ p ∂((μD.prod μD).prod μD), p.1.1 ∈ D ∧ p.1.2 ∈ D ∧ p.2 ∈ D := by
    have h12 : ∀ᵐ p₁₂ ∂(μD.prod μD), p₁₂ ∈ D ×ˢ D := by
      rw [show μD.prod μD = volume.restrict (D ×ˢ D) by
        simp only [μD, Measure.prod_restrict, ← Measure.volume_eq_prod]]
      exact ae_restrict_mem (hD_meas.prod hD_meas)
    have h1 : ∀ᵐ p ∂((μD.prod μD).prod μD), p.1 ∈ D ×ˢ D :=
      (Measure.quasiMeasurePreserving_fst (μ := μD.prod μD) (ν := μD)).ae h12
    have h2 : ∀ᵐ p ∂((μD.prod μD).prod μD), p.2 ∈ D :=
      (Measure.quasiMeasurePreserving_snd (μ := μD.prod μD) (ν := μD)).ae
        (ae_restrict_mem hD_meas)
    filter_upwards [h1, h2] with p ⟨hp1, hp2⟩ hp3
    exact ⟨hp1, hp2, hp3⟩
  have hB_bdd : ∀ᵐ p ∂((μD.prod μD).prod μD), ‖B p‖ ≤ M' ^ 3 * C₁ := by
    filter_upwards [hae_D] with p ⟨hp1, hp2, hp3⟩
    have hq_le : ∀ x ∈ D, ‖q x‖ ≤ M' := fun x hx ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hn_bdd x hx).trans (le_max_left M 0)
    have hhg_le : ‖hg3 k p.1.1 xr‖ ≤ C₁ := by
      rw [HelmholtzPDE.helmholtzGreen3D_comm]
      exact HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist k hr (hdist p.1.1 hp1)
    simp only [B, norm_mul]
    have hM' : 0 ≤ M' := le_max_right M 0
    have h12 : ‖q p.1.1‖ * ‖q p.1.2‖ ≤ M' * M' :=
      mul_le_mul (hq_le _ hp1) (hq_le _ hp2) (norm_nonneg _) hM'
    have h123 : ‖q p.1.1‖ * ‖q p.1.2‖ * ‖q p.2‖ ≤ M' ^ 3 :=
      (mul_le_mul h12 (hq_le _ hp3) (norm_nonneg _) (mul_nonneg hM' hM')).trans_eq (by ring)
    exact mul_le_mul h123 hhg_le (norm_nonneg _) (by positivity)
  have hker := integrable_kernel_kernel_mul_prod hD_bdd k hu
  refine (hker.bdd_mul hB_meas hB_bdd).congr (.of_forall fun p ↦ ?_)
  dsimp only [B, q]
  rw [HelmholtzPDE.helmholtzGreen3D_comm k p.2 p.1.2,
    HelmholtzPDE.helmholtzGreen3D_comm k p.1.2 p.1.1]
  ring

/-- **Twice-iterated 3D Born series decomposition**: iterating the Lippmann--Schwinger equation
twice at $x_r \notin \overline{D}$ splits $u(x_r) - u^i(x_r)$ into `firstBornTerm3D`,
`secondBornTerm3D`, and `thirdBornRemainder3D`. -/
theorem born_series_decomposition_3D {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {w cStar nStar : ℝ} {nEps : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ui u : EuclideanSpace ℝ (Fin 3) → ℂ} {xr : EuclideanSpace ℝ (Fin 3)}
    (hxr : xr ∉ closure D)
    (hn_meas : AEStronglyMeasurable nEps (volume.restrict D))
    {M : ℝ} (hn_bdd : ∀ x ∈ D, |nEps x - nStar| ≤ M)
    (hui : IntegrableOn ui D volume) (hu : IntegrableOn u D volume)
    (hls : ∀ y, u y - ui y = ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
      ((nEps x - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u x) :
    u xr - ui xr =
      firstBornTerm3D D cStar nEps nStar ui xr w +
      secondBornTerm3D D cStar nEps nStar ui xr w +
      thirdBornRemainder3D D cStar nEps nStar u xr w := by
  let μD : Measure E3 := volume.restrict D
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  let k : ℝ := w / cStar
  let q : E3 → ℂ := fun x ↦ ((nEps x - nStar : ℝ) : ℂ)
  obtain ⟨r, hr, hdist⟩ := exists_pos_dist_le_of_notMem_closure hxr
  let C₁ : ℝ := (4 * Real.pi * r)⁻¹
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hq_meas : AEStronglyMeasurable q μD :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hn_meas.sub aestronglyMeasurable_const)
  have hqr_bdd : ∀ᵐ x ∂μD, ‖q x * hg3 k xr x‖ ≤ M' * C₁ := by
    filter_upwards [ae_restrict_mem hD_meas] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((hn_bdd x hx).trans (le_max_left M 0))
      (HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist k hr (hdist x hx)) (norm_nonneg _) hM'
  have hqr_meas : AEStronglyMeasurable (fun x ↦ q x * hg3 k xr x) μD :=
    hq_meas.mul (measurable_hg3_right k xr).aestronglyMeasurable
  have hf1_int : Integrable (fun x ↦ q x * hg3 k xr x * ui x) μD := by
    simpa only [mul_assoc] using hui.integrable.bdd_mul hqr_meas hqr_bdd
  have hDD_eq : (volume.restrict (D ×ˢ D) : Measure (E3 × E3)) = μD.prod μD := by
    simp only [μD, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hF2_gen : ∀ {v : E3 → ℂ}, Integrable v μD →
      Integrable (fun z : E3 × E3 ↦ q z.1 * q z.2 * hg3 k z.1 z.2 * hg3 k z.1 xr * v z.2)
        (μD.prod μD) := fun {v} hv ↦ by
    have hae : ∀ᵐ z ∂(μD.prod μD), z.1 ∈ D ∧ z.2 ∈ D := by
      rw [← hDD_eq]; exact ae_restrict_mem (hD_meas.prod hD_meas)
    have hB_meas : AEStronglyMeasurable (fun z : E3 × E3 ↦ q z.1 * q z.2 * hg3 k z.1 xr)
        (μD.prod μD) :=
      (hq_meas.comp_fst.mul hq_meas.comp_snd).mul
        ((measurable_hg3_left k xr).aestronglyMeasurable.comp_fst)
    have hB_bdd : ∀ᵐ z ∂(μD.prod μD), ‖q z.1 * q z.2 * hg3 k z.1 xr‖ ≤ M' ^ 2 * C₁ := by
      filter_upwards [hae] with z ⟨hz1, hz2⟩
      have hq1 : ‖q z.1‖ ≤ M' := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact (hn_bdd z.1 hz1).trans (le_max_left M 0)
      have hq2 : ‖q z.2‖ ≤ M' := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact (hn_bdd z.2 hz2).trans (le_max_left M 0)
      have hhg : ‖hg3 k z.1 xr‖ ≤ C₁ := by
        rw [HelmholtzPDE.helmholtzGreen3D_comm]
        exact HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist k hr (hdist z.1 hz1)
      simp only [norm_mul]
      exact mul_le_mul ((mul_le_mul hq1 hq2 (norm_nonneg _) hM').trans_eq (sq M').symm)
        hhg (norm_nonneg _) (by positivity)
    refine ((integrable_kernel_mul_prod hD_bdd k hv).bdd_mul hB_meas hB_bdd).congr
      (.of_forall fun z ↦ by dsimp only; ring)
  have hF2_u : Integrable (fun z : E3 × E3 ↦
      q z.1 * q z.2 * hg3 k z.1 z.2 * hg3 k z.1 xr * u z.2) (μD.prod μD) :=
    hF2_gen hu.integrable
  have hF2_ui : Integrable (fun z : E3 × E3 ↦
      q z.1 * q z.2 * hg3 k z.1 z.2 * hg3 k z.1 xr * ui z.2) (μD.prod μD) :=
    hF2_gen hui.integrable
  have hF3 : Integrable (fun p : (E3 × E3) × E3 ↦
      q p.1.1 * q p.1.2 * q p.2 *
        hg3 k p.2 p.1.2 * hg3 k p.1.2 p.1.1 * hg3 k p.1.1 xr * u p.2)
      ((μD.prod μD).prod μD) :=
    integrable_thirdBorn_integrand hD_meas hD_bdd k nStar hxr hn_meas hn_bdd hu.integrable
  have hg1_int : Integrable (fun x₁ ↦ ((w ^ 2 : ℝ) : ℂ) *
      ∫ x₂ in D, q x₁ * q x₂ * hg3 k x₁ x₂ * hg3 k x₁ xr * u x₂) μD :=
    hF2_u.integral_prod_left.const_mul _
  have hstep1 : u xr - ui xr = firstBornTerm3D D cStar nEps nStar ui xr w +
      ((w ^ 4 : ℝ) : ℂ) * ∫ z in D ×ˢ D,
        q z.1 * q z.2 * hg3 k z.1 z.2 * hg3 k z.1 xr * u z.2 := by
    have hsplit : (fun x₁ ↦ q x₁ * hg3 k xr x₁ * u x₁) =
        fun x₁ ↦ (q x₁ * hg3 k xr x₁ * ui x₁) +
          (((w ^ 2 : ℝ) : ℂ) *
            ∫ x₂ in D, q x₁ * q x₂ * hg3 k x₁ x₂ * hg3 k x₁ xr * u x₂) := by
      ext x₁
      have hx₁ : u x₁ = ui x₁ + ((w ^ 2 : ℝ) : ℂ) * ∫ x₂ in D, q x₂ * hg3 k x₁ x₂ * u x₂ :=
        eq_add_of_sub_eq' (hls x₁)
      rw [hx₁, mul_add, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      congr 1
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (.of_forall fun x₂ ↦ ?_)
      dsimp only; rw [HelmholtzPDE.helmholtzGreen3D_comm k xr x₁]; ring
    rw [hls xr, hsplit, MeasureTheory.integral_add hf1_int hg1_int, mul_add,
      firstBornTerm3D_apply]
    congr 1
    rw [MeasureTheory.integral_const_mul, ← mul_assoc, ← MeasureTheory.integral_prod _ hF2_u,
      ← hDD_eq]
    congr 1
    push_cast; ring
  have hstep2 : ((w ^ 4 : ℝ) : ℂ) * ∫ z in D ×ˢ D,
        q z.1 * q z.2 * hg3 k z.1 z.2 * hg3 k z.1 xr * u z.2 =
      secondBornTerm3D D cStar nEps nStar ui xr w +
        thirdBornRemainder3D D cStar nEps nStar u xr w := by
    have hsplit2 : (fun z : E3 × E3 ↦ q z.1 * q z.2 * hg3 k z.1 z.2 * hg3 k z.1 xr * u z.2) =
        fun z : E3 × E3 ↦ (q z.1 * q z.2 * hg3 k z.1 z.2 * hg3 k z.1 xr * ui z.2) +
          (((w ^ 2 : ℝ) : ℂ) * ∫ x₃ in D,
            q z.1 * q z.2 * q x₃ * hg3 k x₃ z.2 * hg3 k z.2 z.1 * hg3 k z.1 xr * u x₃) := by
      ext z
      have hz₂ : u z.2 = ui z.2 + ((w ^ 2 : ℝ) : ℂ) *
          ∫ x₃ in D, q x₃ * hg3 k z.2 x₃ * u x₃ := eq_add_of_sub_eq' (hls z.2)
      rw [hz₂, mul_add, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      congr 1
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (.of_forall fun x₃ ↦ ?_)
      dsimp only
      rw [HelmholtzPDE.helmholtzGreen3D_comm k z.2 x₃,
        HelmholtzPDE.helmholtzGreen3D_comm k z.1 z.2]
      ring
    have hg2_int : Integrable (fun z : E3 × E3 ↦ ((w ^ 2 : ℝ) : ℂ) * ∫ x₃ in D,
        q z.1 * q z.2 * q x₃ * hg3 k x₃ z.2 * hg3 k z.2 z.1 * hg3 k z.1 xr * u x₃)
        (μD.prod μD) :=
      hF3.integral_prod_left.const_mul _
    rw [hDD_eq, hsplit2, MeasureTheory.integral_add hF2_ui hg2_int, mul_add,
      secondBornTerm3D_apply, hDD_eq]
    congr 1
    rw [MeasureTheory.integral_const_mul, ← mul_assoc,
      show ((w ^ 4 : ℝ) : ℂ) * ((w ^ 2 : ℝ) : ℂ) = ((w ^ 6 : ℝ) : ℂ) by push_cast; ring,
      MeasureTheory.integral_prod _ hF3.integral_prod_left,
      thirdBornRemainder3D_apply]
  rw [hstep1, hstep2, add_assoc]

/-- **PDE-to-Born series decomposition (indicator contrast)**: combines
`lippmann_schwinger_eq_3D_of_indicator` and `born_series_decomposition_3D`. -/
theorem lippmann_schwinger_born_series_3D {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {w cStar nStar : ℝ} {nD : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ui u : EuclideanSpace ℝ (Fin 3) → ℂ} {xr : EuclideanSpace ℝ (Fin 3)}
    (hxr : xr ∉ closure D)
    (hn_meas : AEStronglyMeasurable nD (volume.restrict D))
    {M : ℝ} (hn_bdd : ∀ x ∈ D, |nD x - nStar| ≤ M)
    (hui : IntegrableOn ui D volume) (hu : IntegrableOn u D volume)
    (hv : ContDiff ℝ 2 (u - ui))
    (hout : HelmholtzPDE.IsSommerfeldOutgoing3D (w / cStar) (u - ui))
    (hpde : ∀ x, Δ (u - ui) x + ((w / cStar : ℝ) : ℂ) ^ 2 * (u - ui) x =
      -(((w ^ 2 * D.indicator (fun y ↦ nD y - nStar) x : ℝ) : ℂ) * u x)) :
    u xr - ui xr =
      firstBornTerm3D D cStar nD nStar ui xr w +
      secondBornTerm3D D cStar nD nStar ui xr w +
      thirdBornRemainder3D D cStar nD nStar u xr w :=
  born_series_decomposition_3D hD_meas hD_bdd hxr hn_meas hn_bdd hui hu
    (lippmann_schwinger_eq_3D_of_indicator hD_meas hD_bdd hv hout hpde)

end BornSeries

/-! ### 3. 3D Large-Domain Homogenization Estimate (`prop:homolargedomain`) -/
section LargeDomainHomogenization

private lemma notMem_closure_of_forall_dist {D : Set E3} {x : E3} {r : ℝ} (hr : 0 < r)
    (hx : ∀ y ∈ D, r ≤ dist x y) : x ∉ closure D := fun hmem ↦ by
  obtain ⟨y, hyD, hyd⟩ := Metric.mem_closure_iff.mp hmem r hr
  exact not_lt_of_ge (hx y hyD) hyd

private lemma exists_hg3_L2_bound {D : Set E3} (hD_bdd : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (x : E3), ∫ y in D, ‖hg3 k x y‖ ^ 2 ≤ C := by
  obtain ⟨C, hC0, hC⟩ := HelmholtzPDE.exists_bound_integral_norm_rpow_helmholtzGreen3D
    0 zero_le_two (by norm_num) hD_bdd
  refine ⟨C, hC0, fun k x ↦ ?_⟩
  have heq : (fun y : E3 ↦ ‖hg3 k x y‖ ^ 2) = fun y : E3 ↦ ‖hg3 0 x y‖ ^ (2 : ℝ) := by
    ext y
    rw [Real.rpow_two, HelmholtzPDE.norm_helmholtzGreen3D, HelmholtzPDE.norm_helmholtzGreen3D]
  rw [heq]; exact hC x

private lemma memLp_hg3_right_L2 {D : Set E3} (hD_bdd : Bornology.IsBounded D) (k : ℝ) (x : E3) :
    MemLp (fun y : E3 ↦ hg3 k x y) 2 (volume.restrict D) := by
  have hint2 := HelmholtzPDE.integrableOn_norm_rpow_helmholtzGreen3D k x (p := 2)
    (by norm_num) hD_bdd
  have h1 : MemLp (fun y : E3 ↦ ‖hg3 k x y‖ ^ (2 : ℝ≥0∞).toReal) (2 / 2) (volume.restrict D) := by
    rw [ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, memLp_one_iff_integrable]
    exact hint2.integrable
  exact (memLp_norm_rpow_iff (measurable_hg3_right k x).aestronglyMeasurable
    two_ne_zero ENNReal.ofNat_ne_top).mp h1

private lemma memLp_hg3_diff_domain {D : Set E3} (hD_bdd : Bornology.IsBounded D)
    {p : ℝ} (hp0 : 0 < p) (hp3 : p < 3) (k : ℝ) :
    MemLp (fun z : E3 ↦ hg3 k z 0) (ENNReal.ofReal p) (volume.restrict (D - D)) ∧
      lpNorm (fun z : E3 ↦ hg3 k z 0) (ENNReal.ofReal p) (volume.restrict (D - D)) =
        lpNorm (fun z : E3 ↦ hg3 0 0 z) (ENNReal.ofReal p) (volume.restrict (D - D)) := by
  let K₀ : E3 → ℂ := fun z ↦ hg3 0 0 z
  have hint := HelmholtzPDE.integrableOn_norm_rpow_helmholtzGreen3D 0 0 hp3 (hD_bdd.sub hD_bdd)
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 : MemLp (fun z : E3 ↦ ‖K₀ z‖ ^ (ENNReal.ofReal p).toReal)
      (ENNReal.ofReal p / ENNReal.ofReal p) (volume.restrict (D - D)) := by
    rw [ENNReal.toReal_ofReal hp0.le, ENNReal.div_self hq0 hqt, memLp_one_iff_integrable]
    exact hint.integrable
  have hK₀_lp : MemLp K₀ (ENNReal.ofReal p) (volume.restrict (D - D)) :=
    (memLp_norm_rpow_iff (measurable_hg3_right 0 0).aestronglyMeasurable hq0 hqt).mp h1
  have hnorm : ∀ z : E3, ‖hg3 k z 0‖ = ‖K₀ z‖ := fun z ↦ by
    simp only [K₀, HelmholtzPDE.norm_helmholtzGreen3D, norm_sub_rev]
  have heLp : eLpNorm (fun z : E3 ↦ hg3 k z 0) (ENNReal.ofReal p) (volume.restrict (D - D)) =
      eLpNorm K₀ (ENNReal.ofReal p) (volume.restrict (D - D)) :=
    eLpNorm_congr_norm_ae (measurable_hg3_left k 0).aestronglyMeasurable
      (measurable_hg3_right 0 0).aestronglyMeasurable (Filter.Eventually.of_forall hnorm)
  refine ⟨hK₀_lp.norm.mono' (measurable_hg3_left k 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ (hnorm z).le), ?_⟩
  exact congrArg ENNReal.toReal heLp

private lemma eLpNorm_two_le_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P)
    {B : ℝ} (hB : 0 ≤ B) (hle : ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ B ^ 2) :
    eLpNorm f 2 P ≤ ENNReal.ofReal B := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  rw [hlint]
  calc (ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (B ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by positivity)
    _ = ENNReal.ofReal B := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg B) (by positivity),
          ← Real.rpow_natCast B 2, ← Real.rpow_mul hB]
        norm_num

private lemma integrable_sub_mean_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : E3 → Ω → ℝ} {nStar M : ℝ}
    (hn_joint : Measurable (Function.uncurry n)) (hn_mean : ∀ z, ∫ ϖ, n z ϖ ∂P = nStar)
    (hn_bdd : ∀ z ϖ, |n z ϖ - nStar| ≤ M) :
    ∀ z, ∫ ϖ, (n z ϖ - nStar) ∂P = 0 := fun z ↦ by
  have hmeas : Measurable (n z) := hn_joint.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (n z) P := by
    refine (integrable_const (M + |nStar|)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ϖ ↦ ?_)
    rw [Real.norm_eq_abs, show n z ϖ = (n z ϖ - nStar) + nStar by ring]
    exact (abs_add_le _ _).trans (add_le_add (hn_bdd z ϖ) le_rfl)
  rw [integral_sub hint (integrable_const nStar), hn_mean z, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self]

private lemma thirdBornRemainder3D_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Set E3} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D) {n : E3 → Ω → ℝ} {nStar M : ℝ} {φ : ℝ → ℝ}
    (hn_joint : Measurable (Function.uncurry n)) (hn_mean : ∀ z, ∫ ϖ, n z ϖ ∂P = nStar)
    (hn_bdd : ∀ z ϖ, |n z ϖ - nStar| ≤ M) (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ)
    (hmix : IsSpatialAlphaMixing n P φ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hφ_lp' : MemLp (fun z : E3 ↦ Real.sqrt (φ (‖z‖ / 2)))
      (ENNReal.ofReal ((2 + β) / (1 + β))) volume)
    {C_hg2 C_hg1 : ℝ} (hC_hg2 : ∀ k x, ∫ y in D, ‖hg3 k x y‖ ^ 2 ≤ C_hg2)
    (hC_hg1 : ∀ k x, ∫ y in D, ‖hg3 k x y‖ ≤ C_hg1) (hC_hg1_nn : 0 ≤ C_hg1)
    {w cStar : ℝ} {ui : E3 → ℂ} {u : Ω → E3 → ℂ} {C_stab : ℝ} (hC_stab : 0 ≤ C_stab)
    (hu_l2 : ∀ ϖ, MemLp (u ϖ) 2 (volume.restrict D))
    (hu_stab : ∀ᵐ ϖ ∂P, ∫ x in D, ‖u ϖ x‖ ^ 2 ≤ C_stab ^ 2 * ∫ x in D, ‖ui x‖ ^ 2)
    {xr : E3} {dist_r : ℝ} (hdist_r : 0 < dist_r) (hxr : ∀ x ∈ D, dist_r ≤ dist xr x)
    {ε : ℝ} (hε : 0 < ε) {R₃ : Ω → ℂ} (hR₃_meas : AEStronglyMeasurable R₃ P)
    (hR₃_ae : ∀ᵐ ϖ ∂P,
      R₃ ϖ = thirdBornRemainder3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar (u ϖ) xr w) :
    let p : ℝ := 2 + β
    let p' : ℝ := (2 + β) / (1 + β)
    let C₁ : ℝ := (4 * Real.pi * dist_r)⁻¹
    let K₃ : ℝ := Real.sqrt (24 * M ^ 6 * C₁ ^ 2 * volume.real D ^ 2 * C_hg2 *
      lpNorm (fun z : E3 ↦ hg3 0 0 z) (ENNReal.ofReal p) (volume.restrict (D - D)) ^ 2 *
      lpNorm (fun z : E3 ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') volume ^ 2)
    eLpNorm R₃ 2 P ≤
      ENNReal.ofReal (K₃ * (w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) * ε ^ (3 / p')) := by
  intro p p' C₁ K₃
  let μD : Measure E3 := volume.restrict D
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  have _ : Nonempty Ω := Measure.nonempty_of_neZero P
  have hM : 0 ≤ M := (abs_nonneg _).trans (hn_bdd 0 (Classical.arbitrary Ω))
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC_hg2_nn : 0 ≤ C_hg2 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hC_hg2 0 0)
  let k : ℝ := w / cStar
  let q : E3 → Ω → ℝ := fun x ϖ ↦ n x ϖ - nStar
  have hq_joint : Measurable (Function.uncurry q) := hn_joint.sub measurable_const
  have hq_mean : ∀ z, ∫ ϖ, q z ϖ ∂P = 0 := integrable_sub_mean_bound hn_joint hn_mean hn_bdd
  have hq_mix : IsSpatialAlphaMixing q P φ := isSpatialAlphaMixing_sub_const nStar hmix
  have hpp' : p.HolderConjugate p' := Real.holderConjugate_iff.mpr
    ⟨by linarith, by dsimp only [p, p']; field_simp; ring⟩
  obtain ⟨hK_lp, hK_lpNorm⟩ := memLp_hg3_diff_domain hD_bdd (by positivity : 0 < p)
    (by linarith : p < 3) k
  have hDD_eq : (volume.restrict (D ×ˢ D) : Measure (E3 × E3)) = μD.prod μD := by
    simp only [μD, Measure.prod_restrict, ← Measure.volume_eq_prod]
  let I₃ : E3 → Ω → ℂ := fun x₃ ϖ ↦ ∫ z in D ×ˢ D,
    hg3 k z.1 xr * hg3 k (z.1 - z.2) 0 * hg3 k x₃ z.2 *
      (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ)
  have hI₃_sm : StronglyMeasurable (Function.uncurry I₃) := by
    let F : (E3 × Ω) × (E3 × E3) → ℂ := fun r ↦
      hg3 k r.2.1 xr * hg3 k (r.2.1 - r.2.2) 0 * hg3 k r.1.1 r.2.2 *
        (q (ε⁻¹ • r.2.1) r.1.2 : ℂ) * (q (ε⁻¹ • r.2.2) r.1.2 : ℂ)
    have hF_meas : Measurable F :=
      ((((((measurable_hg3_left k xr).comp (measurable_fst.comp measurable_snd)).mul
        ((measurable_hg3_left k 0).comp
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))).mul
        ((measurable_hg3_pair k).comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))).mul
        (Complex.continuous_ofReal.measurable.comp (hq_joint.comp
          (((measurable_const_smul ε⁻¹).comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))))).mul
        (Complex.continuous_ofReal.measurable.comp (hq_joint.comp
          (((measurable_const_smul ε⁻¹).comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst)))))
    rw [show Function.uncurry I₃ = fun x ↦ ∫ z, F (x, z) ∂(μD.prod μD) from
      funext fun ⟨x₃, ϖ⟩ ↦ by dsimp only [Function.uncurry, I₃, F]; rw [hDD_eq]]
    exact hF_meas.stronglyMeasurable.integral_prod_right'
  have hI₃_bdd : ∀ x₃ ϖ, ‖I₃ x₃ ϖ‖ ≤ C₁ * M ^ 2 * C_hg1 ^ 2 := fun x₃ ϖ ↦ by
    let v : E3 × E3 → ℂ := fun z ↦ hg3 k z.1 z.2 * hg3 k z.2 x₃
    have hv_int : Integrable v (μD.prod μD) :=
      integrable_kernel_mul_prod hD_bdd k (integrable_hg3_left hD_bdd k x₃)
    have hae : ∀ᵐ z ∂(μD.prod μD), z ∈ D ×ˢ D := by
      rw [← hDD_eq]; exact ae_restrict_mem (hD_meas.prod hD_meas)
    have hnorm_le : ∀ᵐ z ∂(μD.prod μD),
        ‖hg3 k z.1 xr * hg3 k (z.1 - z.2) 0 * hg3 k x₃ z.2 *
          (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ)‖ ≤ C₁ * M ^ 2 * ‖v z‖ := by
      filter_upwards [hae] with z hz
      have h1 : ‖hg3 k z.1 xr‖ ≤ C₁ := by
        rw [HelmholtzPDE.helmholtzGreen3D_comm]
        exact HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist k hdist_r (hxr z.1 hz.1)
      have h2 : ‖(q (ε⁻¹ • z.1) ϖ : ℂ)‖ ≤ M := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hn_bdd _ ϖ
      have h3 : ‖(q (ε⁻¹ • z.2) ϖ : ℂ)‖ ≤ M := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hn_bdd _ ϖ
      rw [← hg3_eq_sub_zero k z.1 z.2, HelmholtzPDE.helmholtzGreen3D_comm k x₃ z.2]
      simp only [v, norm_mul]
      calc ‖hg3 k z.1 xr‖ * ‖hg3 k z.1 z.2‖ * ‖hg3 k z.2 x₃‖ *
            ‖(q (ε⁻¹ • z.1) ϖ : ℂ)‖ * ‖(q (ε⁻¹ • z.2) ϖ : ℂ)‖
          = (‖hg3 k z.1 xr‖ * (‖(q (ε⁻¹ • z.1) ϖ : ℂ)‖ * ‖(q (ε⁻¹ • z.2) ϖ : ℂ)‖)) *
              (‖hg3 k z.1 z.2‖ * ‖hg3 k z.2 x₃‖) := by ring
        _ ≤ (C₁ * (M * M)) * (‖hg3 k z.1 z.2‖ * ‖hg3 k z.2 x₃‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) hM) (by positivity) hC₁)
              (by positivity)
        _ = C₁ * M ^ 2 * (‖hg3 k z.1 z.2‖ * ‖hg3 k z.2 x₃‖) := by ring
    have hv_norm_int : (∫ z, ‖v z‖ ∂(μD.prod μD)) ≤ C_hg1 ^ 2 := by
      rw [integral_prod_symm _ hv_int.norm]
      have hinner : ∀ x₂ : E3, (∫ x₁, ‖v (x₁, x₂)‖ ∂μD) ≤ C_hg1 * ‖hg3 k x₂ x₃‖ := fun x₂ ↦ by
        rw [show (fun x₁ : E3 ↦ ‖v (x₁, x₂)‖) = fun x₁ ↦ ‖hg3 k x₂ x₁‖ * ‖hg3 k x₂ x₃‖ from
          funext fun _ ↦ by dsimp only [v]; rw [norm_mul, HelmholtzPDE.helmholtzGreen3D_comm],
          integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hC_hg1 k x₂) (norm_nonneg _)
      have h3_eq : (∫ x₂, ‖hg3 k x₂ x₃‖ ∂μD) = ∫ x₂, ‖hg3 k x₃ x₂‖ ∂μD :=
        integral_congr_ae (.of_forall fun x₂ ↦ by
          dsimp only; rw [HelmholtzPDE.helmholtzGreen3D_comm])
      calc ∫ x₂, ∫ x₁, ‖v (x₁, x₂)‖ ∂μD ∂μD
          ≤ ∫ x₂, C_hg1 * ‖hg3 k x₂ x₃‖ ∂μD :=
            integral_mono hv_int.norm.integral_prod_right
              ((integrable_hg3_left hD_bdd k x₃).norm.const_mul C_hg1) hinner
        _ = C_hg1 * ∫ x₂, ‖hg3 k x₃ x₂‖ ∂μD := by rw [integral_const_mul, h3_eq]
        _ ≤ C_hg1 * C_hg1 := mul_le_mul_of_nonneg_left (hC_hg1 k x₃) hC_hg1_nn
        _ = C_hg1 ^ 2 := by ring
    dsimp only [I₃]
    rw [hDD_eq]
    calc ‖∫ z, hg3 k z.1 xr * hg3 k (z.1 - z.2) 0 * hg3 k x₃ z.2 *
            (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ) ∂(μD.prod μD)‖
        ≤ ∫ z, ‖hg3 k z.1 xr * hg3 k (z.1 - z.2) 0 * hg3 k x₃ z.2 *
            (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ)‖ ∂(μD.prod μD) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, C₁ * M ^ 2 * ‖v z‖ ∂(μD.prod μD) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hv_int.norm.const_mul (C₁ * M ^ 2)) hnorm_le
      _ = C₁ * M ^ 2 * ∫ z, ‖v z‖ ∂(μD.prod μD) := integral_const_mul _ _
      _ ≤ C₁ * M ^ 2 * C_hg1 ^ 2 := mul_le_mul_of_nonneg_left hv_norm_int (by positivity)
  have hR₃_pw : ∀ ϖ,
      ‖thirdBornRemainder3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar (u ϖ) xr w‖ ^ 2 ≤
        w ^ 12 * M ^ 2 * (∫ x₃ in D, ‖u ϖ x₃‖ ^ 2) * ∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2 := fun ϖ ↦ by
    have hres_eq : (fun x ↦ rescaledField ε n x ϖ) = fun x ↦ n (ε⁻¹ • x) ϖ :=
      funext fun x ↦ rescaledField_apply ε n x ϖ
    have hres_meas : AEStronglyMeasurable (fun x ↦ rescaledField ε n x ϖ) μD := by
      rw [hres_eq]
      exact (hn_joint.comp
        ((measurable_const_smul ε⁻¹).prodMk measurable_const)).aestronglyMeasurable
    have hG_int := integrable_thirdBorn_integrand hD_meas hD_bdd k nStar
      (notMem_closure_of_forall_dist hdist_r hxr) hres_meas
      (fun x _ ↦ by rw [rescaledField_apply]; exact hn_bdd _ ϖ) ((hu_l2 ϖ).integrable one_le_two)
    have hthird_eq :
        thirdBornRemainder3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar (u ϖ) xr w =
          ((w ^ 6 : ℝ) : ℂ) * ∫ x₃ in D, ((q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃) * I₃ x₃ ϖ := by
      rw [thirdBornRemainder3D_apply]
      congr 1
      have hG_fub := (integral_prod _ hG_int.integral_prod_left).symm.trans
        ((integral_prod _ hG_int).symm.trans (integral_prod_symm _ hG_int))
      rw [hG_fub]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₃ ↦ ?_)
      dsimp only [I₃]
      rw [hDD_eq, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [q]
      rw [rescaledField_apply, rescaledField_apply, rescaledField_apply,
        ← hg3_eq_sub_zero k z.1 z.2, HelmholtzPDE.helmholtzGreen3D_comm k z.1 z.2,
        HelmholtzPDE.helmholtzGreen3D_comm k x₃ z.2]
      ring
    have hf_mem : MemLp (fun x₃ ↦ ‖(q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃‖) (ENNReal.ofReal 2) μD := by
      have hsm : AEStronglyMeasurable (fun x₃ ↦ ‖(q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃‖) μD :=
        ((Complex.continuous_ofReal.measurable.comp (hq_joint.comp
          ((measurable_const_smul ε⁻¹).prodMk measurable_const))).aestronglyMeasurable.mul
            (hu_l2 ϖ).aestronglyMeasurable).norm
      have h2_mem : MemLp (fun x₃ ↦ M * ‖u ϖ x₃‖) (ENNReal.ofReal 2) μD := by
        simpa only [ENNReal.ofReal_ofNat] using ((hu_l2 ϖ).norm.const_mul M)
      refine h2_mem.mono' hsm (Filter.Eventually.of_forall fun x₃ ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hn_bdd _ ϖ) (norm_nonneg _)
    have hg_mem : MemLp (fun x₃ ↦ ‖I₃ x₃ ϖ‖) (ENNReal.ofReal 2) μD := by
      have hsm : AEStronglyMeasurable (fun x₃ ↦ ‖I₃ x₃ ϖ‖) μD :=
        (hI₃_sm.comp_measurable (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
      have hC_mem : MemLp (fun _ : E3 ↦ C₁ * M ^ 2 * C_hg1 ^ 2) (ENNReal.ofReal 2) μD :=
        memLp_const _
      refine hC_mem.mono' hsm (Filter.Eventually.of_forall fun x₃ ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hI₃_bdd x₃ ϖ
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hf_mem hg_mem
    have hcs_norm : ‖∫ x₃ in D, ((q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃) * I₃ x₃ ϖ‖ ≤
        (∫ x₃ in D, ‖(q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa only [norm_mul] using hcs
    have hcs_sq : ‖∫ x₃ in D, ((q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃) * I₃ x₃ ϖ‖ ^ 2 ≤
        (∫ x₃ in D, ‖(q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃‖ ^ 2) * ∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs_norm 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      norm_num [Real.rpow_two]
    have hqu_le : (∫ x₃ in D, ‖(q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃‖ ^ 2) ≤
        M ^ 2 * ∫ x₃ in D, ‖u ϖ x₃‖ ^ 2 := by
      have h1 : ∀ x₃, ‖(q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃‖ ^ 2 ≤ M ^ 2 * ‖u ϖ x₃‖ ^ 2 := fun x₃ ↦ by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        dsimp only [q]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hn_bdd _ ϖ) 2) (sq_nonneg _)
      have hu2_int : Integrable (fun x₃ ↦ ‖u ϖ x₃‖ ^ 2) μD :=
        (memLp_two_iff_integrable_sq_norm (hu_l2 ϖ).aestronglyMeasurable).mp (hu_l2 ϖ)
      have hf2_mem : MemLp (fun x₃ ↦ ‖(q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃‖) 2 μD := by
        simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hf_mem
      have hf2_int : Integrable (fun x₃ ↦ ‖(q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃‖ ^ 2) μD :=
        ((memLp_two_iff_integrable_sq_norm hf2_mem.aestronglyMeasurable).mp hf2_mem).congr
          (Filter.Eventually.of_forall fun _ ↦ by
            dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)])
      rw [← integral_const_mul]
      exact integral_mono hf2_int (hu2_int.const_mul (M ^ 2)) h1
    rw [hthird_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul,
      show 6 * 2 = 12 by norm_num]
    calc w ^ 12 * ‖∫ x₃ in D, ((q (ε⁻¹ • x₃) ϖ : ℂ) * u ϖ x₃) * I₃ x₃ ϖ‖ ^ 2
        ≤ w ^ 12 * ((M ^ 2 * ∫ x₃ in D, ‖u ϖ x₃‖ ^ 2) * ∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hcs_sq.trans (mul_le_mul_of_nonneg_right hqu_le (integral_nonneg fun _ ↦ sq_nonneg _)))
            (by positivity)
      _ = w ^ 12 * M ^ 2 * (∫ x₃ in D, ‖u ϖ x₃‖ ^ 2) * ∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2 := by ring
  have hI₃_sq_int : Integrable (fun r : E3 × Ω ↦ ‖I₃ r.1 r.2‖ ^ 2) (μD.prod P) :=
    (integrable_const ((C₁ * M ^ 2 * C_hg1 ^ 2) ^ 2)).mono'
      (hI₃_sm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hI₃_bdd r.1 r.2) 2)
  have hR₃_ae_le : ∀ᵐ ϖ ∂P, ‖R₃ ϖ‖ ^ 2 ≤
      w ^ 12 * M ^ 2 * C_stab ^ 2 * (∫ x in D, ‖ui x‖ ^ 2) * ∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2 := by
    filter_upwards [hR₃_ae, hu_stab] with ϖ hR hst
    rw [hR]
    refine (hR₃_pw ϖ).trans ?_
    have hmul : w ^ 12 * M ^ 2 * (∫ x₃ in D, ‖u ϖ x₃‖ ^ 2) ≤
        w ^ 12 * M ^ 2 * (C_stab ^ 2 * ∫ x in D, ‖ui x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hst (by positivity)
    exact (mul_le_mul_of_nonneg_right hmul (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq
      (by ring)
  have hR₃_sq_int : Integrable (fun ϖ ↦ ‖R₃ ϖ‖ ^ 2) P := by
    have hC_int : Integrable (fun _ : Ω ↦ w ^ 12 * M ^ 2 * C_stab ^ 2 *
        (∫ x in D, ‖ui x‖ ^ 2) * (volume.real D * (C₁ * M ^ 2 * C_hg1 ^ 2) ^ 2)) P :=
      integrable_const _
    refine hC_int.mono' (hR₃_meas.norm.pow 2) ?_
    filter_upwards [hR₃_ae_le] with ϖ hϖ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine hϖ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2
        ≤ ∫ _ in D, (C₁ * M ^ 2 * C_hg1 ^ 2) ^ 2 :=
          integral_mono
            ((integrable_const ((C₁ * M ^ 2 * C_hg1 ^ 2) ^ 2)).mono'
              ((hI₃_sm.comp_measurable
                (measurable_id.prodMk measurable_const)).norm.pow 2).aestronglyMeasurable
              (Filter.Eventually.of_forall fun x₃ ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (norm_nonneg _) (hI₃_bdd x₃ ϖ) 2))
            (integrable_const _) (fun x₃ ↦ pow_le_pow_left₀ (norm_nonneg _) (hI₃_bdd x₃ ϖ) 2)
      _ = volume.real D * (C₁ * M ^ 2 * C_hg1 ^ 2) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
  have hint_sq_le : ∫ ϖ, ‖R₃ ϖ‖ ^ 2 ∂P ≤
      (K₃ * (w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) * ε ^ (3 / p')) ^ 2 := by
    have h_inner_int : Integrable (fun ϖ ↦ ∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2) P :=
      hI₃_sq_int.integral_prod_right
    have h_fub : (∫ ϖ, (∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2) ∂P) =
        ∫ x₃ in D, ∫ ϖ, ‖I₃ x₃ ϖ‖ ^ 2 ∂P :=
      (integral_prod_symm _ hI₃_sq_int).symm.trans (integral_prod _ hI₃_sq_int)
    have hx₃_le : ∀ x₃ ∈ D, (∫ ϖ, ‖I₃ x₃ ϖ‖ ^ 2 ∂P) ≤
        24 * M ^ 4 * C₁ ^ 2 * volume.real D * C_hg2 *
          lpNorm (fun z : E3 ↦ hg3 0 0 z) (ENNReal.ofReal p) (volume.restrict (D - D)) ^ 2 *
          lpNorm (fun z : E3 ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') volume ^ 2 *
          ε ^ (2 * (3 : ℝ) / p') := fun x₃ _ ↦ by
      have hmix_est := integral_sq_double_integral_mul_bdd_le hD_meas hD_bdd hpp' hC₁
        (measurable_hg3_left k xr).aestronglyMeasurable
        (fun x hx ↦ by
          rw [HelmholtzPDE.helmholtzGreen3D_comm]
          exact HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist k hdist_r (hxr x hx))
        hK_lp (memLp_hg3_right_L2 hD_bdd k x₃) hq_joint hq_mean hn_bdd hφ_nn hφ_anti hq_mix
        hφ_lp' hε
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hK_lpNorm] at hmix_est
      refine hmix_est.trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC_hg2 k x₃)
          (by positivity)) (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg hε.le _)
    calc ∫ ϖ, ‖R₃ ϖ‖ ^ 2 ∂P
        ≤ ∫ ϖ, w ^ 12 * M ^ 2 * C_stab ^ 2 * (∫ x in D, ‖ui x‖ ^ 2) *
            (∫ x₃ in D, ‖I₃ x₃ ϖ‖ ^ 2) ∂P :=
          integral_mono_ae hR₃_sq_int (h_inner_int.const_mul _) hR₃_ae_le
      _ = w ^ 12 * M ^ 2 * C_stab ^ 2 * (∫ x in D, ‖ui x‖ ^ 2) *
            ∫ x₃ in D, ∫ ϖ, ‖I₃ x₃ ϖ‖ ^ 2 ∂P := by
          rw [integral_const_mul, h_fub]
      _ ≤ w ^ 12 * M ^ 2 * C_stab ^ 2 * (∫ x in D, ‖ui x‖ ^ 2) *
            (volume.real D * (24 * M ^ 4 * C₁ ^ 2 * volume.real D * C_hg2 *
              lpNorm (fun z : E3 ↦ hg3 0 0 z) (ENNReal.ofReal p) (volume.restrict (D - D)) ^ 2 *
              lpNorm (fun z : E3 ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') volume ^ 2 *
              ε ^ (2 * (3 : ℝ) / p'))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hconst_le := setIntegral_mono_on hI₃_sq_int.integral_prod_left
            (integrableOn_const (C := 24 * M ^ 4 * C₁ ^ 2 * volume.real D * C_hg2 *
              lpNorm (fun z : E3 ↦ hg3 0 0 z) (ENNReal.ofReal p) (volume.restrict (D - D)) ^ 2 *
              lpNorm (fun z : E3 ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') volume ^ 2 *
              ε ^ (2 * (3 : ℝ) / p')) (hs := hD_bdd.measure_lt_top.ne))
            hD_meas hx₃_le
          rwa [setIntegral_const, smul_eq_mul] at hconst_le
      _ = (K₃ * (w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) * ε ^ (3 / p')) ^ 2 := by
          have hK₃_sq : K₃ ^ 2 = 24 * M ^ 6 * C₁ ^ 2 * volume.real D ^ 2 * C_hg2 *
              lpNorm (fun z : E3 ↦ hg3 0 0 z) (ENNReal.ofReal p) (volume.restrict (D - D)) ^ 2 *
              lpNorm (fun z : E3 ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') volume ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hui_sq : Real.sqrt (∫ x in D, ‖ui x‖ ^ 2) ^ 2 = ∫ x in D, ‖ui x‖ ^ 2 :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
          have hε_sq : (ε ^ (3 / p')) ^ 2 = ε ^ (2 * (3 : ℝ) / p') := by
            rw [← Real.rpow_natCast (ε ^ (3 / p')) 2, ← Real.rpow_mul hε.le]
            congr 1; push_cast; ring
          rw [mul_pow, mul_pow, mul_pow, mul_pow, hK₃_sq, hui_sq, hε_sq, ← pow_mul]
          ring
  exact eLpNorm_two_le_of_integral_sq_le hR₃_meas hR₃_sq_int (by positivity) hint_sq_le

/-- **3D large-domain homogenization estimate (general incident wave)**: under spatial
$\alpha$-mixing of $n$ with $\sqrt{\varphi(\|\cdot\|/2)} \in L^{p'}(\mathbb{R}^3)$, $p = 2 + \beta
\in (2, 3)$, $p' = (2 + \beta)/(1 + \beta)$, and $L^2(D)$-stability $\lVert u(\varpi)
\rVert_{L^2(D)} \le C_{\mathrm{stab}} \lVert u^i \rVert_{L^2(D)}$, the Born approximation error
at $x_r$ bounded away from $D$ satisfies
$\lVert (u - u^i - \mathcal{U}^s)(x_r) \rVert_{L^2(\Omega)} \le C (\omega^4 \lVert u^i
\rVert_{L^\infty(D)} + \omega^6 C_{\mathrm{stab}} \lVert u^i \rVert_{L^2(D)}) \varepsilon^{3/p'}$
with $C > 0$ independent of $\omega, c^\star, u^i, u, C_{\mathrm{stab}}, x_r, \varepsilon$. -/
theorem prop_homo_large_domain_3D_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ} {nStar M : ℝ} {φ : ℝ → ℝ}
    (hn_joint : Measurable (Function.uncurry n)) (hn_mean : ∀ z, ∫ ϖ, n z ϖ ∂P = nStar)
    (hn_bdd : ∀ z ϖ, |n z ϖ - nStar| ≤ M) (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ)
    (hmix : IsSpatialAlphaMixing n P φ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hφ_lp' : MemLp (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (φ (‖z‖ / 2)))
      (ENNReal.ofReal ((2 + β) / (1 + β))) volume)
    {dist_r : ℝ} (hdist_r : 0 < dist_r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w cStar : ℝ} {ui : EuclideanSpace ℝ (Fin 3) → ℂ} {C_ui : ℝ}, 0 ≤ C_ui →
        (∀ x ∈ D, ‖ui x‖ ≤ C_ui) → MemLp ui 2 (volume.restrict D) →
        ∀ {u : Ω → EuclideanSpace ℝ (Fin 3) → ℂ} {C_stab : ℝ}, 0 ≤ C_stab →
        (∀ ϖ, MemLp (u ϖ) 2 (volume.restrict D)) →
        (∀ᵐ ϖ ∂P, ∫ x in D, ‖u ϖ x‖ ^ 2 ≤ C_stab ^ 2 * ∫ x in D, ‖ui x‖ ^ 2) →
        ∀ {xr : EuclideanSpace ℝ (Fin 3)}, (∀ x ∈ D, dist_r ≤ dist xr x) →
        AEStronglyMeasurable (fun ϖ ↦ u ϖ xr) P →
        ∀ {ε : ℝ}, 0 < ε →
        (∀ᵐ ϖ ∂P, ∀ y, u ϖ y - ui y = ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
          ((rescaledField ε n x ϖ - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u ϖ x) →
        eLpNorm (fun ϖ ↦ u ϖ xr - ui xr -
          firstBornTerm3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar ui xr w) 2 P ≤
          ENNReal.ofReal (C * (w ^ 4 * C_ui + w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) *
            ε ^ (3 / ((2 + β) / (1 + β)))) := by
  classical
  have _ : Nonempty Ω := Measure.nonempty_of_neZero P
  have hM : 0 ≤ M := (abs_nonneg _).trans (hn_bdd 0 (Classical.arbitrary Ω))
  let p : ℝ := 2 + β
  let p' : ℝ := (2 + β) / (1 + β)
  let C₁ : ℝ := (4 * Real.pi * dist_r)⁻¹
  have hC₁ : 0 ≤ C₁ := by positivity
  obtain ⟨C_hg2, hC_hg2_nn, hC_hg2⟩ := exists_hg3_L2_bound hD_bdd
  obtain ⟨C_hg1, hC_hg1_nn, hC_hg1⟩ :=
    HelmholtzPDE.exists_bound_integral_norm_rpow_helmholtzGreen3D 0 zero_le_one (by norm_num) hD_bdd
  have hC_hg1' : ∀ k (x : E3), ∫ y in D, ‖hg3 k x y‖ ≤ C_hg1 := fun k x ↦ by
    have heq : (fun y : E3 ↦ ‖hg3 k x y‖) = fun y : E3 ↦ ‖hg3 0 x y‖ ^ (1 : ℝ) := by
      ext y
      rw [Real.rpow_one, HelmholtzPDE.norm_helmholtzGreen3D, HelmholtzPDE.norm_helmholtzGreen3D]
    rw [heq]; exact hC_hg1 x
  let C_Kp : ℝ := lpNorm (fun z : E3 ↦ hg3 0 0 z) (ENNReal.ofReal p) (volume.restrict (D - D))
  let C_φ : ℝ := lpNorm (fun z : E3 ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal p') volume
  let K₂ : ℝ := Real.sqrt (24 * M ^ 4 * C₁ ^ 2 * volume.real D ^ 2 * C_Kp ^ 2 * C_φ ^ 2)
  let K₃ : ℝ :=
    Real.sqrt (24 * M ^ 6 * C₁ ^ 2 * volume.real D ^ 2 * C_hg2 * C_Kp ^ 2 * C_φ ^ 2)
  refine ⟨max K₂ K₃ + 1, by positivity, ?_⟩
  intro w cStar ui C_ui hC_ui hui_bdd hui_l2 u C_stab hC_stab hu_l2 hu_stab xr hxr
    hu_xr_meas ε hε hls
  let μD : Measure E3 := volume.restrict D
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_bdd.measure_lt_top.ne
  have hDD_eq : (volume.restrict (D ×ˢ D) : Measure (E3 × E3)) = μD.prod μD := by
    simp only [μD, Measure.prod_restrict, ← Measure.volume_eq_prod]
  let k : ℝ := w / cStar
  let q : E3 → Ω → ℝ := fun x ϖ ↦ n x ϖ - nStar
  have hq_joint : Measurable (Function.uncurry q) := hn_joint.sub measurable_const
  have hq_mean : ∀ z, ∫ ϖ, q z ϖ ∂P = 0 := integrable_sub_mean_bound hn_joint hn_mean hn_bdd
  have hq_mix : IsSpatialAlphaMixing q P φ := isSpatialAlphaMixing_sub_const nStar hmix
  have hpp' : p.HolderConjugate p' := Real.holderConjugate_iff.mpr
    ⟨by linarith, by dsimp only [p, p']; field_simp; ring⟩
  obtain ⟨hK_lp, hK_lpNorm⟩ := memLp_hg3_diff_domain hD_bdd (by positivity : 0 < p)
    (by linarith : p < 3) k
  let S₁ : Ω → ℂ := fun ϖ ↦
    firstBornTerm3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar ui xr w
  let S₂ : Ω → ℂ := fun ϖ ↦
    secondBornTerm3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar ui xr w
  let R₃ : Ω → ℂ := fun ϖ ↦ u ϖ xr - ui xr - S₁ ϖ - S₂ ϖ
  let ui' : E3 → ℂ := hui_l2.aestronglyMeasurable.mk ui
  have hui'_sm : StronglyMeasurable ui' := hui_l2.aestronglyMeasurable.stronglyMeasurable_mk
  have hui'_ae : ui =ᵐ[μD] ui' := hui_l2.aestronglyMeasurable.ae_eq_mk
  have hS₁_meas : AEStronglyMeasurable S₁ P := by
    let F : Ω × E3 → ℂ := fun r ↦ (q (ε⁻¹ • r.2) r.1 : ℂ) * hg3 k xr r.2 * ui' r.2
    have hF_sm : StronglyMeasurable F :=
      ((Complex.continuous_ofReal.measurable.comp (hq_joint.comp
        (((measurable_const_smul ε⁻¹).comp measurable_snd).prodMk
          measurable_fst))).stronglyMeasurable.mul
        ((measurable_hg3_right k xr).comp measurable_snd).stronglyMeasurable).mul
        (hui'_sm.comp_measurable measurable_snd)
    rw [show S₁ = fun ϖ ↦ ((w ^ 2 : ℝ) : ℂ) * ∫ x, F (ϖ, x) ∂μD from funext fun ϖ ↦ by
      simp only [S₁, firstBornTerm3D_apply]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hui'_ae] with x hx
      dsimp only [F, q, k]; rw [rescaledField_apply, hx]]
    exact (hF_sm.integral_prod_right'.const_mul _).aestronglyMeasurable
  have hS₂_meas : AEStronglyMeasurable S₂ P := by
    have hui'_ae2 : (fun z : E3 × E3 ↦ ui z.2) =ᵐ[μD.prod μD] fun z ↦ ui' z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μD) (ν := μD)).ae hui'_ae
    let F : Ω × (E3 × E3) → ℂ := fun r ↦
      (q (ε⁻¹ • r.2.1) r.1 : ℂ) * (q (ε⁻¹ • r.2.2) r.1 : ℂ) *
        hg3 k r.2.1 r.2.2 * hg3 k r.2.1 xr * ui' r.2.2
    have hF_sm : StronglyMeasurable F :=
      ((((Complex.continuous_ofReal.measurable.comp (hq_joint.comp
        (((measurable_const_smul ε⁻¹).comp (measurable_fst.comp measurable_snd)).prodMk
          measurable_fst))).stronglyMeasurable.mul
        (Complex.continuous_ofReal.measurable.comp (hq_joint.comp
          (((measurable_const_smul ε⁻¹).comp (measurable_snd.comp measurable_snd)).prodMk
            measurable_fst))).stronglyMeasurable).mul
        ((measurable_hg3_pair k).comp measurable_snd).stronglyMeasurable).mul
        ((measurable_hg3_left k xr).comp
          (measurable_fst.comp measurable_snd)).stronglyMeasurable).mul
        (hui'_sm.comp_measurable (measurable_snd.comp measurable_snd))
    rw [show S₂ = fun ϖ ↦ ((w ^ 4 : ℝ) : ℂ) * ∫ z, F (ϖ, z) ∂(μD.prod μD) from
        funext fun ϖ ↦ by
      simp only [S₂, secondBornTerm3D_apply, hDD_eq]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hui'_ae2] with z hz
      dsimp only [F, q, k]; rw [rescaledField_apply, rescaledField_apply, hz]]
    exact (hF_sm.integral_prod_right'.const_mul _).aestronglyMeasurable
  have hR₃_meas : AEStronglyMeasurable R₃ P :=
    ((hu_xr_meas.sub aestronglyMeasurable_const).sub hS₁_meas).sub hS₂_meas
  have hS₂_bdd : ∀ ϖ, ‖S₂ ϖ‖ ≤ w ^ 4 * M ^ 2 * C₁ * C_hg1 * (volume.real D * C_ui) := fun ϖ ↦ by
    have hker := integrable_kernel_mul_prod hD_bdd k (hui_l2.integrable one_le_two)
    have hae : ∀ᵐ z ∂(μD.prod μD), z ∈ D ×ˢ D := by
      rw [← hDD_eq]; exact ae_restrict_mem (hD_meas.prod hD_meas)
    have hnorm_le : ∀ᵐ z ∂(μD.prod μD),
        ‖(q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ) *
          hg3 k z.1 z.2 * hg3 k z.1 xr * ui z.2‖ ≤
          M ^ 2 * C₁ * ‖hg3 k z.1 z.2 * ui z.2‖ := by
      filter_upwards [hae] with z hz
      have h1 : ‖(q (ε⁻¹ • z.1) ϖ : ℂ)‖ ≤ M := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hn_bdd _ ϖ
      have h2 : ‖(q (ε⁻¹ • z.2) ϖ : ℂ)‖ ≤ M := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hn_bdd _ ϖ
      have h3 : ‖hg3 k z.1 xr‖ ≤ C₁ := by
        rw [HelmholtzPDE.helmholtzGreen3D_comm]
        exact HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist k hdist_r (hxr z.1 hz.1)
      simp only [norm_mul]
      calc ‖(q (ε⁻¹ • z.1) ϖ : ℂ)‖ * ‖(q (ε⁻¹ • z.2) ϖ : ℂ)‖ *
            ‖hg3 k z.1 z.2‖ * ‖hg3 k z.1 xr‖ * ‖ui z.2‖
          = (‖(q (ε⁻¹ • z.1) ϖ : ℂ)‖ * ‖(q (ε⁻¹ • z.2) ϖ : ℂ)‖ * ‖hg3 k z.1 xr‖) *
              (‖hg3 k z.1 z.2‖ * ‖ui z.2‖) := by ring
        _ ≤ (M * M * C₁) * (‖hg3 k z.1 z.2‖ * ‖ui z.2‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hM) h3 (norm_nonneg _) (by positivity))
              (by positivity)
        _ = M ^ 2 * C₁ * (‖hg3 k z.1 z.2‖ * ‖ui z.2‖) := by ring
    have hker_norm : (∫ z, ‖hg3 k z.1 z.2 * ui z.2‖ ∂(μD.prod μD)) ≤
        C_hg1 * (volume.real D * C_ui) := by
      rw [integral_prod_symm _ hker.norm]
      have hinner : ∀ x₂ : E3, (∫ x₁, ‖hg3 k x₁ x₂ * ui x₂‖ ∂μD) ≤ C_hg1 * ‖ui x₂‖ := fun x₂ ↦ by
        rw [show (fun x₁ : E3 ↦ ‖hg3 k x₁ x₂ * ui x₂‖) = fun x₁ ↦ ‖hg3 k x₂ x₁‖ * ‖ui x₂‖ from
          funext fun _ ↦ by rw [norm_mul, HelmholtzPDE.helmholtzGreen3D_comm], integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hC_hg1' k x₂) (norm_nonneg _)
      have hui_int_le : (∫ x₂ in D, ‖ui x₂‖) ≤ volume.real D * C_ui := by
        have hconst := setIntegral_mono_on (hui_l2.integrable one_le_two).norm
          (integrableOn_const (C := C_ui) (hs := hD_bdd.measure_lt_top.ne)) hD_meas hui_bdd
        rwa [setIntegral_const, smul_eq_mul] at hconst
      calc ∫ x₂, ∫ x₁, ‖hg3 k x₁ x₂ * ui x₂‖ ∂μD ∂μD
          ≤ ∫ x₂, C_hg1 * ‖ui x₂‖ ∂μD :=
            integral_mono hker.norm.integral_prod_right
              ((hui_l2.integrable one_le_two).norm.const_mul C_hg1) hinner
        _ = C_hg1 * ∫ x₂, ‖ui x₂‖ ∂μD := integral_const_mul _ _
        _ ≤ C_hg1 * (volume.real D * C_ui) := mul_le_mul_of_nonneg_left hui_int_le hC_hg1_nn
    dsimp only [S₂]
    rw [secondBornTerm3D_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, hDD_eq,
      abs_of_nonneg (by positivity : 0 ≤ w ^ 4)]
    have hres_q : ∀ x : E3,
        ((rescaledField ε n x ϖ - nStar : ℝ) : ℂ) = (q (ε⁻¹ • x) ϖ : ℂ) := fun x ↦ by
      dsimp only [q]; rw [rescaledField_apply]
    simp_rw [hres_q]
    calc w ^ 4 * ‖∫ z, (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ) *
            hg3 k z.1 z.2 * hg3 k z.1 xr * ui z.2 ∂(μD.prod μD)‖
        ≤ w ^ 4 * ∫ z, ‖(q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ) *
            hg3 k z.1 z.2 * hg3 k z.1 xr * ui z.2‖ ∂(μD.prod μD) :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ w ^ 4 * ∫ z, M ^ 2 * C₁ * ‖hg3 k z.1 z.2 * ui z.2‖ ∂(μD.prod μD) :=
          mul_le_mul_of_nonneg_left
            (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hker.norm.const_mul (M ^ 2 * C₁)) hnorm_le) (by positivity)
      _ = w ^ 4 * (M ^ 2 * C₁ * ∫ z, ‖hg3 k z.1 z.2 * ui z.2‖ ∂(μD.prod μD)) := by
          rw [integral_const_mul]
      _ ≤ w ^ 4 * (M ^ 2 * C₁ * (C_hg1 * (volume.real D * C_ui))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hker_norm (by positivity))
            (by positivity)
      _ = w ^ 4 * M ^ 2 * C₁ * C_hg1 * (volume.real D * C_ui) := by ring
  have hS₂_sq_int : Integrable (fun ϖ ↦ ‖S₂ ϖ‖ ^ 2) P :=
    (integrable_const ((w ^ 4 * M ^ 2 * C₁ * C_hg1 * (volume.real D * C_ui)) ^ 2)).mono'
      (hS₂_meas.norm.pow 2) (Filter.Eventually.of_forall fun ϖ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS₂_bdd ϖ) 2)
  have hS₂_eLp : eLpNorm S₂ 2 P ≤ ENNReal.ofReal (K₂ * (w ^ 4 * C_ui) * ε ^ (3 / p')) := by
    have hmix_est := integral_sq_double_integral_mul_bdd_le hD_meas hD_bdd hpp' hC₁
      (measurable_hg3_left k xr).aestronglyMeasurable
      (fun x hx ↦ by
        rw [HelmholtzPDE.helmholtzGreen3D_comm]
        exact HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist k hdist_r (hxr x hx))
      hK_lp hui_l2 hq_joint hq_mean hn_bdd hφ_nn hφ_anti hq_mix hφ_lp' hε
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hK_lpNorm] at hmix_est
    have hui_l2_le : ∫ x in D, ‖ui x‖ ^ 2 ≤ volume.real D * C_ui ^ 2 := by
      have hconst := setIntegral_mono_on
        ((memLp_two_iff_integrable_sq_norm hui_l2.aestronglyMeasurable).mp hui_l2)
        (integrableOn_const (C := C_ui ^ 2) (hs := hD_bdd.measure_lt_top.ne)) hD_meas
        fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hui_bdd x hx) 2
      rwa [setIntegral_const, smul_eq_mul] at hconst
    have hS₂_eq : ∀ ϖ, ‖S₂ ϖ‖ ^ 2 = w ^ 8 * ‖∫ z in D ×ˢ D,
        hg3 k z.1 xr * hg3 k (z.1 - z.2) 0 * ui z.2 *
          (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ)‖ ^ 2 := fun ϖ ↦ by
      have hint_eq : (∫ z in D ×ˢ D, ((rescaledField ε n z.1 ϖ - nStar : ℝ) : ℂ) *
            ((rescaledField ε n z.2 ϖ - nStar : ℝ) : ℂ) *
            hg3 k z.1 z.2 * hg3 k z.1 xr * ui z.2) =
          ∫ z in D ×ˢ D, hg3 k z.1 xr * hg3 k (z.1 - z.2) 0 * ui z.2 *
            (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          dsimp only [q]
          rw [rescaledField_apply, rescaledField_apply, ← hg3_eq_sub_zero k z.1 z.2]; ring)
      rw [show S₂ ϖ = ((w ^ 4 : ℝ) : ℂ) * ∫ z in D ×ˢ D, hg3 k z.1 xr * hg3 k (z.1 - z.2) 0 *
          ui z.2 * (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ) from by
        dsimp only [S₂]; rw [secondBornTerm3D_apply, hint_eq],
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul]
    have hsq_le : ∫ ϖ, ‖S₂ ϖ‖ ^ 2 ∂P ≤ (K₂ * (w ^ 4 * C_ui) * ε ^ (3 / p')) ^ 2 := by
      simp_rw [hS₂_eq, integral_const_mul]
      calc w ^ 8 * ∫ ϖ, ‖∫ z in D ×ˢ D, hg3 k z.1 xr * hg3 k (z.1 - z.2) 0 * ui z.2 *
              (q (ε⁻¹ • z.1) ϖ : ℂ) * (q (ε⁻¹ • z.2) ϖ : ℂ)‖ ^ 2 ∂P
          ≤ w ^ 8 * (24 * M ^ 4 * C₁ ^ 2 * volume.real D * (∫ x in D, ‖ui x‖ ^ 2) *
              C_Kp ^ 2 * C_φ ^ 2 * ε ^ (2 * (3 : ℝ) / p')) :=
            mul_le_mul_of_nonneg_left hmix_est (by positivity)
        _ ≤ w ^ 8 * (24 * M ^ 4 * C₁ ^ 2 * volume.real D * (volume.real D * C_ui ^ 2) *
              C_Kp ^ 2 * C_φ ^ 2 * ε ^ (2 * (3 : ℝ) / p')) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hui_l2_le (by positivity))
                (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg hε.le _)) (by positivity)
        _ = (K₂ * (w ^ 4 * C_ui) * ε ^ (3 / p')) ^ 2 := by
            have hK₂_sq : K₂ ^ 2 =
                24 * M ^ 4 * C₁ ^ 2 * volume.real D ^ 2 * C_Kp ^ 2 * C_φ ^ 2 :=
              Real.sq_sqrt (by positivity)
            have hε_sq : (ε ^ (3 / p')) ^ 2 = ε ^ (2 * (3 : ℝ) / p') := by
              rw [← Real.rpow_natCast (ε ^ (3 / p')) 2, ← Real.rpow_mul hε.le]
              congr 1; push_cast; ring
            rw [mul_pow, mul_pow, mul_pow, hK₂_sq, hε_sq, ← pow_mul]
            ring
    exact eLpNorm_two_le_of_integral_sq_le hS₂_meas hS₂_sq_int (by positivity) hsq_le
  have hR₃_ae : ∀ᵐ ϖ ∂P, R₃ ϖ =
      thirdBornRemainder3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar (u ϖ) xr w := by
    filter_upwards [hls] with ϖ hϖ
    have hres_eq : (fun x ↦ rescaledField ε n x ϖ) = fun x ↦ n (ε⁻¹ • x) ϖ :=
      funext fun x ↦ rescaledField_apply ε n x ϖ
    have hres_meas : AEStronglyMeasurable (fun x ↦ rescaledField ε n x ϖ) μD := by
      rw [hres_eq]
      exact (hn_joint.comp
        ((measurable_const_smul ε⁻¹).prodMk measurable_const)).aestronglyMeasurable
    have hborn := born_series_decomposition_3D hD_meas hD_bdd
      (notMem_closure_of_forall_dist hdist_r hxr) hres_meas
      (fun x _ ↦ by rw [rescaledField_apply]; exact hn_bdd _ ϖ)
      (hui_l2.integrable one_le_two) ((hu_l2 ϖ).integrable one_le_two) hϖ
    dsimp only [R₃, S₁, S₂]
    rw [hborn]; ring
  have hR₃_eLp : eLpNorm R₃ 2 P ≤
      ENNReal.ofReal (K₃ * (w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) *
        ε ^ (3 / p')) :=
    thirdBornRemainder3D_eLpNorm_le hD_meas hD_bdd hn_joint hn_mean hn_bdd
      hφ_nn hφ_anti hmix hβ0 hβ1 hφ_lp' hC_hg2 hC_hg1' hC_hg1_nn hC_stab hu_l2 hu_stab hdist_r hxr
      hε hR₃_meas hR₃_ae
  have hsplit_eq : (fun ϖ ↦ u ϖ xr - ui xr - S₁ ϖ) = S₂ + R₃ := funext fun ϖ ↦ by
    simp only [Pi.add_apply, R₃]; ring
  rw [hsplit_eq]
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add hS₂_eLp hR₃_eLp).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : K₂ * (w ^ 4 * C_ui) ≤ (max K₂ K₃ + 1) * (w ^ 4 * C_ui) :=
    mul_le_mul_of_nonneg_right ((le_max_left K₂ K₃).trans (by linarith)) (by positivity)
  have h2 : K₃ * (w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) ≤
      (max K₂ K₃ + 1) * (w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_right ((le_max_right K₂ K₃).trans (by linarith)) (by positivity)
  have hε_nn : 0 ≤ ε ^ (3 / p') := Real.rpow_nonneg hε.le _
  change K₂ * (w ^ 4 * C_ui) * ε ^ (3 / p') +
      K₃ * (w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) * ε ^ (3 / p') ≤
    (max K₂ K₃ + 1) * (w ^ 4 * C_ui + w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) *
      ε ^ (3 / p')
  nlinarith [mul_le_mul_of_nonneg_right h1 hε_nn, mul_le_mul_of_nonneg_right h2 hε_nn]

/-- **3D large-domain homogenization estimate (`prop:homolargedomain`, `eq:homogN`)**: for a
point-source incident wave $u^i(x) = \Gamma^{\omega/c^\star}(x, x_e)$ emitted at $x_e$ bounded
away from $D$ and observed at $x_r$ bounded away from $D$,
$\lVert (u - u^i - \mathcal{U}^s)(x_e, x_r, \omega) \rVert_{L^2(\Omega)} \le
C (\omega^4 + \omega^6 C_{\mathrm{stab}}) \varepsilon^{3 / p'}$
with $p' = (2 + \beta)/(1 + \beta)$ and $C > 0$ independent of $\omega, c^\star, x_e, x_r, u,
C_{\mathrm{stab}}, \varepsilon$. -/
theorem prop_homo_large_domain_3D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ} {nStar M : ℝ} {φ : ℝ → ℝ}
    (hn_joint : Measurable (Function.uncurry n)) (hn_mean : ∀ z, ∫ ϖ, n z ϖ ∂P = nStar)
    (hn_bdd : ∀ z ϖ, |n z ϖ - nStar| ≤ M) (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ)
    (hmix : IsSpatialAlphaMixing n P φ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hφ_lp' : MemLp (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (φ (‖z‖ / 2)))
      (ENNReal.ofReal ((2 + β) / (1 + β))) volume)
    {dist_e dist_r : ℝ} (hdist_e : 0 < dist_e) (hdist_r : 0 < dist_r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w cStar : ℝ} {xe xr : EuclideanSpace ℝ (Fin 3)},
        (∀ x ∈ D, dist_e ≤ dist xe x) → (∀ x ∈ D, dist_r ≤ dist xr x) →
        ∀ {u : Ω → EuclideanSpace ℝ (Fin 3) → ℂ} {C_stab : ℝ}, 0 ≤ C_stab →
        (∀ ϖ, MemLp (u ϖ) 2 (volume.restrict D)) →
        (∀ᵐ ϖ ∂P, ∫ x in D, ‖u ϖ x‖ ^ 2 ≤ C_stab ^ 2 *
          ∫ x in D, ‖hg3 (w / cStar) x xe‖ ^ 2) →
        AEStronglyMeasurable (fun ϖ ↦ u ϖ xr) P →
        ∀ {ε : ℝ}, 0 < ε →
        (∀ᵐ ϖ ∂P, ∀ y, u ϖ y - hg3 (w / cStar) y xe = ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
          ((rescaledField ε n x ϖ - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u ϖ x) →
        eLpNorm (fun ϖ ↦ u ϖ xr - hg3 (w / cStar) xr xe -
          bornScatteredField3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar xe xr w) 2 P ≤
          ENNReal.ofReal (C * (w ^ 4 + w ^ 6 * C_stab) * ε ^ (3 / ((2 + β) / (1 + β)))) := by
  obtain ⟨C_gen, hC_gen, hgen⟩ := prop_homo_large_domain_3D_general hD_meas hD_bdd hn_joint
    hn_mean hn_bdd hφ_nn hφ_anti hmix hβ0 hβ1 hφ_lp' hdist_r
  obtain ⟨C_hg2, hC_hg2_nn, hC_hg2⟩ := exists_hg3_L2_bound hD_bdd
  let C_ui : ℝ := (4 * Real.pi * dist_e)⁻¹
  have hC_ui : 0 ≤ C_ui := by positivity
  refine ⟨C_gen * max C_ui (Real.sqrt C_hg2) + 1, by positivity, ?_⟩
  intro w cStar xe xr hxe hxr u C_stab hC_stab hu_l2 hu_stab hu_xr_meas ε hε hls
  let ui : E3 → ℂ := fun x ↦ hg3 (w / cStar) x xe
  have hui_bdd : ∀ x ∈ D, ‖ui x‖ ≤ C_ui := fun x hx ↦ by
    dsimp only [ui]
    rw [HelmholtzPDE.helmholtzGreen3D_comm]
    exact HelmholtzPDE.norm_helmholtzGreen3D_le_of_dist (w / cStar) hdist_e (hxe x hx)
  have hui_l2 : MemLp ui 2 (volume.restrict D) :=
    MemLp.ae_eq (.of_forall fun x ↦ HelmholtzPDE.helmholtzGreen3D_comm (w / cStar) xe x)
      (memLp_hg3_right_L2 hD_bdd (w / cStar) xe)
  have hest := hgen hC_ui hui_bdd hui_l2 hC_stab hu_l2 hu_stab hxr hu_xr_meas hε hls
  have hborn_eq : (fun ϖ ↦ u ϖ xr - hg3 (w / cStar) xr xe -
        bornScatteredField3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar xe xr w) =
      fun ϖ ↦ u ϖ xr - ui xr -
        firstBornTerm3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar ui xr w := by
    ext ϖ; dsimp only [ui]; rw [firstBornTerm3D_helmholtzGreen3D]
  rw [hborn_eq]
  refine hest.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsqrt_le : Real.sqrt (∫ x in D, ‖ui x‖ ^ 2) ≤ Real.sqrt C_hg2 := by
    refine Real.sqrt_le_sqrt ?_
    have h_eq : ∫ x in D, ‖ui x‖ ^ 2 = ∫ y in D, ‖hg3 (w / cStar) xe y‖ ^ 2 :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [ui]; rw [HelmholtzPDE.helmholtzGreen3D_comm])
    rw [h_eq]
    exact hC_hg2 (w / cStar) xe
  have hterm : C_gen * (w ^ 4 * C_ui + w ^ 6 * C_stab * Real.sqrt (∫ x in D, ‖ui x‖ ^ 2)) ≤
      (C_gen * max C_ui (Real.sqrt C_hg2) + 1) * (w ^ 4 + w ^ 6 * C_stab) := by
    have h1 : C_ui ≤ max C_ui (Real.sqrt C_hg2) := le_max_left _ _
    have h2 : Real.sqrt (∫ x in D, ‖ui x‖ ^ 2) ≤ max C_ui (Real.sqrt C_hg2) :=
      hsqrt_le.trans (le_max_right _ _)
    have hw4 : 0 ≤ w ^ 4 := by positivity
    have hw6 : 0 ≤ w ^ 6 * C_stab := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hw4, mul_le_mul_of_nonneg_left h2 hw6]
  exact mul_le_mul_of_nonneg_right hterm
    (Real.rpow_nonneg hε.le (3 / ((2 + β) / (1 + β))))

/-- **3D large-domain homogenization estimate under radial moment decay (`eq:Decaying`)**:
combines `prop_homo_large_domain_3D` with `memLp_sqrt_half_of_rpow_moment` when $\varphi \le \Phi$
and $\int_{\mathbb{R}^3} \Phi(\|x\|) \|x\|^q\,\mathrm{d}x < \infty$ for some $q > 3$. -/
theorem prop_homo_large_domain_3D_of_rpow_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D)
    {n : EuclideanSpace ℝ (Fin 3) → Ω → ℝ} {nStar M : ℝ} {φ Φ : ℝ → ℝ}
    (hn_joint : Measurable (Function.uncurry n)) (hn_mean : ∀ z, ∫ ϖ, n z ϖ ∂P = nStar)
    (hn_bdd : ∀ z ϖ, |n z ϖ - nStar| ≤ M) (hφ_nn : ∀ r, 0 ≤ φ r) (hφ_anti : Antitone φ)
    (hmix : IsSpatialAlphaMixing n P φ) {q : ℝ} (hq : 3 < q)
    (hΦ_nn : ∀ r ≥ 0, 0 ≤ Φ r) (hΦ_anti : AntitoneOn Φ (Ici 0))
    (hmom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Φ ‖x‖ * ‖x‖ ^ q) volume)
    (hφ_le : ∀ r ≥ 0, φ r ≤ Φ r) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {dist_e dist_r : ℝ} (hdist_e : 0 < dist_e) (hdist_r : 0 < dist_r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w cStar : ℝ} {xe xr : EuclideanSpace ℝ (Fin 3)},
        (∀ x ∈ D, dist_e ≤ dist xe x) → (∀ x ∈ D, dist_r ≤ dist xr x) →
        ∀ {u : Ω → EuclideanSpace ℝ (Fin 3) → ℂ} {C_stab : ℝ}, 0 ≤ C_stab →
        (∀ ϖ, MemLp (u ϖ) 2 (volume.restrict D)) →
        (∀ᵐ ϖ ∂P, ∫ x in D, ‖u ϖ x‖ ^ 2 ≤ C_stab ^ 2 *
          ∫ x in D, ‖hg3 (w / cStar) x xe‖ ^ 2) →
        AEStronglyMeasurable (fun ϖ ↦ u ϖ xr) P →
        ∀ {ε : ℝ}, 0 < ε →
        (∀ᵐ ϖ ∂P, ∀ y, u ϖ y - hg3 (w / cStar) y xe = ((w ^ 2 : ℝ) : ℂ) * ∫ x in D,
          ((rescaledField ε n x ϖ - nStar : ℝ) : ℂ) * hg3 (w / cStar) y x * u ϖ x) →
        eLpNorm (fun ϖ ↦ u ϖ xr - hg3 (w / cStar) xr xe -
          bornScatteredField3D D cStar (fun x ↦ rescaledField ε n x ϖ) nStar xe xr w) 2 P ≤
          ENNReal.ofReal (C * (w ^ 4 + w ^ 6 * C_stab) * ε ^ (3 / ((2 + β) / (1 + β)))) := by
  have hp'_ge1 : 1 ≤ ENNReal.ofReal ((2 + β) / (1 + β)) :=
    ENNReal.one_le_ofReal.mpr ((one_le_div (by positivity)).mpr (by linarith))
  obtain ⟨C, hC, hmain⟩ := prop_homo_large_domain_3D hD_meas hD_bdd hn_joint hn_mean hn_bdd
    hφ_nn hφ_anti hmix hβ0 hβ1 (memLp_sqrt_half_of_rpow_moment (by norm_num)
      (by exact_mod_cast hq) hΦ_nn hΦ_anti hmom hφ_anti hφ_le hp'_ge1) hdist_e hdist_r
  refine ⟨C, hC, ?_⟩
  intro w cStar xe xr hxe hxr u C_stab hC_stab hu_l2 hu_stab hu_xr_meas ε hε hls
  exact hmain hxe hxr hC_stab hu_l2 hu_stab hu_xr_meas hε hls

end LargeDomainHomogenization

end Papers.arxiv_2505_07566
