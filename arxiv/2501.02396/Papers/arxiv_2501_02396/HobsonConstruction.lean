module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.Defs
public import Papers.arxiv_2501_02396.HobsonGirsanov
public import PaperLib.Probability.BrownianMotion.Planar.Correlated
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import TauCeti.Probability.BrownianMotion.Filtered
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Papers.arxiv_2501_02396.SpacetimeIto
import PaperLib.Probability.StochasticCalculus.Girsanov
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# The Hobson Construction and Solution of the Hobson PDE (Sections 5–6)

This module formalizes the Hobson equation `(5.3)`, Proposition 5.1, and Proposition 6.1 from
Sections 5 and 6 of Yuri Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure
in the exponential Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`),
building on the two-factor Girsanov machinery in `Papers.«arxiv-2501.02396».HobsonGirsanov`:

1. **Hobson equation `(5.3)` and Proposition 5.1 (`SatisfiesHobsonEquation`,
   `hobson_relativeEntropy_eq`, `hobson_isEntropyMinimalEMM`)**:
   for locally Brownian-integrable $(H, \xi, \lambda)$ solving
   $\frac{1}{2}\lambda^2 \bullet \Lambda_T - H \bullet B^\lambda_T - \xi \bullet \tilde{B}_T -
   \frac{1}{2}\xi^2 \bullet \Lambda_T = J$, $D_{\mathrm{KL}}(Q^\xi \| P) = \mathrm{ofReal}(J)$
   and $I(Q^\xi, P) = J$ hold when $(H - \lambda) \bullet B^\lambda_T$ has zero $Q^\xi$-expectation,
   and $Q^\xi$ is the entropy-minimal equivalent martingale measure whenever
   $Q^\xi \in \mathcal{M}^e$
   and $(H - \lambda) \bullet B^\lambda_T$ has zero $Q$-expectation under every finite-entropy
   equivalent martingale measure $Q \in \mathcal{M}^e$.
2. **Terminal value PDE `(6.1)`, algebraic reduction `(6.2)`, and Proposition 6.1
   (`IsHobsonPDESolution`, `hobson_algebraic_identity`, `hobsonPDE_yields_hobsonEquation`)**:
   a $C^{1,2}$ solution $f$ of the Hobson terminal value PDE on $[0, T]$ produces controls
   $H_t = \rho \beta(t, Y_t) f'(t, Y_t)$, $\xi_t = \bar{\rho} \beta(t, Y_t) f'(t, Y_t)$,
   $J = f(0, Y_0)$ solving the Hobson equation `(5.3)`.

## Main declarations

* `Papers.«arxiv-2501.02396».SatisfiesHobsonEquation`
* `Papers.«arxiv-2501.02396».hobson_relativeEntropy_eq`
* `Papers.«arxiv-2501.02396».hobson_isEntropyMinimalEMM`
* `Papers.«arxiv-2501.02396».IsHobsonPDESolution`
* `Papers.«arxiv-2501.02396».hobson_algebraic_identity`
* `Papers.«arxiv-2501.02396».hobsonPDE_yields_hobsonEquation`

## Source correspondence

* Section 5 (`Sonin_03.01.2025.tex`, lines 393–413, `\label{Hequation}`, `\label{EMM}`):
  `SatisfiesHobsonEquation`, `hobson_relativeEntropy_eq`, `hobson_isEntropyMinimalEMM`.
* Section 6 (`Sonin_03.01.2025.tex`, lines 414–444, `\label{PDE}`, `\label{Hobson1}`):
  `IsHobsonPDESolution`, `hobson_algebraic_identity`, `hobsonPDE_yields_hobsonEquation`.

## Formalization Notes

* In Section 6 (`Sonin_03.01.2025.tex`, line 427), the proposition statement swaps $\rho$ and
  $\bar{\rho}$ in the formulas for $\xi_t$ and $H_t$; line 435 of the proof states the correct
  formulas $H_t = \rho_t \theta_t$ and $\xi_t = \bar{\rho}_t \theta_t$, which are formalized here.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Hobson Equation `(5.3)` and Proposition 5.1 (Section 5) -/

/-- The **Hobson equation** `(5.3)` (`\label{Hequation}`, `Sonin_03.01.2025.tex:393`):
$$\frac{1}{2}\lambda^2 \bullet \Lambda_T - H \bullet B^\lambda_T - \xi \bullet \tilde{B}_T -
  \frac{1}{2}\xi^2 \bullet \Lambda_T = J \quad P\text{-a.s.},$$
where $H \bullet B^\lambda_T = H \bullet B_T + \int_0^T H_s \lambda_s\,ds$ is formulated via
`localItoIntegral` for general locally Brownian-integrable integrands. -/
@[expose] def SatisfiesHobsonEquation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (J : ℝ) : Prop :=
  ∀ᵐ ω ∂P,
    (1 / 2) * itoQuadVar lam T ω -
      (hB.localItoIntegral H T ω + ∫ s in Ioc 0 T, H s ω * lam s ω ∂nnvolume) -
      hBtilde.localItoIntegral xi T ω -
      (1 / 2) * itoQuadVar xi T ω = J

/-- Definitional unfolding of `SatisfiesHobsonEquation`. -/
theorem SatisfiesHobsonEquation_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (lam xi H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (J : ℝ) :
    SatisfiesHobsonEquation hB hBtilde lam xi H T J ↔
      ∀ᵐ ω ∂P,
        (1 / 2) * itoQuadVar lam T ω -
          (hB.localItoIntegral H T ω + ∫ s in Ioc 0 T, H s ω * lam s ω ∂nnvolume) -
          hBtilde.localItoIntegral xi T ω -
          (1 / 2) * itoQuadVar xi T ω = J := Iff.rfl

private lemma integrable_of_integral_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : ∫ ω, f ω ∂P = 1) : Integrable f P := by
  by_contra hni; rw [integral_undef hni] at hf; norm_num at hf

private lemma log_hobsonDensity_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hcBtilde : ∀ᵐ ω ∂P, Continuous (fun t ↦ B_tilde t ω))
    {lam xi H : ℝ≥0 → Ω → ℝ}
    (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi)
    (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} {J : ℝ}
    (hHobson : SatisfiesHobsonEquation hB hBtilde lam xi H T J) :
    (fun ω ↦ Real.log (hobsonDensity hB hBtilde lam xi T ω)) =ᵐ[P]
      fun ω ↦ J + (hB.localItoIntegral (H - lam) T ω +
        ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h1 := (hB.localItoIntegral_neg_indist hcB hlam).ae_eq_eval T
  have h2 := (hBtilde.localItoIntegral_neg_indist hcBtilde hxi).ae_eq_eval T
  have h3 := (hB.localItoIntegral_sub_indist hcB hH hlam).ae_eq_eval T
  have hHlam := hH.ae_integrableOn_mul hlam
  have hlam2 := hlam.ae_integrableOn_sq
  filter_upwards [hHobson, h1, h2, h3, hHlam, hlam2] with
    ω hHob h1ω h2ω h3ω hHlω hl2ω
  have hqv_lam : itoQuadVar (-lam) T ω = itoQuadVar lam T ω := by simp [itoQuadVar_apply]
  have hqv_xi : itoQuadVar (-xi) T ω = itoQuadVar xi T ω := by simp [itoQuadVar_apply]
  have hlog : Real.log (hobsonDensity hB hBtilde lam xi T ω) =
      hB.localItoIntegral (-lam) T ω - (1 / 2) * itoQuadVar (-lam) T ω +
        (hBtilde.localItoIntegral (-xi) T ω - (1 / 2) * itoQuadVar (-xi) T ω) := by
    rw [hobsonDensity_apply, hB.stochasticExp_apply, hBtilde.stochasticExp_apply,
      ← Real.exp_add, Real.log_exp]
  have hint_sub : ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume =
      (∫ s in Ioc 0 T, H s ω * lam s ω ∂nnvolume) - itoQuadVar lam T ω := by
    have heq : (fun s ↦ (H s ω - lam s ω) * lam s ω) =
        fun s ↦ H s ω * lam s ω - (lam s ω) ^ 2 := by ext s; ring
    rw [heq, integral_sub (hHlω T) (hl2ω T), itoQuadVar_apply]
  simp only [Pi.neg_apply, Pi.sub_apply] at h1ω h2ω h3ω
  rw [hlog, h1ω, h2ω, h3ω, hqv_lam, hqv_xi, hint_sub]
  linarith

private lemma llr_hobsonMeasure_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    {lam xi : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hZ_aem : AEMeasurable (hobsonDensity hB hBtilde lam xi T) P) :
    MeasureTheory.llr (hobsonMeasure P hB hBtilde lam xi T) P =ᵐ[P]
      fun ω ↦ Real.log (hobsonDensity hB hBtilde lam xi T ω) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦ Real.log (hobsonDensity hB hBtilde lam xi T ω)
  have hf_aem : AEMeasurable f P := Real.measurable_log.comp_aemeasurable hZ_aem
  have hQ_eq : hobsonMeasure P hB hBtilde lam xi T =
      P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (f ω))) := by
    rw [hobsonMeasure_def, girsanovMeasure_def]
    congr 1 with ω; rw [Real.exp_log (hobsonDensity_pos hB hBtilde lam xi T ω)]
  rw [hQ_eq]; exact TauCeti.llr_withDensity_exp hf_aem

/-- **Proposition 5.1(a)** (`Sonin_03.01.2025.tex`, lines 396 & 403–409):
if $Q^\xi = Z^\xi_T P$ is a probability measure ($\mathbb{E}[Z^\xi_T] = 1$), $(H, \xi, J)$ solves
the Hobson equation `(5.3)`, and $(H - \lambda) \bullet B^\lambda_T$ has zero $Q^\xi$-expectation,
then the relative entropy equals $J$: $D_{\mathrm{KL}}(Q^\xi \| P) = \mathrm{ENNReal.ofReal}(J)$
and $I(Q^\xi, P) = J$. -/
theorem hobson_relativeEntropy_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hcBtilde : ∀ᵐ ω ∂P, Continuous (fun t ↦ B_tilde t ω))
    {lam xi H : ℝ≥0 → Ω → ℝ}
    (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi)
    (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} {J : ℝ}
    (hZ_one : ∫ ω, hobsonDensity hB hBtilde lam xi T ω ∂P = 1)
    (hHobson : SatisfiesHobsonEquation hB hBtilde lam xi H T J)
    (hη_int : Integrable (fun ω ↦ hB.localItoIntegral (H - lam) T ω +
      ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume)
      (hobsonMeasure P hB hBtilde lam xi T))
    (hη_zero : ∫ ω, (hB.localItoIntegral (H - lam) T ω +
      ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume)
      ∂(hobsonMeasure P hB hBtilde lam xi T) = 0) :
    InformationTheory.klDiv (hobsonMeasure P hB hBtilde lam xi T) P = ENNReal.ofReal J ∧
      relativeEntropy (hobsonMeasure P hB hBtilde lam xi T) P = J := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Q := hobsonMeasure P hB hBtilde lam xi T
  have hZ_int : Integrable (hobsonDensity hB hBtilde lam xi T) P :=
    integrable_of_integral_eq_one hZ_one
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_hobsonMeasure hB hBtilde hZ_one
  have hQP : Q ≪ P := hobsonMeasure_absolutelyContinuous P hB hBtilde lam xi T
  have hllr_Q : MeasureTheory.llr Q P =ᵐ[Q]
      fun ω ↦ J + (hB.localItoIntegral (H - lam) T ω +
        ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume) :=
    hQP.ae_eq ((llr_hobsonMeasure_ae_eq hB hBtilde
      hZ_int.aestronglyMeasurable.aemeasurable).trans
      (log_hobsonDensity_ae_eq hB hBtilde hcB hcBtilde hlam hxi hH hHobson))
  have hllr_int : Integrable (MeasureTheory.llr Q P) Q :=
    ((integrable_const J).add hη_int).congr hllr_Q.symm
  have hllr_val : ∫ ω, MeasureTheory.llr Q P ω ∂Q = J := by
    rw [integral_congr_ae hllr_Q, integral_add (integrable_const J) hη_int,
      integral_const, hη_zero, add_zero]; simp
  have hnonneg : 0 ≤ J := by
    have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hQP hllr_int
    rw [hllr_val] at h; simpa using h
  have hkl : InformationTheory.klDiv Q P = ENNReal.ofReal J := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hQP hllr_int, hllr_val]; simp
  exact ⟨hkl, by rw [relativeEntropy_def, hkl, ENNReal.toReal_ofReal hnonneg]⟩

/-- **Proposition 5.1(b)** (`Sonin_03.01.2025.tex`, lines 398–402 & 411–412):
if, in addition to Proposition 5.1(a), $Q^\xi \in \mathcal{M}^e$ is an equivalent martingale
measure and $(H - \lambda) \bullet B^\lambda_T$ has zero $Q$-expectation under every
finite-entropy equivalent martingale measure $Q \in \mathcal{M}^e$, then $Q^\xi$ is the
entropy-minimal equivalent martingale measure (`IsEntropyMinimalEMM`) with relative entropy $J$. -/
theorem hobson_isEntropyMinimalEMM {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hBtilde : IsFilteredPreBrownianReal ℱ B_tilde P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hcBtilde : ∀ᵐ ω ∂P, Continuous (fun t ↦ B_tilde t ω))
    {lam xi H : ℝ≥0 → Ω → ℝ}
    (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hxi : LocallyBrownianIntegrable ℱ P xi)
    (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} {𝒳 : Set (ℝ≥0 → Ω → ℝ)} {J : ℝ}
    (hZ_one : ∫ ω, hobsonDensity hB hBtilde lam xi T ω ∂P = 1)
    (hHobson : SatisfiesHobsonEquation hB hBtilde lam xi H T J)
    (hη_int : Integrable (fun ω ↦ hB.localItoIntegral (H - lam) T ω +
      ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume)
      (hobsonMeasure P hB hBtilde lam xi T))
    (hη_zero : ∫ ω, (hB.localItoIntegral (H - lam) T ω +
      ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume)
      ∂(hobsonMeasure P hB hBtilde lam xi T) = 0)
    (hQ_emm : IsEquivMartingaleMeasure ℱ P T 𝒳 (hobsonMeasure P hB hBtilde lam xi T))
    (hOrth : ∀ Q, IsEquivMartingaleMeasure ℱ P T 𝒳 Q →
      InformationTheory.klDiv Q P ≠ ⊤ →
      Integrable (fun ω ↦ hB.localItoIntegral (H - lam) T ω +
        ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume) Q ∧
      ∫ ω, (hB.localItoIntegral (H - lam) T ω +
        ∫ s in Ioc 0 T, (H s ω - lam s ω) * lam s ω ∂nnvolume) ∂Q = 0) :
    IsEntropyMinimalEMM ℱ P T 𝒳 (hobsonMeasure P hB hBtilde lam xi T) ∧
      InformationTheory.klDiv (hobsonMeasure P hB hBtilde lam xi T) P = ENNReal.ofReal J ∧
      relativeEntropy (hobsonMeasure P hB hBtilde lam xi T) P = J := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Q₀ := hobsonMeasure P hB hBtilde lam xi T
  have hQ₀_prob : IsProbabilityMeasure Q₀ := hQ_emm.1.1
  have hQ₀P : Q₀ ≪ P := hobsonMeasure_absolutelyContinuous P hB hBtilde lam xi T
  have hZ_int : Integrable (hobsonDensity hB hBtilde lam xi T) P :=
    integrable_of_integral_eq_one hZ_one
  have hPQ₀ : P ≪ Q₀ :=
    absolutelyContinuous_hobsonMeasure hB hBtilde hZ_int.aestronglyMeasurable.aemeasurable
  obtain ⟨hkl_Q₀, hrel_Q₀⟩ := hobson_relativeEntropy_eq hB hBtilde hcB hcBtilde hlam hxi hH
    hZ_one hHobson hη_int hη_zero
  refine ⟨⟨hQ_emm, by rw [hkl_Q₀]; exact ENNReal.ofReal_ne_top, fun Q hQ ↦ ?_⟩, hkl_Q₀, hrel_Q₀⟩
  by_cases hQ_top : InformationTheory.klDiv Q P = ⊤
  · rw [hQ_top]; exact le_top
  · have hQ_prob : IsProbabilityMeasure Q := hQ.1.1
    have hQP : Q ≪ P := hQ.1.2.1
    obtain ⟨hηQ_int, hηQ_zero⟩ := hOrth Q hQ hQ_top
    have hllr_P := (llr_hobsonMeasure_ae_eq hB hBtilde
      hZ_int.aestronglyMeasurable.aemeasurable).trans
      (log_hobsonDensity_ae_eq hB hBtilde hcB hcBtilde hlam hxi hH hHobson)
    have hllr_Q₀ := hQ₀P.ae_eq hllr_P
    have hllr_Q := hQP.ae_eq hllr_P
    have hint_eq : ∫ ω, MeasureTheory.llr Q₀ P ω ∂Q = ∫ ω, MeasureTheory.llr Q₀ P ω ∂Q₀ := by
      rw [integral_congr_ae hllr_Q, integral_congr_ae hllr_Q₀,
        integral_add (integrable_const J) hηQ_int, integral_add (integrable_const J) hη_int,
        hηQ_zero, hη_zero]; simp
    rw [TauCeti.klDiv_eq_klDiv_add_klDiv (hQP.trans hPQ₀) hQ₀P
      (((integrable_const J).add hηQ_int).congr hllr_Q.symm)
      (((integrable_const J).add hη_int).congr hllr_Q₀.symm) hint_eq]
    exact le_add_self

/-! ### 2. Terminal Value PDE `(6.1)` and Proposition 6.1 (Section 6) -/

/-- A function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves the **Hobson terminal value
PDE** `(6.1)` (`\label{PDE}`, `Sonin_03.01.2025.tex:421`) on $[0, T]$ if $f \in C^2(\mathbb{R}^2)$,
$f(T, y) = 0$ for all $y$, and
$$\dot{f} + \frac{1}{2}\beta^2 f'' - \frac{1}{2}(1 - \rho^2)\beta^2 (f')^2 +
  (\alpha - \rho\beta\lambda) f' + \frac{1}{2}\lambda^2 = 0.$$ -/
@[expose] def IsHobsonPDESolution (α β lam : ℝ → ℝ → ℝ) (ρ T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry f) ∧ (∀ y, f T y = 0) ∧
    ∀ t y,
      deriv (fun s ↦ f s y) t +
        (1 / 2) * (β t y) ^ 2 * deriv (deriv (f t)) y -
        (1 / 2) * (1 - ρ ^ 2) * (β t y) ^ 2 * (deriv (f t) y) ^ 2 +
        (α t y - ρ * β t y * lam t y) * deriv (f t) y +
        (1 / 2) * (lam t y) ^ 2 = 0

private lemma localItoIntegral_correlatedBMCoord_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P) (ρ : ℝ)
    (hW : IsFilteredPreBrownianReal ℱ (correlatedBMCoord ρ ![B, B_tilde]) P)
    {θ : ℝ≥0 → Ω → ℝ} (hθ : LocallyBrownianIntegrable ℱ P θ) (T : ℝ≥0) :
    hW.localItoIntegral θ T =ᵐ[P]
      fun ω ↦ ρ * hBBt.isFilteredPreBrownianReal_fst.localItoIntegral θ T ω +
        Real.sqrt (1 - ρ ^ 2) * hBBt.isFilteredPreBrownianReal_snd.localItoIntegral θ T ω := by
  classical
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  have hcB := hBBt.ae_continuous_fst; have hcBt := hBBt.ae_continuous_snd
  have hW_eq : ρ • B + Real.sqrt (1 - ρ ^ 2) • B_tilde = correlatedBMCoord ρ ![B, B_tilde] := by
    ext t ω; simp [correlatedBMCoord_apply]
  have hcU : ∀ᵐ ω ∂P, Continuous (fun t ↦ (ρ • B + Real.sqrt (1 - ρ ^ 2) • B_tilde) t ω) := by
    filter_upwards [hcB, hcBt] with ω h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ correlatedBMCoord ρ ![B, B_tilde] t ω) := by
    filter_upwards [hcU] with ω h; simpa only [hW_eq] using h
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hθ.exists_isLocalizingSequence_brownianIntegrable
  have hU : IsFilteredPreBrownianReal ℱ (ρ • B + Real.sqrt (1 - ρ ^ 2) • B_tilde) P := by
    rwa [hW_eq]
  have hstep (n : ℕ) : ∀ᵐ ω ∂P,
      stoppedProcess (hW.localItoIntegral θ) (τ n) T ω =
        hW.itoIntegral (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ n ω' then θ t ω' else 0) T ω ∧
      stoppedProcess (hB.localItoIntegral θ) (τ n) T ω =
        hB.itoIntegral (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ n ω' then θ t ω' else 0) T ω ∧
      stoppedProcess (hBt.localItoIntegral θ) (τ n) T ω =
        hBt.itoIntegral (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ n ω' then θ t ω' else 0) T ω ∧
      hW.itoIntegral (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ n ω' then θ t ω' else 0) T ω =
        ρ * hB.itoIntegral (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ n ω' then θ t ω' else 0) T ω +
        Real.sqrt (1 - ρ ^ 2) *
          hBt.itoIntegral (fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ n ω' then θ t ω' else 0) T ω := by
    have hsW := (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcW hθ
      (hτ_loc.isStoppingTime n) (hτ_bi n)).ae_eq_eval T
    have hsB := (hB.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcB hθ
      (hτ_loc.isStoppingTime n) (hτ_bi n)).ae_eq_eval T
    have hsBt := (hBt.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcBt hθ
      (hτ_loc.isStoppingTime n) (hτ_bi n)).ae_eq_eval T
    have hlin := (itoIntegral_linearComb_driver_indist hU hB hBt hcB hcBt (hτ_bi n)).ae_eq_eval T
    have hU_eq := (itoIntegral_congr_driver_indist hU hW hcU hcW
      (Eventually.of_forall fun ω t ↦ congrFun (congrFun hW_eq t) ω) (hτ_bi n)).ae_eq_eval T
    filter_upwards [hsW, hsB, hsBt, hlin, hU_eq] with ω hWω hBω hBtω hlinω hUω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlinω
    exact ⟨hWω, hBω, hBtω, hUω ▸ hlinω⟩
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hstep] with ω htop hst
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).exists
  obtain ⟨hWω, hBω, hBtω, hlinω⟩ := hst n
  rw [stoppedProcess_eq_of_le (τ := τ n) hn.le] at hWω hBω hBtω
  rw [hWω, hlinω, ← hBω, ← hBtω]

/-- **Algebraic reduction `(6.2)` (`\label{Hobson1}`, `Sonin_03.01.2025.tex:430–435`)**:
if $\theta$ is locally Brownian-integrable and satisfies
$$J + \theta \bullet W_T + \left(\rho\theta\lambda + \frac{1}{2}(1 - \rho^2)\theta^2 -
  \frac{1}{2}\lambda^2\right) \bullet \Lambda_T = 0,$$
where $W_t = \rho B_t + \sqrt{1 - \rho^2}\tilde{B}_t$ (`correlatedBMCoord ρ ![B, B_tilde]`), then
$H_t := \rho\theta_t$, $\xi_t := \sqrt{1 - \rho^2}\theta_t$, and $J$ satisfy the Hobson equation
`(5.3)`. -/
theorem hobson_algebraic_identity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1)
    {hW : IsFilteredPreBrownianReal ℱ (correlatedBMCoord ρ ![B, B_tilde]) P}
    {lam θ : ℝ≥0 → Ω → ℝ}
    (hlam : LocallyBrownianIntegrable ℱ P lam)
    (hθ : LocallyBrownianIntegrable ℱ P θ)
    {T : ℝ≥0} {J : ℝ}
    (hHobson1 : ∀ᵐ ω ∂P,
      J + hW.localItoIntegral θ T ω +
        ∫ s in Ioc 0 T, (ρ * θ s ω * lam s ω +
          (1 / 2) * (1 - ρ ^ 2) * (θ s ω) ^ 2 - (1 / 2) * (lam s ω) ^ 2) ∂nnvolume = 0) :
    SatisfiesHobsonEquation hBBt.isFilteredPreBrownianReal_fst
      hBBt.isFilteredPreBrownianReal_snd
      lam (fun t ω ↦ Real.sqrt (1 - ρ ^ 2) * θ t ω)
      (fun t ω ↦ ρ * θ t ω) T J := by
  have : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  let hB := hBBt.isFilteredPreBrownianReal_fst
  let hBt := hBBt.isFilteredPreBrownianReal_snd
  have hcB := hBBt.ae_continuous_fst; have hcBt := hBBt.ae_continuous_snd
  have hW_eq := localItoIntegral_correlatedBMCoord_ae_eq hBBt ρ hW hθ T
  have hH_eq := (hB.localItoIntegral_const_mul_indist hcB ρ hθ).ae_eq_eval T
  have hxi_eq :=
    (hBt.localItoIntegral_const_mul_indist hcBt (Real.sqrt (1 - ρ ^ 2)) hθ).ae_eq_eval T
  have hθlam := hθ.ae_integrableOn_mul hlam
  have hθ2 := hθ.ae_integrableOn_sq
  have hlam2 := hlam.ae_integrableOn_sq
  filter_upwards [hHobson1, hW_eq, hH_eq, hxi_eq, hθlam, hθ2, hlam2] with
    ω h62 hWω hHω hxiω hθlω hθ2ω hlam2ω
  have hqv_xi : itoQuadVar (fun t ω' ↦ Real.sqrt (1 - ρ ^ 2) * θ t ω') T ω =
      (1 - ρ ^ 2) * itoQuadVar θ T ω := by
    have h1 : 0 ≤ 1 - ρ ^ 2 := by
      have : ρ ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_le]; exact hρ
      linarith
    simp only [itoQuadVar_apply, mul_pow, Real.sq_sqrt h1, integral_const_mul]
  have hint_Hlam : ∫ s in Ioc 0 T, (ρ * θ s ω) * lam s ω ∂nnvolume =
      ρ * ∫ s in Ioc 0 T, θ s ω * lam s ω ∂nnvolume := by
    rw [show (fun s ↦ (ρ * θ s ω) * lam s ω) = fun s ↦ ρ * (θ s ω * lam s ω) by ext s; ring,
      integral_const_mul]
  have hint_62 : ∫ s in Ioc 0 T, (ρ * θ s ω * lam s ω +
      (1 / 2) * (1 - ρ ^ 2) * (θ s ω) ^ 2 - (1 / 2) * (lam s ω) ^ 2) ∂nnvolume =
      ρ * (∫ s in Ioc 0 T, θ s ω * lam s ω ∂nnvolume) +
        (1 / 2) * (1 - ρ ^ 2) * itoQuadVar θ T ω - (1 / 2) * itoQuadVar lam T ω := by
    have hi1 : IntegrableOn
        (fun s ↦ ρ * (θ s ω * lam s ω) + ((1 / 2) * (1 - ρ ^ 2)) * (θ s ω) ^ 2)
        (Ioc 0 T) nnvolume :=
      ((hθlω T).const_mul ρ).add ((hθ2ω T).const_mul ((1 / 2) * (1 - ρ ^ 2)))
    rw [show (fun s ↦ ρ * θ s ω * lam s ω +
          (1 / 2) * (1 - ρ ^ 2) * (θ s ω) ^ 2 - (1 / 2) * (lam s ω) ^ 2) =
        fun s ↦ (ρ * (θ s ω * lam s ω) +
          ((1 / 2) * (1 - ρ ^ 2)) * (θ s ω) ^ 2) - (1 / 2) * (lam s ω) ^ 2 by ext s; ring,
      integral_sub hi1 ((hlam2ω T).const_mul (1 / 2)),
      integral_add ((hθlω T).const_mul ρ) ((hθ2ω T).const_mul ((1 / 2) * (1 - ρ ^ 2))),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [itoQuadVar_apply]
  rw [hint_62] at h62; rw [hHω, hxiω, hqv_xi, hint_Hlam]; linarith [hWω]

private lemma contDiff_partial_space {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry fun t y ↦ deriv (f t) y) := by
  have heq : (Function.uncurry fun t y ↦ deriv (f t) y) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨t, y⟩
    have hcurve := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    exact ((((hf.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt.comp
      y hcurve).hasDerivAt).deriv
  rw [heq]; exact (hf.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const

private lemma locallyBrownianIntegrable_deriv_mul_of_isItoProcess {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Y μ σ : ℝ≥0 → Ω → ℝ} (hY : IsItoProcess ℱ W P Y μ σ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ σ t ω * deriv (f (t : ℝ)) (Y t ω)) := by
  have hfy_cont : Continuous (Function.uncurry fun t y ↦ deriv (f t) y) :=
    (contDiff_partial_space hf).continuous
  have hty_pred : IsStronglyPredictable ℱ (fun s ω ↦ ((s : ℝ), Y s ω)) :=
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) fun _ ↦ NNReal.continuous_coe).prodMk
      hY.isStronglyPredictable_X
  have hfy_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (f (s : ℝ)) (Y s ω)) :=
    hfy_cont.comp_stronglyMeasurable hty_pred
  have hprod_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ s ω * deriv (f (s : ℝ)) (Y s ω)) :=
    StronglyMeasurable.mul hY.locallyBrownianIntegrable_diff.isStronglyPredictable hfy_pred
  refine ⟨hprod_pred, ?_⟩
  filter_upwards [hY.ae_continuous_X, hY.locallyBrownianIntegrable_diff.ae_memLp] with ω hcY hm T
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hfy_cont.comp (NNReal.continuous_coe.prodMk hcY)).continuousOn (s := Icc 0 T))
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
  refine (hm'.const_mul (max B 0)).mono
    (((hprod_pred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  have hb :
      |(Function.uncurry (fun t y ↦ deriv (f t) y) ∘ fun (x : ℝ≥0) ↦ ((x : ℝ), Y x ω)) s| ≤
        B := by
    simpa only [Real.norm_eq_abs] using hB s ⟨zero_le, hs.2⟩
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right B 0)]
  exact (mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) (abs_nonneg _)).trans_eq
    (mul_comm _ _)

/-- **Proposition 6.1** (`Sonin_03.01.2025.tex`, lines 424–443):
if $f \in C^{1,2}$ solves the terminal value PDE `(6.1)` on $[0, T]$ and $Y$ is an Itô process
solving $dY_t = \alpha(t, Y_t)\,dt + \beta(t, Y_t)\,dW_t$ with $Y_0 = y_0$ driven by
$W_t = \rho B_t + \sqrt{1 - \rho^2}\tilde{B}_t$ (`correlatedBMCoord ρ ![B, B_tilde]`), then
$$H_t := \rho\beta(t, Y_t)f'(t, Y_t), \qquad \xi_t := \sqrt{1 - \rho^2}\beta(t, Y_t)f'(t, Y_t),
  \qquad J := f(0, y_0)$$
solve the Hobson equation `(5.3)`. -/
theorem hobsonPDE_yields_hobsonEquation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B B_tilde : ℝ≥0 → Ω → ℝ}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B B_tilde P)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) {α β lam : ℝ → ℝ → ℝ} {T : ℝ≥0} {y₀ : ℝ}
    {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsItoProcess ℱ (correlatedBMCoord ρ ![B, B_tilde]) P Y
      (fun t ω ↦ α (t : ℝ) (Y t ω)) (fun t ω ↦ β (t : ℝ) (Y t ω)))
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = y₀) {f : ℝ → ℝ → ℝ}
    (hf : IsHobsonPDESolution α β lam ρ (T : ℝ) f)
    (hlam : LocallyBrownianIntegrable ℱ P (fun t ω ↦ lam (t : ℝ) (Y t ω))) :
    SatisfiesHobsonEquation hBBt.isFilteredPreBrownianReal_fst
      hBBt.isFilteredPreBrownianReal_snd (fun t ω ↦ lam (t : ℝ) (Y t ω))
      (fun t ω ↦ Real.sqrt (1 - ρ ^ 2) * (β (t : ℝ) (Y t ω) * deriv (f (t : ℝ)) (Y t ω)))
      (fun t ω ↦ ρ * (β (t : ℝ) (Y t ω) * deriv (f (t : ℝ)) (Y t ω))) T (f 0 y₀) := by
  let θ : ℝ≥0 → Ω → ℝ := fun t ω ↦ β (t : ℝ) (Y t ω) * deriv (f (t : ℝ)) (Y t ω)
  have hθ_loc : LocallyBrownianIntegrable ℱ P θ :=
    locallyBrownianIntegrable_deriv_mul_of_isItoProcess hY hf.1
  have hHobson1 : ∀ᵐ ω ∂P, f 0 y₀ + hY.isFilteredPreBrownian.localItoIntegral θ T ω +
      ∫ s in Ioc (0 : ℝ≥0) T, (ρ * θ s ω * lam (s : ℝ) (Y s ω) +
        (1 / 2) * (1 - ρ ^ 2) * (θ s ω) ^ 2 - (1 / 2) * (lam (s : ℝ) (Y s ω)) ^ 2)
        ∂nnvolume = 0 := by
    filter_upwards [ito_formula_spacetime_ae_eq hY hf.1 T, hY0] with ω hitoω hy0
    have hθ_comm :
        (fun (s : ℝ≥0) ω' ↦ deriv (f (s : ℝ)) (Y s ω') * β (s : ℝ) (Y s ω')) = θ := by
      ext s ω'; dsimp [θ]; ring
    rw [hθ_comm] at hitoω
    have hpde_int : (∫ s in Ioc (0 : ℝ≥0) T, (deriv (fun r ↦ f r (Y s ω)) (s : ℝ) +
        deriv (f (s : ℝ)) (Y s ω) * α (s : ℝ) (Y s ω) +
        (1 / 2) * deriv (deriv (f (s : ℝ))) (Y s ω) * (β (s : ℝ) (Y s ω)) ^ 2) ∂nnvolume) =
        ∫ s in Ioc (0 : ℝ≥0) T, (ρ * θ s ω * lam (s : ℝ) (Y s ω) +
          (1 / 2) * (1 - ρ ^ 2) * (θ s ω) ^ 2 - (1 / 2) * (lam (s : ℝ) (Y s ω)) ^ 2)
          ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hpde := hf.2.2 (s : ℝ) (Y s ω); dsimp only [θ]
      linarith [show (β (s : ℝ) (Y s ω) * deriv (f (s : ℝ)) (Y s ω)) ^ 2 =
        (β (s : ℝ) (Y s ω)) ^ 2 * (deriv (f (s : ℝ)) (Y s ω)) ^ 2 by ring]
    rw [hf.2.1 (Y T ω), hy0, hpde_int] at hitoω; linarith
  exact hobson_algebraic_identity hBBt hρ (hW := hY.isFilteredPreBrownian) hlam hθ_loc hHobson1

end Papers.arxiv_2501_02396
end
