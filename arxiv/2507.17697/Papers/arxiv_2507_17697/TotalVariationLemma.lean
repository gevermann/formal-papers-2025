module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_17697.AuxFoundations
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.GaussianSum
import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Total Variation Convergence of Rescaled Gaussians and Repaired Efficiency Lemma

This module formalizes Appendix A.3.3 (`\label{totalvariationconvergencelemma}`, L1873–1899) of
Janis Keck, *Frequentist Asymptotics of Variational Laplace* (`arXiv:2507.17697`):

1. **Paper-normalized total variation distance and Pinsker's inequality** (Eqs. L768, L774,
   L1886): `paperTVDist μ ν = 2⁻¹ * tvDist μ ν`, eventwise absolute-difference bounds and exact
   supremum representation over measurable sets, the `L¹`-density representation, real-valued
   Pinsker bounds `tvDist_le_sqrt_two_mul_klDiv` and `paperTVDist_le_sqrt_half_mul_klDiv`, and the
   closed-form multivariate Gaussian KL upper bound for total variation (Eq. L1890–1895).
2. **Core probabilistic Gaussian total variation convergence**: general varying-space and
   fixed-space convergence in probability of `tvDist (multivariateGaussian (m₁ n ω) (S₁ n ω))`
   against `multivariateGaussian (m₂ n ω) S₂` whenever `m₁ n - m₂ n → 0` and entrywise `S₁ n → S₂`
   in probability (L1888–1898).
3. **Repaired Lemma `totalvariationconvergencelemma`** (`totalvariationconvergencelemma_repaired`):
   under `HasLAN` and `IsLocallyRegularEstimator`, Hájek–Le Cam asymptotic linearity
   (`hajek_efficiency_iff_asymptotic_linearity`) implies `r n • (μ_est n - θ₀) - r n • (θ_hat n -
   θ₀) → 0` in `(P n θ₀)`-probability (Eq. `eff_equivalence`, L1882), yielding total variation
   convergence of the centered, rescaled Gaussian approximations, together with a 2D LAN witness.
4. **Note 1 counterexample on `N(θ, 1)`**: in the genuine i.i.d. Gaussian location model
   `hodgesModel n θ = Measure.pi (fun _ : Fin n ↦ gaussianReal θ 1)` (satisfying continuous
   differentiability of `θ ↦ √p(y|θ)` for every `y` and constant invertible Fisher information
   `I(θ) = 1`), both the sample mean `hodgesMLE` and the sign-flipped Hodges estimator
   `hodgesFlipped` are asymptotically efficient at every `θ ∈ ℝ`, yet at `θ₀ = 0` the total
   variation distance between `N(√n (hodgesFlipped - 0), 1)` and `N(√n (hodgesMLE - 0), 1)` fails
   to converge to `0` in probability (both in univariate `gaussianReal` and in `Fin 1`
   `multivariateGaussian` form).

## Main declarations

* `Papers.arxiv_2507_17697.paperTVDist`, `Papers.arxiv_2507_17697.paperTVDist_def`,
  `Papers.arxiv_2507_17697.abs_measureReal_sub_le_paperTVDist`,
  `Papers.arxiv_2507_17697.paperTVDist_eq_iSup_abs_measureReal_sub`,
  `Papers.arxiv_2507_17697.paperTVDist_withDensity_eq_half_integral_abs_sub`: paper-normalized
  total variation distance (Eqs. L768, L774).
* `Papers.arxiv_2507_17697.tvDist_le_sqrt_two_mul_klDiv`,
  `Papers.arxiv_2507_17697.paperTVDist_le_sqrt_half_mul_klDiv`,
  `Papers.arxiv_2507_17697.paperTVDist_multivariateGaussian_le_sqrt`: Pinsker's inequality
  (Eq. L1886) and closed-form multivariate Gaussian KL upper bound (Eq. L1890–1895).
* `Papers.arxiv_2507_17697.tendsto_tvDist_multivariateGaussian_varying`,
  `Papers.arxiv_2507_17697.tendsto_paperTVDist_multivariateGaussian_varying`,
  `Papers.arxiv_2507_17697.tendsto_tvDist_multivariateGaussian_of_diff_isLittleOP`,
  `Papers.arxiv_2507_17697.tendsto_paperTVDist_multivariateGaussian_of_diff_isLittleOP`:
  probabilistic Gaussian total variation convergence.
* `Papers.arxiv_2507_17697.tendsto_diff_of_locallyRegular_efficient`,
  `Papers.arxiv_2507_17697.totalvariationconvergencelemma_repaired`,
  `Papers.arxiv_2507_17697.exists_repaired_totalvariationconvergencelemma_witness`:
  Eq. `eff_equivalence` (L1882), repaired Lemma `totalvariationconvergencelemma`, and 2D LAN
  witness.
* `Papers.arxiv_2507_17697.hodgesModel`, `Papers.arxiv_2507_17697.hodgesMLE`,
  `Papers.arxiv_2507_17697.hodgesFlipped`,
  `Papers.arxiv_2507_17697.contDiff_sqrt_gaussianPDFReal`,
  `Papers.arxiv_2507_17697.fisherInfo_gaussianReal_unit`,
  `Papers.arxiv_2507_17697.hodgesMLE_asymptotically_efficient`,
  `Papers.arxiv_2507_17697.hodgesFlipped_asymptotically_efficient`,
  `Papers.arxiv_2507_17697.erratum_totalvariationconvergencelemma_counterexample`,
  `Papers.arxiv_2507_17697.erratum_totalvariationconvergencelemma_multivariate_counterexample`:
  Note 1 counterexample on `N(θ, 1)`.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):
* Eqs. L768, L774: `paperTVDist`, `paperTVDist_eq_iSup_abs_measureReal_sub`,
  `paperTVDist_withDensity_eq_half_integral_abs_sub`.
* Eq. L1886, L1890–1895: `tvDist_le_sqrt_two_mul_klDiv`, `paperTVDist_le_sqrt_half_mul_klDiv`,
  `paperTVDist_multivariateGaussian_le_sqrt`.
* `\label{eff_equivalence}` (L1882), `\label{totalvariationconvergencelemma}` (L1873–1899):
  `tendsto_diff_of_locallyRegular_efficient`,
  `tendsto_tvDist_multivariateGaussian_of_diff_isLittleOP`,
  `totalvariationconvergencelemma_repaired`.

## Source notes

* `\label{totalvariationconvergencelemma}` (L1873–1882): the proof cites Lemma 8.14 of van der Vaart
  (1998) to deduce `\eqref{eff_equivalence}` from pointwise asymptotic efficiency
  `\eqref{efficiency}`, omitting van der Vaart's local regularity hypothesis on the two estimators.
  Without local regularity, the sign-flipped Hodges estimator `hodgesFlipped` and sample mean
  `hodgesMLE` in `N(θ, 1)` satisfy every hypothesis of `\label{totalvariationconvergencelemma}` yet
  violate its conclusion at `θ₀ = 0` (`erratum_totalvariationconvergencelemma_counterexample`);
  `totalvariationconvergencelemma_repaired` restores local regularity via
  `IsLocallyRegularEstimator`.
* Typographical note: L1876 writes `\widetilde{\Sigma}^{(n)} \overset{\mathbb{P}}{\longrightarrow}
  \Sigma` where convergence to `\widetilde{\Sigma}` is intended (as used in L1891–1897).
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. Paper-Normalized Total Variation Distance & Pinsker's Inequality (L768, L774, L1886) -/

section PinskerAndGaussianKL

/-- The `[0, 1]`-normalized total variation distance `(1/2) * tvDist μ ν` used in `thesis.tex`
(Eqs. L768, L774: `‖P - Q‖_TV = sup_B |P(B) - Q(B)| = (1/2) ∫ |p - q|`). -/
noncomputable def paperTVDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  2⁻¹ * tvDist μ ν

/-- Unfolding lemma for `paperTVDist`. -/
theorem paperTVDist_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    paperTVDist μ ν = 2⁻¹ * tvDist μ ν :=
  by rfl

/-- Nonnegativity of `paperTVDist`. -/
@[simp]
theorem paperTVDist_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ paperTVDist μ ν :=
  mul_nonneg (by positivity) tvDist_nonneg

/-- Symmetry of `paperTVDist`. -/
theorem paperTVDist_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    paperTVDist μ ν = paperTVDist ν μ := by
  rw [paperTVDist_def, paperTVDist_def, tvDist_comm]

/-- Triangle inequality for `paperTVDist`. -/
theorem paperTVDist_triangle {α : Type*} [MeasurableSpace α] (μ ν ξ : Measure α)
    [IsFiniteMeasure ν] :
    paperTVDist μ ξ ≤ paperTVDist μ ν + paperTVDist ν ξ := by
  rw [paperTVDist_def, paperTVDist_def, paperTVDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (tvDist_triangle μ ν ξ) (by positivity)

/-- **Eventwise bound by `paperTVDist`** (Eq. L768): for probability measures `μ` and `ν` and any
measurable event `s`, `|μ.real s - ν.real s| ≤ paperTVDist μ ν`. -/
theorem abs_measureReal_sub_le_paperTVDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ paperTVDist μ ν := by
  have h1 : ∀ A, MeasurableSet A → μ.real A - ν.real A ≤ 2⁻¹ * tvDist μ ν := by
    intro A hA
    by_cases hle : ν A ≤ μ A
    · have hnn : 0 ≤ μ.real A - ν.real A :=
        sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ A) hle)
      have hsub : ENNReal.ofReal (μ.real A - ν.real A) = μ A - ν A := by
        rw [ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
      have hsup : μ A - ν A ≤ ⨆ (B : Set α) (_ : MeasurableSet B), μ B - ν B :=
        le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ μ B - ν B) A hA
      have hetv : 2 * ENNReal.ofReal (μ.real A - ν.real A) ≤ etvDist μ ν := by
        rw [hsub, etvDist_eq_two_mul_iSup_sub (by simp : μ univ = ν univ)]
        gcongr
      have hreal := ENNReal.toReal_mono (etvDist_ne_top μ ν) hetv
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnn] at hreal
      change μ.real A - ν.real A ≤ 2⁻¹ * (etvDist μ ν).toReal
      linarith
    · have hneg : μ.real A - ν.real A ≤ 0 :=
        sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top ν A) (le_of_not_ge hle))
      linarith [tvDist_nonneg (μ := μ) (ν := ν)]
  have h2 : ν.real s - μ.real s ≤ 2⁻¹ * tvDist μ ν := by
    have h := h1 sᶜ hs.compl
    have hμc : μ.real sᶜ = 1 - μ.real s := probReal_compl_eq_one_sub hs
    have hνc : ν.real sᶜ = 1 - ν.real s := probReal_compl_eq_one_sub hs
    linarith
  rw [paperTVDist_def, abs_le]
  exact ⟨by linarith [h2], h1 s hs⟩

/-- **Variational event-supremum representation of `paperTVDist`** (Eq. L768): for probability
measures `μ` and `ν`,
`paperTVDist μ ν = ⨆ (s : {s : Set α // MeasurableSet s}), |μ.real s.1 - ν.real s.1|`. -/
theorem paperTVDist_eq_iSup_abs_measureReal_sub {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperTVDist μ ν = ⨆ (s : {s : Set α // MeasurableSet s}), |μ.real s.1 - ν.real s.1| := by
  have hbdd : BddAbove (Set.range fun s : {s : Set α // MeasurableSet s} ↦
      |μ.real s.1 - ν.real s.1|) :=
    ⟨paperTVDist μ ν, by rintro _ ⟨s, rfl⟩; exact abs_measureReal_sub_le_paperTVDist μ ν s.2⟩
  apply le_antisymm
  · set c : ℝ := ⨆ (s : {s : Set α // MeasurableSet s}), |μ.real s.1 - ν.real s.1|
    have hc_nonneg : 0 ≤ c :=
      le_ciSup_of_le hbdd ⟨∅, MeasurableSet.empty⟩ (abs_nonneg _)
    have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
      rw [etvDist_le_two_mul_iff (by simp : μ univ = ν univ)]
      intro A hA
      have hle_c : μ.real A - ν.real A ≤ c :=
        (le_abs_self _).trans (le_ciSup hbdd ⟨A, hA⟩)
      have hreal : μ.real A ≤ ν.real A + c := by linarith
      rw [← ofReal_measureReal (μ := μ) (s := A), ← ofReal_measureReal (μ := ν) (s := A),
        ← ENNReal.ofReal_add measureReal_nonneg hc_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    have htop : 2 * ENNReal.ofReal c ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
    have htv : tvDist μ ν ≤ 2 * c := by
      have h1 := ENNReal.toReal_mono htop hetv
      simpa [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg] using h1
    rw [paperTVDist_def]
    linarith
  · exact ciSup_le fun s ↦ abs_measureReal_sub_le_paperTVDist μ ν s.2

/-- **`L¹`-density representation of `paperTVDist`** (Eq. L774): when `P = ρ.withDensity (ofReal p)`
and `Q = ρ.withDensity (ofReal q)` for nonnegative `ρ`-integrable densities `p, q`,
`paperTVDist P Q = (1/2) * ∫ x, |p x - q x| ∂ρ`. -/
theorem paperTVDist_withDensity_eq_half_integral_abs_sub {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) {p q : α → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p ρ) (hq_int : Integrable q ρ) :
    paperTVDist (ρ.withDensity fun x ↦ ENNReal.ofReal (p x))
      (ρ.withDensity fun x ↦ ENNReal.ofReal (q x)) =
        2⁻¹ * ∫ x, |p x - q x| ∂ρ := by
  set P := ρ.withDensity fun x ↦ ENNReal.ofReal (p x)
  set Q := ρ.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hP_fin : IsFiniteMeasure P :=
    isFiniteMeasure_withDensity_ofReal hp_int.hasFiniteIntegral
  have hQ_fin : IsFiniteMeasure Q :=
    isFiniteMeasure_withDensity_ofReal hq_int.hasFiniteIntegral
  let p_mk := hp_int.aemeasurable.mk p
  let q_mk := hq_int.aemeasurable.mk q
  let s : Set α := {x | p_mk x ≤ q_mk x}
  have hs : MeasurableSet s :=
    measurableSet_le hp_int.aemeasurable.measurable_mk hq_int.aemeasurable.measurable_mk
  have hp_ae : p =ᵐ[ρ] p_mk := hp_int.aemeasurable.ae_eq_mk
  have hq_ae : q =ᵐ[ρ] q_mk := hq_int.aemeasurable.ae_eq_mk
  have h_hahn : IsHahnDecomposition P Q s := by
    refine ⟨hs, Measure.le_intro fun t ht _ ↦ ?_, Measure.le_intro fun t ht _ ↦ ?_⟩
    · have hts : MeasurableSet (t ∩ s) := ht.inter hs
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ hts, withDensity_apply _ hts]
      refine setLIntegral_mono_ae hq_int.aemeasurable.ennreal_ofReal.restrict ?_
      filter_upwards [hp_ae, hq_ae] with x hpx hqx hxs
      rw [hpx, hqx]
      exact ENNReal.ofReal_le_ofReal hxs.2
    · have hts : MeasurableSet (t ∩ sᶜ) := ht.inter hs.compl
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ hts, withDensity_apply _ hts]
      refine setLIntegral_mono_ae hp_int.aemeasurable.ennreal_ofReal.restrict ?_
      filter_upwards [hp_ae, hq_ae] with x hpx hqx hxs
      rw [hpx, hqx]
      have hnot : ¬ p_mk x ≤ q_mk x := hxs.2
      exact ENNReal.ofReal_le_ofReal (le_of_not_ge hnot)
  have h_eval (f : α → ℝ) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f ρ)
      (A : Set α) (hA : MeasurableSet A) :
      (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)).real A = ∫ x in A, f x ∂ρ := by
    rw [Measure.real, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦ hf_nn x)]
  rw [paperTVDist_def, h_hahn.tvDist_eq,
    h_eval p hp_nn hp_int s hs, h_eval q hq_nn hq_int s hs,
    h_eval p hp_nn hp_int sᶜ hs.compl, h_eval q hq_nn hq_int sᶜ hs.compl,
    ← integral_sub hq_int.integrableOn hp_int.integrableOn,
    ← integral_sub hp_int.integrableOn hq_int.integrableOn]
  congr 1
  have h1 : ∫ x in s, (q x - p x) ∂ρ = ∫ x in s, |p x - q x| ∂ρ := by
    refine setIntegral_congr_ae hs ?_
    filter_upwards [hp_ae, hq_ae] with x hpx hqx hxs
    have hle : p x ≤ q x := by rw [hpx, hqx]; exact hxs
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h2 : ∫ x in sᶜ, (p x - q x) ∂ρ = ∫ x in sᶜ, |p x - q x| ∂ρ := by
    refine setIntegral_congr_ae hs.compl ?_
    filter_upwards [hp_ae, hq_ae] with x hpx hqx hxs
    have hnot : ¬ p_mk x ≤ q_mk x := hxs
    have hge : q x ≤ p x := le_of_not_ge (by rwa [hpx, hqx])
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have habs_int : Integrable (fun x ↦ |p x - q x|) ρ := (hp_int.sub hq_int).norm
  rw [h1, h2, integral_add_compl hs habs_int]

/-- **Pinsker's inequality (`tvDist` form)**: for probability measures `μ` and `ν` with finite
relative entropy `klDiv μ ν ≠ ∞`, `tvDist μ ν ≤ √(2 * (klDiv μ ν).toReal)`. -/
theorem tvDist_le_sqrt_two_mul_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) :
    tvDist μ ν ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  have htop : 2 * klDiv μ ν ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl
  have hreal := ENNReal.toReal_mono htop hpin
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  exact Real.le_sqrt_of_sq_le hreal

/-- **Pinsker's inequality (`paperTVDist` form, Eq. L1886)**: for probability measures `μ` and `ν`
with `klDiv μ ν ≠ ∞`, `paperTVDist μ ν ≤ √((1/2) * (klDiv μ ν).toReal)`. -/
theorem paperTVDist_le_sqrt_half_mul_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) :
    paperTVDist μ ν ≤ Real.sqrt (2⁻¹ * (klDiv μ ν).toReal) := by
  have h := tvDist_le_sqrt_two_mul_klDiv μ ν hkl
  rw [paperTVDist_def]
  calc 2⁻¹ * tvDist μ ν
      ≤ 2⁻¹ * Real.sqrt (2 * (klDiv μ ν).toReal) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.sqrt ((2⁻¹ : ℝ) ^ 2) * Real.sqrt (2 * (klDiv μ ν).toReal) := by
        rw [Real.sqrt_sq (by positivity)]
    _ = Real.sqrt ((2⁻¹ : ℝ) ^ 2 * (2 * (klDiv μ ν).toReal)) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt (2⁻¹ * (klDiv μ ν).toReal) := by
        congr 1; ring

/-- **Closed-form multivariate Gaussian KL upper bound for total variation** (Eq. L1890–1895):
for `m₁ m₂ : EuclideanSpace ℝ ι` and positive-definite covariance matrices `S₁ S₂ : Matrix ι ι ℝ`,
`paperTVDist (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)` is bounded above by
`√((1/4) * ((S₂⁻¹ * S₁).trace - card ι + ⟪m₁ - m₂, S₂⁻¹ (m₁ - m₂)⟫ + log (det S₂ / det S₁)))`. -/
theorem paperTVDist_multivariateGaussian_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    paperTVDist (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ≤
      Real.sqrt (4⁻¹ * (((S₂⁻¹ * S₁).trace - (Fintype.card ι : ℝ)) +
        ⟪m₁ - m₂, S₂⁻¹.toEuclideanLin (m₁ - m₂)⟫ + Real.log (S₂.det / S₁.det))) := by
  have hpin := paperTVDist_le_sqrt_half_mul_klDiv
    (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)
    (klDiv_multivariateGaussian_ne_top hS₁ hS₂)
  rw [toReal_klDiv_multivariateGaussian m₁ m₂ hS₁ hS₂] at hpin
  have hsym : ⟪m₂ - m₁, S₂⁻¹.toEuclideanLin (m₂ - m₁)⟫ =
      ⟪m₁ - m₂, S₂⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by
    have hneg : m₂ - m₁ = -(m₁ - m₂) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hsym] at hpin
  refine hpin.trans_eq ?_
  congr 1
  ring

end PinskerAndGaussianKL

/-! ### 2. Core Probabilistic Gaussian Total Variation Convergence (L1888–1898) -/

section CoreGaussianTVConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tendsto_continuousAt_varying {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {X : (n : ℕ) → Ω n → E} {c : E} {g : E → F}
    (hg : ContinuousAt g c)
    (hX : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖X n ω - c‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖g (X n ω) - g c‖}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hX δ hδ)
  refine measureReal_mono fun ω hω ↦ ?_
  by_contra hlt
  have hdist : dist (X n ω) c < δ := by
    rw [dist_eq_norm]; exact not_le.mp hlt
  have hgdist : dist (g (X n ω)) (g c) < ε := hmap hdist
  rw [dist_eq_norm] at hgdist
  exact not_lt_of_ge hω hgdist

private lemma tendsto_add_varying {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {E : Type*} [SeminormedAddCommGroup E]
    {X Y : (n : ℕ) → Ω n → E}
    (hX : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖X n ω‖}) atTop (𝓝 0))
    (hY : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖Y n ω‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖X n ω + Y n ω‖}) atTop (𝓝 0) := by
  intro ε hε
  have hsum : Tendsto
      (fun n ↦ (P n).real {ω | ε / 2 ≤ ‖X n ω‖} + (P n).real {ω | ε / 2 ≤ ‖Y n ω‖})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | ε ≤ ‖X n ω + Y n ω‖} ⊆ {ω | ε / 2 ≤ ‖X n ω‖} ∪ {ω | ε / 2 ≤ ‖Y n ω‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    linarith [norm_add_le (X n ω) (Y n ω), hlt.1, hlt.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma measureReal_biUnion_finset_le_aux {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset β) (t : β → Set α) :
    μ.real (⋃ b ∈ s, t b) ≤ ∑ b ∈ s, μ.real (t b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le (t a) (⋃ b ∈ s, t b)).trans (add_le_add_right ih (μ.real (t a)))

/-- **Core probabilistic Gaussian total variation convergence (varying probability spaces)**:
given random means `m₁ m₂ : (n : ℕ) → Ω n → EuclideanSpace ℝ ι`, random covariances
`S₁ : (n : ℕ) → Ω n → Matrix ι ι ℝ` that are eventually positive definite, and a fixed positive-
definite matrix `S₂ : Matrix ι ι ℝ`, if `m₁ n - m₂ n → 0` and entrywise `S₁ n i j - S₂ i j → 0`
in `(P n)`-probability, then
`tvDist (multivariateGaussian (m₁ n ω) (S₁ n ω)) (multivariateGaussian (m₂ n ω) S₂) → 0`
in `(P n)`-probability. -/
theorem tendsto_tvDist_multivariateGaussian_varying
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (m₁ m₂ : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (S₁ : (n : ℕ) → Ω n → Matrix ι ι ℝ) (S₂ : Matrix ι ι ℝ)
    (hS₁ : ∀ᶠ n in atTop, ∀ ω, (S₁ n ω).PosDef) (hS₂ : S₂.PosDef)
    (hdiff : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖m₁ n ω - m₂ n ω‖}) atTop (𝓝 0))
    (hcov : ∀ i j : ι, ∀ ε > 0,
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |S₁ n ω i j - S₂ i j|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤
      tvDist (multivariateGaussian (m₁ n ω) (S₁ n ω))
        (multivariateGaussian (m₂ n ω) S₂)}) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup (Matrix ι ι ℝ) := Matrix.seminormedAddCommGroup
  let covTerm : Matrix ι ι ℝ → ℝ := fun S ↦
    (S₂⁻¹ * S).trace - (Fintype.card ι : ℝ) + Real.log (S₂.det / S.det)
  have hS₂_inv_S₂ : S₂⁻¹ * S₂ = 1 :=
    Matrix.nonsing_inv_mul S₂ (isUnit_iff_ne_zero.mpr hS₂.det_pos.ne')
  have hcovTerm_at : covTerm S₂ = 0 := by
    dsimp only [covTerm]
    rw [hS₂_inv_S₂, Matrix.trace_one, div_self hS₂.det_pos.ne', Real.log_one]
    ring
  have hcovTerm_cont : ContinuousAt covTerm S₂ := by
    have htr_cont : Continuous (fun S : Matrix ι ι ℝ ↦ (S₂⁻¹ * S).trace) :=
      (continuous_const.matrix_mul continuous_id).matrix_trace
    have hdet_cont : ContinuousAt (fun S : Matrix ι ι ℝ ↦ S.det) S₂ :=
      continuous_id.matrix_det.continuousAt
    have hdiv_cont : ContinuousAt (fun S : Matrix ι ι ℝ ↦ S₂.det / S.det) S₂ :=
      continuousAt_const.div hdet_cont hS₂.det_pos.ne'
    have hlog_cont : ContinuousAt (fun S : Matrix ι ι ℝ ↦ Real.log (S₂.det / S.det)) S₂ :=
      ContinuousAt.comp (g := Real.log) (f := fun S : Matrix ι ι ℝ ↦ S₂.det / S.det)
        (Real.continuousAt_log (div_pos hS₂.det_pos hS₂.det_pos).ne') hdiv_cont
    exact (htr_cont.continuousAt.sub continuousAt_const).add hlog_cont
  have hmat_prob : ∀ ε > 0,
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖S₁ n ω - S₂‖}) atTop (𝓝 0) := by
    intro ε hε
    let pairs : Finset (ι × ι) := Finset.univ
    have hsum_zero : Tendsto (fun n ↦ ∑ p ∈ pairs,
        (P n).real {ω | ε ≤ |S₁ n ω p.1 p.2 - S₂ p.1 p.2|}) atTop (𝓝 0) := by
      have h_ind : ∀ s : Finset (ι × ι), Tendsto (fun n ↦ ∑ p ∈ s,
          (P n).real {ω | ε ≤ |S₁ n ω p.1 p.2 - S₂ p.1 p.2|}) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p s hp ih =>
            simp_rw [Finset.sum_insert hp]
            simpa using (hcov p.1 p.2 ε hε).add ih
      exact h_ind pairs
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_zero
    have hset_sub : {ω | ε ≤ ‖S₁ n ω - S₂‖} ⊆
        ⋃ p ∈ pairs, {ω | ε ≤ |S₁ n ω p.1 p.2 - S₂ p.1 p.2|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
      by_contra! hall
      have hnorm_lt : ‖S₁ n ω - S₂‖ < ε :=
        (Matrix.norm_lt_iff hε).mpr fun i j ↦ by
          simpa [Real.norm_eq_abs] using hall (i, j) (Finset.mem_univ _)
      exact not_lt_of_ge hω hnorm_lt
    exact (measureReal_mono hset_sub (measure_ne_top (P n) _)).trans
      (measureReal_biUnion_finset_le_aux (P n) pairs _)
  have hcov_prob : ∀ ε > 0,
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |covTerm (S₁ n ω)|}) atTop (𝓝 0) := by
    have h := tendsto_continuousAt_varying (P := P) (X := S₁) (c := S₂) hcovTerm_cont hmat_prob
    intro ε hε
    simpa [hcovTerm_at, Real.norm_eq_abs] using h ε hε
  let quadTerm : EuclideanSpace ℝ ι → ℝ := fun v ↦ ⟪v, S₂⁻¹.toEuclideanLin v⟫
  have hquad_cont : Continuous quadTerm :=
    continuous_id.inner S₂⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  have hquad_zero : quadTerm 0 = 0 := by simp [quadTerm]
  have hquad_prob : ∀ ε > 0,
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |quadTerm (m₁ n ω - m₂ n ω)|}) atTop (𝓝 0) := by
    have h := tendsto_continuousAt_varying (P := P)
      (X := fun n ω ↦ m₁ n ω - m₂ n ω) (c := 0) hquad_cont.continuousAt
      (fun ε hε ↦ by simpa [sub_zero] using hdiff ε hε)
    intro ε hε
    simpa [hquad_zero, Real.norm_eq_abs] using h ε hε
  have hsum_prob := tendsto_add_varying (P := P)
    (X := fun n ω ↦ covTerm (S₁ n ω))
    (Y := fun n ω ↦ quadTerm (m₁ n ω - m₂ n ω))
    (fun ε hε ↦ by simpa [Real.norm_eq_abs] using hcov_prob ε hε)
    (fun ε hε ↦ by simpa [Real.norm_eq_abs] using hquad_prob ε hε)
  intro ε hε
  have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hsum_prob (ε ^ 2) hε_sq)
  filter_upwards [hS₁] with n hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have hpin := tvDist_le_sqrt_two_mul_klDiv
    (multivariateGaussian (m₁ n ω) (S₁ n ω))
    (multivariateGaussian (m₂ n ω) S₂)
    (klDiv_multivariateGaussian_ne_top (hn ω) hS₂)
  have hkl_eq : 2 * (klDiv (multivariateGaussian (m₁ n ω) (S₁ n ω))
      (multivariateGaussian (m₂ n ω) S₂)).toReal =
      covTerm (S₁ n ω) + quadTerm (m₁ n ω - m₂ n ω) := by
    rw [toReal_klDiv_multivariateGaussian (m₁ n ω) (m₂ n ω) (hn ω) hS₂]
    have hsym : ⟪m₂ n ω - m₁ n ω, S₂⁻¹.toEuclideanLin (m₂ n ω - m₁ n ω)⟫ =
        ⟪m₁ n ω - m₂ n ω, S₂⁻¹.toEuclideanLin (m₁ n ω - m₂ n ω)⟫ := by
      have hneg : m₂ n ω - m₁ n ω = -(m₁ n ω - m₂ n ω) := by abel
      rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [hsym]
    dsimp only [covTerm, quadTerm]
    ring
  have h_le_sqrt : ε ≤ Real.sqrt (covTerm (S₁ n ω) + quadTerm (m₁ n ω - m₂ n ω)) :=
    hω.trans (hkl_eq ▸ hpin)
  have hsq : ε ^ 2 ≤ covTerm (S₁ n ω) + quadTerm (m₁ n ω - m₂ n ω) := by
    have hnn : 0 ≤ covTerm (S₁ n ω) + quadTerm (m₁ n ω - m₂ n ω) := by
      rw [← hkl_eq]; positivity
    have h1 : ε ^ 2 ≤ (Real.sqrt (covTerm (S₁ n ω) + quadTerm (m₁ n ω - m₂ n ω))) ^ 2 :=
      pow_le_pow_left₀ hε.le h_le_sqrt 2
    rwa [Real.sq_sqrt hnn] at h1
  exact hsq.trans (le_abs_self _)

/-- Paper-normalized counterpart of `tendsto_tvDist_multivariateGaussian_varying`. -/
theorem tendsto_paperTVDist_multivariateGaussian_varying
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (m₁ m₂ : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (S₁ : (n : ℕ) → Ω n → Matrix ι ι ℝ) (S₂ : Matrix ι ι ℝ)
    (hS₁ : ∀ᶠ n in atTop, ∀ ω, (S₁ n ω).PosDef) (hS₂ : S₂.PosDef)
    (hdiff : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖m₁ n ω - m₂ n ω‖}) atTop (𝓝 0))
    (hcov : ∀ i j : ι, ∀ ε > 0,
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |S₁ n ω i j - S₂ i j|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤
      paperTVDist (multivariateGaussian (m₁ n ω) (S₁ n ω))
        (multivariateGaussian (m₂ n ω) S₂)}) atTop (𝓝 0) := by
  have htv := tendsto_tvDist_multivariateGaussian_varying P m₁ m₂ S₁ S₂ hS₁ hS₂ hdiff hcov
  intro ε hε
  refine (htv (2 * ε) (by positivity)).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, paperTVDist_def]
  constructor <;> intro h <;> linarith

/-- **Core probabilistic Gaussian total variation convergence (`IsLittleOP` form on a fixed space)**
(L1888–1898): if `m₁ - m₂ = o_P(1)` and entrywise `S₁ · · i j - S₂ i j = o_P(1)`, then
`tvDist (multivariateGaussian (m₁ n ω) (S₁ n ω)) (multivariateGaussian (m₂ n ω) S₂) = o_P(1)`. -/
theorem tendsto_tvDist_multivariateGaussian_of_diff_isLittleOP
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m₁ m₂ : ℕ → Ω → EuclideanSpace ℝ ι)
    (S₁ : ℕ → Ω → Matrix ι ι ℝ) (S₂ : Matrix ι ι ℝ)
    (hS₁ : ∀ᶠ n in atTop, ∀ ω, (S₁ n ω).PosDef) (hS₂ : S₂.PosDef)
    (hdiff : IsLittleOP P (fun n ω ↦ m₁ n ω - m₂ n ω))
    (hcov : ∀ i j : ι, IsLittleOP P (fun n ω ↦ S₁ n ω i j - S₂ i j)) :
    IsLittleOP P (fun n ω ↦ tvDist
      (multivariateGaussian (m₁ n ω) (S₁ n ω))
      (multivariateGaussian (m₂ n ω) S₂)) := by
  have h := tendsto_tvDist_multivariateGaussian_varying (fun _ ↦ P) m₁ m₂ S₁ S₂ hS₁ hS₂
    (fun ε hε ↦ hdiff ε hε)
    (fun i j ε hε ↦ by simpa [Real.norm_eq_abs] using hcov i j ε hε)
  intro ε hε
  refine (h ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp [Real.norm_of_nonneg tvDist_nonneg]

/-- Paper-normalized `IsLittleOP` form of `tendsto_tvDist_multivariateGaussian_of_diff_isLittleOP`
(matching L1877). -/
theorem tendsto_paperTVDist_multivariateGaussian_of_diff_isLittleOP
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m₁ m₂ : ℕ → Ω → EuclideanSpace ℝ ι)
    (S₁ : ℕ → Ω → Matrix ι ι ℝ) (S₂ : Matrix ι ι ℝ)
    (hS₁ : ∀ᶠ n in atTop, ∀ ω, (S₁ n ω).PosDef) (hS₂ : S₂.PosDef)
    (hdiff : IsLittleOP P (fun n ω ↦ m₁ n ω - m₂ n ω))
    (hcov : ∀ i j : ι, IsLittleOP P (fun n ω ↦ S₁ n ω i j - S₂ i j)) :
    IsLittleOP P (fun n ω ↦ paperTVDist
      (multivariateGaussian (m₁ n ω) (S₁ n ω))
      (multivariateGaussian (m₂ n ω) S₂)) :=
  (tendsto_tvDist_multivariateGaussian_of_diff_isLittleOP P m₁ m₂ S₁ S₂ hS₁ hS₂ hdiff
    hcov).const_mul 2⁻¹

end CoreGaussianTVConvergence

/-! ### 3. Repaired Lemma `totalvariationconvergencelemma` under `HasLAN` + Local Regularity -/

section RepairedTotalVariationLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Asymptotic equivalence of locally regular efficient estimators** (Eq. `eff_equivalence`,
L1882, van der Vaart Lemma 8.14): in a sequential LAN experiment with positive-definite Fisher
information matrix `I₀_mat`, any two locally regular asymptotically efficient estimators `μ_est`
and `θ_hat` satisfy
`r n • (μ_est n ω - θ₀) - r n • (θ_hat n ω - θ₀) → 0` in `(P n θ₀)`-probability. -/
theorem tendsto_diff_of_locallyRegular_efficient
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ ι → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ ι} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {Λ : (n : ℕ) → EuclideanSpace ℝ ι → Ω n → ℝ} {I₀_mat : Matrix ι ι ℝ}
    {μ_est θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hReg_μ : IsLocallyRegularEstimator atTop P θ₀ r id μ_est (multivariateGaussian 0 I₀_mat⁻¹))
    (hReg_θ : IsLocallyRegularEstimator atTop P θ₀ r id θ_hat (multivariateGaussian 0 I₀_mat⁻¹)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n θ₀).real
      {ω | ε ≤ ‖r n • (μ_est n ω - θ₀) - r n • (θ_hat n ω - θ₀)‖}) atTop (𝓝 0) := by
  have hid_dir : ∀ h : EuclideanSpace ℝ ι,
      Tendsto (fun n ↦ r n • (id (θ₀ + (r n)⁻¹ • h) - id θ₀)) atTop
        (𝓝 ((1 : Matrix ι ι ℝ).toEuclideanLin h)) := by
    intro h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hLAN.eventually_pos] with n hn
    simp [add_sub_cancel_left, smul_inv_smul₀ hn.ne']
  have hcov_id : (1 : Matrix ι ι ℝ) * I₀_mat⁻¹ * (1 : Matrix ι ι ℝ).transpose = I₀_mat⁻¹ := by
    simp
  have hM_opt : multivariateGaussian 0 I₀_mat⁻¹ =
      multivariateGaussian 0 ((1 : Matrix ι ι ℝ) * I₀_mat⁻¹ * (1 : Matrix ι ι ℝ).transpose) := by
    rw [hcov_id]
  have hlin_μ := (hajek_efficiency_iff_asymptotic_linearity hLAN hI₀ hid_dir hReg_μ).mp hM_opt
  have hlin_θ := (hajek_efficiency_iff_asymptotic_linearity hLAN hI₀ hid_dir hReg_θ).mp hM_opt
  have hneg_θ : ∀ ε > 0, Tendsto (fun n ↦ (P n θ₀).real
      {ω | ε ≤ ‖-(r n • (θ_hat n ω - id θ₀) -
        ((1 : Matrix ι ι ℝ) * I₀_mat⁻¹).toEuclideanLin (Δ n ω))‖}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [norm_neg] using hlin_θ ε hε
  have hsum := tendsto_add_varying (P := fun n ↦ P n θ₀) hlin_μ hneg_θ
  intro ε hε
  refine (hsum ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, id_eq]
  have heq_vec :
      r n • (μ_est n ω - θ₀) - ((1 : Matrix ι ι ℝ) * I₀_mat⁻¹).toEuclideanLin (Δ n ω) +
        -(r n • (θ_hat n ω - θ₀) - ((1 : Matrix ι ι ℝ) * I₀_mat⁻¹).toEuclideanLin (Δ n ω)) =
      r n • (μ_est n ω - θ₀) - r n • (θ_hat n ω - θ₀) := by abel
  rw [heq_vec]

/-- **Repaired Lemma `totalvariationconvergencelemma`** (L1873–1899): in a sequential LAN
experiment (`HasLAN atTop P θ₀ r Δ Λ I₀_mat` with `I₀_mat.PosDef`, which follows from continuous
differentiability of `θ ↦ √p(y|θ)` and continuity/invertibility of Fisher information via van der
Vaart Lemma 7.6), if `μ_est` and `θ_hat` are two **locally regular** asymptotically efficient
estimators and `S₁ n` is a sequence of random positive-definite matrices converging entrywise in
`(P n θ₀)`-probability to a positive-definite matrix `S₂`, then
`paperTVDist (multivariateGaussian (r n • (μ_est n ω - θ₀)) (S₁ n ω))
  (multivariateGaussian (r n • (θ_hat n ω - θ₀)) S₂) → 0`
in `(P n θ₀)`-probability. -/
theorem totalvariationconvergencelemma_repaired
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → EuclideanSpace ℝ ι → Measure (Ω n)) [∀ n θ, IsProbabilityMeasure (P n θ)]
    (θ₀ : EuclideanSpace ℝ ι) (r : ℕ → ℝ) (Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (Λ : (n : ℕ) → EuclideanSpace ℝ ι → Ω n → ℝ) (I₀_mat : Matrix ι ι ℝ)
    (μ_est θ_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (S₁ : (n : ℕ) → Ω n → Matrix ι ι ℝ) (S₂ : Matrix ι ι ℝ)
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hReg_μ : IsLocallyRegularEstimator atTop P θ₀ r id μ_est (multivariateGaussian 0 I₀_mat⁻¹))
    (hReg_θ : IsLocallyRegularEstimator atTop P θ₀ r id θ_hat (multivariateGaussian 0 I₀_mat⁻¹))
    (hS₁ : ∀ᶠ n in atTop, ∀ ω, (S₁ n ω).PosDef) (hS₂ : S₂.PosDef)
    (hcov : ∀ i j : ι, ∀ ε > 0,
      Tendsto (fun n ↦ (P n θ₀).real {ω | ε ≤ |S₁ n ω i j - S₂ i j|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n θ₀).real {ω | ε ≤
      paperTVDist (multivariateGaussian (r n • (μ_est n ω - θ₀)) (S₁ n ω))
        (multivariateGaussian (r n • (θ_hat n ω - θ₀)) S₂)}) atTop (𝓝 0) :=
  tendsto_paperTVDist_multivariateGaussian_varying (fun n ↦ P n θ₀)
    (fun n ω ↦ r n • (μ_est n ω - θ₀))
    (fun n ω ↦ r n • (θ_hat n ω - θ₀))
    S₁ S₂ hS₁ hS₂
    (tendsto_diff_of_locallyRegular_efficient hLAN hI₀ hReg_μ hReg_θ)
    hcov

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` instantiating all hypotheses of
`totalvariationconvergencelemma_repaired` with two distinct locally regular efficient estimators
`μ_est ≠ θ_hat` and genuinely varying random covariance matrices `S₁ n ≠ S₂`. -/
theorem exists_repaired_totalvariationconvergencelemma_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
        (hP_prob : ∀ n θ, IsProbabilityMeasure (P n θ))
        (θ₀ : EuclideanSpace ℝ (Fin 2)) (r : ℕ → ℝ)
        (Δ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (Λ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (I₀_mat S₂ : Matrix (Fin 2) (Fin 2) ℝ)
        (μ_est θ_hat : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (S₁ : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
        let _ := hP_prob
        θ₀ ≠ 0 ∧ I₀_mat.PosDef ∧ S₂.PosDef ∧
        (∀ n ω, μ_est n ω ≠ θ_hat n ω) ∧ (∀ n ω, S₁ n ω ≠ S₂) ∧
        HasLAN atTop P θ₀ r Δ Λ I₀_mat ∧
        IsLocallyRegularEstimator atTop P θ₀ r id μ_est (multivariateGaussian 0 I₀_mat⁻¹) ∧
        IsLocallyRegularEstimator atTop P θ₀ r id θ_hat (multivariateGaussian 0 I₀_mat⁻¹) ∧
        (∀ n ω, (S₁ n ω).PosDef) ∧
        (∀ i j : Fin 2, ∀ ε > 0,
          Tendsto (fun n ↦ (P n θ₀).real {ω | ε ≤ |S₁ n ω i j - S₂ i j|}) atTop (𝓝 0)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (P n θ₀).real {ω | ε ≤
          paperTVDist (multivariateGaussian (r n • (μ_est n ω - θ₀)) (S₁ n ω))
            (multivariateGaussian (r n • (θ_hat n ω - θ₀)) S₂)}) atTop (𝓝 0)) := by
  obtain ⟨hnt, P, hP_prob, θ₀, r, Δ, Λ, T_eff, hθ₀_ne, hLAN, -, hReg, -, _⟩ :=
    exists_gaussian_shift_lan_and_regular_estimator_witness
  let _ := hP_prob
  let I₀_mat : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI₀ : I₀_mat.PosDef := Matrix.PosDef.one
  have hI₀_inv : I₀_mat⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [I₀_mat]
  have hReg_θ : IsLocallyRegularEstimator atTop P θ₀ r id T_eff
      (multivariateGaussian 0 I₀_mat⁻¹) := by
    rwa [hI₀_inv]
  let e₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  have he₀_ne : e₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  let μ_est : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ T_eff n ω + ((r n) ^ 2 + 1)⁻¹ • e₀
  have hμ_ne_θ (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : μ_est n ω ≠ T_eff n ω := by
    dsimp [μ_est]
    intro heq
    have h0 : ((r n) ^ 2 + 1)⁻¹ • e₀ = 0 := by simpa using heq
    have hpos : 0 < ((r n) ^ 2 + 1)⁻¹ := inv_pos.mpr (by positivity)
    exact he₀_ne ((smul_eq_zero.mp h0).resolve_left hpos.ne')
  have hshift_zero : Tendsto (fun n ↦ r n • (((r n) ^ 2 + 1)⁻¹ • e₀)) atTop (𝓝 0) := by
    have hscalar : Tendsto (fun n ↦ r n * ((r n) ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
      have h_inv : Tendsto (fun x : ℝ ↦ x * (x ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        refine ⟨max 1 (ε⁻¹ + 1), fun x hx ↦ ?_⟩
        have hx1 : 1 ≤ x := (le_max_left 1 _).trans hx
        have hxε : ε⁻¹ < x := lt_of_lt_of_le (lt_add_one _) ((le_max_right 1 _).trans hx)
        have hx_pos : 0 < x := zero_lt_one.trans_le hx1
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        have hle1 : x * (x ^ 2 + 1)⁻¹ ≤ x⁻¹ := by
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hx_pos]
          nlinarith
        have hlt2 : x⁻¹ < ε := (inv_lt_comm₀ hx_pos hε).mpr hxε
        exact hle1.trans_lt hlt2
      exact h_inv.comp hLAN.tendsto_rate
    simpa [smul_smul] using hscalar.smul_const e₀
  have hReg_μ : IsLocallyRegularEstimator atTop P θ₀ r id μ_est
      (multivariateGaussian 0 I₀_mat⁻¹) := by
    intro h
    have hmeas_μ (n : ℕ) :
        AEMeasurable (fun ω ↦ r n • (μ_est n ω - id (θ₀ + (r n)⁻¹ • h)))
          (P n (θ₀ + (r n)⁻¹ • h)) := by
      have h1 := ((hReg_θ h).forall_aemeasurable n).add_const (r n • (((r n) ^ 2 + 1)⁻¹ • e₀))
      refine h1.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp [μ_est]
      rw [add_sub_right_comm, smul_add]
    refine tendstoInDistribution_of_tendsto_measure_dist_ge (hReg_θ h) hmeas_μ fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, ‖r n • (((r n) ^ 2 + 1)⁻¹ • e₀)‖ < ε :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hshift_zero).eventually (gt_mem_nhds hε)
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    dsimp only
    have hempty : {ω : EuclideanSpace ℝ (Fin 2) |
        ε ≤ dist (r n • (μ_est n ω - id (θ₀ + (r n)⁻¹ • h)))
          (r n • (T_eff n ω - id (θ₀ + (r n)⁻¹ • h)))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hd : dist (r n • (μ_est n ω - id (θ₀ + (r n)⁻¹ • h)))
          (r n • (T_eff n ω - id (θ₀ + (r n)⁻¹ • h))) =
          ‖r n • (((r n) ^ 2 + 1)⁻¹ • e₀)‖ := by
        dsimp [μ_est]
        rw [dist_eq_norm, add_sub_right_comm, smul_add, add_sub_cancel_left]
      rw [hd]; exact hn
    rw [hempty, measureReal_empty]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S₁ : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n _ ↦ ((1 : ℝ) + ((n : ℝ) + 1)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS₁_posDef (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : (S₁ n ω).PosDef := by
    dsimp [S₁]
    have hc : (0 : ℝ) < 1 + ((n : ℝ) + 1)⁻¹ := by positivity
    simpa [Matrix.diagonal_one, Matrix.smul_eq_diagonal_mul] using
      Matrix.PosDef.diagonal fun (_ : Fin 2) ↦ hc
  have hS₁_ne (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : S₁ n ω ≠ S₂ := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    dsimp [S₁, S₂] at h00
    simp only [Matrix.one_apply_eq, mul_one] at h00
    change 1 + ((n : ℝ) + 1)⁻¹ = 1 at h00
    linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hcov (i j : Fin 2) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (P n θ₀).real {ω | ε ≤ |S₁ n ω i j - S₂ i j|}) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [one_div] using h1
    have hev := (tendsto_zero_iff_norm_tendsto_zero.mp hinv).eventually (gt_mem_nhds hε)
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    dsimp only at hn ⊢
    rw [Real.norm_eq_abs] at hn
    have hempty : {ω : EuclideanSpace ℝ (Fin 2) | ε ≤ |S₁ n ω i j - S₂ i j|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      dsimp [S₁, S₂]
      by_cases hij : i = j
      · subst hij
        simpa using hn
      · simp [Matrix.one_apply_ne hij, hε]
    rw [hempty, measureReal_empty]
  exact ⟨hnt, P, hP_prob, θ₀, r, Δ, Λ, I₀_mat, S₂, μ_est, T_eff, S₁,
    hθ₀_ne, hI₀, Matrix.PosDef.one, hμ_ne_θ, hS₁_ne, hLAN, hReg_μ, hReg_θ, hS₁_posDef, hcov,
    totalvariationconvergencelemma_repaired P θ₀ r Δ Λ I₀_mat μ_est T_eff S₁ S₂
      hLAN hI₀ hReg_μ hReg_θ (Eventually.of_forall hS₁_posDef) Matrix.PosDef.one hcov⟩

end RepairedTotalVariationLemma

/-! ### 4. Note 1 Counterexample: Sign-Flipped Hodges Estimator on `N(θ, 1)` (L1873–1879) -/

section HodgesCounterexample

/-- The i.i.d. unit-variance Gaussian location experiment `y₁, …, y_n ~ i.i.d. N(θ, 1)` on
`Fin n → ℝ`. -/
noncomputable def hodgesModel (n : ℕ) (θ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal θ 1

/-- Unfolding lemma for `hodgesModel`. -/
theorem hodgesModel_def (n : ℕ) (θ : ℝ) :
    hodgesModel n θ = Measure.pi fun _ : Fin n ↦ gaussianReal θ 1 :=
  by rfl

/-- Every `hodgesModel n θ` is a Borel probability measure on `Fin n → ℝ`. -/
scoped instance instIsProbabilityMeasureHodgesModel (n : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (hodgesModel n θ) := by
  rw [hodgesModel_def]; infer_instance

/-- **Regularity Hypothesis 1 of Lemma `totalvariationconvergencelemma` (L1875)**: for every
observation `y : ℝ`, the map `θ ↦ √(gaussianPDFReal θ 1 y)` is continuously differentiable
(`ContDiff ℝ 1`, indeed `C^∞`). -/
theorem contDiff_sqrt_gaussianPDFReal (y : ℝ) :
    ContDiff ℝ 1 (fun θ : ℝ ↦ Real.sqrt (gaussianPDFReal θ 1 y)) := by
  have heq : (fun θ : ℝ ↦ Real.sqrt (gaussianPDFReal θ 1 y)) =
      fun θ : ℝ ↦ (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ * Real.exp (-(y - θ) ^ 2 / 4) := by
    ext θ
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv]
    congr 1
    have hexp : Real.exp (-(y - θ) ^ 2 / 2) = (Real.exp (-(y - θ) ^ 2 / 4)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp, Real.sqrt_sq (Real.exp_nonneg _)]
  rw [heq]
  fun_prop

/-- **Regularity Hypothesis 2 of Lemma `totalvariationconvergencelemma` (L1875)**: in the unit-
variance Gaussian location model `p(y|θ) = gaussianPDFReal θ 1 y`, the Fisher information
`I(θ) = ∫ y, (deriv (fun t ↦ log p(y|t)) θ) ^ 2 ∂N(θ, 1)` exists and equals `1` for every `θ : ℝ`
(hence is continuous in `θ` and invertible at `θ₀ = 0`). -/
theorem fisherInfo_gaussianReal_unit (θ : ℝ) :
    Integrable (fun y : ℝ ↦ (deriv (fun t : ℝ ↦ Real.log (gaussianPDFReal t 1 y)) θ) ^ 2)
      (gaussianReal θ 1) ∧
    (∫ y : ℝ, (deriv (fun t : ℝ ↦ Real.log (gaussianPDFReal t 1 y)) θ) ^ 2 ∂gaussianReal θ 1) = 1 ∧
    Continuous (fun _ : ℝ ↦ (1 : ℝ)) ∧ (1 : ℝ) ≠ 0 := by
  have hlog (y t : ℝ) : Real.log (gaussianPDFReal t 1 y) =
      Real.log ((Real.sqrt (2 * Real.pi))⁻¹) - (y - t) ^ 2 / 2 := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hscore (y : ℝ) :
      deriv (fun t : ℝ ↦ Real.log (gaussianPDFReal t 1 y)) θ = y - θ := by
    have hfun : (fun t : ℝ ↦ Real.log (gaussianPDFReal t 1 y)) =
        fun t : ℝ ↦ Real.log ((Real.sqrt (2 * Real.pi))⁻¹) - (y - t) ^ 2 / 2 :=
      funext (hlog y)
    rw [hfun]
    let c₀ : ℝ := Real.log ((Real.sqrt (2 * Real.pi))⁻¹)
    have hpoly : (fun t : ℝ ↦ c₀ - (y - t) ^ 2 / 2) =
        fun t : ℝ ↦ (c₀ - y ^ 2 / 2) + y * t - (2⁻¹ : ℝ) * t ^ 2 := by
      ext t; ring
    change deriv (fun t : ℝ ↦ c₀ - (y - t) ^ 2 / 2) θ = y - θ
    rw [hpoly]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (c₀ - y ^ 2 / 2) + y * t) (0 + y * 1) θ :=
      (hasDerivAt_const θ (c₀ - y ^ 2 / 2)).add ((hasDerivAt_id θ).const_mul y)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (2⁻¹ : ℝ) * t ^ 2) ((2⁻¹ : ℝ) * (2 * θ ^ 1)) θ :=
      (hasDerivAt_pow 2 θ).const_mul (2⁻¹ : ℝ)
    have hd := hd1.sub hd2
    have hd' : HasDerivAt (fun t : ℝ ↦ (c₀ - y ^ 2 / 2) + y * t - (2⁻¹ : ℝ) * t ^ 2)
        (y - θ) θ := by
      convert hd using 1; ring
    exact hd'.deriv
  simp_rw [hscore]
  have hmem : MemLp id 2 (gaussianReal θ 1) := memLp_id_gaussianReal 2
  refine ⟨integrable_sub_sq_of_memLp_two hmem θ, ?_, continuous_const, one_ne_zero⟩
  rw [integral_sub_sq_eq_variance_add_sq hmem θ, variance_id_gaussianReal,
    integral_id_gaussianReal, sub_self]
  norm_num

/-- Sample mean (maximum likelihood estimator) `ȳ_n = n⁻¹ * ∑ i, y_i` on `Fin n → ℝ`. -/
noncomputable def hodgesMLE (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, y i

/-- Unfolding lemma for `hodgesMLE`. -/
theorem hodgesMLE_def (n : ℕ) (y : Fin n → ℝ) :
    hodgesMLE n y = (n : ℝ)⁻¹ * ∑ i : Fin n, y i :=
  by rfl

/-- Sign-flipped Hodges estimator: equals `-hodgesMLE n y` on the shrinking neighborhood
`|hodgesMLE n y| ^ 4 ≤ n⁻¹` (i.e. `|ȳ_n| ≤ n^(-1/4)` for `n ≥ 1`), and `hodgesMLE n y` otherwise. -/
noncomputable def hodgesFlipped (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  if |hodgesMLE n y| ^ 4 ≤ (n : ℝ)⁻¹ then -hodgesMLE n y else hodgesMLE n y

/-- Unfolding lemma for `hodgesFlipped`. -/
theorem hodgesFlipped_def (n : ℕ) (y : Fin n → ℝ) :
    hodgesFlipped n y =
      if |hodgesMLE n y| ^ 4 ≤ (n : ℝ)⁻¹ then -hodgesMLE n y else hodgesMLE n y :=
  by rfl

/-- Exact finite-sample law of the centered, `√n`-rescaled sample mean: for every `n ≥ 1` and
every `θ : ℝ`, `y ↦ √n * (hodgesMLE n y - θ)` has exact law `gaussianReal 0 1` under
`hodgesModel n θ`. -/
theorem hasLaw_sqrt_mul_hodgesMLE_sub {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    HasLaw (fun y : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - θ))
      (gaussianReal 0 1) (hodgesModel n θ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let e1 : ℝ → EuclideanSpace ℝ (Fin 1) := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘ Function.const _
  have he1_meas : Measurable e1 :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  let X : Fin n → (Fin n → ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun i y ↦ e1 (y i - θ)
  have hindep : iIndepFun X (hodgesModel n θ) := by
    rw [hodgesModel_def]
    exact (iIndepFun_pi (X := fun _ : Fin n ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).comp
      (fun _ z ↦ e1 (z - θ)) (fun _ ↦ he1_meas.comp (measurable_id.sub measurable_const))
  have h1_law : ∀ i : Fin n,
      HasLaw (X i) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) (hodgesModel n θ) := by
    intro i
    have hcoord : HasLaw (fun y : Fin n → ℝ ↦ y i) (gaussianReal θ 1) (hodgesModel n θ) := by
      rw [hodgesModel_def]
      exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal θ 1) i).hasLaw
    have hsub : HasLaw (fun y : Fin n → ℝ ↦ y i - θ) (gaussianReal 0 1) (hodgesModel n θ) := by
      simpa [sub_self] using gaussianReal_sub_const hcoord θ
    have hmep : (gaussianReal 0 1).map e1 =
        multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
      have hpi : (Measure.pi fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1).map (fun f : Fin 1 → ℝ ↦ f 0) =
          gaussianReal 0 1 :=
        (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1) 0).map_eq
      rw [← hpi, Measure.map_map he1_meas (measurable_pi_apply 0)]
      refine congrArg (Measure.map · _) (funext fun f ↦ ?_)
      ext j; fin_cases j; rfl
    refine ⟨(he1_meas.comp ((measurable_pi_apply i).sub measurable_const)).aemeasurable, ?_⟩
    have hcomp : X i = e1 ∘ (fun y : Fin n → ℝ ↦ y i - θ) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable he1_meas.aemeasurable hsub.aemeasurable,
      hsub.map_eq, hmep]
  have hsum_mat : (∑ _ : Fin n, (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext j k
    simp [Matrix.one_apply]
  have hsum_law : HasLaw (∑ i : Fin n, X i)
      (multivariateGaussian 0 ((n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) (hodgesModel n θ) := by
    have h := hindep.hasLaw_sum_multivariateGaussian_zero h1_law (fun _ ↦ Matrix.PosSemidef.one)
    rwa [hsum_mat] at h
  let proj : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ (Real.sqrt (n : ℝ))⁻¹ * v 0
  have hproj_meas : Measurable proj := by dsimp [proj]; fun_prop
  have hmap_proj : (multivariateGaussian 0 ((n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map proj =
      gaussianReal 0 1 := by
    let e0 : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ : Fin 1 ↦ (Real.sqrt (n : ℝ))⁻¹
    have hproj_eq : proj = fun v : EuclideanSpace ℝ (Fin 1) ↦ ⟪v, e0⟫ := by
      ext v
      simp [proj, e0, PiLp.inner_apply]
    rw [hproj_eq]
    have hpsd : ((n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul hn_pos.le
    have hlaw_inner := hasLaw_inner_right_multivariateGaussian hpsd
      (HasLaw.id (μ := multivariateGaussian 0 ((n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) e0
    have hv : (⟨e0.ofLp ⬝ᵥ ((n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec e0.ofLp,
        hpsd.dotProduct_mulVec_nonneg e0.ofLp⟩ : ℝ≥0) = 1 := by
      apply NNReal.coe_injective
      change e0.ofLp ⬝ᵥ ((n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec e0.ofLp = 1
      simp only [e0, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_one, Matrix.one_apply_eq, mul_one]
      have hsq : (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) =
          (n : ℝ) * ((Real.sqrt (n : ℝ)) ^ 2)⁻¹ := by ring
      rw [hsq, Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
    rw [inner_zero_left, hv] at hlaw_inner
    exact hlaw_inner.map_eq
  have hfun_eq : (fun y : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - θ)) =
      proj ∘ (∑ i : Fin n, X i) := by
    ext y
    have hsum_eval : ((∑ i : Fin n, X i) y) 0 = (∑ i : Fin n, y i) - (n : ℝ) * θ := by
      have h1 : ((∑ i : Fin n, X i) y) 0 = ∑ i : Fin n, (X i y) 0 := by
        simp [Finset.sum_apply]
      rw [h1]
      have h2 : ∀ i : Fin n, (X i y) 0 = y i - θ := fun _ ↦ rfl
      simp_rw [h2]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    dsimp only [Function.comp_apply, proj, hodgesMLE]
    rw [hsum_eval]
    have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hnsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * ∑ x, y x - θ)
        = (Real.sqrt (n : ℝ))⁻¹ * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((n : ℝ)⁻¹ * ∑ x, y x - θ)) := by
            field_simp [hsqrt]
      _ = (Real.sqrt (n : ℝ))⁻¹ * (∑ x, y x - (n : ℝ) * θ) := by
            rw [hnsq]; congr 1; field_simp [hn_pos.ne']
  rw [hfun_eq]
  exact ⟨hproj_meas.aemeasurable.comp_aemeasurable hsum_law.aemeasurable,
    by rw [← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hsum_law.aemeasurable,
      hsum_law.map_eq, hmap_proj]⟩

private lemma measurable_hodgesMLE (n : ℕ) : Measurable (hodgesMLE n) := by
  have heq : hodgesMLE n = fun y : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y i :=
    funext (hodgesMLE_def n)
  rw [heq]; fun_prop

/-- **Asymptotic efficiency of `hodgesMLE` at EVERY `θ ∈ ℝ`** (Eq. `efficiency`, L718):
`√n * (hodgesMLE n y - θ) →_d N(0, 1)` under `hodgesModel n θ`. -/
theorem hodgesMLE_asymptotically_efficient (θ : ℝ) :
    TendstoInDistribution (fun n (y : Fin n → ℝ) ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - θ))
      atTop (id : ℝ → ℝ) (fun n ↦ hodgesModel n θ) (gaussianReal 0 1) := by
  have hmeas (n : ℕ) :
      AEMeasurable (fun y : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - θ))
        (hodgesModel n θ) :=
    (measurable_const.mul ((measurable_hodgesMLE n).sub measurable_const)).aemeasurable
  refine ⟨hmeas, aemeasurable_id, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
  exact ((hasLaw_sqrt_mul_hodgesMLE_sub hn θ).map_eq).symm

/-- **Asymptotic efficiency of `hodgesFlipped` at EVERY `θ ∈ ℝ`** (Eq. `efficiency`, L718):
despite failing local regularity at `0`, the sign-flipped Hodges estimator satisfies
`√n * (hodgesFlipped n y - θ) →_d N(0, 1)` pointwise for every `θ : ℝ`. -/
theorem hodgesFlipped_asymptotically_efficient (θ : ℝ) :
    TendstoInDistribution (fun n (y : Fin n → ℝ) ↦ Real.sqrt (n : ℝ) * (hodgesFlipped n y - θ))
      atTop (id : ℝ → ℝ) (fun n ↦ hodgesModel n θ) (gaussianReal 0 1) := by
  have hmeas_flip (n : ℕ) :
      AEMeasurable (fun y : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * (hodgesFlipped n y - θ))
        (hodgesModel n θ) := by
    have hm : Measurable (hodgesMLE n) := measurable_hodgesMLE n
    have habs4 : Measurable (fun y : Fin n → ℝ ↦ |hodgesMLE n y| ^ 4) :=
      (continuous_abs.measurable.comp hm).pow_const 4
    have hf : Measurable (hodgesFlipped n) := by
      have heq : hodgesFlipped n =
          fun y ↦ if |hodgesMLE n y| ^ 4 ≤ (n : ℝ)⁻¹ then -hodgesMLE n y else hodgesMLE n y :=
        funext (hodgesFlipped_def n)
      rw [heq]
      exact Measurable.ite (measurableSet_le habs4 measurable_const) hm.neg hm
    exact (measurable_const.mul (hf.sub measurable_const)).aemeasurable
  have habs_meas : Measurable (fun z : ℝ ↦ |z|) := continuous_abs.measurable
  by_cases hθ : θ = 0
  · subst hθ
    have hneg_eff : TendstoInDistribution
        (fun n (y : Fin n → ℝ) ↦ -(Real.sqrt (n : ℝ) * (hodgesMLE n y - 0)))
        atTop (id : ℝ → ℝ) (fun n ↦ hodgesModel n 0) (gaussianReal 0 1) := by
      have hraw := (hodgesMLE_asymptotically_efficient 0).continuous_comp continuous_neg
      have hsymm : (gaussianReal 0 1).map ((fun x : ℝ ↦ -x) ∘ id) = (gaussianReal 0 1).map id := by
        rw [Function.comp_id, Measure.map_id, gaussianReal_map_neg, neg_zero]
      have hpm : (⟨(gaussianReal 0 1).map ((fun x : ℝ ↦ -x) ∘ id), inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective hsymm
      exact ⟨hraw.forall_aemeasurable, aemeasurable_id, hpm ▸ hraw.tendsto⟩
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hneg_eff hmeas_flip fun ε hε ↦ ?_
    have htail : Tendsto (fun n : ℕ ↦ (gaussianReal 0 1).real {z : ℝ | (n : ℝ) < |z| ^ 4})
        atTop (𝓝 0) := by
      have hint4 : Integrable (fun z : ℝ ↦ |z| ^ 4) (gaussianReal 0 1) := by
        have hmem4 : MemLp id 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
        have h := hmem4.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        simpa [Real.norm_eq_abs] using h
      have hinv : Tendsto (fun n : ℕ ↦ (∫ z : ℝ, |z| ^ 4 ∂gaussianReal 0 1) * (n : ℝ)⁻¹)
          atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (∫ z : ℝ, |z| ^ 4 ∂gaussianReal 0 1)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hinv
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hmeas_set : MeasurableSet {z : ℝ | (n : ℝ) < |z| ^ 4} :=
        measurableSet_lt measurable_const (habs_meas.pow_const 4)
      have hmarkov : (n : ℝ) * (gaussianReal 0 1).real {z : ℝ | (n : ℝ) < |z| ^ 4} ≤
          ∫ z : ℝ, |z| ^ 4 ∂gaussianReal 0 1 := by
        calc (n : ℝ) * (gaussianReal 0 1).real {z : ℝ | (n : ℝ) < |z| ^ 4}
            = ∫ _ in {z : ℝ | (n : ℝ) < |z| ^ 4}, (n : ℝ) ∂gaussianReal 0 1 := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ z in {z : ℝ | (n : ℝ) < |z| ^ 4}, |z| ^ 4 ∂gaussianReal 0 1 :=
                setIntegral_mono_on integrableOn_const hint4.integrableOn hmeas_set
                  fun z hz ↦ le_of_lt hz
          _ ≤ ∫ z : ℝ, |z| ^ 4 ∂gaussianReal 0 1 :=
                setIntegral_le_integral hint4 (ae_of_all _ fun z ↦ by positivity)
      exact (le_mul_inv_iff₀ hn_pos).mpr (by linarith)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htail
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlaw_n := hasLaw_sqrt_mul_hodgesMLE_sub hn 0
    have hmeas_z : Measurable (fun y : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - 0)) :=
      measurable_const.mul ((measurable_hodgesMLE n).sub measurable_const)
    have hmeas_gt : MeasurableSet {z : ℝ | (n : ℝ) < |z| ^ 4} :=
      measurableSet_lt measurable_const (habs_meas.pow_const 4)
    have hpull : (gaussianReal 0 1).real {z : ℝ | (n : ℝ) < |z| ^ 4} =
        (hodgesModel n 0).real
          {y : Fin n → ℝ | (n : ℝ) < |Real.sqrt (n : ℝ) * (hodgesMLE n y - 0)| ^ 4} := by
      rw [← hlaw_n.map_eq, map_measureReal_apply hmeas_z hmeas_gt]
      rfl
    rw [hpull]
    refine measureReal_mono fun y hy ↦ ?_
    simp only [Set.mem_ofPred_eq, sub_zero] at hy ⊢
    by_contra! hle_n
    have hsmall : |hodgesMLE n y| ^ 4 ≤ (n : ℝ)⁻¹ := by
      have hpow : |Real.sqrt (n : ℝ) * hodgesMLE n y| ^ 4 =
          (n : ℝ) ^ 2 * |hodgesMLE n y| ^ 4 := by
        rw [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h4 : (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
        rw [h4, Real.sq_sqrt hn_pos.le]
      rw [hpow] at hle_n
      rw [← one_div, le_div_iff₀ hn_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [pow_nonneg (abs_nonneg (hodgesMLE n y)) 4]
    have hflip : hodgesFlipped n y = -hodgesMLE n y := by
      rw [hodgesFlipped_def, ite_eq_left hsmall]
    rw [hflip, mul_neg, dist_self] at hy
    exact not_lt_of_ge hy hε
  · refine tendstoInDistribution_of_tendsto_measure_dist_ge
      (hodgesMLE_asymptotically_efficient θ) hmeas_flip fun ε hε ↦ ?_
    have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
    have htail : Tendsto (fun n : ℕ ↦ 4 / (θ ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (4 / θ ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 ((4 / θ ^ 2) * 0)) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 / θ ^ 2)
      rw [mul_zero] at h1
      exact h1.congr fun n ↦ by ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htail
    have hev_small : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ < (|θ| / 2) ^ 4 :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop 1, hev_small] with n hn hn_small
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlaw_n := hasLaw_sqrt_mul_hodgesMLE_sub hn θ
    have hmeas_z : Measurable (fun y : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - θ)) :=
      measurable_const.mul ((measurable_hodgesMLE n).sub measurable_const)
    let thresh : ℝ := (|θ| / 2) * Real.sqrt (n : ℝ)
    have hthresh_pos : 0 < thresh := by dsimp [thresh]; positivity
    have hsub : {y : Fin n → ℝ |
        ε ≤ dist (Real.sqrt (n : ℝ) * (hodgesFlipped n y - θ))
          (Real.sqrt (n : ℝ) * (hodgesMLE n y - θ))} ⊆
        {y : Fin n → ℝ | thresh ≤ |Real.sqrt (n : ℝ) * (hodgesMLE n y - θ)|} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      have hsmall : |hodgesMLE n y| ^ 4 ≤ (n : ℝ)⁻¹ := by
        by_contra hnot
        have hflip : hodgesFlipped n y = hodgesMLE n y := by
          rw [hodgesFlipped_def, ite_eq_right hnot]
        rw [hflip, dist_self] at hy
        exact not_lt_of_ge hy hε
      have habs_ybar : |hodgesMLE n y| ≤ |θ| / 2 := by
        have hlt4 : |hodgesMLE n y| ^ 4 < (|θ| / 2) ^ 4 := hsmall.trans_lt hn_small
        by_contra! hgt
        have hge4 : (|θ| / 2) ^ 4 ≤ |hodgesMLE n y| ^ 4 :=
          pow_le_pow_left₀ (by positivity) hgt.le 4
        exact not_lt_of_ge hge4 hlt4
      have hdiff_ge : |θ| / 2 ≤ |hodgesMLE n y - θ| := by
        have htri : |θ| ≤ |hodgesMLE n y - θ| + |hodgesMLE n y| := by
          calc |θ| = |θ - hodgesMLE n y + hodgesMLE n y| := by ring_nf
            _ ≤ |θ - hodgesMLE n y| + |hodgesMLE n y| := abs_add_le _ _
            _ = |hodgesMLE n y - θ| + |hodgesMLE n y| := by rw [abs_sub_comm]
        linarith
      dsimp [thresh]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_left hdiff_ge (Real.sqrt_nonneg _)
    have hmeas_ge : MeasurableSet {z : ℝ | thresh ≤ |z|} :=
      measurableSet_le measurable_const habs_meas
    have hpull : (hodgesModel n θ).real
        {y : Fin n → ℝ | thresh ≤ |Real.sqrt (n : ℝ) * (hodgesMLE n y - θ)|} =
        (gaussianReal 0 1).real {z : ℝ | thresh ≤ |z|} := by
      rw [← hlaw_n.map_eq, map_measureReal_apply hmeas_z hmeas_ge]
      rfl
    calc (hodgesModel n θ).real {y |
          ε ≤ dist (Real.sqrt (n : ℝ) * (hodgesFlipped n y - θ))
            (Real.sqrt (n : ℝ) * (hodgesMLE n y - θ))}
        ≤ (gaussianReal 0 1).real {z : ℝ | thresh ≤ |z|} :=
          (measureReal_mono hsub).trans_eq hpull
      _ ≤ 4 / (θ ^ 2 * (n : ℝ)) := by
          have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
            (memLp_id_gaussianReal 2).integrable_sq
          have hint2_val : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
            have h := integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2)
              (P := gaussianReal 0 1) 0
            simpa using h
          have hmarkov : thresh ^ 2 * (gaussianReal 0 1).real {z : ℝ | thresh ≤ |z|} ≤ 1 := by
            rw [← hint2_val]
            calc thresh ^ 2 * (gaussianReal 0 1).real {z : ℝ | thresh ≤ |z|}
                = ∫ _ in {z : ℝ | thresh ≤ |z|}, thresh ^ 2 ∂gaussianReal 0 1 := by
                    rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ ∫ z in {z : ℝ | thresh ≤ |z|}, z ^ 2 ∂gaussianReal 0 1 :=
                    setIntegral_mono_on integrableOn_const hint2.integrableOn hmeas_ge fun z hz ↦ by
                      have h1 : thresh ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ hthresh_pos.le hz 2
                      simpa [sq_abs] using h1
              _ ≤ ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 :=
                    setIntegral_le_integral hint2 (ae_of_all _ fun z ↦ sq_nonneg z)
          have htsq : thresh ^ 2 = θ ^ 2 * (n : ℝ) / 4 := by
            dsimp [thresh]
            rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hn_pos.le]
            ring
          rw [htsq] at hmarkov
          have hpos_den : 0 < θ ^ 2 * (n : ℝ) := mul_pos (sq_pos_of_ne_zero hθ) hn_pos
          rw [le_div_iff₀ hpos_den]
          linarith

/-- Strict positivity of standard Gaussian mass on any closed interval `[a, b]` with `a < b`. -/
private lemma gaussianReal_measureReal_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1).real (Set.Icc a b) := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc a b)]
  have hint_pos : 0 < ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x := by
    let B := max (a ^ 2) (b ^ 2)
    let c := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-B / 2)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hle_on : ∀ x ∈ Set.Icc a b, c ≤ gaussianPDFReal 0 1 x := by
      intro x hx
      rw [gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx2 : x ^ 2 ≤ B := by
        dsimp [B]
        rcases le_total 0 x with hx0 | hx0
        · have hxb : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
          exact hxb.trans (le_max_right _ _)
        · have hxa : (-x) ^ 2 ≤ (-a) ^ 2 :=
            pow_le_pow_left₀ (neg_nonneg.mpr hx0) (neg_le_neg hx.1) 2
          simpa using hxa.trans (le_max_left _ _)
      linarith
    have hvol_fin : (volume : Measure ℝ) (Set.Icc a b) < ∞ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b) volume :=
      integrableOn_const hvol_fin.ne
    calc 0 < (b - a) * c := mul_pos (sub_pos.mpr hab) hc_pos
      _ = ∫ _ in Set.Icc a b, c := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
      _ ≤ ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x :=
            setIntegral_mono_on hint_c (integrable_gaussianPDFReal 0 1).integrableOn
              measurableSet_Icc hle_on
  exact ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr hint_pos).ne' ENNReal.ofReal_ne_top

/-- Uniform total-variation separation between `gaussianReal (-a) 1` and `gaussianReal a 1` for
all `a ≥ 1`: `paperTVDist (gaussianReal (-a) 1) (gaussianReal a 1) ≥ N(0, 1)([-1, 1]) > 0`. -/
theorem measureReal_Icc_le_paperTVDist_gaussianReal_neg {a : ℝ} (ha : 1 ≤ a) :
    (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) ≤
      paperTVDist (gaussianReal (-a) 1) (gaussianReal a 1) := by
  have htv := abs_measureReal_sub_le_paperTVDist (gaussianReal a 1) (gaussianReal (-a) 1)
    (s := Set.Ici (0 : ℝ)) measurableSet_Ici
  rw [paperTVDist_comm (gaussianReal a 1)] at htv
  have hshift (m : ℝ) :
      (gaussianReal m 1).real (Set.Ici (0 : ℝ)) = (gaussianReal 0 1).real (Set.Ici (-m)) := by
    have hm : gaussianReal m 1 = (gaussianReal 0 1).map (· + m) := by
      simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) m).symm
    rw [hm, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1; ext z; simp [neg_le_iff_add_nonneg]
  rw [hshift a, hshift (-a), neg_neg] at htv
  have hdiff : (gaussianReal 0 1).real (Set.Ici (-a)) - (gaussianReal 0 1).real (Set.Ici a) =
      (gaussianReal 0 1).real (Set.Ico (-a) a) := by
    have hunion : Set.Ico (-a) a ∪ Set.Ici a = Set.Ici (-a) :=
      Set.Ico_union_Ici_eq_Ici (by linarith)
    have hdisj : Disjoint (Set.Ico (-a) a) (Set.Ici a) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hx.2 hy
    have hadd := measureReal_union hdisj measurableSet_Ici (μ := gaussianReal 0 1)
    rw [hunion] at hadd
    linarith
  have hmono : (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) ≤
      (gaussianReal 0 1).real (Set.Ico (-a) a) := by
    have _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h1_zero : (gaussianReal 0 1).real ({1} : Set ℝ) = 0 := by
      simp [Measure.real]
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Ico (-a) a ∪ {1} := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨by linarith [hx.1], hlt.trans_le ha⟩
    calc (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1)
        ≤ (gaussianReal 0 1).real (Set.Ico (-a) a ∪ {1}) := measureReal_mono hsub
      _ ≤ (gaussianReal 0 1).real (Set.Ico (-a) a) + (gaussianReal 0 1).real ({1} : Set ℝ) :=
          measureReal_union_le _ _
      _ = (gaussianReal 0 1).real (Set.Ico (-a) a) := by rw [h1_zero, add_zero]
  have hle_abs : (gaussianReal 0 1).real (Set.Ico (-a) a) ≤
      |(gaussianReal 0 1).real (Set.Ici (-a)) - (gaussianReal 0 1).real (Set.Ici a)| := by
    rw [hdiff]
    exact le_abs_self _
  exact hmono.trans (hle_abs.trans htv)

/-- **Note 1 Counterexample (`gaussianReal` form, L1873–1879)**:
in the i.i.d. `N(θ, 1)` model `hodgesModel`,
1. `θ ↦ √p(y|θ)` is continuously differentiable for every `y ∈ ℝ`,
2. Fisher information `I(θ) = 1` exists, is continuous in `θ`, and is invertible at `θ₀ = 0`,
3. both `hodgesFlipped` and `hodgesMLE` are asymptotically efficient at **every** `θ ∈ ℝ`,
4. yet at `θ₀ = 0` with deterministic positive-definite variance `1`, there exists `ε₀ > 0` such
   that `P_{n, 0}(paperTVDist (N(√n (hodgesFlipped - 0), 1)) (N(√n (hodgesMLE - 0), 1)) ≥ ε₀)`
   does **not** converge to `0` as `n → ∞`. -/
theorem erratum_totalvariationconvergencelemma_counterexample :
    (∀ y : ℝ, ContDiff ℝ 1 (fun θ : ℝ ↦ Real.sqrt (gaussianPDFReal θ 1 y))) ∧
    (∀ θ : ℝ,
      (∫ y : ℝ, (deriv (fun t : ℝ ↦ Real.log (gaussianPDFReal t 1 y)) θ) ^ 2
        ∂gaussianReal θ 1) = 1) ∧
    (∀ θ : ℝ, TendstoInDistribution
      (fun n (y : Fin n → ℝ) ↦ Real.sqrt (n : ℝ) * (hodgesFlipped n y - θ))
      atTop (id : ℝ → ℝ) (fun n ↦ hodgesModel n θ) (gaussianReal 0 1)) ∧
    (∀ θ : ℝ, TendstoInDistribution
      (fun n (y : Fin n → ℝ) ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - θ))
      atTop (id : ℝ → ℝ) (fun n ↦ hodgesModel n θ) (gaussianReal 0 1)) ∧
    ∃ ε₀ > 0, ¬ Tendsto (fun n ↦ (hodgesModel n 0).real {y : Fin n → ℝ |
      ε₀ ≤ paperTVDist
        (gaussianReal (Real.sqrt (n : ℝ) * (hodgesFlipped n y - 0)) 1)
        (gaussianReal (Real.sqrt (n : ℝ) * (hodgesMLE n y - 0)) 1)}) atTop (𝓝 0) := by
  refine ⟨contDiff_sqrt_gaussianPDFReal,
    fun θ ↦ (fisherInfo_gaussianReal_unit θ).2.1,
    hodgesFlipped_asymptotically_efficient,
    hodgesMLE_asymptotically_efficient, ?_⟩
  let ε₀ : ℝ := (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1)
  have hε₀_pos : 0 < ε₀ := gaussianReal_measureReal_Icc_pos (by norm_num)
  let p₀ : ℝ := (gaussianReal 0 1).real (Set.Icc (1 : ℝ) 2)
  have hp₀_pos : 0 < p₀ := gaussianReal_measureReal_Icc_pos (by norm_num)
  refine ⟨ε₀, hε₀_pos, fun htend ↦ ?_⟩
  have hev_lt := htend.eventually (gt_mem_nhds hp₀_pos)
  obtain ⟨n, hn16, hlt_p₀⟩ := (eventually_ge_atTop 16 |>.and hev_lt).exists
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn16_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlaw_n := hasLaw_sqrt_mul_hodgesMLE_sub hn1 0
  have hmeas_z : Measurable (fun y : Fin n → ℝ ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - 0)) :=
    measurable_const.mul ((measurable_hodgesMLE n).sub measurable_const)
  have hp₀_eq : p₀ = (hodgesModel n 0).real
      {y : Fin n → ℝ | Real.sqrt (n : ℝ) * (hodgesMLE n y - 0) ∈ Set.Icc (1 : ℝ) 2} := by
    dsimp [p₀]
    rw [← hlaw_n.map_eq, map_measureReal_apply hmeas_z measurableSet_Icc]
    rfl
  have hsub : {y : Fin n → ℝ | Real.sqrt (n : ℝ) * (hodgesMLE n y - 0) ∈ Set.Icc (1 : ℝ) 2} ⊆
      {y : Fin n → ℝ | ε₀ ≤ paperTVDist
        (gaussianReal (Real.sqrt (n : ℝ) * (hodgesFlipped n y - 0)) 1)
        (gaussianReal (Real.sqrt (n : ℝ) * (hodgesMLE n y - 0)) 1)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_zero] at hy ⊢
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hybar_nn : 0 ≤ hodgesMLE n y :=
      nonneg_of_mul_nonneg_right (by linarith [hy.1]) hsqrt_pos
    have hybar_le : |hodgesMLE n y| ≤ 2 / Real.sqrt (n : ℝ) := by
      rw [abs_of_nonneg hybar_nn, le_div_iff₀' hsqrt_pos]
      exact hy.2
    have hsmall : |hodgesMLE n y| ^ 4 ≤ (n : ℝ)⁻¹ := by
      have hpow : |hodgesMLE n y| ^ 4 ≤ (2 / Real.sqrt (n : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) hybar_le 4
      have hrhs : (2 / Real.sqrt (n : ℝ)) ^ 4 = 16 / (n : ℝ) ^ 2 := by
        rw [div_pow]
        have h4 : (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
        rw [h4, Real.sq_sqrt hn_pos.le]
        norm_num
      have h16_le : 16 / (n : ℝ) ^ 2 ≤ (n : ℝ)⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith
      exact hpow.trans (hrhs.trans_le h16_le)
    have hflip : hodgesFlipped n y = -hodgesMLE n y := by
      rw [hodgesFlipped_def, ite_eq_left hsmall]
    rw [hflip, mul_neg]
    exact measureReal_Icc_le_paperTVDist_gaussianReal_neg hy.1
  have hp₀_le : p₀ ≤ (hodgesModel n 0).real {y : Fin n → ℝ | ε₀ ≤ paperTVDist
      (gaussianReal (Real.sqrt (n : ℝ) * (hodgesFlipped n y - 0)) 1)
      (gaussianReal (Real.sqrt (n : ℝ) * (hodgesMLE n y - 0)) 1)} :=
    hp₀_eq.trans_le (measureReal_mono hsub)
  exact not_lt_of_ge hp₀_le hlt_p₀

/-- **Note 1 Counterexample (`multivariateGaussian` form on `EuclideanSpace ℝ (Fin 1)`)**:
direct refutation on `multivariateGaussian` matching the matrix-Gaussian signature of L1877 with
`S₁ = S₂ = 1 : Matrix (Fin 1) (Fin 1) ℝ`. -/
theorem erratum_totalvariationconvergencelemma_multivariate_counterexample :
    ∃ ε₀ > 0, ¬ Tendsto (fun n ↦ (hodgesModel n 0).real {y : Fin n → ℝ |
      ε₀ ≤ paperTVDist
        (multivariateGaussian
          (toLp 2 fun _ : Fin 1 ↦ Real.sqrt (n : ℝ) * (hodgesFlipped n y - 0))
          (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (multivariateGaussian
          (toLp 2 fun _ : Fin 1 ↦ Real.sqrt (n : ℝ) * (hodgesMLE n y - 0))
          (1 : Matrix (Fin 1) (Fin 1) ℝ))}) atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, ε₀, hε₀_pos, hnot⟩ := erratum_totalvariationconvergencelemma_counterexample
  refine ⟨ε₀, hε₀_pos, fun htend ↦ hnot ?_⟩
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) htend
  refine measureReal_mono fun y hy ↦ ?_
  simp only [Set.mem_ofPred_eq] at hy ⊢
  let m₁ : ℝ := Real.sqrt (n : ℝ) * (hodgesFlipped n y - 0)
  let m₂ : ℝ := Real.sqrt (n : ℝ) * (hodgesMLE n y - 0)
  have hproj (m : ℝ) :
      (multivariateGaussian (toLp 2 fun _ : Fin 1 ↦ m) (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
        (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) = gaussianReal m 1 := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal m 1) 0).map_eq
  refine hy.trans ?_
  rw [paperTVDist_eq_iSup_abs_measureReal_sub (gaussianReal m₁ 1) (gaussianReal m₂ 1)]
  refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
  have hpre : MeasurableSet ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ⁻¹' s) :=
    hs.preimage (by fun_prop)
  have heval1 : (gaussianReal m₁ 1).real s =
      (multivariateGaussian (toLp 2 fun _ : Fin 1 ↦ m₁) 1).real
        ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ⁻¹' s) := by
    rw [← hproj m₁, map_measureReal_apply (by fun_prop) hs]
  have heval2 : (gaussianReal m₂ 1).real s =
      (multivariateGaussian (toLp 2 fun _ : Fin 1 ↦ m₂) 1).real
        ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ⁻¹' s) := by
    rw [← hproj m₂, map_measureReal_apply (by fun_prop) hs]
  rw [heval1, heval2]
  exact abs_measureReal_sub_le_paperTVDist _ _ hpre

end HodgesCounterexample

end Papers.arxiv_2507_17697
