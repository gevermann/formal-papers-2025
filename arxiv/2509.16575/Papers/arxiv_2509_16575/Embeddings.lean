module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anaté K. Lakmon, Yaogan Mensah, "On
   quantum Sobolev spaces consisting of Hilbert-Schmidt operators", arXiv:2509.16575,
   https://arxiv.org/abs/2509.16575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.QuantumHarmonic.ReverseHausdorffYoung
public import Papers.arxiv_2509_16575.QuantumSobolev

import Mathlib.Analysis.MeanInequalities

/-!
# Continuous Embeddings of Quantum Sobolev Spaces into $\mathcal{B}(H)$ and Schatten Classes

For a locally compact Hausdorff abelian group $G$ with regular Haar measure $\mu$, a separable
complex Hilbert space $H$, a strongly continuous, topologically irreducible, square-integrable
unitary projective representation $U : G \to \mathcal{U}(H)$ with Heisenberg multiplier $m$, and a
measurable weight $\gamma : \widehat{G} \to \mathbb{R}$:

1. **Sup-norm / bounded-operator embedding (Theorem 3.6)**: whenever $s > 0$ and
   $(1 + \gamma(\cdot)^2)^{-s/2} \in L^2(\widehat{G}, \nu_U)$, the quantum Sobolev space
   $\mathfrak{H}^s_\gamma(G, H)$ embeds continuously into $\mathcal{B}(H)$ with
   $$
     \|T\|_{\mathrm{op}} \le \|(1 + \gamma(\cdot)^2)^{-s/2}\|_{L^2(\widehat{G}, \nu_U)}\,
       \|T\|_{\mathfrak{H}^s_\gamma(G, H)}.
   $$
2. **Schatten-class embedding (Theorem 3.7)**: whenever $\alpha > s > 0$,
   $\alpha^* = \frac{2\alpha}{\alpha - s}$, and
   $(1 + \gamma(\cdot)^2)^{-1} \in L^\alpha(\widehat{G}, \nu_U)$,
   the quantum Sobolev space $\mathfrak{H}^s_\gamma(G, H)$ embeds continuously into
   $S_{\alpha^*}(H)$ with
   $$
     \|T\|_{S_{\alpha^*}(H)} \le \|T\|_{\mathfrak{H}^s_\gamma(G, H)}\,
       \left\|\frac{1}{1 + \gamma(\cdot)^2}\right\|_{L^\alpha(\widehat{G}, \nu_U)}^{s/2}.
   $$

## Main declarations

* `Papers.arxiv_2509_16575.sobolevToBoundedCLM`,
  `Papers.arxiv_2509_16575.continuouslyEmbeds_sobolevToBoundedCLM`,
  `Papers.arxiv_2509_16575.norm_sobolevToBounded_le`: continuous embedding
  $\mathfrak{H}^s_\gamma(G, H) \hookrightarrow \mathcal{B}(H)$ and operator norm bound.
* `Papers.arxiv_2509_16575.sobolevSchattenExponent`,
  `Papers.arxiv_2509_16575.sobolevInterpExponent`: the conjugate Schatten and interpolation
  exponents $\alpha^* = \frac{2\alpha}{\alpha - s}$ and $p = \frac{2\alpha}{\alpha + s}$.
* `Papers.arxiv_2509_16575.sobolevToSchattenCLM`,
  `Papers.arxiv_2509_16575.continuouslyEmbeds_sobolevToSchattenCLM`,
  `Papers.arxiv_2509_16575.norm_sobolevToSchatten_le`: continuous embedding
  $\mathfrak{H}^s_\gamma(G, H) \hookrightarrow S_{\alpha^*}(H)$ and Schatten norm bound.

## Source correspondence

* `LM_qSobolev.tex` (`arXiv:2509.16575`):
  * Section 3, Theorem 3.6 (lines 181--199): `sobolevToBoundedCLM`,
    `continuouslyEmbeds_sobolevToBoundedCLM`, `norm_sobolevToBounded_le`.
  * Section 3, Theorem 3.7 (lines 201--224): `sobolevSchattenExponent`,
    `sobolevInterpExponent`, `sobolevToSchattenCLM`, `continuouslyEmbeds_sobolevToSchattenCLM`,
    `norm_sobolevToSchatten_le`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex QuantumHarmonic
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic

namespace Papers.arxiv_2509_16575

/-! ### Continuous Embedding into Bounded Operators $\mathcal{B}(H)$ (Theorem 3.6) -/

section BoundedEmbedding

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

omit [T2Space G] [μ.Regular] [TopologicalSpace.SeparableSpace H] in
/-- Characterization of $(1 + \gamma(\cdot)^2)^{-s/2} \in L^2(\widehat{G}, \nu_U)$ by
integrability of $(1 + \gamma(\xi)^2)^{-s}$. -/
theorem memLp_sobolevWeight_neg_iff_integrable {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (s : ℝ) :
    MemLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ)) 2 (hm.plancherelMeasure hirr hsq) ↔
      Integrable (fun ξ ↦ (1 + γ ξ ^ 2) ^ (-s)) (hm.plancherelMeasure hirr hsq) := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ))
      (hm.plancherelMeasure hirr hsq) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_sobolevWeight hγ (-s))).aestronglyMeasurable
  have hnorm_sq : ∀ ξ, ‖(sobolevWeight γ (-s) ξ : ℂ)‖ ^ (2 : ℝ) = (1 + γ ξ ^ 2) ^ (-s) := by
    intro ξ
    rw [Real.rpow_two, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos γ (-s) ξ).le,
      sobolevWeight_sq, sobolevWeightSq_def]
  constructor
  · intro hmem
    have hint := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat] at hint
    simpa only [hnorm_sq] using hint
  · intro hint
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine hint.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have h := hnorm_sq ξ
    rw [Real.rpow_two] at h
    exact h.symm

omit [T2Space G] in
/-- When $(1 + \gamma(\cdot)^2)^{-s/2} \in L^2(\widehat{G}, \nu_U)$, the Plancherel transform
$\mathcal{F}_U(T)$ of every $T \in \mathfrak{H}^s_\gamma(G, H)$ is integrable against $\nu_U$
with $L^1$ norm bounded by $\|(1 + \gamma(\cdot)^2)^{-s/2}\|_{L^2(\widehat{G}, \nu_U)}
\|T\|_{\mathfrak{H}^s_\gamma(G, H)}$. -/
theorem integrable_and_norm_integral_quantumFourier_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (s : ℝ)
    (hweight : MemLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ)) 2 (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ s) :
    Integrable (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ)
      (hm.plancherelMeasure hirr hsq) ∧
    ∫ ξ, ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ξ‖
      ∂(hm.plancherelMeasure hirr hsq) ≤ ‖hweight.toLp _‖ * ‖T‖ := by
  let ν := hm.plancherelMeasure hirr hsq
  let wLp : Lp ℂ 2 ν := hweight.toLp _
  let sLp : Lp ℂ 2 ν := T.mem_sobolev.toLp _
  have hint_inner : Integrable (fun ξ ↦ ⟪(wLp : PontryaginDual G → ℂ) ξ,
      (sLp : PontryaginDual G → ℂ) ξ⟫_ℂ) ν :=
    L2.integrable_inner wLp sLp
  have hae_eq : (fun ξ ↦ ⟪(wLp : PontryaginDual G → ℂ) ξ,
      (sLp : PontryaginDual G → ℂ) ξ⟫_ℂ) =ᵐ[ν]
      (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) := by
    filter_upwards [hweight.coeFn_toLp, T.mem_sobolev.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply (𝕜 := ℂ), starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, mul_comm, ← mul_assoc, ← Complex.ofReal_mul, sobolevWeight_neg_mul,
      Complex.ofReal_one, one_mul]
  have hint_F : Integrable
      (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ν :=
    hint_inner.congr hae_eq
  refine ⟨hint_F, ?_⟩
  have hnorm_ae : (fun ξ ↦ ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
      PontryaginDual G → ℂ) ξ‖) =ᵐ[ν]
      fun ξ ↦ ‖(wLp : PontryaginDual G → ℂ) ξ‖ * ‖(sLp : PontryaginDual G → ℂ) ξ‖ := by
    filter_upwards [hae_eq] with ξ hξ
    rw [← hξ, RCLike.inner_apply (𝕜 := ℂ), norm_mul, ← RCLike.star_def, norm_star, mul_comm]
  rw [integral_congr_ae hnorm_ae]
  have hhc : (2 : ℝ).HolderConjugate (2 : ℝ) := ⟨by norm_num, zero_lt_two, zero_lt_two⟩
  have hw2 : MemLp (wLp : PontryaginDual G → ℂ) (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]
    exact Lp.memLp wLp
  have hs2 : MemLp (sLp : PontryaginDual G → ℂ) (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]
    exact Lp.memLp sLp
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hhc hw2 hs2
  have hrpow_w : (∫ ξ, ‖(wLp : PontryaginDual G → ℂ) ξ‖ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) =
      ‖wLp‖ := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)]
    · rw [ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
      congr 2
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        ((Lp.stronglyMeasurable wLp).norm.aemeasurable.pow_const 2).aestronglyMeasurable]
      congr 1
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, ENNReal.rpow_two]
    · exact (Lp.stronglyMeasurable wLp).aestronglyMeasurable
  have hrpow_s : (∫ ξ, ‖(sLp : PontryaginDual G → ℂ) ξ‖ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) =
      ‖T‖ := by
    change (∫ ξ, ‖(sLp : PontryaginDual G → ℂ) ξ‖ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) = ‖sLp‖
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)]
    · rw [ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
      congr 2
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        ((Lp.stronglyMeasurable sLp).norm.aemeasurable.pow_const 2).aestronglyMeasurable]
      congr 1
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, ENNReal.rpow_two]
    · exact (Lp.stronglyMeasurable sLp).aestronglyMeasurable
  rw [hrpow_w, hrpow_s] at hcs
  exact hcs

omit [T2Space G] in
/-- Auxiliary operator-norm bound for elements of $\mathfrak{H}^s_\gamma(G, H)$ under
Theorem 3.6. -/
theorem toHilbertSchmidt_opNorm_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (s : ℝ)
    (hweight : MemLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ)) 2 (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ s) :
    ‖T.toHilbertSchmidt.toContinuousLinearMap‖ ≤ ‖hweight.toLp _‖ * ‖T‖ := by
  obtain ⟨hint_F, hL1⟩ := integrable_and_norm_integral_quantumFourier_le hm hirr hsq s hweight T
  have hrec : T.toHilbertSchmidt.toContinuousLinearMap =
      invQuantumFourier hm hirr hsq
        (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ)
        hint_F :=
    eq_invQuantumFourier_of_ae_eq hm hirr hsq T.toHilbertSchmidt _
      (Filter.EventuallyEq.refl _ _)
  rw [hrec]
  exact (norm_invQuantumFourier_le hm hirr hsq _ hint_F).trans hL1

/-- **Theorem 3.6 (Continuous Embedding into $\mathcal{B}(H)$)**: if
$(1 + \gamma(\cdot)^2)^{-s/2} \in L^2(\widehat{G}, \nu_U)$, then the forgetful operator map
$\mathfrak{H}^s_\gamma(G, H) \toL[\mathbb{C}] \mathcal{B}(H)$ is a bounded linear embedding
with norm at most $\|(1 + \gamma(\cdot)^2)^{-s/2}\|_{L^2(\widehat{G}, \nu_U)}$. -/
def sobolevToBoundedCLM {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (s : ℝ)
    (hweight : MemLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ)) 2 (hm.plancherelMeasure hirr hsq)) :
    QuantumSobolevSpace hm hirr hsq γ s →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.toHilbertSchmidt.toContinuousLinearMap
      map_add' := fun S T ↦ by
        rw [toHilbertSchmidt_add, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
      map_smul' := fun c T ↦ by
        rw [toHilbertSchmidt_smul, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          RingHom.id_apply] }
    ‖hweight.toLp _‖
    (toHilbertSchmidt_opNorm_le hm hirr hsq s hweight)

omit [T2Space G] in
/-- Operator norm bound in Theorem 3.6:
$$
  \|T\|_{\mathrm{op}} \le \|(1 + \gamma(\cdot)^2)^{-s/2}\|_{L^2(\widehat{G}, \nu_U)}\,
    \|T\|_{\mathfrak{H}^s_\gamma(G, H)}.
$$ -/
theorem norm_sobolevToBounded_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (s : ℝ)
    (hweight : MemLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ)) 2 (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ s) :
    ‖T.toHilbertSchmidt.toContinuousLinearMap‖ ≤ ‖hweight.toLp _‖ * ‖T‖ := by
  have h := (sobolevToBoundedCLM hm hirr hsq s hweight).le_opNorm T
  have hop : ‖sobolevToBoundedCLM hm hirr hsq s hweight‖ ≤ ‖hweight.toLp _‖ :=
    LinearMap.mkContinuous_norm_le _ (norm_nonneg _)
      (toHilbertSchmidt_opNorm_le hm hirr hsq s hweight)
  exact h.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg T))

omit [T2Space G] in
/-- **Theorem 3.6**: $\mathfrak{H}^s_\gamma(G, H) \hookrightarrow \mathcal{B}(H)$ whenever
$(1 + \gamma(\cdot)^2)^{-s/2} \in L^2(\widehat{G}, \nu_U)$. -/
theorem continuouslyEmbeds_sobolevToBoundedCLM {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (s : ℝ)
    (hweight : MemLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ)) 2 (hm.plancherelMeasure hirr hsq)) :
    ContinuouslyEmbeds _ _ (sobolevToBoundedCLM hm hirr hsq s hweight) := by
  refine ⟨fun S T hST ↦ toHilbertSchmidt_injective hm hirr hsq γ s ?_,
    ‖hweight.toLp _‖ + 1, by positivity, fun T ↦ ?_⟩
  · ext v
    exact congrArg (fun f : H →L[ℂ] H ↦ f v) hST
  · have h := norm_sobolevToBounded_le hm hirr hsq s hweight T
    change ‖T.toHilbertSchmidt.toContinuousLinearMap‖ ≤ _
    nlinarith [norm_nonneg T]

end BoundedEmbedding

/-! ### Continuous Embedding into Schatten Classes $S_{\alpha^*}(H)$ (Theorem 3.7) -/

section SchattenEmbedding

/-- The target Schatten exponent $\alpha^* = \frac{2\alpha}{\alpha - s}$ for $\alpha > s > 0$. -/
def sobolevSchattenExponent (α s : ℝ) : ℝ :=
  2 * α / (α - s)

/-- The intermediate Hausdorff--Young exponent $p = \frac{2\alpha}{\alpha + s}$ for
$\alpha > s > 0$. -/
def sobolevInterpExponent (α s : ℝ) : ℝ :=
  2 * α / (α + s)

/-- For $\alpha > s > 0$, $1 < \frac{2\alpha}{\alpha + s}$. -/
theorem one_lt_sobolevInterpExponent {α s : ℝ} (hs : 0 < s) (hsα : s < α) :
    1 < sobolevInterpExponent α s := by
  rw [sobolevInterpExponent, one_lt_div (by linarith)]
  linarith

/-- For $\alpha > s > 0$, $\frac{2\alpha}{\alpha + s} < 2$. -/
theorem sobolevInterpExponent_lt_two {α s : ℝ} (hs : 0 < s) (hsα : s < α) :
    sobolevInterpExponent α s < 2 := by
  rw [sobolevInterpExponent, div_lt_iff₀ (by linarith)]
  linarith

/-- For $\alpha > s > 0$, $p = \frac{2\alpha}{\alpha + s}$ and
$\alpha^* = \frac{2\alpha}{\alpha - s}$ are H\"older conjugates:
$\frac{1}{p} + \frac{1}{\alpha^*} = 1$. -/
theorem holderConjugate_sobolevInterp_schatten {α s : ℝ} (hs : 0 < s) (hsα : s < α) :
    (sobolevInterpExponent α s).HolderConjugate (sobolevSchattenExponent α s) := by
  have hp0 : 0 < sobolevInterpExponent α s :=
    zero_lt_one.trans (one_lt_sobolevInterpExponent hs hsα)
  have hq0 : 0 < sobolevSchattenExponent α s := div_pos (by linarith) (by linarith)
  refine ⟨?_, hp0, hq0⟩
  dsimp only [sobolevInterpExponent, sobolevSchattenExponent]
  have hα : α ≠ 0 := by linarith
  have hsub : α - s ≠ 0 := by linarith
  have hadd : α + s ≠ 0 := by linarith
  field_simp [hα, hsub, hadd]
  ring

/-- For $\alpha > s > 0$, $1 \le \alpha^* = \frac{2\alpha}{\alpha - s}$. -/
theorem one_le_sobolevSchattenExponent {α s : ℝ} (hs : 0 < s) (hsα : s < α) :
    1 ≤ sobolevSchattenExponent α s :=
  one_le_of_le_two_holderConjugate (one_lt_sobolevInterpExponent hs hsα)
    (sobolevInterpExponent_lt_two hs hsα).le (holderConjugate_sobolevInterp_schatten hs hsα)

/-- For $\alpha > s > 0$, $2 \le \alpha^* = \frac{2\alpha}{\alpha - s}$. -/
theorem two_le_sobolevSchattenExponent {α s : ℝ} (hs : 0 < s) (hsα : s < α) :
    2 ≤ sobolevSchattenExponent α s :=
  two_le_of_le_two_holderConjugate (one_lt_sobolevInterpExponent hs hsα)
    (sobolevInterpExponent_lt_two hs hsα).le (holderConjugate_sobolevInterp_schatten hs hsα)

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- H\"older-weighted $L^p$ bound on $\mathcal{F}_U(T)$ in Theorem 3.7: for $\alpha > s > 0$,
$p = \frac{2\alpha}{\alpha + s}$, and $(1 + \gamma(\cdot)^2)^{-1} \in L^\alpha(\widehat{G}, \nu_U)$,
every $T \in \mathfrak{H}^s_\gamma(G, H)$ has $\mathcal{F}_U(T) \in L^p(\widehat{G}, \nu_U)$ with
$$
  \|\mathcal{F}_U(T)\|_{L^p(\widehat{G}, \nu_U)} \le
    \|T\|_{\mathfrak{H}^s_\gamma(G, H)}\,
    \left\|\frac{1}{1 + \gamma(\cdot)^2}\right\|_{L^\alpha(\widehat{G}, \nu_U)}^{s/2}.
$$ -/
theorem memLp_and_norm_quantumFourier_interp_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {α s : ℝ} (hs : 0 < s) (hsα : s < α)
    (hweight : MemLp (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
      (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ s) :
    ∃ hmem : MemLp (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
        PontryaginDual G → ℂ)
        (ENNReal.ofReal (sobolevInterpExponent α s)) (hm.plancherelMeasure hirr hsq),
      ‖hmem.toLp _‖ ≤
        ‖T‖ * (eLpNorm (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
          (hm.plancherelMeasure hirr hsq)).toReal ^ (s / 2) := by
  have : Fact (1 ≤ ENNReal.ofReal (sobolevInterpExponent α s)) :=
    fact_one_le_ofReal (one_lt_sobolevInterpExponent hs hsα).le
  let ν := hm.plancherelMeasure hirr hsq
  let p := sobolevInterpExponent α s
  let F : PontryaginDual G → ℂ :=
    (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ)
  have hp1 : 1 < p := one_lt_sobolevInterpExponent hs hsα
  have hp2 : p < 2 := sobolevInterpExponent_lt_two hs hsα
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hα0 : 0 < α := hs.trans hsα
  let r : ℝ := 2 / p
  let r' : ℝ := 2 / (2 - p)
  have hr1 : 1 < r := (one_lt_div hp0).mpr hp2
  have hr'1 : 1 < r' := (one_lt_div (by linarith)).mpr (by linarith)
  have hrr' : r.HolderConjugate r' := by
    refine ⟨?_, zero_lt_one.trans hr1, zero_lt_one.trans hr'1⟩
    dsimp only [r, r']
    field_simp
    ring
  have hexp_α : s * p / 2 * r' = α := by
    dsimp only [p, sobolevInterpExponent, r']
    have hadd : α + s ≠ 0 := by linarith
    have hs0 : s ≠ 0 := hs.ne'
    field_simp [hadd, hs0]
    ring
  let f : PontryaginDual G → ℝ := fun ξ ↦ ((1 + γ ξ ^ 2) ^ (s / 2) * ‖F ξ‖) ^ p
  let g : PontryaginDual G → ℝ := fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹) ^ (s * p / 2)
  have hf_meas : AEStronglyMeasurable f ν :=
    (((measurable_sobolevWeight hγ s).mul
      (Lp.stronglyMeasurable _).measurable.norm).aemeasurable.pow_const p).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g ν :=
    (((measurable_const.add (hγ.pow_const 2)).inv).aemeasurable.pow_const
      (s * p / 2)).aestronglyMeasurable
  have hf_rpow_eq : ∀ ξ, f ξ ^ r = (1 + γ ξ ^ 2) ^ s * ‖F ξ‖ ^ 2 := by
    intro ξ
    dsimp only [f, r]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (one_add_sq_pos γ ξ).le _) (norm_nonneg _)),
      mul_div_cancel₀ _ hp0.ne', Real.rpow_two, mul_pow,
      ← Real.rpow_natCast ((1 + γ ξ ^ 2) ^ (s / 2)), ← Real.rpow_mul (one_add_sq_pos γ ξ).le,
      Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  have hint_fr : Integrable (fun ξ ↦ f ξ ^ r) ν := by
    simpa only [hf_rpow_eq] using
      (isInQuantumSobolev_iff_integrable hm hirr hsq hγ s T.toHilbertSchmidt).mp T.mem_sobolev
  have hg_rpow_eq : ∀ ξ, g ξ ^ r' = ‖((1 + γ ξ ^ 2)⁻¹ : ℂ)‖ ^ α := by
    intro ξ
    dsimp only [g]
    rw [← Real.rpow_mul (inv_nonneg.mpr (one_add_sq_pos γ ξ).le), hexp_α,
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (one_add_sq_pos γ ξ).le)]
  have hint_gr' : Integrable (fun ξ ↦ g ξ ^ r') ν := by
    have hα_int :=
      hweight.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα0.le] at hα_int
    simpa only [hg_rpow_eq] using hα_int
  have hmem_fr : MemLp f (ENNReal.ofReal r) ν := by
    have hr0 : 0 < r := zero_lt_one.trans hr1
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top]
    · rw [ENNReal.toReal_ofReal hr0.le]
      have hlin : (∫⁻ ξ, ‖f ξ‖ₑ ^ r ∂ν) = ENNReal.ofReal (∫ ξ, f ξ ^ r ∂ν) := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg
            (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (one_add_sq_pos γ _).le _)
              (norm_nonneg _)) p) r)
          hint_fr.aestronglyMeasurable, ENNReal.ofReal_toReal]
        · refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          dsimp only [f]
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg
            (mul_nonneg (Real.rpow_nonneg (one_add_sq_pos γ ξ).le _) (norm_nonneg _)) p),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg
            (mul_nonneg (Real.rpow_nonneg (one_add_sq_pos γ ξ).le _) (norm_nonneg _)) p) hr0.le]
        · have hfin := hint_fr.hasFiniteIntegral
          dsimp only [f] at hfin
          simpa only [Real.eNorm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
            (mul_nonneg (Real.rpow_nonneg (one_add_sq_pos γ _).le _) (norm_nonneg _)) p) r)]
            using hfin.ne
      rw [hlin]
      exact ENNReal.ofReal_lt_top
    · exact hf_meas
  have hmem_gr' : MemLp g (ENNReal.ofReal r') ν := by
    have hr'0 : 0 < r' := zero_lt_one.trans hr'1
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hr'0).ne'
      ENNReal.ofReal_ne_top]
    · rw [ENNReal.toReal_ofReal hr'0.le]
      have hlin : (∫⁻ ξ, ‖g ξ‖ₑ ^ r' ∂ν) = ENNReal.ofReal (∫ ξ, g ξ ^ r' ∂ν) := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg
            (Real.rpow_nonneg (inv_nonneg.mpr (one_add_sq_pos γ _).le) _) r')
          hint_gr'.aestronglyMeasurable, ENNReal.ofReal_toReal]
        · refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          dsimp only [g]
          rw [← ofReal_norm, Real.norm_of_nonneg
            (Real.rpow_nonneg (inv_nonneg.mpr (one_add_sq_pos γ ξ).le) _),
            ENNReal.ofReal_rpow_of_nonneg
            (Real.rpow_nonneg (inv_nonneg.mpr (one_add_sq_pos γ ξ).le) _) hr'0.le]
        · have hfin := hint_gr'.hasFiniteIntegral
          dsimp only [g] at hfin
          simpa only [Real.eNorm_of_nonneg (Real.rpow_nonneg
            (Real.rpow_nonneg (inv_nonneg.mpr (one_add_sq_pos γ _).le) _) r')] using hfin.ne
      rw [hlin]
      exact ENNReal.ofReal_lt_top
    · exact hg_meas
  have hprod_eq : ∀ ξ, f ξ * g ξ = ‖F ξ‖ ^ p := by
    intro ξ
    dsimp only [f, g]
    rw [Real.mul_rpow (Real.rpow_nonneg (one_add_sq_pos γ ξ).le _) (norm_nonneg _),
      mul_comm (((1 + γ ξ ^ 2) ^ (s / 2)) ^ p), mul_assoc,
      ← Real.rpow_mul (one_add_sq_pos γ ξ).le,
      Real.inv_rpow (one_add_sq_pos γ ξ).le, ← Real.rpow_neg (one_add_sq_pos γ ξ).le,
      ← Real.rpow_add (one_add_sq_pos γ ξ)]
    have hexp0 : s / 2 * p + -(s * p / 2) = 0 := by ring
    rw [hexp0, Real.rpow_zero, mul_one]
  have : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal r') :=
    ENNReal.holderConjugate_iff.mpr (by
      rw [← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hr1),
        ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hr'1),
        ← ENNReal.ofReal_add (inv_nonneg.mpr (zero_le_one.trans hr1.le))
          (inv_nonneg.mpr (zero_le_one.trans hr'1.le)),
        hrr'.inv_add_inv_eq_one, ENNReal.ofReal_one])
  have hint_prod : Integrable (fun ξ ↦ f ξ * g ξ) ν :=
    hmem_fr.integrable_mul hmem_gr'
  have hmem_Fp : MemLp F (ENNReal.ofReal p) ν := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top]
    · rw [ENNReal.toReal_ofReal hp0.le]
      have hint_Fp : Integrable (fun ξ ↦ ‖F ξ‖ ^ p) ν := by
        simpa only [hprod_eq] using hint_prod
      have hlin : (∫⁻ ξ, ‖F ξ‖ₑ ^ p ∂ν) = ENNReal.ofReal (∫ ξ, ‖F ξ‖ ^ p ∂ν) := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hint_Fp.aestronglyMeasurable, ENNReal.ofReal_toReal]
        · refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        · have hfin := hint_Fp.hasFiniteIntegral
          simpa only [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using hfin.ne
      rw [hlin]
      exact ENNReal.ofReal_lt_top
    · exact (Lp.stronglyMeasurable _).aestronglyMeasurable
  refine ⟨hmem_Fp, ?_⟩
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hrr'
    (Filter.Eventually.of_forall fun ξ ↦
      Real.rpow_nonneg (mul_nonneg (sobolevWeight_pos γ s ξ).le (norm_nonneg _)) p)
    (Filter.Eventually.of_forall fun ξ ↦
      Real.rpow_nonneg (inv_nonneg.mpr (one_add_sq_pos γ ξ).le) _)
    hmem_fr hmem_gr'
  have hLp_pow : ‖hmem_Fp.toLp F‖ ^ p = ∫ ξ, ‖F ξ‖ ^ p ∂ν := by
    rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hmem_Fp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← ENNReal.toReal_rpow, one_div, ← Real.rpow_mul ENNReal.toReal_nonneg,
      inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by simpa only [hprod_eq] using hint_prod.aestronglyMeasurable)]
    congr 1
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (F ξ)) hp0.le]
  have hT_pow : (∫ ξ, f ξ ^ r ∂ν) ^ (1 / r) = ‖T‖ ^ p := by
    simp_rw [hf_rpow_eq]
    rw [← quantumSobolevSpace_norm_sq_eq hm hirr hsq γ s T,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg T)]
    congr 1
    dsimp only [r]
    rw [Nat.cast_ofNat, one_div, inv_div, mul_div_cancel₀ _ two_ne_zero]
  have hW_pow : (∫ ξ, g ξ ^ r' ∂ν) ^ (1 / r') =
      (eLpNorm (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α) ν).toReal ^ (s * p / 2) := by
    simp_rw [hg_rpow_eq]
    have hα_int_eq : ∫ ξ, ‖((1 + γ ξ ^ 2)⁻¹ : ℂ)‖ ^ α ∂ν =
        (eLpNorm (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α) ν).toReal ^ α := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne'
        ENNReal.ofReal_ne_top hweight.aestronglyMeasurable, ENNReal.toReal_ofReal hα0.le,
        ← ENNReal.toReal_rpow, one_div, ← Real.rpow_mul ENNReal.toReal_nonneg,
        inv_mul_cancel₀ hα0.ne', Real.rpow_one]
      have hint_α := hweight.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hα0).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hα0.le] at hint_α
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hint_α.aestronglyMeasurable]
      congr 1
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le]
    rw [hα_int_eq, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1
    have h2p : 2 - p ≠ 0 := by linarith
    rw [one_div, inv_div, ← hexp_α]
    dsimp only [r']
    field_simp [h2p]
  change ∫ a, f a * g a ∂ν ≤ (∫ a, f a ^ r ∂ν) ^ (1 / r) * (∫ a, g a ^ r' ∂ν) ^ (1 / r') at hholder
  simp_rw [hprod_eq] at hholder
  rw [← hLp_pow, hT_pow, hW_pow] at hholder
  have hfinal :=
    Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hholder (inv_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one,
    ← Real.rpow_mul ENNReal.toReal_nonneg,
    show s * p / 2 * p⁻¹ = s / 2 by field_simp [hp0.ne']] at hfinal
  exact hfinal

/-- Auxiliary Schatten $S_{\alpha^*}(H)$ bound for the canonical inclusion
$\mathfrak{H}^s_\gamma(G, H) \hookrightarrow S_{\alpha^*}(H)$. -/
theorem ofLe_toHilbertSchmidt_norm_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {α s : ℝ} (hs : 0 < s) (hsα : s < α)
    (hweight : MemLp (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
      (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ s) :
    ‖T.toHilbertSchmidt.ofLe (one_le_sobolevSchattenExponent hs hsα)
      (two_le_sobolevSchattenExponent hs hsα)‖ ≤
      (eLpNorm (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
        (hm.plancherelMeasure hirr hsq)).toReal ^ (s / 2) * ‖T‖ := by
  have : Fact (1 ≤ ENNReal.ofReal (sobolevInterpExponent α s)) :=
    fact_one_le_ofReal (one_lt_sobolevInterpExponent hs hsα).le
  obtain ⟨hmem_p, hp_le⟩ :=
    memLp_and_norm_quantumFourier_interp_le hm hirr hsq hγ hs hsα hweight T
  have hcompat := invQuantumFourierLp_eq_plancherel_symm hm hirr hsq
    (one_lt_sobolevInterpExponent hs hsα) (sobolevInterpExponent_lt_two hs hsα).le
    (holderConjugate_sobolevInterp_schatten hs hsα)
    (hmem_p.toLp _) (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)
    hmem_p.coeFn_toLp
  rw [(quantumFourierPlancherel hm hirr hsq).symm_apply_apply] at hcompat
  have heq_op : T.toHilbertSchmidt.ofLe (one_le_sobolevSchattenExponent hs hsα)
      (two_le_sobolevSchattenExponent hs hsα) =
      invQuantumFourierLp hm hirr hsq (one_lt_sobolevInterpExponent hs hsα)
        (sobolevInterpExponent_lt_two hs hsα).le
        (holderConjugate_sobolevInterp_schatten hs hsα) (hmem_p.toLp _) := by
    ext v
    rw [TauCeti.SchattenSpace.toContinuousLinearMap_ofLe]
    exact congrFun (congrArg DFunLike.coe hcompat.symm) v
  rw [heq_op, mul_comm]
  exact (invQuantumFourierLp_apply_norm_le hm hirr hsq
    (one_lt_sobolevInterpExponent hs hsα) (sobolevInterpExponent_lt_two hs hsα).le
    (holderConjugate_sobolevInterp_schatten hs hsα) (hmem_p.toLp _)).trans hp_le

/-- **Theorem 3.7 (Continuous Embedding into Schatten Class $S_{\alpha^*}(H)$)**: for
$\alpha > s > 0$ and $\alpha^* = \frac{2\alpha}{\alpha - s}$, if
$(1 + \gamma(\cdot)^2)^{-1} \in L^\alpha(\widehat{G}, \nu_U)$, then the canonical inclusion
$\mathfrak{H}^s_\gamma(G, H) \toL[\mathbb{C}] S_{\alpha^*}(H)$ is a continuous linear embedding
with norm at most $\|(1 + \gamma(\cdot)^2)^{-1}\|_{L^\alpha(\widehat{G}, \nu_U)}^{s/2}$. -/
def sobolevToSchattenCLM {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {α s : ℝ} (hs : 0 < s) (hsα : s < α)
    (hweight : MemLp (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
      (hm.plancherelMeasure hirr hsq)) :
    QuantumSobolevSpace hm hirr hsq γ s →L[ℂ]
      SchattenEnd ℂ H (sobolevSchattenExponent α s) (one_le_sobolevSchattenExponent hs hsα) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦
        T.toHilbertSchmidt.ofLe (one_le_sobolevSchattenExponent hs hsα)
          (two_le_sobolevSchattenExponent hs hsα)
      map_add' := fun S T ↦ by
        ext v
        simp [TauCeti.SchattenSpace.toContinuousLinearMap_ofLe,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, toHilbertSchmidt_add]
      map_smul' := fun c T ↦ by
        ext v
        simp [TauCeti.SchattenSpace.toContinuousLinearMap_ofLe,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, toHilbertSchmidt_smul] }
    ((eLpNorm (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
      (hm.plancherelMeasure hirr hsq)).toReal ^ (s / 2))
    (ofLe_toHilbertSchmidt_norm_le hm hirr hsq hγ hs hsα hweight)

/-- Schatten norm bound in Theorem 3.7:
$$
  \|T\|_{S_{\alpha^*}(H)} \le \|T\|_{\mathfrak{H}^s_\gamma(G, H)}\,
    \left\|\frac{1}{1 + \gamma(\cdot)^2}\right\|_{L^\alpha(\widehat{G}, \nu_U)}^{s/2}.
$$ -/
theorem norm_sobolevToSchatten_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {α s : ℝ} (hs : 0 < s) (hsα : s < α)
    (hweight : MemLp (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
      (hm.plancherelMeasure hirr hsq))
    (T : QuantumSobolevSpace hm hirr hsq γ s) :
    ‖T.toHilbertSchmidt.ofLe (one_le_sobolevSchattenExponent hs hsα)
      (two_le_sobolevSchattenExponent hs hsα)‖ ≤
      ‖T‖ * (eLpNorm (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
        (hm.plancherelMeasure hirr hsq)).toReal ^ (s / 2) := by
  have h := (sobolevToSchattenCLM hm hirr hsq hγ hs hsα hweight).le_opNorm T
  have hop : ‖sobolevToSchattenCLM hm hirr hsq hγ hs hsα hweight‖ ≤
      (eLpNorm (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
        (hm.plancherelMeasure hirr hsq)).toReal ^ (s / 2) :=
    LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (ofLe_toHilbertSchmidt_norm_le hm hirr hsq hγ hs hsα hweight)
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg T))

/-- **Theorem 3.7**: $\mathfrak{H}^s_\gamma(G, H) \hookrightarrow S_{\alpha^*}(H)$ for
$\alpha > s > 0$, $\alpha^* = \frac{2\alpha}{\alpha - s}$, and
$(1 + \gamma(\cdot)^2)^{-1} \in L^\alpha(\widehat{G}, \nu_U)$. -/
theorem continuouslyEmbeds_sobolevToSchattenCLM {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {α s : ℝ} (hs : 0 < s) (hsα : s < α)
    (hweight : MemLp (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
      (hm.plancherelMeasure hirr hsq)) :
    ContinuouslyEmbeds _ _ (sobolevToSchattenCLM hm hirr hsq hγ hs hsα hweight) := by
  refine ⟨fun S T hST ↦ toHilbertSchmidt_injective hm hirr hsq γ s ?_,
    (eLpNorm (fun ξ ↦ ((1 + γ ξ ^ 2)⁻¹ : ℂ)) (ENNReal.ofReal α)
      (hm.plancherelMeasure hirr hsq)).toReal ^ (s / 2) + 1, by positivity, fun T ↦ ?_⟩
  · ext v
    have hv := congrArg (fun X ↦ X.toContinuousLinearMap v) hST
    simpa only [sobolevToSchattenCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, TauCeti.SchattenSpace.toContinuousLinearMap_ofLe] using hv
  · have h := norm_sobolevToSchatten_le hm hirr hsq hγ hs hsα hweight T
    change ‖T.toHilbertSchmidt.ofLe _ _‖ ≤ _
    nlinarith [norm_nonneg T]

end SchattenEmbedding

end Papers.arxiv_2509_16575
