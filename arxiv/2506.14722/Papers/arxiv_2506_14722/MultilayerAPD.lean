module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankitha E Bangera, "A stochastic noise
   model based excess noise factor expressions for staircase avalanche photodiodes",
   arXiv:2506.14722 (v1), https://arxiv.org/abs/2506.14722v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14722.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Generalized Excess Noise Factor Expressions for Multilayer Graded-Bandgap APDs

Formalizes the stochastic cascade noise model and closed-form mean gain, mean-square gain, and
excess noise factor formulas for $n$-layer graded-bandgap avalanche photodiodes (APDs) under
generalized multi-electron impact ionization laws, verified under standard Lean axioms.

## Main declarations

- `excessNoiseFactor_eq_one_add_variance_div_sq`: identity
  $F(m) = 1 + \mathrm{var}(m) / \langle m \rangle^2$ for square-integrable gains with non-zero
  mean.
- `noiseCurrentSpectralIntensity_totalApdGain`, `noiseCurrentSpectralIntensity_unit_absorption`,
  `excessNoiseFactor_totalApdGain`: noise current spectral intensity
  $S^I(f) = 2 q M_0^2 \langle m_{\mathrm{L}}^2 \rangle I$, simplification at $M_0 = 1$, and
  scale-invariance of $F$ under non-zero absorption-region gain $M_0 \ne 0$
  (`\label{eqn_2}`–`\label{eqn_3}`).
- `integral_one_add_ionization_eq`, `integral_one_add_ionization_sq_eq`: single-layer first and
  second moments $\langle 1 + Y \rangle = 1 + \sum_{i=1}^m i p_i$ and
  $\langle (1 + Y)^2 \rangle = 1 + \sum_{i=1}^m i(i + 2) p_i$
  (`\label{Appendix_B_eqn_1}`–`\label{Appendix_B_eqn_4}`).
- `mean_totalLayerGain_eq_prod_mean`, `mean_totalLayerGain_eq_generalized`,
  `sq_mean_totalLayerGain_eq_generalized`, `mean_sq_totalLayerGain_eq_generalized`,
  `excessNoiseFactor_layerGain_eq`, `excessNoiseFactor_totalLayerGain_eq`,
  `excessNoiseFactor_totalLayerGain_eq_prod`: multi-layer cascade moment and excess noise factor
  identities under layer-wise statistical independence (`\label{eqn_1}`,
  `\label{eqn_6}`–`\label{eqn_8}`, `\label{Appendix_B_eqn_4}`–`\label{Appendix_B_eqn_8}`).
- `canonical_mean_totalLayerGain_eq`, `canonical_mean_sq_totalLayerGain_eq`,
  `canonical_excessNoiseFactor_layerGain_eq`, `canonical_excessNoiseFactor_totalLayerGain_eq`,
  `canonical_noiseCurrentSpectralIntensity_eq`: instantiations on the canonical product
  probability measure `canonicalLayerMeasure`.

## Source correspondence

Formalizes Section 2.1 (`\label{subsec2_1}`, `\label{eqn_1}`–`\label{eqn_8}`) and Appendix B
(`\label{secA2}`, `\label{Appendix_B_eqn_1}`–`\label{Appendix_B_eqn_8}`) of `arXiv:2506.14722v1`
(`Manuscript_ArXiv_Ankitha_Staircase_APD.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14722

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section DetectorNoiseRelations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variance decomposition of the excess noise factor: for any square-integrable real-valued
gain variable $m$ with $\langle m \rangle \ne 0$,
$F(m) = \langle m^2 \rangle / \langle m \rangle^2 = 1 + \mathrm{var}(m) / \langle m \rangle^2$. -/
theorem excessNoiseFactor_eq_one_add_variance_div_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : Ω → ℝ} (hm : MemLp m 2 μ) (hmean : ∫ ω, m ω ∂μ ≠ 0) :
    excessNoiseFactor μ m = 1 + ProbabilityTheory.variance m μ / (∫ ω, m ω ∂μ) ^ 2 := by
  rw [excessNoiseFactor_def, variance_eq_sub hm]
  dsimp [Pi.pow_apply]
  have hsq : (∫ ω, m ω ∂μ) ^ 2 ≠ 0 := pow_ne_zero 2 hmean
  field_simp
  ring

/-- Noise current spectral intensity of an $n$-layer APD with absorption-region gain $M_0$ in
terms of the mean-square total layer-gain $\langle m_{\mathrm{L}}^2 \rangle$:
$S^I(f) = 2 q M_0^2 \langle m_{\mathrm{L}}^2 \rangle I$. -/
theorem noiseCurrentSpectralIntensity_totalApdGain {n : ℕ} (q I M₀ : ℝ) (μ : Measure Ω)
    (X : Fin n → Ω → ℕ) :
    noiseCurrentSpectralIntensity q I μ (totalApdGain M₀ X) =
      2 * q * (M₀ ^ 2 * ∫ ω, totalLayerGain X ω ^ 2 ∂μ) * I := by
  rw [noiseCurrentSpectralIntensity_def]
  have hsq : (fun ω ↦ totalApdGain M₀ X ω ^ 2) = fun ω ↦ M₀ ^ 2 * totalLayerGain X ω ^ 2 := by
    ext ω
    simp [mul_pow]
  rw [hsq, integral_const_mul]

/-- When the absorption region exhibits no electron multiplication ($M_0 = 1$), the noise current
spectral intensity reduces to $S^I(f) = 2 q \langle m_{\mathrm{L}}^2 \rangle I$. -/
theorem noiseCurrentSpectralIntensity_unit_absorption {n : ℕ} (q I : ℝ) (μ : Measure Ω)
    (X : Fin n → Ω → ℕ) :
    noiseCurrentSpectralIntensity q I μ (totalApdGain 1 X) =
      2 * q * (∫ ω, totalLayerGain X ω ^ 2 ∂μ) * I := by
  rw [noiseCurrentSpectralIntensity_totalApdGain]
  ring

/-- Scale invariance of the excess noise factor under any non-zero deterministic absorption-region
gain $M_0 \ne 0$: $F(M_0 m_{\mathrm{L}}) = F(m_{\mathrm{L}})$. -/
theorem excessNoiseFactor_totalApdGain {n : ℕ} {M₀ : ℝ} (hM₀ : M₀ ≠ 0) (μ : Measure Ω)
    (X : Fin n → Ω → ℕ) :
    excessNoiseFactor μ (totalApdGain M₀ X) = excessNoiseFactor μ (totalLayerGain X) := by
  rw [excessNoiseFactor_def, excessNoiseFactor_def]
  have hnum : (fun ω ↦ totalApdGain M₀ X ω ^ 2) = fun ω ↦ M₀ ^ 2 * totalLayerGain X ω ^ 2 := by
    ext ω
    simp [mul_pow]
  have hden : (fun ω ↦ totalApdGain M₀ X ω) = fun ω ↦ M₀ * totalLayerGain X ω := by
    ext ω
    simp
  rw [hnum, hden, integral_const_mul, integral_const_mul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hM₀)

end DetectorNoiseRelations

section SingleLayerMoments

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma ionization_comp_eq_indicator_sum {m : ℕ} {Y : Ω → ℕ} (g : ℕ → ℝ) {ω : Ω}
    (hω : Y ω ≤ m) :
    g (Y ω) = {ω' | Y ω' = 0}.indicator (fun _ ↦ g 0) ω +
      ∑ i : Fin m, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω := by
  by_cases h0 : Y ω = 0
  · simp [h0]
  · have hpos : 1 ≤ Y ω := Nat.one_le_iff_ne_zero.mpr h0
    let i₀ : Fin m := ⟨Y ω - 1, by omega⟩
    have hi₀ : i₀.val + 1 = Y ω := Nat.sub_add_cancel hpos
    have hsum :
        ∑ i : Fin m, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω =
          g (i₀.val + 1) := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have hne_val : Y ω ≠ i.val + 1 := by
          intro heq
          apply hne
          ext
          dsimp [i₀]
          omega
        simp [hne_val]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i₀))
    simp [h0, hsum, hi₀]

private lemma integral_ionization_comp_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {p : Fin m → ℝ} {Y : Ω → ℕ}
    (hlaw : IsLayerIonizationLaw μ m p Y) (g : ℕ → ℝ) :
    ∫ ω, g (Y ω) ∂μ =
      (1 - ∑ i : Fin m, p i) * g 0 + ∑ i : Fin m, p i * g (i.val + 1) := by
  obtain ⟨hmeas, hle, hpi, hp0⟩ := (isLayerIonizationLaw_iff μ m p Y).mp hlaw
  have hs0 : MeasurableSet {ω | Y ω = 0} := hmeas (measurableSet_singleton 0)
  have hsi : ∀ i : Fin m, MeasurableSet {ω | Y ω = i.val + 1} :=
    fun i ↦ hmeas (measurableSet_singleton (i.val + 1))
  have hint0 : Integrable ({ω | Y ω = 0}.indicator (fun _ ↦ g 0)) μ :=
    (integrable_const (g 0)).indicator hs0
  have hinti : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable ({ω | Y ω = i.val + 1}.indicator (fun _ ↦ g (i.val + 1))) μ :=
    fun i _ ↦ (integrable_const (g (i.val + 1))).indicator (hsi i)
  have hint_sum : Integrable
      (fun ω ↦ ∑ i : Fin m, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω) μ := by
    have hsum_fn :
        (fun ω ↦ ∑ i : Fin m, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω) =
          ∑ i : Fin m, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) := by
      ext ω
      simp
    rw [hsum_fn]
    exact Finset.sum_induction _ (fun f ↦ Integrable f μ) (fun _ _ ha hb ↦ ha.add hb)
      (integrable_zero _ _ _) hinti
  have hae : (fun ω ↦ g (Y ω)) =ᵐ[μ] fun ω ↦
      {ω' | Y ω' = 0}.indicator (fun _ ↦ g 0) ω +
        ∑ i : Fin m, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω := by
    filter_upwards [hle] with ω hω
    exact ionization_comp_eq_indicator_sum g hω
  have hsum_int :
      ∫ ω, ∑ i : Fin m, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω ∂μ =
        ∑ i : Fin m, ∫ ω, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω ∂μ := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hint_s : Integrable
          (fun ω ↦ ∑ i ∈ s, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω) μ := by
        have hs_fn :
            (fun ω ↦ ∑ i ∈ s, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) ω) =
              ∑ i ∈ s, {ω' | Y ω' = i.val + 1}.indicator (fun _ ↦ g (i.val + 1)) := by
          ext ω
          simp
        rw [hs_fn]
        exact Finset.sum_induction _ (fun f ↦ Integrable f μ) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
          (integrable_zero _ _ _) (fun i _ ↦ hinti i (Finset.mem_univ i))
      rw [integral_add (hinti a (Finset.mem_univ a)) hint_s, ih]
  rw [integral_congr_ae hae, integral_add hint0 hint_sum,
    hsum_int, integral_indicator_const _ hs0, smul_eq_mul, hp0]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (hsi i), smul_eq_mul, hpi i]

/-- First moment of the single-layer electron-multiplication gain $1 + Y$:
$\langle 1 + Y \rangle = 1 + \sum_{i=1}^m i p_i$. -/
theorem integral_one_add_ionization_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {p : Fin m → ℝ} {Y : Ω → ℕ}
    (_hp : IsValidLayerProbs m p) (hlaw : IsLayerIonizationLaw μ m p Y) :
    ∫ ω, (1 + (Y ω : ℝ)) ∂μ = 1 + ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * p i := by
  rw [integral_ionization_comp_eq hlaw (fun k ↦ 1 + (k : ℝ))]
  have hterm :
      ∑ i : Fin m, p i * (1 + ((i.val + 1 : ℕ) : ℝ)) =
        (∑ i : Fin m, p i) + ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * p i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hterm]
  ring

/-- Second moment of the single-layer electron-multiplication gain $1 + Y$:
$\langle (1 + Y)^2 \rangle = 1 + \sum_{i=1}^m i(i + 2) p_i$. -/
theorem integral_one_add_ionization_sq_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {p : Fin m → ℝ} {Y : Ω → ℕ}
    (_hp : IsValidLayerProbs m p) (hlaw : IsLayerIonizationLaw μ m p Y) :
    ∫ ω, (1 + (Y ω : ℝ)) ^ 2 ∂μ =
      1 + ∑ i : Fin m, (((i.val + 1) * (i.val + 3) : ℕ) : ℝ) * p i := by
  rw [integral_ionization_comp_eq hlaw (fun k ↦ (1 + (k : ℝ)) ^ 2)]
  have hterm :
      ∑ i : Fin m, p i * (1 + ((i.val + 1 : ℕ) : ℝ)) ^ 2 =
        (∑ i : Fin m, p i) + ∑ i : Fin m, (((i.val + 1) * (i.val + 3) : ℕ) : ℝ) * p i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hterm]
  ring

/-- Square-integrability of `layerGain X x` under a bounded layer impact-ionization law. -/
theorem memLp_layerGain {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {p : Fin m → ℝ} {X : Fin n → Ω → ℕ} {x : Fin n}
    (hlaw : IsLayerIonizationLaw μ m p (X x)) :
    MemLp (layerGain X x) 2 μ := by
  obtain ⟨hmeas, hle, _, _⟩ := (isLayerIonizationLaw_iff μ m p (X x)).mp hlaw
  have hmeas_gain : Measurable (layerGain X x) := by
    have heq : layerGain X x = fun ω ↦ 1 + (X x ω : ℝ) := by
      ext ω
      simp
    rw [heq]
    fun_prop
  refine MemLp.of_bound hmeas_gain.aestronglyMeasurable (1 + (m : ℝ)) ?_
  filter_upwards [hle] with ω hω
  rw [layerGain_apply, Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Square-integrability of `totalLayerGain X` when each layer obeys a bounded
impact-ionization law. -/
theorem memLp_totalLayerGain {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    MemLp (totalLayerGain X) 2 μ := by
  have hmeas_prod : Measurable (totalLayerGain X) := by
    have heq : totalLayerGain X = fun ω ↦ ∏ x : Fin n, (1 + (X x ω : ℝ)) := by
      ext ω
      simp
    rw [heq]
    refine Finset.measurable_prod Finset.univ fun x _ ↦ ?_
    obtain ⟨hmeas_x, _, _, _⟩ := (isLayerIonizationLaw_iff μ m (p x) (X x)).mp (hlaw x)
    fun_prop
  refine MemLp.of_bound hmeas_prod.aestronglyMeasurable ((1 + (m : ℝ)) ^ n) ?_
  have hae_all : ∀ᵐ ω ∂μ, ∀ x : Fin n, X x ω ≤ m :=
    ae_all_iff.mpr fun x ↦ ((isLayerIonizationLaw_iff μ m (p x) (X x)).mp (hlaw x)).2.1
  filter_upwards [hae_all] with ω hω
  have hnonneg : 0 ≤ totalLayerGain X ω := by
    rw [totalLayerGain_apply]
    exact Finset.prod_nonneg fun x _ ↦ by positivity
  rw [Real.norm_of_nonneg hnonneg, totalLayerGain_apply]
  have hle_prod : ∏ x : Fin n, (1 + (X x ω : ℝ)) ≤ ∏ _ : Fin n, (1 + (m : ℝ)) := by
    gcongr with x _
    exact Nat.cast_le.mpr (hω x)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle_prod

end SingleLayerMoments

section MultilayerCascade

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma one_add_weighted_sum_pos {m : ℕ} {p : Fin m → ℝ} (hp : IsValidLayerProbs m p) :
    0 < 1 + ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * p i := by
  obtain ⟨hp_nn, _⟩ := (isValidLayerProbs_iff m p).mp hp
  have hsum_nn : 0 ≤ ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * p i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hp_nn i)
  linarith

/-- Mean total layer-gain factorization across statistically independent layers:
$\langle m_{\mathrm{L}} \rangle = \prod_{x=1}^n \langle m_x \rangle$. -/
theorem mean_totalLayerGain_eq_prod_mean {μ : Measure Ω}
    {n m : ℕ} {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ∂μ = ∏ x : Fin n, ∫ ω, layerGain X x ω ∂μ := by
  have hmX : ∀ x : Fin n, AEMeasurable (X x) μ :=
    fun x ↦ ((isLayerIonizationLaw_iff μ m (p x) (X x)).mp (hlaw x)).1.aemeasurable
  have hf : ∀ x : Fin n, AEStronglyMeasurable (fun k : ℕ ↦ 1 + (k : ℝ)) (μ.map (X x)) :=
    fun _ ↦ measurable_from_top.aestronglyMeasurable
  have hprod := hind.integral_fun_prod_comp hmX hf
  simpa only [totalLayerGain_apply, layerGain_apply] using hprod

/-- Closed-form generalized mean total layer-gain for an $n$-layer graded-bandgap APD:
$\langle m_{\mathrm{L}} \rangle = \prod_{x=1}^n (1 + \sum_{i=1}^m i p_{xi})$. -/
theorem mean_totalLayerGain_eq_generalized {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x))
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ∂μ = generalizedMeanLayerGain p := by
  rw [mean_totalLayerGain_eq_prod_mean hind hlaw, generalizedMeanLayerGain_def]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp only [layerGain_apply]
  exact integral_one_add_ionization_eq (hp x) (hlaw x)

/-- Square of the mean total layer-gain for an $n$-layer graded-bandgap APD:
$\langle m_{\mathrm{L}} \rangle^2 = \prod_{x=1}^n (1 + \sum_{i=1}^m i p_{xi})^2$. -/
theorem sq_mean_totalLayerGain_eq_generalized {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x))
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    (∫ ω, totalLayerGain X ω ∂μ) ^ 2 =
      ∏ x : Fin n, (1 + ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * p x i) ^ 2 := by
  rw [mean_totalLayerGain_eq_generalized hp hind hlaw, generalizedMeanLayerGain_def,
    Finset.prod_pow]

/-- Closed-form mean-square total layer-gain for an $n$-layer graded-bandgap APD:
$\langle m_{\mathrm{L}}^2 \rangle = \prod_{x=1}^n (1 + \sum_{i=1}^m i(i + 2) p_{xi})$. -/
theorem mean_sq_totalLayerGain_eq_generalized {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x))
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ^ 2 ∂μ = generalizedMeanSqLayerGain p := by
  have hmX : ∀ x : Fin n, AEMeasurable (X x) μ :=
    fun x ↦ ((isLayerIonizationLaw_iff μ m (p x) (X x)).mp (hlaw x)).1.aemeasurable
  have hf : ∀ x : Fin n, AEStronglyMeasurable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ 2) (μ.map (X x)) :=
    fun _ ↦ measurable_from_top.aestronglyMeasurable
  have hprod := hind.integral_fun_prod_comp hmX hf
  have hsq_eq : (fun ω ↦ totalLayerGain X ω ^ 2) = fun ω ↦ ∏ x : Fin n, (1 + (X x ω : ℝ)) ^ 2 := by
    ext ω
    rw [totalLayerGain_apply, Finset.prod_pow]
  rw [hsq_eq, hprod, generalizedMeanSqLayerGain_def]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  exact integral_one_add_ionization_sq_eq (hp x) (hlaw x)

/-- Single-layer excess noise factor in terms of the layer's ionization probabilities:
$F_x = (1 + \sum_{i=1}^m i(i + 2) p_{xi}) / (1 + \sum_{i=1}^m i p_{xi})^2$. -/
theorem excessNoiseFactor_layerGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {p : Fin m → ℝ} {X : Fin n → Ω → ℕ} {x : Fin n}
    (hp : IsValidLayerProbs m p) (hlaw : IsLayerIonizationLaw μ m p (X x)) :
    excessNoiseFactor μ (layerGain X x) = generalizedLayerExcessNoiseFactor p := by
  rw [excessNoiseFactor_def, generalizedLayerExcessNoiseFactor_def]
  have hsq : (fun ω ↦ layerGain X x ω ^ 2) = fun ω ↦ (1 + (X x ω : ℝ)) ^ 2 := by
    ext ω
    simp
  have hlin : (fun ω ↦ layerGain X x ω) = fun ω ↦ 1 + (X x ω : ℝ) := by
    ext ω
    simp
  rw [hsq, hlin, integral_one_add_ionization_sq_eq hp hlaw, integral_one_add_ionization_eq hp hlaw]

/-- Closed-form generalized total excess noise factor for an $n$-layer graded-bandgap APD:
$F(M_{\mathrm{L}}, p_{xi}) = \prod_{x=1}^n F_x$. -/
theorem excessNoiseFactor_totalLayerGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x))
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) = generalizedTotalExcessNoiseFactor p := by
  rw [excessNoiseFactor_def, mean_sq_totalLayerGain_eq_generalized hp hind hlaw,
    sq_mean_totalLayerGain_eq_generalized hp hind hlaw, generalizedMeanSqLayerGain_def,
    generalizedTotalExcessNoiseFactor_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [generalizedLayerExcessNoiseFactor_def]

/-- Multiplicative decomposition of the total excess noise factor across independent layers:
$F(m_{\mathrm{L}}) = \prod_{x=1}^n F(m_x)$. -/
theorem excessNoiseFactor_totalLayerGain_eq_prod {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x))
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) = ∏ x : Fin n, excessNoiseFactor μ (layerGain X x) := by
  rw [excessNoiseFactor_totalLayerGain_eq hp hind hlaw, generalizedTotalExcessNoiseFactor_def]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  exact (excessNoiseFactor_layerGain_eq (hp x) (hlaw x)).symm

/-- Variance identity for the total layer-gain of an $n$-layer graded-bandgap APD:
$F(m_{\mathrm{L}}) = 1 + \mathrm{var}(m_{\mathrm{L}}) / \langle m_{\mathrm{L}} \rangle^2$. -/
theorem excessNoiseFactor_totalLayerGain_eq_one_add_variance {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x))
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) =
      1 + ProbabilityTheory.variance (totalLayerGain X) μ / (∫ ω, totalLayerGain X ω ∂μ) ^ 2 := by
  refine excessNoiseFactor_eq_one_add_variance_div_sq (memLp_totalLayerGain hlaw) ?_
  rw [mean_totalLayerGain_eq_generalized hp hind hlaw, generalizedMeanLayerGain_def]
  exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ (one_add_weighted_sum_pos (hp x)).ne'

/-- Closed-form noise current spectral intensity of an $n$-layer graded-bandgap APD with
absorption-region gain $M_0$:
$S^I(f) = 2 q M_0^2 \bigl(\prod_{x=1}^n (1 + \sum_{i=1}^m i(i + 2) p_{xi})\bigr) I$. -/
theorem noiseCurrentSpectralIntensity_totalApdGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (q I M₀ : ℝ) {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x))
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    noiseCurrentSpectralIntensity q I μ (totalApdGain M₀ X) =
      2 * q * (M₀ ^ 2 * generalizedMeanSqLayerGain p) * I := by
  rw [noiseCurrentSpectralIntensity_totalApdGain,
    mean_sq_totalLayerGain_eq_generalized hp hind hlaw]

/-- Closed-form overall excess noise factor $F(M_{\mathrm{T}})$ of an $n$-layer graded-bandgap
APD when the absorption-region gain satisfies $M_0 \ne 0$. -/
theorem excessNoiseFactor_totalApdGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {M₀ : ℝ} (hM₀ : M₀ ≠ 0) {p : Fin n → Fin m → ℝ} {X : Fin n → Ω → ℕ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x))
    (hind : iIndepFun X μ) (hlaw : ∀ x : Fin n, IsLayerIonizationLaw μ m (p x) (X x)) :
    excessNoiseFactor μ (totalApdGain M₀ X) = generalizedTotalExcessNoiseFactor p := by
  rw [excessNoiseFactor_totalApdGain hM₀, excessNoiseFactor_totalLayerGain_eq hp hind hlaw]

end MultilayerCascade

section CanonicalInstantiation

/-- Mean total layer-gain on the canonical product probability space `canonicalLayerMeasure`. -/
theorem canonical_mean_totalLayerGain_eq {n m : ℕ} {p : Fin n → Fin m → ℝ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x)) :
    ∫ ω, totalLayerGain canonicalIonization ω ∂(canonicalLayerMeasure hp) =
      generalizedMeanLayerGain p :=
  mean_totalLayerGain_eq_generalized hp (iIndepFun_canonicalIonization hp)
    (isLayerIonizationLaw_canonicalIonization hp)

/-- Mean-square total layer-gain on `canonicalLayerMeasure`. -/
theorem canonical_mean_sq_totalLayerGain_eq {n m : ℕ} {p : Fin n → Fin m → ℝ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x)) :
    ∫ ω, totalLayerGain canonicalIonization ω ^ 2 ∂(canonicalLayerMeasure hp) =
      generalizedMeanSqLayerGain p :=
  mean_sq_totalLayerGain_eq_generalized hp (iIndepFun_canonicalIonization hp)
    (isLayerIonizationLaw_canonicalIonization hp)

/-- Layer-wise excess noise factor on `canonicalLayerMeasure`. -/
theorem canonical_excessNoiseFactor_layerGain_eq {n m : ℕ} {p : Fin n → Fin m → ℝ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x)) (x : Fin n) :
    excessNoiseFactor (canonicalLayerMeasure hp) (layerGain canonicalIonization x) =
      generalizedLayerExcessNoiseFactor (p x) :=
  excessNoiseFactor_layerGain_eq (hp x) (isLayerIonizationLaw_canonicalIonization hp x)

/-- Total excess noise factor on `canonicalLayerMeasure`. -/
theorem canonical_excessNoiseFactor_totalLayerGain_eq {n m : ℕ} {p : Fin n → Fin m → ℝ}
    (hp : ∀ x : Fin n, IsValidLayerProbs m (p x)) :
    excessNoiseFactor (canonicalLayerMeasure hp) (totalLayerGain canonicalIonization) =
      generalizedTotalExcessNoiseFactor p :=
  excessNoiseFactor_totalLayerGain_eq hp (iIndepFun_canonicalIonization hp)
    (isLayerIonizationLaw_canonicalIonization hp)

/-- Noise current spectral intensity on `canonicalLayerMeasure`. -/
theorem canonical_noiseCurrentSpectralIntensity_eq {n m : ℕ} (q I M₀ : ℝ)
    {p : Fin n → Fin m → ℝ} (hp : ∀ x : Fin n, IsValidLayerProbs m (p x)) :
    noiseCurrentSpectralIntensity q I (canonicalLayerMeasure hp)
      (totalApdGain M₀ canonicalIonization) =
        2 * q * (M₀ ^ 2 * generalizedMeanSqLayerGain p) * I :=
  noiseCurrentSpectralIntensity_totalApdGain_eq q I M₀ hp
    (iIndepFun_canonicalIonization hp) (isLayerIonizationLaw_canonicalIonization hp)

end CanonicalInstantiation

end Papers.arxiv_2506_14722
