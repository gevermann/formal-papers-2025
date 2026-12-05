module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Papers.arxiv_2505_08565.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Entropy Characterization of Symmetric Distributions

Formalization of Section 2 (excluding the Section 2.1 concrete examples in
`CharacterizationExamples.lean` and the counterexamples in
`CharacterizationCounterexamples.lean`) of Avhad, Lahiri, and Kattumannil (`arXiv:2505.08565`),
"On testing the class of symmetry using entropy characterization and empirical likelihood
approach", proved under standard Lean axioms.

## Main declarations

- `cdf_add_eq_survivalFun_sub`, `survivalFun_add_eq_cdf_sub`, `cdf_eq_survivalFun_reflect`,
  `survivalFun_eq_cdf_reflect`, `cdf_center_eq_half`, `survivalFun_center_eq_half`,
  `isSymmetricAbout_iff_isNegInvariant_sub`, `isSymmetricAbout_iff_cdf_add_eq_survivalFun_sub`:
  reflection identities (`\label{sym}`) and equivalence with `Measure.IsNegInvariant`.
- `condUpperDiff_eq_condLowerDiff_reflect`, `condUpperDiff_center_eq_condLowerDiff_center`:
  conditional excess-deficit reflection identity (`\label{sym1}`) for affine $\phi(x) = a x + b$.
- `genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricAbout`,
  `genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricMeasure`: sound affine forward
  implication $(i) \implies (ii)$ of Theorem 1 (`\label{theorem1}`) for symmetric weight $w$.
- `departureDelta1_integrand_eq`, `departureDelta2_integrand_eq`,
  `integrable_departureDelta1_integrand`, `integrable_departureDelta2_integrand`,
  `departureDelta_eq_zero_of_isSymmetricMeasure`: integrand reductions, integrability, and
  vanishing of $\Delta = \Delta_1 - \Delta_2$ (`\label{char}`) under distributional symmetry.
- `ae_condUpperDiff_eq_condLowerDiff_of_genCumulResidualEntropy_eq`,
  `isSymmetricAbout_of_condUpperDiff_eq_condLowerDiff_median`,
  `isSymmetricMeasure_of_condUpperDiff_eq_condLowerDiff_median`,
  `isSymmetricMeasure_of_genCumulResidualEntropy_eq`: restricted conditional converse of Theorem 1
  under additional global sign and median tail-balance hypotheses (witnessed non-vacuous in
  `CharacterizationExamples.lean`).

## Source correspondence

- `cdf_add_eq_survivalFun_sub`, `cdf_center_eq_half`, `isSymmetricAbout_iff_isNegInvariant_sub`,
  `isSymmetricAbout_iff_cdf_add_eq_survivalFun_sub`: Section 2, Eq. (`\label{sym}`, lines 90–102).
- `condUpperDiff_eq_condLowerDiff_reflect`, `condUpperDiff_center_eq_condLowerDiff_center`:
  Section 2, Eq. (`\label{sym1}`, lines 95–115).
- `genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricAbout`,
  `genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricMeasure`: Theorem 1
  (`\label{theorem1}`, lines 84–122).
- `ae_condUpperDiff_eq_condLowerDiff_of_genCumulResidualEntropy_eq`,
  `isSymmetricAbout_of_condUpperDiff_eq_condLowerDiff_median`: Theorem 1 restricted conditional
  converse (`\label{xx}`, `\label{ness}`, `\label{lb}`, lines 126–193).
- `departureDelta_eq_zero_of_isSymmetricMeasure`: Section 2, Eq. (`\label{char}`, lines 198–200).

## Formalization notes

- The paper's unamended Theorem 1 (`\label{theorem1}`, lines 84–193, both for non-affine antitone
  $\phi$ and the $(ii) \implies (i)$ converse) and Eq. (`\label{char}`, lines 197–200, claiming
  $\Delta_1 = \Delta_2$ characterizes symmetry) are refuted in
  `CharacterizationCounterexamples.lean`, as the proof assumes constant sign of $g(u)$ and $G(y)$
  without justification. Here
  `genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricMeasure` proves the sound affine forward
  implication, while `isSymmetricMeasure_of_genCumulResidualEntropy_eq` proves a restricted
  conditional converse under additional global sign and median tail-balance hypotheses (witnessed
  non-vacuous in `CharacterizationExamples.lean`). See `Papers/arxiv-2505.08565/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_08565

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Reflection Identities for Symmetric Distributions (`\label{sym}`) -/

private abbrev reflectAbout (u₀ x : ℝ) : ℝ := 2 * u₀ - x

private lemma measurable_reflectAbout (u₀ : ℝ) : Measurable (reflectAbout u₀) :=
  measurable_const.sub measurable_id

private lemma reflectAbout_involutive (u₀ : ℝ) : Function.Involutive (reflectAbout u₀) := by
  intro x; simp [reflectAbout]

private lemma preimage_reflectAbout_Iic (u₀ c : ℝ) :
    reflectAbout u₀ ⁻¹' Iic c = Ici (2 * u₀ - c) := by
  ext x
  simp only [mem_preimage, reflectAbout, mem_Iic, mem_Ici]
  constructor <;> intro h <;> linarith

/-- Reflection identity $F(u_0 + x) = \bar{F}(u_0 - x)$ (`\label{sym}`, line 92) for an atomless
probability measure symmetric about $u_0$. -/
theorem cdf_add_eq_survivalFun_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {u₀ : ℝ} (hsym : IsSymmetricAbout μ u₀) (x : ℝ) :
    cdf μ (u₀ + x) = survivalFun μ (u₀ - x) := by
  have hmap : μ.map (reflectAbout u₀) = μ := isSymmetricAbout_iff.mp hsym
  have hpre : reflectAbout u₀ ⁻¹' Iic (u₀ + x) = Ici (u₀ - x) := by
    rw [preimage_reflectAbout_Iic]; ring_nf
  rw [cdf_eq_real, measureReal_def]
  conv_lhs =>
    rw [← hmap, Measure.map_apply (measurable_reflectAbout u₀) measurableSet_Iic, hpre]
  rw [← measureReal_def, ← measureReal_congr Ioi_ae_eq_Ici, survivalFun_eq_measureReal_Ioi]

/-- Reflection identity $\bar{F}(u_0 + x) = F(u_0 - x)$ (`\label{sym}`, line 92). -/
theorem survivalFun_add_eq_cdf_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {u₀ : ℝ} (hsym : IsSymmetricAbout μ u₀) (x : ℝ) :
    survivalFun μ (u₀ + x) = cdf μ (u₀ - x) := by
  rw [survivalFun_def, cdf_add_eq_survivalFun_sub hsym x, survivalFun_def, sub_sub_cancel]

/-- Reflection identity $F(u) = \bar{F}(2 u_0 - u)$ for any $u \in \mathbb{R}$. -/
theorem cdf_eq_survivalFun_reflect {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {u₀ : ℝ} (hsym : IsSymmetricAbout μ u₀) (u : ℝ) :
    cdf μ u = survivalFun μ (2 * u₀ - u) := by
  have h := cdf_add_eq_survivalFun_sub hsym (u - u₀)
  have h1 : u₀ + (u - u₀) = u := by ring
  have h2 : u₀ - (u - u₀) = 2 * u₀ - u := by ring
  rwa [h1, h2] at h

/-- Reflection identity $\bar{F}(u) = F(2 u_0 - u)$ for any $u \in \mathbb{R}$. -/
theorem survivalFun_eq_cdf_reflect {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {u₀ : ℝ} (hsym : IsSymmetricAbout μ u₀) (u : ℝ) :
    survivalFun μ u = cdf μ (2 * u₀ - u) := by
  have h := survivalFun_add_eq_cdf_sub hsym (u - u₀)
  have h1 : u₀ + (u - u₀) = u := by ring
  have h2 : u₀ - (u - u₀) = 2 * u₀ - u := by ring
  rwa [h1, h2] at h

/-- At the center of symmetry $u_0$, $F(u_0) = 1 / 2$ (line 102). -/
theorem cdf_center_eq_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {u₀ : ℝ} (hsym : IsSymmetricAbout μ u₀) :
    cdf μ u₀ = 1 / 2 := by
  have h := cdf_add_eq_survivalFun_sub hsym 0
  simp only [add_zero, sub_zero, survivalFun_def] at h
  linarith

/-- At the center of symmetry $u_0$, $\bar{F}(u_0) = 1 / 2$ (line 102). -/
theorem survivalFun_center_eq_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {u₀ : ℝ} (hsym : IsSymmetricAbout μ u₀) :
    survivalFun μ u₀ = 1 / 2 := by
  rw [survivalFun_def, cdf_center_eq_half hsym]; norm_num

/-- Symmetry of $\mu$ about $u_0$ is equivalent to negation invariance (`Measure.IsNegInvariant`)
of the shifted pushforward measure $\mu \circ (x \mapsto x - u_0)^{-1}$. -/
public theorem isSymmetricAbout_iff_isNegInvariant_sub (μ : Measure ℝ) (u₀ : ℝ) :
    IsSymmetricAbout μ u₀ ↔ (μ.map (fun x : ℝ ↦ x - u₀)).IsNegInvariant := by
  have hsub : Measurable (fun x : ℝ ↦ x - u₀) := measurable_id.sub measurable_const
  have hadd : Measurable (fun x : ℝ ↦ x + u₀) := measurable_id.add measurable_const
  have hneg : (μ.map (fun x : ℝ ↦ x - u₀)).neg = μ.map (fun x : ℝ ↦ u₀ - x) := by
    rw [Measure.neg_def, Measure.map_map measurable_neg hsub]
    congr 1; ext x; simp
  rw [isSymmetricAbout_iff]
  refine ⟨fun hmap ↦ ⟨?_⟩, fun hinv ↦ ?_⟩
  · have h1 := congrArg (Measure.map (fun x : ℝ ↦ x - u₀)) hmap
    rw [Measure.map_map hsub (measurable_reflectAbout u₀)] at h1
    have hc : (fun x : ℝ ↦ x - u₀) ∘ reflectAbout u₀ = fun x : ℝ ↦ u₀ - x := by
      ext x; simp [reflectAbout]; ring
    rwa [hneg, ← hc]
  · have hmap : μ.map (fun x : ℝ ↦ u₀ - x) = μ.map (fun x : ℝ ↦ x - u₀) :=
      hneg.symm.trans hinv.neg_eq_self
    have h1 := congrArg (Measure.map (fun x : ℝ ↦ x + u₀)) hmap
    have hsub' : Measurable (fun x : ℝ ↦ u₀ - x) := measurable_const.sub measurable_id
    rw [Measure.map_map hadd hsub', Measure.map_map hadd hsub] at h1
    have hc1 : (fun x : ℝ ↦ x + u₀) ∘ (fun x : ℝ ↦ u₀ - x) = fun x : ℝ ↦ 2 * u₀ - x := by
      ext x; simp; ring
    have hc2 : (fun x : ℝ ↦ x + u₀) ∘ (fun x : ℝ ↦ x - u₀) = id := by ext x; simp
    rwa [hc1, hc2, Measure.map_id] at h1

/-- Characterization of symmetry about $u_0$ via the reflection identity
$F(u_0 + x) = \bar{F}(u_0 - x)$ (`\label{sym}`, line 92) for atomless probability measures. -/
public theorem isSymmetricAbout_iff_cdf_add_eq_survivalFun_sub
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] (u₀ : ℝ) :
    IsSymmetricAbout μ u₀ ↔ ∀ x : ℝ, cdf μ (u₀ + x) = survivalFun μ (u₀ - x) := by
  refine ⟨cdf_add_eq_survivalFun_sub, fun h ↦ ?_⟩
  rw [isSymmetricAbout_iff]
  have hprob_map : IsProbabilityMeasure (μ.map (reflectAbout u₀)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_reflectAbout u₀).aemeasurable).mpr
      inferInstance
  change μ.map (reflectAbout u₀) = μ
  rw [← Measure.cdf_eq_iff]; ext x
  rw [cdf_eq_real, measureReal_def,
    Measure.map_apply (measurable_reflectAbout u₀) measurableSet_Iic,
    preimage_reflectAbout_Iic u₀ x, ← measureReal_def,
    ← measureReal_congr Ioi_ae_eq_Ici, ← survivalFun_eq_measureReal_Ioi]
  have hx := (h (x - u₀)).symm
  have h2 : u₀ - (x - u₀) = 2 * u₀ - x := by ring
  rwa [add_sub_cancel, h2] at hx

/-! ### 2. Conditional Excess-Deficit Symmetry and Theorem 1 (`\label{sym1}`, `\label{theorem1}`) -/

/-- Conditional excess-deficit reflection identity (`\label{sym1}`, lines 95–115):
for $\phi(x) = a x + b$ and a measure symmetric about $u_0$,
$\mathbb{E}[\phi(X) - \phi(u) \mid X \ge u] =
\mathbb{E}[\phi(2 u_0 - u) - \phi(X) \mid X \le 2 u_0 - u]$. -/
theorem condUpperDiff_eq_condLowerDiff_reflect {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {u₀ u a b : ℝ} (hsym : IsSymmetricAbout μ u₀)
    {φ : ℝ → ℝ} (hφ : φ = fun x ↦ a * x + b) :
    condUpperDiff μ φ u = condLowerDiff μ φ (2 * u₀ - u) := by
  have hmap : μ.map (reflectAbout u₀) = μ := isSymmetricAbout_iff.mp hsym
  have hsm : StronglyMeasurable ((Ici u).indicator (fun x : ℝ ↦ φ x - φ u)) :=
    ((by rw [hφ]; fun_prop : Continuous (fun x : ℝ ↦ φ x - φ u)).stronglyMeasurable).indicator
      measurableSet_Ici
  have hint_eq : ∫ x in Ici u, (φ x - φ u) ∂μ =
      ∫ y in Iic (2 * u₀ - u), (φ (2 * u₀ - u) - φ y) ∂μ := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic]
    conv_lhs =>
      rw [← hmap, integral_map_of_stronglyMeasurable (measurable_reflectAbout u₀) hsm]
    congr 1; ext y
    by_cases hy : y ≤ 2 * u₀ - u
    · have hy' : reflectAbout u₀ y ∈ Ici u := by simp only [reflectAbout, mem_Ici]; linarith
      rw [indicator_of_mem hy', indicator_of_mem (mem_Iic.mpr hy), hφ]
      simp only [reflectAbout]; ring
    · have hy' : reflectAbout u₀ y ∉ Ici u := by simp only [reflectAbout, mem_Ici]; linarith
      rw [indicator_of_notMem hy', indicator_of_notMem (mem_Iic.mpr.mt hy)]
  rw [condUpperDiff_def, condLowerDiff_def, survivalFun_eq_cdf_reflect hsym u, hint_eq]

/-- Conditional excess-deficit equality at the center of symmetry $u_0$ (`\label{sym1}`,
line 96): $\mathbb{E}[\phi(X) - \phi(u_0) \mid X \ge u_0] =
\mathbb{E}[\phi(u_0) - \phi(X) \mid X \le u_0]$ for affine $\phi(x) = a x + b$. -/
public theorem condUpperDiff_center_eq_condLowerDiff_center
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {u₀ a b : ℝ}
    (hsym : IsSymmetricAbout μ u₀) {φ : ℝ → ℝ} (hφ : φ = fun x ↦ a * x + b) :
    condUpperDiff μ φ u₀ = condLowerDiff μ φ u₀ := by
  have h := condUpperDiff_eq_condLowerDiff_reflect (u := u₀) hsym hφ
  have h2 : 2 * u₀ - u₀ = u₀ := by ring
  rwa [h2] at h

/-- Forward implication $(i) \implies (ii)$ of Theorem 1 (`\label{theorem1}`, lines 84–122)
about a center $u_0$: if $\mu$ is atomless and symmetric about $u_0$, $\phi(x) = a x + b$ is
affine, and $w(2 u_0 - u) = w(u)$, then $\mathcal{GCRE}(X) = \mathcal{GCE}(X)$. -/
theorem genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricAbout
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {u₀ a b : ℝ}
    (hsym : IsSymmetricAbout μ u₀) {w φ : ℝ → ℝ}
    (hw : ∀ u : ℝ, w (2 * u₀ - u) = w u) (hφ : φ = fun x ↦ a * x + b)
    (hint : Integrable (fun u ↦ w u * condUpperDiff μ φ u) μ) :
    genCumulResidualEntropy μ w φ = genCumulEntropy μ w φ := by
  have hmap : μ.map (reflectAbout u₀) = μ := isSymmetricAbout_iff.mp hsym
  have h_eq : (fun u ↦ w (reflectAbout u₀ u) * condLowerDiff μ φ (reflectAbout u₀ u)) =
      fun u ↦ w u * condUpperDiff μ φ u := by
    ext u; simp only [reflectAbout]
    rw [hw u, condUpperDiff_eq_condLowerDiff_reflect hsym hφ]
  have haesm : AEStronglyMeasurable (fun u ↦ w u * condLowerDiff μ φ u)
      (μ.map (reflectAbout u₀)) := by
    rw [hmap]
    have hcomp : (fun u ↦ w u * condLowerDiff μ φ u) =
        (fun u ↦ w u * condUpperDiff μ φ u) ∘ reflectAbout u₀ := by
      ext u
      have hu := congr_fun h_eq (reflectAbout u₀ u)
      dsimp only [Function.comp_apply]
      rwa [reflectAbout_involutive u₀ u] at hu
    rw [hcomp]
    exact hint.aestronglyMeasurable.comp_measurePreserving ⟨measurable_reflectAbout u₀, hmap⟩
  have hmap_int :
      ∫ u, w u * condLowerDiff μ φ u ∂(μ.map (reflectAbout u₀)) =
        ∫ u, w u * condUpperDiff μ φ u ∂μ := by
    rw [integral_map (measurable_reflectAbout u₀).aemeasurable haesm, h_eq]
  rw [hmap] at hmap_int
  rw [genCumulResidualEntropy_def, genCumulEntropy_def, hmap_int]

/-- Forward implication $(i) \implies (ii)$ of Theorem 1 (`\label{theorem1}`, lines 84–122)
for $\mu \in \mathcal{F}_S$ with weight $w$ symmetric about the center of $\mu$ and affine
$\phi(x) = a x + b$. -/
theorem genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricMeasure
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {a b : ℝ} {w φ : ℝ → ℝ}
    (hsym : ∃ u₀ : ℝ, IsSymmetricAbout μ u₀ ∧ ∀ u : ℝ, w (2 * u₀ - u) = w u)
    (hφ : φ = fun x ↦ a * x + b)
    (hint : Integrable (fun u ↦ w u * condUpperDiff μ φ u) μ) :
    genCumulResidualEntropy μ w φ = genCumulEntropy μ w φ := by
  obtain ⟨u₀, hsym₀, hw⟩ := hsym
  exact genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricAbout hsym₀ hw hφ hint

/-! ### 3. Departure Measure Identities and Eq. (12) (`\label{char}`) -/

/-- Exact cancellation of $\bar{F}(u)$ in the $\Delta_1$ integrand:
$\bar{F}(u) F(u)\,\mathbb{E}[X - u \mid X \ge u] = F(u) \int_{[u, \infty)} (x - u)\, d\mu(x)$. -/
theorem departureDelta1_integrand_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    (survivalFun μ u * cdf μ u) * condUpperDiff μ id u =
      cdf μ u * ∫ x in Ici u, (x - u) ∂μ := by
  rw [condUpperDiff_def]
  by_cases hs : survivalFun μ u = 0
  · rw [hs, zero_mul, zero_mul]
    have hioi : μ (Ioi u) = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp
        ((survivalFun_eq_measureReal_Ioi μ u).symm.trans hs)
    have hint_eq : ∫ x in Ici u, (x - u) ∂μ = ∫ x in Ioi u, (x - u) ∂μ := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
      congr 1; ext x
      by_cases hx : x = u
      · subst hx; simp
      · have hiff : x ∈ Ici u ↔ x ∈ Ioi u := by
          simp only [mem_Ici, mem_Ioi]
          exact ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hx), le_of_lt⟩
        by_cases hmem : x ∈ Ici u
        · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem)]
        · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hiff.mpr hmem)]
    rw [hint_eq, setIntegral_measure_zero _ hioi, mul_zero]
  · simp only [id_eq]
    calc (survivalFun μ u * cdf μ u) * ((survivalFun μ u)⁻¹ * ∫ x in Ici u, (x - u) ∂μ)
        = (survivalFun μ u * (survivalFun μ u)⁻¹) * (cdf μ u * ∫ x in Ici u, (x - u) ∂μ) := by
          ring
      _ = cdf μ u * ∫ x in Ici u, (x - u) ∂μ := by rw [mul_inv_cancel₀ hs, one_mul]

/-- Exact cancellation of $F(u)$ in the $\Delta_2$ integrand:
$\bar{F}(u) F(u)\,\mathbb{E}[u - X \mid X \le u] =
\bar{F}(u) \int_{(-\infty, u]} (u - x)\, d\mu(x)$. -/
theorem departureDelta2_integrand_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    (survivalFun μ u * cdf μ u) * condLowerDiff μ id u =
      survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ := by
  rw [condLowerDiff_def]
  by_cases hc : cdf μ u = 0
  · rw [hc, mul_zero, zero_mul]
    have hiic : μ (Iic u) = 0 :=
      (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp ((cdf_eq_real μ u).symm.trans hc)
    rw [setIntegral_measure_zero _ hiic, mul_zero]
  · simp only [id_eq]
    calc (survivalFun μ u * cdf μ u) * ((cdf μ u)⁻¹ * ∫ x in Iic u, (u - x) ∂μ)
        = (cdf μ u * (cdf μ u)⁻¹) * (survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ) := by
          ring
      _ = survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ := by rw [mul_inv_cancel₀ hc, one_mul]

/-- Measurability of the truncated upper expectation
$u \mapsto \int_{[u, \infty)} (x - u)\, d\mu(x)$ for any probability measure with finite first
moment. -/
theorem measurable_setIntegral_Ici_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Measurable fun u : ℝ ↦ ∫ x in Ici u, (x - u) ∂μ := by
  have hpos : Integrable (fun x : ℝ ↦ max x 0) μ := hint.sup (integrable_const 0)
  have hneg : Integrable (fun x : ℝ ↦ max (-x) 0) μ := hint.neg.sup (integrable_const 0)
  have hanti_pos : Antitone fun u : ℝ ↦ ∫ x in Ici u, max x 0 ∂μ := fun _ _ huv ↦
    setIntegral_mono_set hpos.integrableOn (ae_of_all _ fun _ ↦ le_max_right _ _)
      (Eventually.of_forall fun _ hx ↦ le_trans huv hx)
  have hanti_neg : Antitone fun u : ℝ ↦ ∫ x in Ici u, max (-x) 0 ∂μ := fun _ _ huv ↦
    setIntegral_mono_set hneg.integrableOn (ae_of_all _ fun _ ↦ le_max_right _ _)
      (Eventually.of_forall fun _ hx ↦ le_trans huv hx)
  have hanti_meas : Antitone fun u : ℝ ↦ μ.real (Ici u) := fun _ _ huv ↦
    measureReal_mono (Ici_subset_Ici.mpr huv)
  have hsplit : (fun u : ℝ ↦ ∫ x in Ici u, (x - u) ∂μ) =
      fun u : ℝ ↦ (∫ x in Ici u, max x 0 ∂μ) - (∫ x in Ici u, max (-x) 0 ∂μ) -
        u * μ.real (Ici u) := by
    ext u
    have hde : (fun x : ℝ ↦ x - u) = fun x : ℝ ↦ (max x 0 - max (-x) 0) - u := by
      ext x; rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    calc ∫ x in Ici u, (x - u) ∂μ
        = ∫ x in Ici u, ((max x 0 - max (-x) 0) - u) ∂μ := by rw [hde]
      _ = (∫ x in Ici u, (max x 0 - max (-x) 0) ∂μ) - ∫ _ in Ici u, u ∂μ :=
          integral_sub (hpos.sub hneg).integrableOn
            (integrableOn_const (hs := measure_ne_top μ _))
      _ = (∫ x in Ici u, max x 0 ∂μ) - (∫ x in Ici u, max (-x) 0 ∂μ) - u * μ.real (Ici u) := by
          rw [integral_sub hpos.integrableOn hneg.integrableOn, setIntegral_const, smul_eq_mul,
            mul_comm]
  rw [hsplit]
  exact ((hanti_pos.measurable.sub hanti_neg.measurable).sub
    (measurable_id.mul hanti_meas.measurable))

private lemma map_neg_props {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ) :
    IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -x)) ∧
      Integrable id (μ.map (fun x : ℝ ↦ -x)) :=
  ⟨(Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance,
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hint.neg⟩

/-- Measurability of the truncated lower expectation
$u \mapsto \int_{(-\infty, u]} (u - x)\, d\mu(x)$ for any probability measure with finite first
moment. -/
theorem measurable_setIntegral_Iic_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Measurable fun u : ℝ ↦ ∫ x in Iic u, (u - x) ∂μ := by
  let ν := μ.map (fun x : ℝ ↦ -x)
  obtain ⟨hν_prob, hν_int⟩ := map_neg_props hint
  have heq : (fun u : ℝ ↦ ∫ x in Iic u, (u - x) ∂μ) =
      fun u : ℝ ↦ ∫ y in Ici (-u), (y - (-u)) ∂ν := by
    ext u
    have hsm : StronglyMeasurable ((Ici (-u)).indicator (fun y : ℝ ↦ y - (-u))) :=
      ((continuous_id.sub continuous_const).stronglyMeasurable).indicator measurableSet_Ici
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      integral_map_of_stronglyMeasurable measurable_neg hsm]
    congr 1; ext x
    by_cases hx : x ≤ u
    · have hx' : -x ∈ Ici (-u) := by simp only [mem_Ici]; linarith
      rw [indicator_of_mem (mem_Iic.mpr hx), indicator_of_mem hx']; ring
    · have hx' : -x ∉ Ici (-u) := by simp only [mem_Ici]; linarith
      rw [indicator_of_notMem (mem_Iic.mpr.mt hx), indicator_of_notMem hx']
  rw [heq]
  exact (measurable_setIntegral_Ici_sub ν hν_int).comp measurable_neg

/-- Integrability of the $\Delta_1$ integrand whenever $\mu$ is a probability measure with
finite first moment (`Integrable id μ`). -/
theorem integrable_departureDelta1_integrand {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Integrable (fun u ↦ (survivalFun μ u * cdf μ u) * condUpperDiff μ id u) μ := by
  have heq : (fun u ↦ (survivalFun μ u * cdf μ u) * condUpperDiff μ id u) =
      fun u ↦ cdf μ u * ∫ x in Ici u, (x - u) ∂μ :=
    funext (departureDelta1_integrand_eq μ)
  rw [heq]
  have hmeas : Measurable (fun u ↦ cdf μ u * ∫ x in Ici u, (x - u) ∂μ) :=
    (monotone_cdf μ).measurable.mul (measurable_setIntegral_Ici_sub μ hint)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * ∫ x, |x| ∂μ) (Eventually.of_forall ?_)
  intro u
  have hnn_int : 0 ≤ ∫ x in Ici u, (x - u) ∂μ :=
    setIntegral_nonneg measurableSet_Ici fun _ hx ↦ sub_nonneg.mpr (mem_Ici.mp hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cdf_nonneg μ u) hnn_int)]
  have hsplit : ∫ x in Ici u, (x - u) ∂μ = (∫ x in Ici u, x ∂μ) - u * μ.real (Ici u) := by
    have hid : (fun x : ℝ ↦ x - u) = fun x : ℝ ↦ id x - u := rfl
    rw [hid, integral_sub hint.integrableOn (integrableOn_const (hs := measure_ne_top μ _)),
      setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have habs : ∫ x in Ici u, x ∂μ ≤ ∫ x, |x| ∂μ :=
    (integral_mono hint.integrableOn hint.norm.integrableOn fun x ↦ le_abs_self x).trans
      (setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ abs_nonneg _))
  have hnn_abs : 0 ≤ ∫ x, |x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rcases le_total 0 u with hu | hu
  · have hle : ∫ x in Ici u, (x - u) ∂μ ≤ ∫ x, |x| ∂μ := by
      rw [hsplit]; linarith [mul_nonneg hu (measureReal_nonneg (μ := μ) (s := Ici u))]
    calc cdf μ u * ∫ x in Ici u, (x - u) ∂μ
          ≤ 1 * ∫ x, |x| ∂μ := mul_le_mul (cdf_le_one μ u) hle hnn_int zero_le_one
        _ ≤ 2 * ∫ x, |x| ∂μ := by linarith
  · have hle1 : μ.real (Ici u) ≤ 1 :=
      (measureReal_mono (subset_univ (Ici u))).trans (by simp [measureReal_def])
    have hle : ∫ x in Ici u, (x - u) ∂μ ≤ ∫ x, |x| ∂μ + (-u) := by
      rw [hsplit]; nlinarith [neg_nonneg.mpr hu]
    have hiic : cdf μ u * (-u) ≤ ∫ x, |x| ∂μ := by
      rw [cdf_eq_real, mul_comm]
      calc (-u) * μ.real (Iic u) = ∫ _ in Iic u, (-u) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Iic u, |x| ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              hint.norm.integrableOn measurableSet_Iic fun x hx ↦
                (neg_le_neg (mem_Iic.mp hx)).trans (neg_le_abs x)
        _ ≤ ∫ x, |x| ∂μ :=
            setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
    calc cdf μ u * ∫ x in Ici u, (x - u) ∂μ
          ≤ cdf μ u * (∫ x, |x| ∂μ + (-u)) := mul_le_mul_of_nonneg_left hle (cdf_nonneg μ u)
        _ = cdf μ u * ∫ x, |x| ∂μ + cdf μ u * (-u) := by ring
        _ ≤ 1 * ∫ x, |x| ∂μ + ∫ x, |x| ∂μ :=
            add_le_add (mul_le_mul_of_nonneg_right (cdf_le_one μ u) hnn_abs) hiic
        _ = 2 * ∫ x, |x| ∂μ := by ring

/-- Integrability of the $\Delta_2$ integrand whenever $\mu$ is a probability measure with
finite first moment (`Integrable id μ`). -/
theorem integrable_departureDelta2_integrand {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Integrable (fun u ↦ (survivalFun μ u * cdf μ u) * condLowerDiff μ id u) μ := by
  have heq : (fun u ↦ (survivalFun μ u * cdf μ u) * condLowerDiff μ id u) =
      fun u ↦ survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ :=
    funext (departureDelta2_integrand_eq μ)
  rw [heq]
  have hmeas : Measurable (fun u ↦ survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ) :=
    (measurable_survivalFun μ).mul (measurable_setIntegral_Iic_sub μ hint)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * ∫ x, |x| ∂μ) (Eventually.of_forall ?_)
  intro u
  have hnn_int : 0 ≤ ∫ x in Iic u, (u - x) ∂μ :=
    setIntegral_nonneg measurableSet_Iic fun _ hx ↦ sub_nonneg.mpr (mem_Iic.mp hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (survivalFun_nonneg μ u) hnn_int)]
  have hsplit : ∫ x in Iic u, (u - x) ∂μ = u * μ.real (Iic u) - ∫ x in Iic u, x ∂μ := by
    have hid : (fun x : ℝ ↦ u - x) = fun x : ℝ ↦ u - id x := rfl
    rw [hid, integral_sub (integrableOn_const (hs := measure_ne_top μ _)) hint.integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have habs : -(∫ x in Iic u, x ∂μ) ≤ ∫ x, |x| ∂μ :=
    (neg_le_abs _).trans
      ((by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x : ℝ ↦ x) :
        |∫ x in Iic u, x ∂μ| ≤ ∫ x in Iic u, |x| ∂μ).trans
        (setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)))
  have hnn_abs : 0 ≤ ∫ x, |x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rcases le_total u 0 with hu | hu
  · have hle : ∫ x in Iic u, (u - x) ∂μ ≤ ∫ x, |x| ∂μ := by
      rw [hsplit]
      have hnp : u * μ.real (Iic u) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hu (measureReal_nonneg (μ := μ) (s := Iic u))
      linarith
    calc survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ
          ≤ 1 * ∫ x, |x| ∂μ := mul_le_mul (survivalFun_le_one μ u) hle hnn_int zero_le_one
        _ ≤ 2 * ∫ x, |x| ∂μ := by linarith
  · have hle1 : μ.real (Iic u) ≤ 1 :=
      (measureReal_mono (subset_univ (Iic u))).trans (by simp [measureReal_def])
    have hle : ∫ x in Iic u, (u - x) ∂μ ≤ ∫ x, |x| ∂μ + u := by
      rw [hsplit]; nlinarith
    have hici : survivalFun μ u * u ≤ ∫ x, |x| ∂μ := by
      rw [survivalFun_eq_measureReal_Ioi, mul_comm]
      calc u * μ.real (Ioi u) = ∫ _ in Ioi u, u ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Ioi u, |x| ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              hint.norm.integrableOn measurableSet_Ioi fun x hx ↦
                (mem_Ioi.mp hx).le.trans (le_abs_self x)
        _ ≤ ∫ x, |x| ∂μ :=
            setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
    calc survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ
          ≤ survivalFun μ u * (∫ x, |x| ∂μ + u) :=
            mul_le_mul_of_nonneg_left hle (survivalFun_nonneg μ u)
        _ = survivalFun μ u * ∫ x, |x| ∂μ + survivalFun μ u * u := by ring
        _ ≤ 1 * ∫ x, |x| ∂μ + ∫ x, |x| ∂μ :=
            add_le_add (mul_le_mul_of_nonneg_right (survivalFun_le_one μ u) hnn_abs) hici
        _ = 2 * ∫ x, |x| ∂μ := by ring

/-- Vanishing of the symmetry departure measure $\Delta = \Delta_1 - \Delta_2 = 0$
(`(i) \implies` Eq. (`\label{char}`), lines 198–200) for any atomless symmetric probability
measure with finite mean. -/
theorem departureDelta_eq_zero_of_isSymmetricMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsym : IsSymmetricMeasure μ)
    (hint : Integrable id μ) :
    departureDelta1 μ = departureDelta2 μ ∧ departureDelta μ = 0 := by
  obtain ⟨u₀, hsym₀⟩ := isSymmetricMeasure_iff.mp hsym
  have hw : ∀ u : ℝ, (survivalFun μ (2 * u₀ - u) * cdf μ (2 * u₀ - u)) =
      survivalFun μ u * cdf μ u := by
    intro u
    rw [← cdf_eq_survivalFun_reflect hsym₀ u, ← survivalFun_eq_cdf_reflect hsym₀ u, mul_comm]
  have h12 : departureDelta1 μ = departureDelta2 μ := by
    rw [departureDelta1_def, departureDelta2_def]
    exact genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricAbout hsym₀ hw
      (a := 1) (b := 0) (by ext x; simp) (integrable_departureDelta1_integrand hint)
  exact ⟨h12, by rw [departureDelta_def, h12, sub_self]⟩

/-! ### 4. Restricted Conditional Converse of Theorem 1 (`\label{theorem1}`, lines 126–193) -/

/-- Restricted conditional first step of the converse of Theorem 1 (`\label{xx}`–`\label{ness}`,
lines 126–144): the paper's unamended Theorem 1 (`\label{theorem1}`) and Eq. (`\label{char}`)
converse are irreparably false (refuted in `CharacterizationCounterexamples.lean`), whereas under
$w > 0$, integrability of both $\mathcal{GCRE}$ and $\mathcal{GCE}$ integrals,
$\mathcal{GCRE}(X) = \mathcal{GCE}(X)$, and the additional global sign hypothesis
$\mathbb{E}[u - X \mid X \le u] \le \mathbb{E}[X - u \mid X \ge u]$ everywhere, the two
conditional expectations agree $\mu$-almost everywhere. -/
theorem ae_condUpperDiff_eq_condLowerDiff_of_genCumulResidualEntropy_eq
    {μ : Measure ℝ} {w : ℝ → ℝ} (hw : ∀ u : ℝ, 0 < w u)
    (hint_gcre : Integrable (fun u ↦ w u * condUpperDiff μ id u) μ)
    (hint_gce : Integrable (fun u ↦ w u * condLowerDiff μ id u) μ)
    (heq : genCumulResidualEntropy μ w id = genCumulEntropy μ w id)
    (hle : ∀ u : ℝ, condLowerDiff μ id u ≤ condUpperDiff μ id u) :
    ∀ᵐ u ∂μ, condUpperDiff μ id u = condLowerDiff μ id u := by
  have heq' : (fun u ↦ w u * (condUpperDiff μ id u - condLowerDiff μ id u)) =
      fun u ↦ w u * condUpperDiff μ id u - w u * condLowerDiff μ id u := by
    ext u; ring
  have hdiff_int : Integrable (fun u ↦ w u * (condUpperDiff μ id u - condLowerDiff μ id u)) μ := by
    rw [heq']; exact hint_gcre.sub hint_gce
  have hdiff_nonneg : 0 ≤ᵐ[μ] fun u ↦ w u * (condUpperDiff μ id u - condLowerDiff μ id u) :=
    Eventually.of_forall fun u ↦ mul_nonneg (hw u).le (sub_nonneg.mpr (hle u))
  have hint_zero : ∫ u, w u * (condUpperDiff μ id u - condLowerDiff μ id u) ∂μ = 0 := by
    rw [heq', integral_sub hint_gcre hint_gce, ← genCumulResidualEntropy_def,
      ← genCumulEntropy_def, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hint_zero
  filter_upwards [hae] with u hu
  rcases mul_eq_zero.mp hu with hwu | hdu
  · exact absurd hwu (hw u).ne'
  · linarith

private lemma survivalFun_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (v : ℝ) : survivalFun (μ.map (fun x : ℝ ↦ -x)) v = cdf μ (-v) := by
  have hν_prob : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
    Measure.map_apply measurable_neg measurableSet_Ioi]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi v = Iio (-v) := by ext x; simp
  rw [hpre, ← measureReal_def, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]

private lemma integral_Iic_cdf_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (t : ℝ) :
    ∫ u in Iic t, cdf μ u = ∫ v in Ioi (-t), survivalFun (μ.map (fun x : ℝ ↦ -x)) v := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (-t) = Iio t := by ext x; simp
  have h_eq := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (survivalFun (μ.map (fun x : ℝ ↦ -x))) (Ioi (-t))
  rw [hpre] at h_eq
  rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← h_eq]
  refine setIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_
  rw [survivalFun_map_neg, neg_neg]

private lemma integrableOn_cdf_Iic_and_integral_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (t : ℝ) :
    IntegrableOn (cdf μ) (Iic t) ∧ ∫ u in Iic t, cdf μ u = ∫ x in Iic t, (t - x) ∂μ := by
  let ν := μ.map (fun x : ℝ ↦ -x)
  obtain ⟨hν_prob, hν_int⟩ := map_neg_props hint
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre_t : (fun x : ℝ ↦ -x) ⁻¹' Ioi (-t) = Iio t := by ext x; simp
  have hint_iio : IntegrableOn (cdf μ) (Iio t) := by
    have hcomp : (fun x : ℝ ↦ survivalFun ν (-x)) = cdf μ := by
      ext x; rw [survivalFun_map_neg, neg_neg]
    rw [← hcomp, ← hpre_t]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
      (integrableOn_survivalFun_Ioi hν_int (-t))
  have h_rhs : ∫ y in Ioi (-t), (y - (-t)) ∂ν = ∫ x in Iic t, (t - x) ∂μ := by
    have hsm : StronglyMeasurable ((Ioi (-t)).indicator (fun y : ℝ ↦ y - (-t))) :=
      ((continuous_id.sub continuous_const).stronglyMeasurable).indicator measurableSet_Ioi
    rw [← integral_indicator measurableSet_Ioi,
      integral_map_of_stronglyMeasurable measurable_neg hsm]
    have hind : (fun x : ℝ ↦ (Ioi (-t)).indicator (fun y : ℝ ↦ y - (-t)) (-x)) =
        (Iio t).indicator (fun x : ℝ ↦ t - x) := by
      ext x; by_cases hx : -x ∈ Ioi (-t)
      · have hx' : x ∈ Iio t := by simp only [mem_Ioi, mem_Iio] at hx ⊢; linarith
        rw [indicator_of_mem hx, indicator_of_mem hx']; ring
      · have hx' : x ∉ Iio t := by simp only [mem_Ioi, mem_Iio] at hx ⊢; linarith
        rw [indicator_of_notMem hx, indicator_of_notMem hx']
    rw [hind, integral_indicator measurableSet_Iio, setIntegral_congr_set Iio_ae_eq_Iic]
  exact ⟨hint_iio.congr_set_ae Iio_ae_eq_Iic.symm,
    (integral_Iic_cdf_eq t).trans
      ((integral_survivalFun_Ioi_eq_setIntegral_sub hν_int (-t)).trans h_rhs)⟩

/-- Restricted conditional second step of the converse of Theorem 1 (`\label{eqlty}`–`\label{lb}`,
lines 158–193): the paper's unamended Theorem 1 (`\label{theorem1}`) and Eq. (`\label{char}`)
converse are irreparably false (refuted in `CharacterizationCounterexamples.lean`), whereas at a
median $u_0$ ($F(u_0) = 1 / 2$) of an atomless probability measure with finite mean, if
$\mathbb{E}[X - u_0 \mid X \ge u_0] = \mathbb{E}[u_0 - X \mid X \le u_0]$ and the additional
median tail-balance hypothesis holds that $y \mapsto \bar{F}(u_0 + y) - F(u_0 - y)$ does not
change sign on $[0, \infty)$, then $\mu$ is symmetric about $u_0$. -/
theorem isSymmetricAbout_of_condUpperDiff_eq_condLowerDiff_median
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable id μ) {u₀ : ℝ} (hmed : cdf μ u₀ = 1 / 2)
    (hdiff : condUpperDiff μ id u₀ = condLowerDiff μ id u₀)
    (hsign : (∀ y ∈ Ici (0 : ℝ), 0 ≤ survivalFun μ (u₀ + y) - cdf μ (u₀ - y)) ∨
      (∀ y ∈ Ici (0 : ℝ), survivalFun μ (u₀ + y) - cdf μ (u₀ - y) ≤ 0)) :
    IsSymmetricAbout μ u₀ := by
  have hsurv_u0 : survivalFun μ u₀ = 1 / 2 := by rw [survivalFun_def, hmed]; norm_num
  have hpre_add : (fun y : ℝ ↦ u₀ + y) ⁻¹' Ioi u₀ = Ioi (0 : ℝ) := by
    ext y; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  have hpre_sub : (fun y : ℝ ↦ u₀ - y) ⁻¹' Iio u₀ = Ioi (0 : ℝ) := by
    ext y; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
  have hmp_add := measurePreserving_add_left volume u₀
  have hmp_sub := Measure.measurePreserving_sub_left volume u₀
  have hupper_eq : ∫ x in Ici u₀, (x - u₀) ∂μ = ∫ y in Ioi (0 : ℝ), survivalFun μ (u₀ + y) := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
      ← integral_survivalFun_Ioi_eq_setIntegral_sub hint u₀]
    have h := hmp_add.setIntegral_preimage_emb (MeasurableEquiv.addLeft u₀).measurableEmbedding
      (survivalFun μ) (Ioi u₀)
    rw [hpre_add] at h; exact h.symm
  have hlower_eq : ∫ x in Iic u₀, (u₀ - x) ∂μ = ∫ y in Ioi (0 : ℝ), cdf μ (u₀ - y) := by
    obtain ⟨_, hc_eq⟩ := integrableOn_cdf_Iic_and_integral_eq hint u₀
    rw [← hc_eq, setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have h := hmp_sub.setIntegral_preimage_emb (MeasurableEquiv.subLeft u₀).measurableEmbedding
      (cdf μ) (Iio u₀)
    rw [hpre_sub] at h; exact h.symm
  have hint_pos_upper : IntegrableOn (fun y : ℝ ↦ survivalFun μ (u₀ + y)) (Ioi 0) := by
    rw [← hpre_add]
    exact (hmp_add.integrableOn_comp_preimage (MeasurableEquiv.addLeft u₀).measurableEmbedding).mpr
      (integrableOn_survivalFun_Ioi hint u₀)
  have hint_pos_lower : IntegrableOn (fun y : ℝ ↦ cdf μ (u₀ - y)) (Ioi 0) := by
    rw [← hpre_sub]
    exact (hmp_sub.integrableOn_comp_preimage (MeasurableEquiv.subLeft u₀).measurableEmbedding).mpr
      ((integrableOn_cdf_Iic_and_integral_eq hint u₀).1.mono_set Iio_subset_Iic_self)
  have hint_eq : ∫ y in Ioi (0 : ℝ), survivalFun μ (u₀ + y) =
      ∫ y in Ioi (0 : ℝ), cdf μ (u₀ - y) := by
    simp only [condUpperDiff_def, condLowerDiff_def, id_eq, hsurv_u0, hmed] at hdiff
    have h_mul := mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ)⁻¹ ≠ 0) hdiff
    rwa [hupper_eq, hlower_eq] at h_mul
  have hint_sub_zero :
      ∫ y in Ioi (0 : ℝ), (survivalFun μ (u₀ + y) - cdf μ (u₀ - y)) = 0 := by
    rw [integral_sub hint_pos_upper hint_pos_lower, hint_eq, sub_self]
  let G : ℝ → ℝ := fun y ↦ survivalFun μ (u₀ + y) - cdf μ (u₀ - y)
  have hae_zero : G =ᵐ[volume.restrict (Ioi 0)] 0 := by
    rcases hsign with hnn | hnp
    · exact (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ hnn y hy.le)
        (hint_pos_upper.sub hint_pos_lower)).mp hint_sub_zero
    · have hneg_zero : ∫ y in Ioi (0 : ℝ), (-G y) = 0 := by
        rw [integral_neg, hint_sub_zero, neg_zero]
      have hneg_ae := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ neg_nonneg.mpr (hnp y hy.le))
        (hint_pos_upper.sub hint_pos_lower).neg).mp hneg_zero
      filter_upwards [hneg_ae] with y hy
      simp only [Pi.zero_apply, neg_eq_zero] at hy ⊢; exact hy
  have hG_cont : Continuous G :=
    ((continuous_survivalFun_of_noAtoms μ).comp (continuous_const.add continuous_id)).sub
      ((Measure.continuous_cdf_of_noAtoms μ).comp (continuous_const.sub continuous_id))
  have hG_Ioi : ∀ y ∈ Ioi (0 : ℝ), G y = 0 := by
    intro y hy; by_contra hne
    have hopen : IsOpen ({z : ℝ | G z ≠ 0} ∩ Ioi 0) :=
      (isOpen_ne_fun hG_cont continuous_const).inter isOpen_Ioi
    have hpos : 0 < volume ({z : ℝ | G z ≠ 0} ∩ Ioi 0) := hopen.measure_pos volume ⟨y, hne, hy⟩
    have hae' : ∀ᵐ z ∂volume, z ∈ Ioi (0 : ℝ) → G z = 0 :=
      (ae_restrict_iff' measurableSet_Ioi).mp hae_zero
    have heqset : {z : ℝ | G z ≠ 0} ∩ Ioi 0 = {z : ℝ | ¬(z ∈ Ioi (0 : ℝ) → G z = 0)} := by
      ext z; simp [and_comm]
    exact hpos.ne' (heqset ▸ ae_iff.mp hae')
  refine (isSymmetricAbout_iff_cdf_add_eq_survivalFun_sub u₀).mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hG0 := hG_Ioi (-x) (neg_pos.mpr hlt)
    dsimp only [G] at hG0
    rw [sub_neg_eq_add] at hG0; rw [sub_eq_add_neg]; linarith
  · simp [hmed, hsurv_u0]
  · have hG0 := hG_Ioi x hgt
    dsimp only [G] at hG0
    rw [survivalFun_def] at hG0 ⊢; linarith

/-- Restricted conditional median converse of Theorem 1: the paper's unamended Theorem 1
(`\label{theorem1}`) and Eq. (`\label{char}`) converse are irreparably false (refuted in
`CharacterizationCounterexamples.lean`), whereas under the additional median tail-balance
hypotheses of `isSymmetricAbout_of_condUpperDiff_eq_condLowerDiff_median`,
$\mu \in \mathcal{F}_S$. -/
theorem isSymmetricMeasure_of_condUpperDiff_eq_condLowerDiff_median
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable id μ) {u₀ : ℝ} (hmed : cdf μ u₀ = 1 / 2)
    (hdiff : condUpperDiff μ id u₀ = condLowerDiff μ id u₀)
    (hsign : (∀ y ∈ Ici (0 : ℝ), 0 ≤ survivalFun μ (u₀ + y) - cdf μ (u₀ - y)) ∨
      (∀ y ∈ Ici (0 : ℝ), survivalFun μ (u₀ + y) - cdf μ (u₀ - y) ≤ 0)) :
    IsSymmetricMeasure μ :=
  isSymmetricMeasure_iff.mpr
    ⟨u₀, isSymmetricAbout_of_condUpperDiff_eq_condLowerDiff_median hint hmed hdiff hsign⟩

private lemma continuousAt_setIntegral_Ioi_unit {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_le : ∀ x, f x ≤ 1) (hf_int : ∀ a, IntegrableOn f (Ioi a))
    (hf_ioc : ∀ a b, IntegrableOn f (Ioc a b)) (u₀ : ℝ) :
    ContinuousAt (fun u : ℝ ↦ ∫ x in Ioi u, f x) u₀ := by
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {u} hu ↦ ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have hdiff : ∀ a b : ℝ, a ≤ b → |(∫ x in Ioi a, f x) - (∫ x in Ioi b, f x)| ≤ b - a := by
    intro a b hab
    have hsplit : Ioi a = Ioc a b ∪ Ioi b := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
      refine ⟨fun hxa ↦ ?_, fun h ↦ h.elim And.left (lt_of_le_of_lt hab)⟩
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hxa, hxb⟩
      · exact Or.inr (not_le.mp hxb)
    have hdisj : Disjoint (Ioc a b) (Ioi b) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx2 hx1.2
    have hadd : ∫ x in Ioi a, f x = (∫ x in Ioc a b, f x) + (∫ x in Ioi b, f x) := by
      rw [hsplit]; exact setIntegral_union hdisj measurableSet_Ioi (hf_ioc a b) (hf_int b)
    rw [hadd, add_sub_cancel_right,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hf_nn x)]
    calc ∫ x in Ioc a b, f x
          ≤ ∫ _ in Ioc a b, (1 : ℝ) :=
            setIntegral_mono_on (hf_ioc a b) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun x _ ↦ hf_le x
      _ = b - a := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]
  rcases le_total u u₀ with hle | hle
  · refine (hdiff u u₀ hle).trans_lt ?_
    rw [abs_sub_comm] at hu
    exact (le_abs_self (u₀ - u)).trans_lt hu
  · rw [abs_sub_comm]; exact (hdiff u₀ u hle).trans_lt ((le_abs_self (u - u₀)).trans_lt hu)

/-- Restricted conditional converse $(ii) \implies (i)$ of Theorem 1 (`\label{theorem1}`,
lines 126–193): the paper's unamended Theorem 1 (`\label{theorem1}`) and Eq. (`\label{char}`)
converse are irreparably false (refuted in `CharacterizationCounterexamples.lean`), while
`genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricMeasure` proves the sound affine forward
implication and this theorem proves a restricted conditional converse under additional global sign
($\mathbb{E}[u - X \mid X \le u] \le \mathbb{E}[X - u \mid X \ge u]$ everywhere) and median
tail-balance hypotheses ($y \mapsto \bar{F}(u_0 + y) - F(u_0 - y)$ of constant sign on
$[0, \infty)$ at a median $u_0 \in \mathrm{supp}(\mu)$), witnessed non-vacuous in
`CharacterizationExamples.lean`. -/
theorem isSymmetricMeasure_of_genCumulResidualEntropy_eq
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable id μ) {w : ℝ → ℝ} (hw : ∀ u : ℝ, 0 < w u)
    (hint_gcre : Integrable (fun u ↦ w u * condUpperDiff μ id u) μ)
    (hint_gce : Integrable (fun u ↦ w u * condLowerDiff μ id u) μ)
    (heq : genCumulResidualEntropy μ w id = genCumulEntropy μ w id)
    (hle : ∀ u : ℝ, condLowerDiff μ id u ≤ condUpperDiff μ id u)
    {u₀ : ℝ} (hu₀_supp : u₀ ∈ μ.support) (hmed : cdf μ u₀ = 1 / 2)
    (hsign : (∀ y ∈ Ici (0 : ℝ), 0 ≤ survivalFun μ (u₀ + y) - cdf μ (u₀ - y)) ∨
      (∀ y ∈ Ici (0 : ℝ), survivalFun μ (u₀ + y) - cdf μ (u₀ - y) ≤ 0)) :
    IsSymmetricAbout μ u₀ ∧ IsSymmetricMeasure μ := by
  have hae := ae_condUpperDiff_eq_condLowerDiff_of_genCumulResidualEntropy_eq
    hw hint_gcre hint_gce heq hle
  have hsurv : 0 < survivalFun μ u₀ := by rw [survivalFun_def, hmed]; norm_num
  have hcdf : 0 < cdf μ u₀ := by rw [hmed]; norm_num
  have hcont_u : ContinuousAt (condUpperDiff μ id) u₀ := by
    have heq_u : condUpperDiff μ id =
        fun u ↦ (survivalFun μ u)⁻¹ * ∫ x in Ioi u, survivalFun μ x := by
      ext u; simp only [condUpperDiff_def, id_eq]
      rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
        integral_survivalFun_Ioi_eq_setIntegral_sub hint u]
    rw [heq_u]
    exact ((continuous_survivalFun_of_noAtoms μ).continuousAt.inv₀ hsurv.ne').mul
      (continuousAt_setIntegral_Ioi_unit (survivalFun_nonneg μ) (survivalFun_le_one μ)
        (integrableOn_survivalFun_Ioi hint) (fun a b ↦ integrableOn_survivalFun_Ioc μ a b) u₀)
  have hcont_l : ContinuousAt (condLowerDiff μ id) u₀ := by
    let ν := μ.map (fun x : ℝ ↦ -x)
    obtain ⟨hν_prob, hν_int⟩ := map_neg_props hint
    have heq_l : condLowerDiff μ id =
        fun u ↦ (cdf μ u)⁻¹ * ∫ x in Ioi (-u), survivalFun ν x := by
      ext u; obtain ⟨_, hc⟩ := integrableOn_cdf_Iic_and_integral_eq hint u
      simp only [condLowerDiff_def, id_eq]
      rw [← hc, integral_Iic_cdf_eq u]
    rw [heq_l]
    exact ((Measure.continuous_cdf_of_noAtoms μ).continuousAt.inv₀ hcdf.ne').mul
      ((continuousAt_setIntegral_Ioi_unit (survivalFun_nonneg ν) (survivalFun_le_one ν)
        (integrableOn_survivalFun_Ioi hν_int) (fun a b ↦ integrableOn_survivalFun_Ioc ν a b)
        (-u₀)).comp continuous_neg.continuousAt)
  have hdiff : condUpperDiff μ id u₀ = condLowerDiff μ id u₀ := by
    by_contra hne
    have hopen_nhds : {u : ℝ | condUpperDiff μ id u ≠ condLowerDiff μ id u} ∈ 𝓝 u₀ := by
      have hne0 : condUpperDiff μ id u₀ - condLowerDiff μ id u₀ ≠ 0 := sub_ne_zero.mpr hne
      filter_upwards [(hcont_u.sub hcont_l).eventually_ne hne0] with u hu
      exact sub_ne_zero.mp hu
    have hpos : 0 < μ {u : ℝ | condUpperDiff μ id u ≠ condLowerDiff μ id u} :=
      (Measure.mem_support_iff_forall u₀).mp hu₀_supp _ hopen_nhds
    have hzero : μ {u : ℝ | condUpperDiff μ id u ≠ condLowerDiff μ id u} = 0 := by rwa [← ae_iff]
    exact hpos.ne' hzero
  have hsym := isSymmetricAbout_of_condUpperDiff_eq_condLowerDiff_median hint hmed hdiff hsign
  exact ⟨hsym, isSymmetricMeasure_iff.mpr ⟨u₀, hsym⟩⟩

end Papers.arxiv_2505_08565
