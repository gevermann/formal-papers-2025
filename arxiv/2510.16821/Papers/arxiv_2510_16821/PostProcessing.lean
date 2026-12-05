module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Plato, Bernd Hofmann, "Sparse
   variational regularization with oversmoothing penalty term in the scale of sequence spaces
   *", arXiv:2510.16821, https://arxiv.org/abs/2510.16821, DOI:
   https://doi.org/10.1088/1361-6420/ae57d4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16821.ConvergenceRates
public import Papers.arxiv_2510_16821.WellPosedness

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries

/-!
# Conjugate Hilbert-Space Rates, Sparse Post-Processing, and Oversmoothing Model Witness

This module formalizes the conjugate-exponent `ℓ_2(ℕ, ℝ)` convergence-rate and adjoint-range
characterization, the hard-thresholding post-processing scheme yielding guaranteed sparse
approximations across all penalty exponents `0 ≤ p ≤ q`, and a concrete intended-domain
oversmoothing model instantiating well-posedness, convergence rates, adjoint range, and sparse
post-processing simultaneously, proved under standard Lean axioms in
`namespace Papers.arxiv_2510_16821`.

## Main declarations

* **Conjugate `ℓ_2` rates & adjoint range**: `two_lt_of_inv_add_inv_eq_one`,
  `convRateGamma1_conjugate_two`, `apriori_convergence_rate_conjugate_two_isBigO`,
  `surjective_precomp_stabilityExtension`, `range_adjoint_eq_range_inclusionCLM`.
* **Hard-thresholding sparse post-processing**: `postProcSeq`, `postProcSeq_def`,
  `postProcSeq_of_pos`, `postProcSeq_of_nonpos`, `memℓp_zero_postProcSeq`,
  `exists_postProcessing_convergence_rates`, `postProcessing_convergence_rates_isBigO`,
  `postProcessing_convergence_rates_isBigO_of_forall`.
* **Intended-domain oversmoothing witness**: `harmonicSeq`, `memℓp_harmonicSeq_of_one_lt`,
  `memℓp_harmonicSeq_three_halves`, `oversmoothingSolution`, `not_memℓp_harmonicSeq_of_le_one`,
  `oversmoothingForwardOp`, `hasTwoSidedStability_oversmoothingForwardOp`,
  `tikhonovExtended_oversmoothingSolution_eq_top`, `oversmoothingPerturbedData`,
  `norm_oversmoothingPerturbedData_sub`, `oversmoothing_model_joint_nonvacuity`.

## Source correspondence

* `arXiv:2510.16821` (`main.tex`):
  - Example 1 (lines 610–626): `two_lt_of_inv_add_inv_eq_one`, `convRateGamma1_conjugate_two`,
    `apriori_convergence_rate_conjugate_two_isBigO`, `surjective_precomp_stabilityExtension`,
    `range_adjoint_eq_range_inclusionCLM`.
  - Section 4.4 and Corollary 11 (`\label{th:postproc}`, lines 929–999): `postProcSeq`,
    `exists_postProcessing_convergence_rates`, `postProcessing_convergence_rates_isBigO`,
    `postProcessing_convergence_rates_isBigO_of_forall`.
  - Joint intended-domain instantiation of Proposition 5, Theorem 7, Example 1, and Corollary 11:
    `oversmoothing_model_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_16821

open Asymptotics Filter Set Topology SequenceSpace
open scoped ENNReal NNReal lp

/-! ### 1. Conjugate-Exponent `ℓ_2(ℕ, ℝ)` Convergence Rate and Adjoint Range -/

/-- Scoped `Fact (1 ≤ ENNReal.ofReal 2)` instance for Hilbert `ℓ_2(ℕ, ℝ)` spaces. -/
scoped instance instFactOneLeOfRealTwo : Fact (1 ≤ ENNReal.ofReal 2) :=
  fact_one_le_ofReal one_le_two

private lemma pos_of_one_lt_of_inv_add_inv {q a : ℝ} (hq1 : 1 < q) (hqa : 1 / q + 1 / a = 1) :
    0 < a := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have h1q : 1 / q < 1 := (div_lt_one hq0).mpr hq1
  have h1a : 0 < 1 / a := by linarith
  exact one_div_pos.mp h1a

private lemma holderConjugate_ofReal_of_inv_add_inv {q a : ℝ} (hq1 : 1 < q)
    (hqa : 1 / q + 1 / a = 1) :
    (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal a) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have ha0 : 0 < a := pos_of_one_lt_of_inv_add_inv hq1 hqa
  refine ENNReal.HolderConjugate.of_toReal ?_
  rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal ha0.le]
  exact Real.holderConjugate_iff.mpr ⟨hq1, by simpa only [one_div] using hqa⟩

/-- Scoped self-conjugacy instance `(ENNReal.ofReal 2).HolderConjugate (ENNReal.ofReal 2)`. -/
scoped instance instHolderConjugateOfRealTwo :
    (ENNReal.ofReal 2).HolderConjugate (ENNReal.ofReal 2) :=
  holderConjugate_ofReal_of_inv_add_inv one_lt_two (by norm_num)

/-- If `1 < q < 2` and `a` is Hölder conjugate to `q` (`1 / q + 1 / a = 1`), then `2 < a`. -/
theorem two_lt_of_inv_add_inv_eq_one {q a : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    (hqa : 1 / q + 1 / a = 1) : 2 < a := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have ha0 : 0 < a := pos_of_one_lt_of_inv_add_inv hq1 hqa
  have hqa' : a + q = q * a := by
    have h := hqa
    field_simp [hq0.ne', ha0.ne'] at h
    linarith
  nlinarith

/-- For `r = 2` and Hölder conjugate exponents `1 < q < 2` and `a` satisfying `1 / q + 1 / a = 1`,
the convergence-rate exponent `convRateGamma1 q 2 a` equals `1 / 2`. -/
theorem convRateGamma1_conjugate_two {q a : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    (hqa : 1 / q + 1 / a = 1) : convRateGamma1 q 2 a = 1 / 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have ha2 : 2 < a := two_lt_of_inv_add_inv_eq_one hq1 hq2 hqa
  have ha0 : 0 < a := by linarith
  have haq : a - q ≠ 0 := by linarith
  have hqa' : a + q = q * a := by
    have h := hqa
    field_simp [hq0.ne', ha0.ne'] at h
    linarith
  rw [convRateGamma1_def]
  field_simp [haq]
  linarith

/-- Asymptotic `O(δ^(1 / 2))` convergence rate in `ℓ_2(ℕ, ℝ)` and `O(δ^(-γ₂))` penalty-gauge
stability bound for oversmoothing Tikhonov regularization with `0 ≤ p ≤ q`, `1 < q < 2`, and
conjugate conditional-stability exponent `a` (`1 / q + 1 / a = 1`). -/
theorem apriori_convergence_rate_conjugate_two_isBigO {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p q a d₁ d₂ σ : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : 1 < q) (hq2 : q < 2) (hqa : 1 / q + 1 / a = 1)
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal 2)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability (two_lt_of_inv_add_inv_eq_one hq1 hq2 hqa).le d₁ d₂ A)
    (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ))
    {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hq2.le) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hpq.trans hq2.le) A (vδ δ) σ (aprioriAlpha p q a σ δ) (uδ δ)) :
    ((fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal (hpq.trans hq2.le)) (uδ δ) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hq2.le) uDag‖) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ (1 / 2 : ℝ))) ∧
      ((fun δ ↦ lp.powerGauge (uδ δ)) =O[𝓝[>] 0] (fun δ ↦ δ ^ (-stabRateGamma2 p q a))) := by
  have h := apriori_convergence_rates_isBigO hp0 hpq hq2.le
    (two_lt_of_inv_add_inv_eq_one hq1 hq2 hqa) hσ hA uDag hδ
  rwa [convRateGamma1_conjugate_two hq1 hq2 hqa] at h

/-- Surjectivity of the Banach-space transpose `B' : StrongDual ℝ V →L[ℝ] StrongDual ℝ ℓ_a(ℕ, ℝ)`
of the canonical conditional-stability extension `B = stabilityExtension hra hA` into a real Banach
space `V`, deduced from the bounded inverse on `B.range` and Hahn–Banach extension. -/
theorem surjective_precomp_stabilityExtension {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {r a d₁ d₂ : ℝ} (hra : r ≤ a) [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal a)]
    {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V} (hA : HasTwoSidedStability hra d₁ d₂ A) :
    Function.Surjective
      (ContinuousLinearMap.precomp ℝ (stabilityExtension hra hA) :
        StrongDual ℝ V →L[ℝ] StrongDual ℝ ℓ^(ENNReal.ofReal a)(ℕ, ℝ)) := by
  intro φ
  let B := stabilityExtension hra hA
  let e : ℓ^(ENNReal.ofReal a)(ℕ, ℝ) ≃L[ℝ] B.range := stabilityExtensionRangeEquiv hra hA
  let f₀ : StrongDual ℝ B.range := φ.comp e.symm.toContinuousLinearMap
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq B.range f₀
  refine ⟨g, ContinuousLinearMap.ext fun w ↦ ?_⟩
  change g (B w) = φ w
  have hBw : B w = (e w : V) := (coe_stabilityExtensionRangeEquiv_apply hra hA w).symm
  rw [hBw, hg (e w)]
  change φ (e.symm (e w)) = φ w
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Adjoint-range identity `ℛ(A') = ℓ_q(ℕ, ℝ)` for `A : ℓ_2(ℕ, ℝ) →L[ℝ] V` satisfying two-sided
conditional stability with exponent `a` Hölder conjugate to `q` (`1 < q < 2`, `1 / q + 1 / a = 1`):
under the canonical Riesz–Hölder self-duality `lp.dualEquiv` of `ℓ_2(ℕ, ℝ)`, the range of the
Banach-space transpose `A' = ContinuousLinearMap.precomp ℝ A` coincides with the image of
`ℓ_q(ℕ, ℝ)` in `ℓ_2(ℕ, ℝ)`. -/
theorem range_adjoint_eq_range_inclusionCLM {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {q a d₁ d₂ : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hqa : 1 / q + 1 / a = 1)
    [Fact (1 ≤ ENNReal.ofReal q)] {A : ℓ^(ENNReal.ofReal 2)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability (two_lt_of_inv_add_inv_eq_one hq1 hq2 hqa).le d₁ d₂ A) :
    (lp.dualEquiv ℝ ℕ (ENNReal.ofReal 2) (ENNReal.ofReal 2) ENNReal.ofReal_ne_top).symm ''
        Set.range
          (ContinuousLinearMap.precomp ℝ A :
            StrongDual ℝ V →L[ℝ] StrongDual ℝ ℓ^(ENNReal.ofReal 2)(ℕ, ℝ)) =
      Set.range (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hq2.le)) := by
  have ha2 : 2 < a := two_lt_of_inv_add_inv_eq_one hq1 hq2 hqa
  have : Fact (1 ≤ ENNReal.ofReal a) := fact_one_le_ofReal (by linarith)
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal a) :=
    holderConjugate_ofReal_of_inv_add_inv hq1 hqa
  let B := stabilityExtension ha2.le hA
  let E := lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal ha2.le)
  let D₂ := lp.dualEquiv ℝ ℕ (ENNReal.ofReal 2) (ENNReal.ofReal 2) ENNReal.ofReal_ne_top
  let Dqa := lp.dualEquiv ℝ ℕ (ENNReal.ofReal q) (ENNReal.ofReal a) ENNReal.ofReal_ne_top
  have hAE : B.comp E = A := stabilityExtension_comp_inclusionCLM ha2.le hA
  have hB_surj := surjective_precomp_stabilityExtension ha2.le hA
  have hinc_eq :
      lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ)
          (lp.holderConjugate_antitone (p' := ENNReal.ofReal 2) (q' := ENNReal.ofReal q)
            (ENNReal.ofReal_le_ofReal ha2.le)) =
        lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hq2.le) := rfl
  have hAu : ∀ u, A u = B (E u) := fun u ↦ (DFunLike.congr_fun hAE u).symm
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    let w : ℓ^(ENNReal.ofReal q)(ℕ, ℝ) :=
      Dqa.symm (ContinuousLinearMap.precomp ℝ B g)
    have hw : Dqa w = ContinuousLinearMap.precomp ℝ B g := Dqa.apply_symm_apply _
    have hpre :
        (ContinuousLinearMap.precomp ℝ A g : StrongDual ℝ ℓ^(ENNReal.ofReal 2)(ℕ, ℝ)) =
          ContinuousLinearMap.precomp ℝ E (Dqa w) := by
      ext u
      change g (A u) = Dqa w (E u)
      rw [hw, hAu u]
      rfl
    refine ⟨w, ?_⟩
    change _ = D₂.symm (ContinuousLinearMap.precomp ℝ A g)
    rw [hpre, lp.precomp_scaleInclusionCLM_dualEquiv (p' := ENNReal.ofReal 2)
      (ENNReal.ofReal_le_ofReal ha2.le) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top w,
      D₂.symm_apply_apply, hinc_eq]
  · rintro ⟨w, rfl⟩
    obtain ⟨g, hg⟩ := hB_surj (Dqa w)
    refine ⟨ContinuousLinearMap.precomp ℝ A g, ⟨g, rfl⟩, ?_⟩
    have hpre :
        (ContinuousLinearMap.precomp ℝ A g : StrongDual ℝ ℓ^(ENNReal.ofReal 2)(ℕ, ℝ)) =
          ContinuousLinearMap.precomp ℝ E (Dqa w) := by
      ext u
      change g (A u) = Dqa w (E u)
      rw [← hg, hAu u]
      rfl
    change D₂.symm (ContinuousLinearMap.precomp ℝ A g) = _
    rw [hpre, lp.precomp_scaleInclusionCLM_dualEquiv (p' := ENNReal.ofReal 2)
      (ENNReal.ofReal_le_ofReal ha2.le) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top w,
      D₂.symm_apply_apply, hinc_eq]

/-! ### 2. Sparse Post-Processing via Hard Thresholding -/

section PostProcessing

/-- Totalized sparse post-processing map `v_{β_δ}^δ = H_{β_δ}(u) ∈ ℓ⁰(ℕ, ℝ)` equal to
`postProcElement q a hδ u` for noise levels `0 < δ` and `0` for `δ ≤ 0`. -/
def postProcSeq {p : ℝ} (q a δ : ℝ) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) : ℓ⁰(ℕ, ℝ) :=
  if hδ : 0 < δ then postProcElement q a hδ u else 0

theorem postProcSeq_def {p : ℝ} (q a δ : ℝ) :
    postProcSeq (p := p) q a δ =
      fun u ↦ if hδ : 0 < δ then postProcElement q a hδ u else 0 := by rfl

@[simp, grind =] theorem postProcSeq_of_pos {p : ℝ} (q a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    postProcSeq q a δ u = postProcElement q a hδ u := by
  simp [postProcSeq, hδ]

@[simp, grind =] theorem postProcSeq_of_nonpos {p : ℝ} (q a : ℝ) {δ : ℝ} (hδ : δ ≤ 0)
    (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    postProcSeq q a δ u = 0 := by
  have hnot : ¬ 0 < δ := not_lt.mpr hδ
  simp [postProcSeq, hnot]

/-- Every post-processed element `postProcSeq q a δ u` has finite support (`Memℓp · 0`). -/
theorem memℓp_zero_postProcSeq {p : ℝ} (q a δ : ℝ) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    Memℓp (postProcSeq q a δ u : ℕ → ℝ) 0 :=
  lp.memℓp (postProcSeq q a δ u)

private lemma inclusion_postProcElement_eq_hardThresholdLp {p q a : ℝ} (s : ℝ≥0∞)
    {δ : ℝ} (hδ : 0 < δ) (u : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)) :
    lp.inclusion (zero_le : 0 ≤ s) (postProcElement q a hδ u) =
      lp.hardThresholdLp s ENNReal.ofReal_ne_top (postProcBeta_pos q a hδ) u := by
  rw [postProcElement_def, ← lp.hardThresholdLp_def]

private lemma le_rpow_one_div_of_rpow_le' {x y τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ)
    (h : x ^ τ ≤ y) : x ≤ y ^ (1 / τ) := by
  calc x = (x ^ τ) ^ (1 / τ) := by rw [← Real.rpow_mul hx, mul_one_div_cancel hτ.ne', Real.rpow_one]
    _ ≤ y ^ (1 / τ) := Real.rpow_le_rpow (Real.rpow_nonneg hx τ) h (one_div_pos.mpr hτ).le

private lemma isBigO_nhdsGT_zero_of_eventually_le' {f : ℝ → ℝ} {C γ : ℝ}
    (hf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ f δ ∧ f δ ≤ C * δ ^ γ) :
    f =O[𝓝[>] (0 : ℝ)] (fun δ ↦ δ ^ γ) := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_nhdsWithin_of_forall fun _ hδ ↦ hδ
  refine IsBigO.of_bound C ((hf.and hpos).mono fun δ ⟨⟨hf0, hfle⟩, hδ⟩ ↦ ?_)
  rwa [Real.norm_of_nonneg hf0, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le γ)]

/-- Quantitative convergence rate `‖v_{β_δ}^δ - u^†‖_r ≤ C₁ * δ^γ₁`, penalty-gauge stability
`ℛ_p(v_{β_δ}^δ) ≤ C₂ * δ^(-γ₂)`, and support-cardinality sparsity bound
`‖v_{β_δ}^δ‖_0 ≤ C₂ * δ^(-(q a / (a - q)))` for the hard-thresholded post-processed element
`v_{β_δ}^δ = postProcElement q a hδ uMin ∈ ℓ⁰(ℕ, ℝ)` with threshold `β_δ = δ^(a / (a - q))`. -/
theorem exists_postProcessing_convergence_rates {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p q r a d₁ d₂ σ : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)]
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {δ : ℝ} (hδ : 0 < δ), ∀ {vδ : V},
      ‖vδ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ →
      ∀ {uMin : ℓ^(ENNReal.ofReal p)(ℕ, ℝ)},
        IsTikhonovMinimizer (hpq.trans hqr) A vδ σ (aprioriAlpha p q a σ δ) uMin →
        ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) (postProcElement q a hδ uMin) -
            lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖ ≤
          C₁ * δ ^ convRateGamma1 q r a ∧
          lp.powerGauge
              (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal p) (postProcElement q a hδ uMin)) ≤
            C₂ * δ ^ (-stabRateGamma2 p q a) ∧
          ‖postProcElement q a hδ uMin‖ ≤ C₂ * δ ^ (-(q * a / (a - q))) := by
  obtain ⟨C₁₀, hC₁₀_pos, C₂, hC₂_pos, hmain⟩ :=
    exists_apriori_convergence_rates hp0 hpq hqr hra hσ hA uDag
  have hr1 : 1 ≤ r := one_le_of_fact_one_le_ofReal r
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hqa : q < a := hqr.trans_lt hra
  let hpr : p ≤ r := hpq.trans hqr
  let C₁ : ℝ := C₂ ^ (1 / r) + C₁₀
  refine ⟨C₁, by positivity, C₂, hC₂_pos, fun {δ} hδ {vδ} hvδ {uMin} hMin ↦ ?_⟩
  obtain ⟨herr_min, hgauge_min⟩ := hmain hδ hvδ hMin
  have hβ : 0 < postProcBeta q a δ := postProcBeta_pos q a hδ
  obtain ⟨hjack, hbern⟩ := hardThreshold_jackson_bernstein hp0 le_rfl hpr hr1 hβ uMin
  refine ⟨?_, ?_, ?_⟩
  · have hpost_rpow :
        ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) (postProcElement q a hδ uMin) -
            lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin‖ ^ r ≤
          C₂ * δ ^ (convRateGamma1 q r a * r) := by
      rw [inclusion_postProcElement_eq_hardThresholdLp (ENNReal.ofReal r) hδ uMin]
      calc ‖lp.hardThresholdLp (ENNReal.ofReal r) ENNReal.ofReal_ne_top hβ uMin -
              lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin‖ ^ r
          ≤ lp.powerGauge uMin * postProcBeta q a δ ^ (r - p) := hjack
        _ ≤ (C₂ * δ ^ (-stabRateGamma2 p q a)) * postProcBeta q a δ ^ (r - p) :=
            mul_le_mul_of_nonneg_right hgauge_min (Real.rpow_nonneg hβ.le _)
        _ = C₂ * (postProcBeta q a δ ^ (r - p) * δ ^ (-stabRateGamma2 p q a)) := by ring
        _ = C₂ * δ ^ (convRateGamma1 q r a * r) := by
            rw [postProcBeta_rpow_mul_rpow_neg_stabRateGamma2 hqa hr0 hδ]
    have hpost_r :
        ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) (postProcElement q a hδ uMin) -
            lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin‖ ≤
          C₂ ^ (1 / r) * δ ^ convRateGamma1 q r a := by
      refine (le_rpow_one_div_of_rpow_le' (norm_nonneg _) hr0 hpost_rpow).trans_eq ?_
      rw [Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
        mul_assoc (convRateGamma1 q r a), mul_one_div_cancel hr0.ne', mul_one]
    rw [show lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) (postProcElement q a hδ uMin) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag =
        (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) (postProcElement q a hδ uMin) -
          lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin) +
        (lp.inclusion (ENNReal.ofReal_le_ofReal hpr) uMin -
          lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag) by abel]
    refine (norm_add_le _ _).trans ?_
    dsimp only [C₁]
    linarith [hpost_r, herr_min]
  · rw [inclusion_postProcElement_eq_hardThresholdLp (ENNReal.ofReal p) hδ uMin]
    calc lp.powerGauge
            (lp.hardThresholdLp (ENNReal.ofReal p) ENNReal.ofReal_ne_top hβ uMin)
        ≤ lp.powerGauge uMin * postProcBeta q a δ ^ (-(p - p)) := hbern
      _ = lp.powerGauge uMin := by rw [sub_self, neg_zero, Real.rpow_zero, mul_one]
      _ ≤ C₂ * δ ^ (-stabRateGamma2 p q a) := hgauge_min
  · have h0_eq :
        ‖postProcElement q a hδ uMin‖ =
          lp.powerGauge (lp.hardThresholdLp 0 ENNReal.ofReal_ne_top hβ uMin) := by
      rw [← inclusion_postProcElement_eq_hardThresholdLp 0 hδ uMin, lp.inclusion_refl,
        AddMonoidHom.id_apply, lp.powerGauge_zero_exp]
    have hbern0 := lp.powerGauge_hardThresholdLp_le (zero_le : 0 ≤ ENNReal.ofReal p)
      ENNReal.ofReal_ne_top hβ uMin
    rw [ENNReal.toReal_zero, ENNReal.toReal_ofReal hp0, zero_sub] at hbern0
    rw [h0_eq]
    calc lp.powerGauge (lp.hardThresholdLp 0 ENNReal.ofReal_ne_top hβ uMin)
        ≤ lp.powerGauge uMin * postProcBeta q a δ ^ (-p) := hbern0
      _ ≤ (C₂ * δ ^ (-stabRateGamma2 p q a)) * postProcBeta q a δ ^ (-p) :=
          mul_le_mul_of_nonneg_right hgauge_min (Real.rpow_nonneg hβ.le _)
      _ = C₂ * (δ ^ (-stabRateGamma2 p q a) * postProcBeta q a δ ^ (-p)) := by ring
      _ = C₂ * δ ^ (-(q * a / (a - q))) := by
          rw [postProcBeta_def, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, stabRateGamma2_def]
          congr 2
          field_simp [(sub_pos.mpr hqa).ne']
          ring

/-- Asymptotic `O(δ^γ₁)` convergence rate, `O(δ^(-γ₂))` penalty-gauge stability rate, and
`O(δ^(-(q a / (a - q))))` support-cardinality sparsity bound as `δ → 0⁺` for the sparse
hard-thresholded post-processed sequence `postProcSeq q a δ (uδ δ) ∈ ℓ⁰(ℕ, ℝ)` across all penalty
exponents `0 ≤ p ≤ q ≤ r < a` (`1 ≤ r`). -/
theorem postProcessing_convergence_rates_isBigO {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p q r a d₁ d₂ σ : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)]
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ))
    {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hδ : ∀ᶠ δ in 𝓝[>] 0,
      ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ ∧
        IsTikhonovMinimizer (hpq.trans hqr) A (vδ δ) σ (aprioriAlpha p q a σ δ) (uδ δ)) :
    ((fun δ ↦ ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) (postProcSeq q a δ (uδ δ)) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ convRateGamma1 q r a)) ∧
      ((fun δ ↦ lp.powerGauge
          (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal p) (postProcSeq q a δ (uδ δ)))) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ (-stabRateGamma2 p q a))) ∧
      ((fun δ ↦ ‖postProcSeq q a δ (uδ δ)‖) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ (-(q * a / (a - q))))) ∧
      (∀ δ : ℝ, Memℓp (postProcSeq q a δ (uδ δ) : ℕ → ℝ) 0) := by
  obtain ⟨C₁, _, C₂, _, hC⟩ :=
    exists_postProcessing_convergence_rates hp0 hpq hqr hra hσ hA uDag
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_nhdsWithin_of_forall fun _ h ↦ h
  refine ⟨isBigO_nhdsGT_zero_of_eventually_le' (C := C₁)
      ((hδ.and hpos).mono fun δ ⟨⟨hv, hu⟩, h0⟩ ↦ ⟨norm_nonneg _, ?_⟩),
    isBigO_nhdsGT_zero_of_eventually_le' (C := C₂)
      ((hδ.and hpos).mono fun δ ⟨⟨hv, hu⟩, h0⟩ ↦ ⟨lp.powerGauge_nonneg _, ?_⟩),
    isBigO_nhdsGT_zero_of_eventually_le' (C := C₂)
      ((hδ.and hpos).mono fun δ ⟨⟨hv, hu⟩, h0⟩ ↦ ⟨lp.norm_nonneg' _, ?_⟩),
    fun δ ↦ memℓp_zero_postProcSeq q a δ (uδ δ)⟩
  · rw [postProcSeq_of_pos q a h0]
    exact (hC h0 hv hu).1
  · rw [postProcSeq_of_pos q a h0]
    exact (hC h0 hv hu).2.1
  · rw [postProcSeq_of_pos q a h0]
    exact (hC h0 hv hu).2.2

/-- Pointwise-in-`δ > 0` convenience specialization of the asymptotic sparse post-processing
convergence, penalty-stability, and support-cardinality bounds as `δ → 0⁺`. -/
theorem postProcessing_convergence_rates_isBigO_of_forall {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p q r a d₁ d₂ σ : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hra : r < a) [Fact (1 ≤ ENNReal.ofReal r)]
    (hσ : 0 < σ) {A : ℓ^(ENNReal.ofReal r)(ℕ, ℝ) →L[ℝ] V}
    (hA : HasTwoSidedStability hra.le d₁ d₂ A) (uDag : ℓ^(ENNReal.ofReal q)(ℕ, ℝ))
    {vδ : ℝ → V} {uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ)}
    (hv : ∀ δ > 0, ‖vδ δ - A (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag)‖ ≤ δ)
    (hu : ∀ δ > 0,
      IsTikhonovMinimizer (hpq.trans hqr) A (vδ δ) σ (aprioriAlpha p q a σ δ) (uδ δ)) :
    ((fun δ ↦ ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal r) (postProcSeq q a δ (uδ δ)) -
        lp.inclusion (ENNReal.ofReal_le_ofReal hqr) uDag‖) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ convRateGamma1 q r a)) ∧
      ((fun δ ↦ lp.powerGauge
          (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal p) (postProcSeq q a δ (uδ δ)))) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ (-stabRateGamma2 p q a))) ∧
      ((fun δ ↦ ‖postProcSeq q a δ (uδ δ)‖) =O[𝓝[>] 0]
        (fun δ ↦ δ ^ (-(q * a / (a - q))))) ∧
      (∀ δ : ℝ, Memℓp (postProcSeq q a δ (uδ δ) : ℕ → ℝ) 0) :=
  postProcessing_convergence_rates_isBigO hp0 hpq hqr hra hσ hA uDag
    (eventually_nhdsWithin_of_forall fun δ hδ ↦ ⟨hv δ hδ, hu δ hδ⟩)

end PostProcessing

/-! ### 3. Concrete Intended-Domain Oversmoothing Non-Vacuity Witness -/

section OversmoothingWitness

/-- Scoped `Fact (1 ≤ ENNReal.ofReal (3 / 2))` instance for Banach `ℓ_{3/2}(ℕ, ℝ)` spaces. -/
scoped instance instFactOneLeOfRealThreeHalves : Fact (1 ≤ ENNReal.ofReal (3 / 2)) :=
  fact_one_le_ofReal (by norm_num)

/-- Scoped `Fact (1 ≤ ENNReal.ofReal 3)` instance for Banach `ℓ_3(ℕ, ℝ)` spaces. -/
scoped instance instFactOneLeOfRealThree : Fact (1 ≤ ENNReal.ofReal 3) :=
  fact_one_le_ofReal (by norm_num)

/-- Shifted harmonic sequence `n ↦ (n + 1)⁻¹` on `ℕ`, serving as the exact sought-after solution in
`ℓ_{3/2}(ℕ, ℝ) \ ℓ_p(ℕ, ℝ)` for all oversmoothing penalty exponents `0 ≤ p ≤ 1`. -/
def harmonicSeq : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹

theorem harmonicSeq_def : harmonicSeq = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := by rfl

@[simp, grind =] theorem harmonicSeq_apply (n : ℕ) :
    harmonicSeq n = ((n + 1 : ℕ) : ℝ)⁻¹ := by rfl

/-- The harmonic sequence `harmonicSeq` belongs to `ℓ_s(ℕ, ℝ)` for every exponent `1 < s`. -/
theorem memℓp_harmonicSeq_of_one_lt {s : ℝ} (hs : 1 < s) :
    Memℓp harmonicSeq (ENNReal.ofReal s) := by
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
  have hsum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) := by
    have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
    exact (_root_.summable_nat_add_iff 1).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using h0)
  refine memℓp_gen (hsum.congr fun n ↦ ?_)
  have hn_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
  rw [ENNReal.toReal_ofReal hs0, harmonicSeq_apply, Real.norm_of_nonneg (inv_nonneg.mpr hn_nonneg),
    Real.inv_rpow hn_nonneg]

/-- The harmonic sequence `harmonicSeq` belongs to `ℓ_{3/2}(ℕ, ℝ)`. -/
theorem memℓp_harmonicSeq_three_halves : Memℓp harmonicSeq (ENNReal.ofReal (3 / 2)) :=
  memℓp_harmonicSeq_of_one_lt (by norm_num)

/-- Bundled exact solution `u^† = ((n + 1)⁻¹)_{n ∈ ℕ} ∈ ℓ_{3/2}(ℕ, ℝ)` for the oversmoothing model
problem. -/
def oversmoothingSolution : ℓ^(ENNReal.ofReal (3 / 2))(ℕ, ℝ) :=
  ⟨harmonicSeq, memℓp_harmonicSeq_three_halves⟩

theorem oversmoothingSolution_def :
    oversmoothingSolution = ⟨harmonicSeq, memℓp_harmonicSeq_three_halves⟩ := by rfl

@[simp, grind =] theorem oversmoothingSolution_apply (n : ℕ) :
    oversmoothingSolution n = ((n + 1 : ℕ) : ℝ)⁻¹ := by rfl

/-- For every oversmoothing penalty exponent `0 ≤ p ≤ 1`, the harmonic sequence `harmonicSeq` does
not belong to `ℓ_p(ℕ, ℝ)`. -/
theorem not_memℓp_harmonicSeq_of_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ¬ Memℓp harmonicSeq (ENNReal.ofReal p) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · rw [ENNReal.ofReal_zero, memℓp_zero_iff]
    intro hfin
    have huniv : {n : ℕ | harmonicSeq n ≠ 0} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, harmonicSeq_apply]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  · intro hmem
    have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0
    have hsum : Summable (fun n : ℕ ↦ ‖harmonicSeq n‖ ^ p) := by
      have h := (memℓp_gen_iff (by rw [hp_toReal]; exact hp_pos)).mp hmem
      rwa [hp_toReal] at h
    have hharm_le : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ‖harmonicSeq n‖ ^ p := fun n ↦ by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hn0 : 0 < ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hn1
      have hrpow_le : ((n + 1 : ℕ) : ℝ) ^ p ≤ ((n + 1 : ℕ) : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hp1
      calc ((n + 1 : ℕ) : ℝ)⁻¹
          ≤ (((n + 1 : ℕ) : ℝ) ^ p)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hn0 p) hrpow_le
        _ = (((n + 1 : ℕ) : ℝ)⁻¹) ^ p := (Real.inv_rpow hn0.le p).symm
        _ = ‖harmonicSeq n‖ ^ p := by
            rw [harmonicSeq_apply, Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
    have hsum_shift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
      Summable.of_nonneg_of_le (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hharm_le hsum
    have hsum_nat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
      (_root_.summable_nat_add_iff 1).mp
        (by simpa only [Nat.cast_add, Nat.cast_one] using hsum_shift)
    exact Real.not_summable_natCast_inv hsum_nat

/-- Canonical embedding forward operator `A : ℓ_2(ℕ, ℝ) →L[ℝ] ℓ_3(ℕ, ℝ)` for the oversmoothing
sequence-space model problem (`r = 2`, `a = 3`). -/
def oversmoothingForwardOp :
    ℓ^(ENNReal.ofReal 2)(ℕ, ℝ) →L[ℝ] ℓ^(ENNReal.ofReal 3)(ℕ, ℝ) :=
  lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 3))

theorem oversmoothingForwardOp_def :
    oversmoothingForwardOp =
      lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ)
        (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 3)) := by rfl

@[simp, grind =] theorem oversmoothingForwardOp_apply (u : ℓ^(ENNReal.ofReal 2)(ℕ, ℝ)) :
    oversmoothingForwardOp u =
      lp.inclusion (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 3)) u := by
  rw [oversmoothingForwardOp_def, lp.scaleInclusionCLM_apply]

/-- The model forward operator `oversmoothingForwardOp : ℓ_2(ℕ, ℝ) →L[ℝ] ℓ_3(ℕ, ℝ)` satisfies
two-sided conditional stability with constants `d₁ = 1` and `d₂ = 1`. -/
theorem hasTwoSidedStability_oversmoothingForwardOp :
    HasTwoSidedStability (by norm_num : (2 : ℝ) ≤ 3) 1 1 oversmoothingForwardOp := by
  rw [hasTwoSidedStability_def]
  refine ⟨zero_lt_one, le_rfl, fun u ↦ ?_⟩
  rw [oversmoothingForwardOp_apply, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Genuine oversmoothing property: for every penalty exponent `0 ≤ p ≤ 1`, data `vδ`, and
regularization parameter `α`, the extended Tikhonov functional evaluates to `⊤` at the exact
solution `oversmoothingSolution ∈ ℓ_{3/2}(ℕ, ℝ) ↪ ℓ_2(ℕ, ℝ)`. -/
theorem tikhonovExtended_oversmoothingSolution_eq_top {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (vδ : ℓ^(ENNReal.ofReal 3)(ℕ, ℝ)) (α : ℝ) :
    tikhonovExtended p oversmoothingForwardOp vδ 2 α
        (lp.inclusion (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 2 : ℝ) ≤ 2))
          oversmoothingSolution) = ⊤ := by
  refine tikhonovExtended_eq_top_of_not_memℓp p oversmoothingForwardOp vδ 2 α ?_
  rw [lp.coeFn_inclusion]
  exact not_memℓp_harmonicSeq_of_le_one hp0 hp1

/-- Explicit perturbed data family `v^δ = A u^† + δ e₀ ∈ ℓ_3(ℕ, ℝ)` achieving exact noise norm `δ`
for every `δ > 0`. -/
def oversmoothingPerturbedData (δ : ℝ) : ℓ^(ENNReal.ofReal 3)(ℕ, ℝ) :=
  oversmoothingForwardOp
    (lp.inclusion (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 2 : ℝ) ≤ 2))
      oversmoothingSolution) +
    δ • lp.single (ENNReal.ofReal 3) 0 (1 : ℝ)

theorem oversmoothingPerturbedData_def (δ : ℝ) :
    oversmoothingPerturbedData δ =
      oversmoothingForwardOp
        (lp.inclusion (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 2 : ℝ) ≤ 2))
          oversmoothingSolution) +
        δ • lp.single (ENNReal.ofReal 3) 0 (1 : ℝ) := by rfl

@[simp, grind =] theorem oversmoothingPerturbedData_apply (δ : ℝ) (n : ℕ) :
    oversmoothingPerturbedData δ n =
      ((n + 1 : ℕ) : ℝ)⁻¹ + if n = 0 then δ else 0 := by
  rw [oversmoothingPerturbedData_def, lp.coeFn_add, Pi.add_apply, oversmoothingForwardOp_apply,
    lp.inclusion_apply, lp.inclusion_apply, oversmoothingSolution_apply, lp.coeFn_smul,
    Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- For every positive noise level `0 < δ`, `oversmoothingPerturbedData δ` has exact perturbation
norm `δ` relative to the noise-free image `oversmoothingForwardOp u^†`. -/
theorem norm_oversmoothingPerturbedData_sub {δ : ℝ} (hδ : 0 < δ) :
    ‖oversmoothingPerturbedData δ -
        oversmoothingForwardOp
          (lp.inclusion (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 2 : ℝ) ≤ 2))
            oversmoothingSolution)‖ = δ := by
  have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 3) 0 (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3)) 0
      (1 : ℝ), norm_one]
  rw [oversmoothingPerturbedData_def, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hδ.le, hsingle, mul_one]

/-- Comprehensive intended-domain non-vacuity witness across the entire oversmoothing regime
`0 ≤ p ≤ 1` (`q = 3 / 2`, `r = 2`, `a = 3`, `σ = 2`):
1. `oversmoothingForwardOp : ℓ_2(ℕ, ℝ) →L[ℝ] ℓ_3(ℕ, ℝ)` satisfies `HasTwoSidedStability _ 1 1`, is
   injective, strictly singular, non-compact, ill-posed of type II, and has adjoint range equal to
   `ℓ_{3/2}(ℕ, ℝ) ↪ ℓ_2(ℕ, ℝ)`;
2. `oversmoothingSolution ∈ ℓ_{3/2}(ℕ, ℝ)` has infinite oversmoothing Tikhonov functional value `⊤`
   for all `vδ` and `α`;
3. `oversmoothingPerturbedData` is a concrete non-zero perturbed data family with exact noise norm
   `δ` for all `δ > 0`;
4. for every admissible perturbed data family `vδ`, global Tikhonov minimizers
   `uδ δ ∈ ℓ_p(ℕ, ℝ)` exist for all `δ > 0`, and both `uδ δ` and their sparse post-processed
   approximations `postProcSeq (3 / 2) 3 δ (uδ δ) ∈ ℓ⁰(ℕ, ℝ)` converge in `ℓ_2(ℕ, ℝ)` to
   `oversmoothingSolution` at rate `O(δ^(1 / 2))` with `O(δ^(-γ₂))` penalty-gauge stability and
   `O(δ^(-3))` support-cardinality sparsity as `δ → 0⁺`. -/
theorem oversmoothing_model_joint_nonvacuity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let hqr : (3 / 2 : ℝ) ≤ 2 := by norm_num
    let hpr : p ≤ 2 := by linarith
    (HasTwoSidedStability (by norm_num : (2 : ℝ) ≤ 3) 1 1 oversmoothingForwardOp ∧
      Function.Injective oversmoothingForwardOp ∧
      oversmoothingForwardOp.IsStrictlySingular ∧
      ¬ IsCompactOperator oversmoothingForwardOp ∧
      IsNashedIllPosedTypeII oversmoothingForwardOp ∧
      (lp.dualEquiv ℝ ℕ (ENNReal.ofReal 2) (ENNReal.ofReal 2) ENNReal.ofReal_ne_top).symm ''
          Set.range
            (ContinuousLinearMap.precomp ℝ oversmoothingForwardOp :
              StrongDual ℝ ℓ^(ENNReal.ofReal 3)(ℕ, ℝ) →L[ℝ]
                StrongDual ℝ ℓ^(ENNReal.ofReal 2)(ℕ, ℝ)) =
        Set.range (lp.scaleInclusionCLM ℝ (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_le_ofReal hqr))) ∧
    (∀ (vδ : ℓ^(ENNReal.ofReal 3)(ℕ, ℝ)) (α : ℝ),
      tikhonovExtended p oversmoothingForwardOp vδ 2 α
        (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) oversmoothingSolution) = ⊤) ∧
    (∀ δ > 0,
      oversmoothingPerturbedData δ ≠
        oversmoothingForwardOp
          (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) oversmoothingSolution) ∧
      ‖oversmoothingPerturbedData δ -
          oversmoothingForwardOp
            (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) oversmoothingSolution)‖ ≤ δ) ∧
    (∀ (vδ : ℝ → ℓ^(ENNReal.ofReal 3)(ℕ, ℝ)),
      (∀ δ > 0,
        ‖vδ δ - oversmoothingForwardOp
            (lp.inclusion (ENNReal.ofReal_le_ofReal hqr) oversmoothingSolution)‖ ≤ δ) →
      ∃ uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ),
        (∀ δ > 0,
          IsTikhonovMinimizer hpr oversmoothingForwardOp (vδ δ) 2
            (aprioriAlpha p (3 / 2) 3 2 δ) (uδ δ)) ∧
        ((fun δ ↦ ‖lp.inclusion (ENNReal.ofReal_le_ofReal hpr) (uδ δ) -
            lp.inclusion (ENNReal.ofReal_le_ofReal hqr) oversmoothingSolution‖) =O[𝓝[>] 0]
          (fun δ ↦ δ ^ (1 / 2 : ℝ))) ∧
        ((fun δ ↦ lp.powerGauge (uδ δ)) =O[𝓝[>] 0]
          (fun δ ↦ δ ^ (-stabRateGamma2 p (3 / 2) 3))) ∧
        ((fun δ ↦ ‖lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal 2)
              (postProcSeq (3 / 2) 3 δ (uδ δ)) -
            lp.inclusion (ENNReal.ofReal_le_ofReal hqr) oversmoothingSolution‖) =O[𝓝[>] 0]
          (fun δ ↦ δ ^ (1 / 2 : ℝ))) ∧
        ((fun δ ↦ lp.powerGauge
            (lp.inclusion (zero_le : 0 ≤ ENNReal.ofReal p)
              (postProcSeq (3 / 2) 3 δ (uδ δ)))) =O[𝓝[>] 0]
          (fun δ ↦ δ ^ (-stabRateGamma2 p (3 / 2) 3))) ∧
        ((fun δ ↦ ‖postProcSeq (3 / 2) 3 δ (uδ δ)‖) =O[𝓝[>] 0]
          (fun δ ↦ δ ^ (-3 : ℝ))) ∧
        (∀ δ : ℝ, Memℓp (postProcSeq (3 / 2) 3 δ (uδ δ) : ℕ → ℝ) 0)) := by
  dsimp only
  have hA := hasTwoSidedStability_oversmoothingForwardOp
  have hra : (2 : ℝ) < 3 := by norm_num
  have hq1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hq2 : (3 / 2 : ℝ) < 2 := by norm_num
  have hqa : 1 / (3 / 2 : ℝ) + 1 / (3 : ℝ) = 1 := by norm_num
  have hpq : p ≤ 3 / 2 := by linarith
  have hσ : (0 : ℝ) < 2 := by norm_num
  obtain ⟨hA_inj, hA_nc, hA_ss, hA_II⟩ := hA.illPosed_modelScheme hra
  have hadj := range_adjoint_eq_range_inclusionCLM hq1 hq2 hqa hA
  refine ⟨⟨hA, hA_inj, hA_ss, hA_nc, hA_II, hadj⟩,
    tikhonovExtended_oversmoothingSolution_eq_top hp0 hp1,
    fun δ hδ ↦ ⟨fun heq ↦ ?_, (norm_oversmoothingPerturbedData_sub hδ).le⟩,
    fun vδ hvδ ↦ ?_⟩
  · have h0 := norm_oversmoothingPerturbedData_sub hδ
    rw [heq, sub_self, norm_zero] at h0
    exact hδ.ne h0
  · classical
    have hex : ∀ {δ : ℝ}, 0 < δ →
        ∃ u₀ : ℓ^(ENNReal.ofReal p)(ℕ, ℝ),
          IsTikhonovMinimizer (hpq.trans hq2.le) oversmoothingForwardOp (vδ δ) 2
            (aprioriAlpha p (3 / 2) 3 2 δ) u₀ := fun {δ} hδ ↦ by
      obtain ⟨u₀, hMin, -, -⟩ := exists_tikhonovMinimizer hp0 (hpq.trans hq2.le) hra hσ hA
        (aprioriAlpha_pos p (3 / 2) 3 2 hδ) (vδ δ)
      exact ⟨u₀, hMin⟩
    let uδ : ℝ → ℓ^(ENNReal.ofReal p)(ℕ, ℝ) :=
      fun δ ↦ if hδ : 0 < δ then Classical.choose (hex hδ) else 0
    have huδ : ∀ δ > 0,
        IsTikhonovMinimizer (hpq.trans hq2.le) oversmoothingForwardOp (vδ δ) 2
          (aprioriAlpha p (3 / 2) 3 2 δ) (uδ δ) := fun δ hδ ↦ by
      simp only [uδ, hδ, ↓reduceDIte]
      exact Classical.choose_spec (hex hδ)
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖vδ δ - oversmoothingForwardOp
            (lp.inclusion (ENNReal.ofReal_le_ofReal hq2.le) oversmoothingSolution)‖ ≤ δ ∧
          IsTikhonovMinimizer (hpq.trans hq2.le) oversmoothingForwardOp (vδ δ) 2
            (aprioriAlpha p (3 / 2) 3 2 δ) (uδ δ) :=
      eventually_nhdsWithin_of_forall fun δ hδ ↦ ⟨hvδ δ hδ, huδ δ hδ⟩
    obtain ⟨hconv_u, hstab_u⟩ :=
      apriori_convergence_rate_conjugate_two_isBigO hp0 hpq hq1 hq2 hqa hσ hA
        oversmoothingSolution hev
    obtain ⟨hconv_post, hstab_post, hcard_post, hmem0_post⟩ :=
      postProcessing_convergence_rates_isBigO hp0 hpq hq2.le hra hσ hA
        oversmoothingSolution hev
    rw [convRateGamma1_conjugate_two hq1 hq2 hqa] at hconv_post
    have hcard_exp : -((3 / 2 : ℝ) * 3 / (3 - 3 / 2)) = -3 := by norm_num
    rw [hcard_exp] at hcard_post
    exact ⟨uδ, huδ, hconv_u, hstab_u, hconv_post, hstab_post, hcard_post, hmem0_post⟩

end OversmoothingWitness

end Papers.arxiv_2510_16821
