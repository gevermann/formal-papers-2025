module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2505_17851.CompositeMinimax
import Papers.arxiv_2505_17851.SimpleNull
import Papers.arxiv_2505_17851.StructuralResults

/-!
# Atomic Strict-Interval Counterexamples and Joint Intended-Domain Non-Vacuity

This module formalizes the sharp counterexamples to strict threshold separation (`ℓ < u`) in
non-atomless exponential families (`arXiv:2505.17851v1`, Corollary 6, Theorem 9, and
Theorem 11), together with a joint intended-domain non-vacuity witness for the main theorems
under standard Lean axioms:

1. **Atomic Gaussian exponential family**: `atomGaussianMeasure := volume + 100 • dirac 0` and
   `atomGaussianDensity` form a valid exponential family on `[-1, 1]` satisfying
   `IsDensityFamily`, `HasTVContinuousMutuallyAbsCont`, `expFamilyDomain = univ`, and the
   multi-value condition `∀ c₁ c₂, atomGaussianMeasure {y | id y ∉ {c₁, c₂}} ≠ 0`
   (`atomGaussian_standing_hypotheses`).
2. **Collapse to `ℓ = u = 0`**: for `α = 1 / 10`, `g = id`, and symmetric alternative prior
   `Λ₁ = (1/2) δ_{-1} + (1/2) δ_1`, the unique optimal rule puts probability `c₀ ∈ (0, 1)` on the
   atom `0` and `1` elsewhere (`twoSidedStatRule id 0 0 (constDecisionRule c₀)`), strictly
   outperforming every two-sided rule `twoSidedStatRule id ℓ u γ` with `ℓ < u` across:
   - simple null `θ₀ = 0` (`not_strict_lt_twoSidedStatRule_simpleNull_atom`),
   - composite integrated null with `Λ₀ = δ_0`
     (`not_strict_lt_twoSidedStatRule_compositeAvg_atom`),
   - composite supremum null on `[-1/5, 1/5]`
     (`not_strict_lt_twoSidedStatRule_compositeSup_atom`).
3. **Joint intended-domain non-vacuity**: `normalProspect_joint_nonvacuity` inhabits all standing
   hypotheses of Theorems 5, 8, 9, 10, and 11 simultaneously on `N(θ, 1)` over `[-1, 1]` with
   `Θ₀ = [-1/5, 1/5]`, uniform `Λ₀`, uniform `Λ₁`, `prospectWeight (69 / 100)`, and `α = 1 / 10`.

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{cor:convexity}` (line 421) — `not_strict_lt_twoSidedStatRule_simpleNull_atom`
- `\label{theorem:composiste_null_exponential}` (line 690) —
  `not_strict_lt_twoSidedStatRule_compositeAvg_atom`
- `\label{theorem:composiste_exponential_supremum}` (line 775) —
  `atomGaussian_standing_hypotheses`, `not_strict_lt_twoSidedStatRule_compositeSup_atom`
- Sections IV–VI standing assumptions — `normalProspect_joint_nonvacuity`

## Formalization Notes

In `arXiv:2505.17851v1` (Corollary 6 line 421, Theorem 9 line 690, Theorem 11 line 775), the
statements claim strict interval endpoints `ℓ < u` without excluding atoms of `T` (in Theorem 11,
assuming only that `T` takes more than two values). On `atomGaussianMeasure`, `T = id` takes
uncountably many values (`atomGaussian_standing_hypotheses`), yet every strict-interval rule
`ℓ < u` is strictly suboptimal for all three formulations (`ℓ = u = 0` is uniquely optimal).
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### 1. Atomic Gaussian Exponential Family & Standing Hypotheses -/

section AtomicModel

/-- Reference measure `volume + 100 • δ₀` on `ℝ` with an atom of mass `100` at `0`. -/
noncomputable def atomGaussianMeasure : Measure ℝ :=
  volume + (100 : ℝ≥0∞) • Measure.dirac 0

/-- Definitional equality for `atomGaussianMeasure`. -/
theorem atomGaussianMeasure_def :
    atomGaussianMeasure = volume + (100 : ℝ≥0∞) • Measure.dirac 0 := (rfl)

/-- `atomGaussianMeasure` is `σ`-finite. -/
instance instSigmaFiniteAtomGaussianMeasure : SigmaFinite atomGaussianMeasure := by
  refine Measure.sigmaFinite_of_countable (S := range fun n : ℕ ↦ Icc (-(n : ℝ)) n)
    (countable_range _) (fun s hs ↦ ?_) ?_
  · rcases hs with ⟨n, rfl⟩
    rw [atomGaussianMeasure_def, add_apply, smul_apply, smul_eq_mul, Real.volume_Icc]
    have hdir : Measure.dirac (0 : ℝ) (Icc (-(n : ℝ)) n) ≤ 1 := by
      rw [Measure.dirac_apply' _ measurableSet_Icc]
      by_cases h0 : (0 : ℝ) ∈ Icc (-(n : ℝ)) n <;> simp [h0]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.coe_lt_top (hdir.trans_lt ENNReal.one_lt_top)⟩
  · ext y
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    exact ⟨n, by linarith [neg_abs_le y], (le_abs_self y).trans hn⟩

/-- Exponential-family density with base measure `atomGaussianMeasure`, base density
`gaussianBaseMeasureDensity 1`, and sufficient statistic `id`. -/
noncomputable def atomGaussianDensity (θ y : ℝ) : ℝ :=
  expFamilyDensity atomGaussianMeasure (gaussianBaseMeasureDensity 1) id θ y

/-- Unapplied definitional equality for `atomGaussianDensity`. -/
theorem atomGaussianDensity_def (θ : ℝ) :
    atomGaussianDensity θ =
      expFamilyDensity atomGaussianMeasure (gaussianBaseMeasureDensity 1) id θ := (rfl)

/-- Pointwise evaluation of `atomGaussianDensity`. -/
@[simp, grind =] theorem atomGaussianDensity_apply (θ y : ℝ) :
    atomGaussianDensity θ y =
      expFamilyDensity atomGaussianMeasure (gaussianBaseMeasureDensity 1) id θ y := (rfl)

private lemma atomGaussian_vol_integral (θ : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y)) volume ∧
      ∫ y : ℝ, gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y) ∂volume =
        Real.exp (θ ^ 2 / 2) := by
  have hmem :
      θ ∈ expFamilyDomain volume (gaussianBaseMeasureDensity 1) (gaussianSuffStat 1) := by
    rw [expFamilyDomain_gaussian_eq_univ zero_lt_one]; exact mem_univ θ
  rw [mem_expFamilyDomain_iff] at hmem
  have hint :
      Integrable (fun y : ℝ ↦ gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y)) volume := by
    simpa [gaussianSuffStat_apply] using hmem
  have hc := expFamilyNormConst_gaussian zero_lt_one θ
  rw [expFamilyNormConst_apply, show gaussianSuffStat 1 = (id : ℝ → ℝ) from
    funext fun z ↦ by simp [gaussianSuffStat_apply]] at hc
  have hinv := congrArg Inv.inv hc
  rw [inv_inv, ← Real.exp_neg] at hinv
  exact ⟨hint, by simpa [neg_div, neg_neg] using hinv⟩

private lemma atomGaussian_integrable (θ : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y))
      atomGaussianMeasure := by
  rw [atomGaussianMeasure_def]
  exact (atomGaussian_vol_integral θ).1.add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))

private lemma atomGaussian_normDenom (θ : ℝ) :
    ∫ y : ℝ, gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y) ∂atomGaussianMeasure =
      Real.exp (θ ^ 2 / 2) + 100 * (√(2 * Real.pi))⁻¹ := by
  have hdir_val :
      ∫ y : ℝ, gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y)
        ∂((100 : ℝ≥0∞) • Measure.dirac 0) = 100 * (√(2 * Real.pi))⁻¹ := by
    rw [integral_smul_measure,
      MeasureTheory.integral_dirac
        (fun y ↦ gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y)) 0,
      smul_eq_mul]
    simp [gaussianBaseMeasureDensity_apply]
  rw [atomGaussianMeasure_def, integral_add_measure (atomGaussian_vol_integral θ).1
      ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)),
    (atomGaussian_vol_integral θ).2, hdir_val]

private lemma atomGaussian_normDenom_symm (θ : ℝ) :
    expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id (-θ) =
      expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id θ := by
  simp only [expFamilyNormConst_apply, atomGaussian_normDenom, neg_sq]

private lemma atomGaussianDensity_integrable (θ : ℝ) {δ : ℝ → ℝ} (hδ : IsRandomizedTest δ) :
    Integrable (fun y : ℝ ↦ δ y * atomGaussianDensity θ y) atomGaussianMeasure := by
  have h0 := (atomGaussian_integrable θ).const_mul
    (expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id θ)
  have heq : (fun y : ℝ ↦ expFamilyNormConst atomGaussianMeasure
      (gaussianBaseMeasureDensity 1) id θ *
      (gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y))) = atomGaussianDensity θ := by
    ext y; simp only [atomGaussianDensity_apply, expFamilyDensity_apply, mul_assoc]
  rw [heq] at h0
  exact h0.bdd_mul hδ.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (hδ.nonneg y)]; exact hδ.le_one y)

private lemma atomGaussianDensity_integrable_vol (θ : ℝ) :
    Integrable (fun y : ℝ ↦ atomGaussianDensity θ y) volume := by
  have h0 := atomGaussianDensity_integrable θ isRandomizedTest_alwaysRejectRule
  simp only [alwaysRejectRule_apply, one_mul] at h0
  exact h0.mono_measure ((Measure.le_add_right le_rfl).trans_eq atomGaussianMeasure_def.symm)

/-- All standing hypotheses of Theorem 5, Corollary 6, Theorem 8, Theorem 9, Theorem 10, and
Theorem 11 (including `T` taking more than two values) hold for `atomGaussianDensity` on
`[-1, 1]`. -/
theorem atomGaussian_standing_hypotheses :
    expFamilyDomain atomGaussianMeasure (gaussianBaseMeasureDensity 1) id = univ ∧
      IsDensityFamily atomGaussianMeasure
        (fun θ : Icc (-1 : ℝ) 1 ↦ atomGaussianDensity θ) ∧
      HasTVContinuousMutuallyAbsCont atomGaussianMeasure
        (fun θ : Icc (-1 : ℝ) 1 ↦ atomGaussianDensity θ) ∧
      (∀ c₁ c₂ : ℝ, atomGaussianMeasure {y : ℝ | id y ∉ ({c₁, c₂} : Set ℝ)} ≠ 0) := by
  have hh_meas : Measurable (gaussianBaseMeasureDensity 1) := by
    simp_rw [gaussianBaseMeasureDensity_def]; fun_prop
  have hh_nn : ∀ y, 0 ≤ gaussianBaseMeasureDensity 1 y := fun y ↦ by
    rw [gaussianBaseMeasureDensity_apply]; positivity
  have hh_pos : atomGaussianMeasure {y : ℝ | 0 < gaussianBaseMeasureDensity 1 y} ≠ 0 := by
    have huniv : {y : ℝ | 0 < gaussianBaseMeasureDensity 1 y} = univ :=
      eq_univ_of_forall fun y ↦ by
        simp only [mem_ofPred_eq, gaussianBaseMeasureDensity_apply]; positivity
    rw [huniv, atomGaussianMeasure_def, add_apply, Real.volume_univ]
    exact ne_of_gt (lt_of_lt_of_le (by simp) le_self_add)
  have hdom : expFamilyDomain atomGaussianMeasure (gaussianBaseMeasureDensity 1) id = univ := by
    ext θ; simp only [mem_expFamilyDomain_iff, mem_univ, iff_true]
    exact atomGaussian_integrable θ
  have hsub : Icc (-1 : ℝ) 1 ⊆
      expFamilyDomain atomGaussianMeasure (gaussianBaseMeasureDensity 1) id := by
    rw [hdom]; exact subset_univ _
  refine ⟨hdom, ?_, ?_, ?_⟩
  · simpa [atomGaussianDensity_def] using
      isDensityFamily_expFamilyDensity hh_meas hh_nn measurable_id hh_pos hsub
  · simpa [atomGaussianDensity_def] using
      hasTVContinuousMutuallyAbsCont_expFamilyDensity hh_nn hh_pos isCompact_Icc hsub
  · intro c₁ c₂ hzero
    have hvol0 : volume {y : ℝ | id y ∉ ({c₁, c₂} : Set ℝ)} = 0 := by
      have hle : volume {y : ℝ | id y ∉ ({c₁, c₂} : Set ℝ)} ≤
          atomGaussianMeasure {y : ℝ | id y ∉ ({c₁, c₂} : Set ℝ)} :=
        (Measure.le_add_right le_rfl).trans_eq atomGaussianMeasure_def.symm _
      exact le_antisymm (hle.trans_eq hzero) bot_le
    have huniv : volume (univ : Set ℝ) = 0 := by
      rw [show (univ : Set ℝ) = {y : ℝ | id y ∉ ({c₁, c₂} : Set ℝ)} ∪ ({c₁, c₂} : Set ℝ) by
        ext y; simp; tauto]
      exact measure_union_null hvol0 ((Set.toFinite _).measure_zero volume)
    rw [Real.volume_univ] at huniv
    exact ENNReal.top_ne_zero huniv

end AtomicModel

/-! ### 2. Atomic Counterexamples to Strict `ℓ < u` Across All Three Formulations -/

section AtomicCounterexamples

private noncomputable def atomOptProb (b : ℝ) : ℝ :=
  1 / 10 - (9 / 1000 : ℝ) * √(2 * Real.pi) * Real.exp (b ^ 2 / 2)

private lemma atom_sqrt_pi_lt : √(2 * Real.pi) < 3 :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith [Real.pi_lt_four])

private lemma atom_exp_sq_lt {b : ℝ} (hb : |b| ≤ 1 / 5) : Real.exp (b ^ 2 / 2) < 2 := by
  have hb2 : b ^ 2 / 2 ≤ 1 / 50 := by
    have : b ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := sq_le_sq' (by linarith [abs_le.mp hb]) (abs_le.mp hb).2
    linarith
  have h1 : (49 / 50 : ℝ) ≤ Real.exp (-(b ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-(b ^ 2 / 2))]
  have h2 : Real.exp (b ^ 2 / 2) ≤ 50 / 49 := by
    rw [← inv_inv (Real.exp (b ^ 2 / 2)), ← Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  linarith

private lemma atomOptProb_mem_Ioo {b : ℝ} (hb : |b| ≤ 1 / 5) :
    atomOptProb b ∈ Ioo (0 : ℝ) 1 := by
  have hpi := atom_sqrt_pi_lt
  have hexp := atom_exp_sq_lt hb
  have hprod : (9 / 1000 : ℝ) * √(2 * Real.pi) * Real.exp (b ^ 2 / 2) < 9 / 1000 * 3 * 2 := by
    have h1 : (9 / 1000 : ℝ) * √(2 * Real.pi) < 9 / 1000 * 3 := by nlinarith
    exact mul_lt_mul h1 hexp.le (Real.exp_pos _) (by positivity)
  have hpos_p : 0 < (9 / 1000 : ℝ) * √(2 * Real.pi) * Real.exp (b ^ 2 / 2) := by positivity
  dsimp [atomOptProb]
  exact ⟨by linarith, by linarith⟩

private lemma twoSidedStatRule_eq_one_of_lt {Y : Type*} {T : Y → ℝ} {ℓ u : EReal} {γ : Y → ℝ}
    {y : Y} (h : u < (T y : EReal) ∨ (T y : EReal) < ℓ) :
    twoSidedStatRule T ℓ u γ y = 1 := by
  rw [twoSidedStatRule_apply, ite_eq_left_iff]; exact fun hc ↦ absurd h hc

private lemma twoSidedStatRule_eq_zero_of_Ioo {Y : Type*} {T : Y → ℝ} {ℓ u : EReal} {γ : Y → ℝ}
    {y : Y} (hℓ : ℓ < (T y : EReal)) (hu : (T y : EReal) < u) :
    twoSidedStatRule T ℓ u γ y = 0 := by
  rw [twoSidedStatRule_apply]; split_ifs with h1 h2
  · exact absurd h1 (not_or.mpr ⟨hu.not_gt, hℓ.not_gt⟩)
  · exact absurd h2 (not_or.mpr ⟨hℓ.ne', hu.ne⟩)
  · rfl

private lemma atomGaussian_powerFun_atomOpt (b θ : ℝ) :
    let c₀ := atomOptProb b
    let δ₀ := twoSidedStatRule id 0 0 (constDecisionRule c₀)
    powerFun atomGaussianMeasure atomGaussianDensity δ₀ θ =
      (Real.exp (θ ^ 2 / 2) + 100 * c₀ * (√(2 * Real.pi))⁻¹) /
        (Real.exp (θ ^ 2 / 2) + 100 * (√(2 * Real.pi))⁻¹) := by
  intro c₀ δ₀
  have h_ae_vol : (fun y ↦ δ₀ y * atomGaussianDensity θ y) =ᵐ[volume]
      fun y ↦ atomGaussianDensity θ y := by
    filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ 0} = 0)] with y hy
    have hδ1 : δ₀ y = 1 := twoSidedStatRule_eq_one_of_lt (by
      rcases lt_or_gt_of_ne hy with h1 | h2
      · exact Or.inr (EReal.coe_lt_coe_iff.mpr h1)
      · exact Or.inl (EReal.coe_lt_coe_iff.mpr h2))
    rw [hδ1, one_mul]
  have hprod_vol : Integrable (fun y : ℝ ↦ δ₀ y * atomGaussianDensity θ y) volume :=
    (atomGaussianDensity_integrable_vol θ).congr h_ae_vol.symm
  have hf_dir : Integrable (fun y : ℝ ↦ δ₀ y * atomGaussianDensity θ y)
      ((100 : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hvol_val : ∫ y : ℝ, δ₀ y * atomGaussianDensity θ y ∂volume =
      expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id θ *
        Real.exp (θ ^ 2 / 2) := by
    rw [integral_congr_ae h_ae_vol, show atomGaussianDensity θ = fun y ↦
        expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id θ *
          (gaussianBaseMeasureDensity 1 y * Real.exp (θ * id y)) from
      funext fun y ↦ by simp only [atomGaussianDensity_apply, expFamilyDensity_apply, mul_assoc],
      integral_const_mul, (atomGaussian_vol_integral θ).2]
  have hdir_val : ∫ y : ℝ, δ₀ y * atomGaussianDensity θ y ∂((100 : ℝ≥0∞) • Measure.dirac 0) =
      expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id θ *
        (100 * c₀ * (√(2 * Real.pi))⁻¹) := by
    rw [integral_smul_measure,
      MeasureTheory.integral_dirac (fun y ↦ δ₀ y * atomGaussianDensity θ y) 0, smul_eq_mul,
      show δ₀ 0 = c₀ by simp [δ₀, twoSidedStatRule_apply]]
    simp [atomGaussianDensity_apply, expFamilyDensity_apply, gaussianBaseMeasureDensity_apply]
    ring
  rw [powerFun_apply, atomGaussianMeasure_def, integral_add_measure hprod_vol hf_dir,
    hvol_val, hdir_val, ← mul_add, expFamilyNormConst_apply, atomGaussian_normDenom,
    ← div_eq_inv_mul]

private lemma atomGaussian_powerFun_atomOpt_at_endpoints {b : ℝ} (hb : |b| ≤ 1 / 5) :
    let c₀ := atomOptProb b
    let δ₀ := twoSidedStatRule id 0 0 (constDecisionRule c₀)
    powerFun atomGaussianMeasure atomGaussianDensity δ₀ b = 1 / 10 ∧
      powerFun atomGaussianMeasure atomGaussianDensity δ₀ (-b) = 1 / 10 ∧
      ∀ θ ∈ Icc (-|b|) |b|, powerFun atomGaussianMeasure atomGaussianDensity δ₀ θ ≤ 1 / 10 := by
  intro c₀ δ₀
  have hc₀ := atomOptProb_mem_Ioo hb
  have hval : ∀ θ : ℝ, powerFun atomGaussianMeasure atomGaussianDensity δ₀ θ =
      (Real.exp (θ ^ 2 / 2) + 100 * c₀ * (√(2 * Real.pi))⁻¹) /
        (Real.exp (θ ^ 2 / 2) + 100 * (√(2 * Real.pi))⁻¹) := fun θ ↦
    atomGaussian_powerFun_atomOpt b θ
  have hZ_pos : ∀ θ : ℝ, 0 < Real.exp (θ ^ 2 / 2) + 100 * (√(2 * Real.pi))⁻¹ := fun θ ↦ by
    positivity
  have hb_eq : powerFun atomGaussianMeasure atomGaussianDensity δ₀ b = 1 / 10 := by
    rw [hval b, div_eq_iff (hZ_pos b).ne']
    have hpi_ne : √(2 * Real.pi) ≠ 0 := by positivity
    dsimp [c₀, atomOptProb]; field_simp [hpi_ne]; ring
  have hnb_eq : powerFun atomGaussianMeasure atomGaussianDensity δ₀ (-b) = 1 / 10 := by
    rw [hval (-b), neg_sq, ← hval b, hb_eq]
  refine ⟨hb_eq, hnb_eq, fun θ hθ ↦ ?_⟩
  rw [hval θ, ← hb_eq, hval b, div_le_div_iff₀ (hZ_pos θ) (hZ_pos b)]
  have hexp : Real.exp (θ ^ 2 / 2) ≤ Real.exp (b ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by linarith [sq_le_sq.mpr (abs_le.mpr hθ)])
  have hconst_pos : 0 < 100 * (1 - c₀) * (√(2 * Real.pi))⁻¹ := by
    have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀.2; positivity
  nlinarith

private lemma atomGaussian_zero_lt_of_feasible {b : ℝ} (hb : |b| ≤ 1 / 5)
    {δ : ℝ → ℝ} (hδ : IsRandomizedTest δ) (hδ0 : δ 0 = 1) :
    1 / 10 < powerFun atomGaussianMeasure atomGaussianDensity δ b := by
  have hf_vol : Integrable (fun y ↦ δ y * atomGaussianDensity b y) volume :=
    (atomGaussianDensity_integrable b hδ).mono_measure
      ((Measure.le_add_right le_rfl).trans_eq atomGaussianMeasure_def.symm)
  have hf_dir : Integrable (fun y ↦ δ y * atomGaussianDensity b y)
      ((100 : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hvol_nn : 0 ≤ ∫ y, δ y * atomGaussianDensity b y ∂volume :=
    integral_nonneg fun y ↦ mul_nonneg (hδ.nonneg y)
      (expFamilyDensity_nonneg (fun z ↦ by rw [gaussianBaseMeasureDensity_apply]; positivity) b y)
  have hdir_val : ∫ y, δ y * atomGaussianDensity b y ∂((100 : ℝ≥0∞) • Measure.dirac 0) =
      100 * (√(2 * Real.pi))⁻¹ / (Real.exp (b ^ 2 / 2) + 100 * (√(2 * Real.pi))⁻¹) := by
    rw [integral_smul_measure,
      MeasureTheory.integral_dirac (fun y ↦ δ y * atomGaussianDensity b y) 0,
      smul_eq_mul, hδ0, one_mul, atomGaussianDensity_apply, expFamilyDensity_apply,
      expFamilyNormConst_apply, atomGaussian_normDenom, gaussianBaseMeasureDensity_apply]
    simp only [id_eq, mul_zero, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, neg_zero, ENNReal.toReal_ofNat]
    ring
  rw [powerFun_apply, atomGaussianMeasure_def, integral_add_measure hf_vol hf_dir, hdir_val]
  have hden_pos : 0 < Real.exp (b ^ 2 / 2) + 100 * (√(2 * Real.pi))⁻¹ := by positivity
  have hinv_pi : (1 / 3 : ℝ) < (√(2 * Real.pi))⁻¹ := by
    rw [← one_div]; exact one_div_lt_one_div_of_lt (by positivity) atom_sqrt_pi_lt
  have hc_lt : 1 / 10 <
      100 * (√(2 * Real.pi))⁻¹ / (Real.exp (b ^ 2 / 2) + 100 * (√(2 * Real.pi))⁻¹) := by
    rw [lt_div_iff₀ hden_pos]; linarith [atom_exp_sq_lt hb]
  linarith

private lemma cosh_lt_cosh_of_abs_lt {x y : ℝ} (h : |x| < |y|) : Real.cosh x < Real.cosh y := by
  rw [← Real.cosh_abs x, ← Real.cosh_abs y, Real.cosh_eq, Real.cosh_eq]
  have hexp_lt : Real.exp |x| < Real.exp |y| := Real.exp_lt_exp.mpr h
  have hsum_pos : 0 < |x| + |y| := by linarith [abs_nonneg x]
  have hneg_lt : Real.exp (-(|x| + |y|)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hsum_pos)
  have hprod : 0 < (Real.exp |y| - Real.exp |x|) * (1 - Real.exp (-(|x| + |y|))) :=
    mul_pos (sub_pos.mpr hexp_lt) (sub_pos.mpr hneg_lt)
  have he1 : Real.exp |y| * Real.exp (-(|x| + |y|)) = Real.exp (-|x|) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp |x| * Real.exp (-(|x| + |y|)) = Real.exp (-|y|) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith [show (Real.exp |y| - Real.exp |x|) * (1 - Real.exp (-(|x| + |y|))) =
    Real.exp |y| - Real.exp |x| - Real.exp |y| * Real.exp (-(|x| + |y|)) +
      Real.exp |x| * Real.exp (-(|x| + |y|)) by ring]

private lemma atomGaussian_symm_strict_improvement {b : ℝ} (hb : |b| ≤ 1 / 5)
    {ℓ u : EReal} (hℓu : ℓ < u) {γ : ℝ → ℝ}
    (hδ : IsRandomizedTest (twoSidedStatRule id ℓ u γ))
    (hfeas_b :
      powerFun atomGaussianMeasure atomGaussianDensity (twoSidedStatRule id ℓ u γ) b ≤ 1 / 10)
    (hfeas_nb :
      powerFun atomGaussianMeasure atomGaussianDensity (twoSidedStatRule id ℓ u γ) (-b) ≤
        1 / 10) :
    let δ₀ := twoSidedStatRule id 0 0 (constDecisionRule (atomOptProb b))
    (1 / 2 : ℝ) *
        powerFun atomGaussianMeasure atomGaussianDensity (twoSidedStatRule id ℓ u γ) (-1) +
        (1 / 2 : ℝ) *
          powerFun atomGaussianMeasure atomGaussianDensity (twoSidedStatRule id ℓ u γ) 1 <
      (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ₀ (-1) +
        (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ₀ 1 := by
  intro δ₀
  let δ := twoSidedStatRule id ℓ u γ
  have hc₀ := atomOptProb_mem_Ioo hb
  have hδ₀ : IsRandomizedTest δ₀ := isRandomizedTest_twoSidedStatRule measurable_id 0 0
    (isRandomizedTest_constDecisionRule (Ioo_subset_Icc_self hc₀))
  have h0_mem : ℓ ≤ (0 : EReal) ∧ (0 : EReal) ≤ u := by
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    exact absurd hfeas_b (not_le_of_gt
      (atomGaussian_zero_lt_of_feasible hb hδ (twoSidedStatRule_eq_one_of_lt hnot.symm)))
  have h_pos_vol : 0 < volume ({y : ℝ | ℓ < (y : EReal) ∧ (y : EReal) < u} \ {0}) := by
    have hlt_split : ℓ < (0 : EReal) ∨ (0 : EReal) < u := by
      rcases eq_or_lt_of_le h0_mem.1 with rfl | h1
      · exact Or.inr (by simpa using hℓu)
      · exact Or.inl h1
    rcases hlt_split with hℓ0 | h0u
    · obtain ⟨x, hxℓ, hx0⟩ := EReal.exists_between_coe_real hℓ0
      have hx0' : x < 0 := EReal.coe_lt_coe_iff.mp hx0
      exact (by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith :
        0 < volume (Ioo x 0)).trans_le (measure_mono fun y hy ↦
          ⟨⟨hxℓ.trans (EReal.coe_lt_coe_iff.mpr hy.1),
            (EReal.coe_lt_coe_iff.mpr hy.2).trans_le h0_mem.2⟩,
            fun h0 ↦ by rw [Set.mem_singleton_iff] at h0; linarith [hy.2]⟩)
    · obtain ⟨x, hx0, hxu⟩ := EReal.exists_between_coe_real h0u
      have hx0' : 0 < x := EReal.coe_lt_coe_iff.mp hx0
      exact (by rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith :
        0 < volume (Ioo 0 x)).trans_le (measure_mono fun y hy ↦
          ⟨⟨h0_mem.1.trans_lt (EReal.coe_lt_coe_iff.mpr hy.1),
            (EReal.coe_lt_coe_iff.mpr hy.2).trans hxu⟩,
            fun h0 ↦ by rw [Set.mem_singleton_iff] at h0; linarith [hy.1]⟩)
  let c₁ := expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id 1
  let cb := expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id b
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]; rw [expFamilyNormConst_apply, atomGaussian_normDenom]; positivity
  have hcb_pos : 0 < cb := by
    dsimp [cb]; rw [expFamilyNormConst_apply, atomGaussian_normDenom]; positivity
  let k : ℝ := c₁ / cb
  have hk_pos : 0 < k := div_pos hc₁_pos hcb_pos
  let H_sym : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * atomGaussianDensity (-1) y +
    (1 / 2 : ℝ) * atomGaussianDensity 1 y
  let f_sym : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * atomGaussianDensity (-b) y +
    (1 / 2 : ℝ) * atomGaussianDensity b y
  let D : ℝ → ℝ := fun y ↦ H_sym y - k * f_sym y
  have hD_eq : ∀ y : ℝ, D y =
      c₁ * (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
        (Real.cosh y - Real.cosh (b * y)) := fun y ↦ by
    have hcn1 : expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id (-1) =
        c₁ := atomGaussian_normDenom_symm 1
    have hcnb : expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id (-b) =
        cb := atomGaussian_normDenom_symm b
    have hH : H_sym y = c₁ * (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) * Real.cosh y := by
      dsimp [H_sym]; simp only [atomGaussianDensity_apply, expFamilyDensity_apply, hcn1,
        gaussianBaseMeasureDensity_apply, id_eq, Real.cosh_eq, neg_mul, one_mul, mul_one, one_pow]
      have h1 : expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id 1 = c₁ :=
        rfl
      rw [h1]; ring
    have hf : f_sym y = cb * (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
        Real.cosh (b * y) := by
      dsimp [f_sym]; simp only [atomGaussianDensity_apply, expFamilyDensity_apply, hcnb,
        gaussianBaseMeasureDensity_apply, id_eq, Real.cosh_eq, neg_mul, mul_one, one_pow]
      have h1 : expFamilyNormConst atomGaussianMeasure (gaussianBaseMeasureDensity 1) id b = cb :=
        rfl
      rw [h1]; ring
    dsimp [D, k]; rw [hH, hf]; field_simp [hcb_pos.ne']
  have hD_0 : D 0 = 0 := by rw [hD_eq 0]; simp
  have hD_pos : ∀ y : ℝ, y ≠ 0 → 0 < D y := fun y hy ↦ by
    rw [hD_eq y]
    have hlt : |b * y| < |y| := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_lt
        (by simpa using mul_lt_mul_of_pos_right (by norm_num : (1 / 5 : ℝ) < 1) (abs_pos.mpr hy))
    exact mul_pos (by positivity) (sub_pos.mpr (cosh_lt_cosh_of_abs_lt hlt))
  have hδ₀_y : ∀ y : ℝ, y ≠ 0 → δ₀ y = 1 := fun y hy ↦
    twoSidedStatRule_eq_one_of_lt (by
      rcases lt_or_gt_of_ne hy with h1 | h2
      · exact Or.inr (EReal.coe_lt_coe_iff.mpr h1)
      · exact Or.inl (EReal.coe_lt_coe_iff.mpr h2))
  have hdiff_nn : ∀ y : ℝ, 0 ≤ (δ₀ y - δ y) * D y := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hD_0]
    · rw [hδ₀_y y hy]; exact mul_nonneg (sub_nonneg.mpr (hδ.le_one y)) (hD_pos y hy).le
  have hD_int_vol : Integrable D volume :=
    (((atomGaussianDensity_integrable_vol (-1)).const_mul _).add
      ((atomGaussianDensity_integrable_vol 1).const_mul _)).sub
      ((((atomGaussianDensity_integrable_vol (-b)).const_mul _).add
        ((atomGaussianDensity_integrable_vol b).const_mul _)).const_mul k)
  have hbdd_diff : ∀ y : ℝ, ‖δ₀ y - δ y‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hδ₀.nonneg y, hδ.le_one y], by linarith [hδ₀.le_one y, hδ.nonneg y]⟩
  have h_vol_pos : 0 < ∫ y, (δ₀ y - δ y) * D y ∂volume := by
    have hint_diff : Integrable (fun y ↦ (δ₀ y - δ y) * D y) volume :=
      hD_int_vol.bdd_mul (c := 1) (hδ₀.measurable.sub hδ.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall hbdd_diff)
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hdiff_nn) hint_diff]
    exact h_pos_vol.trans_le (measure_mono fun y hy ↦ by
      have hy0 : y ≠ 0 := by simpa [Set.mem_singleton_iff] using hy.2
      simp only [Function.mem_support, δ, hδ₀_y y hy0,
        twoSidedStatRule_eq_zero_of_Ioo (T := id) hy.1.1 hy.1.2, sub_zero, one_mul]
      exact (hD_pos y hy0).ne')
  have hD_int_atom : Integrable D atomGaussianMeasure := by
    rw [atomGaussianMeasure_def]
    exact hD_int_vol.add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
  have h_atom_pos : 0 < ∫ y, (δ₀ y - δ y) * D y ∂atomGaussianMeasure := by
    have h_mul_int : Integrable (fun y ↦ (δ₀ y - δ y) * D y) atomGaussianMeasure :=
      hD_int_atom.bdd_mul (c := 1) (hδ₀.measurable.sub hδ.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall hbdd_diff)
    have h_dir0 : ∫ y, (δ₀ y - δ y) * D y ∂((100 : ℝ≥0∞) • Measure.dirac 0) = 0 := by
      rw [integral_smul_measure,
        MeasureTheory.integral_dirac (fun y ↦ (δ₀ y - δ y) * D y) 0, hD_0, mul_zero, smul_zero]
    rw [atomGaussianMeasure_def, integral_add_measure
        (h_mul_int.mono_measure
          ((Measure.le_add_right le_rfl).trans_eq atomGaussianMeasure_def.symm))
        ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)), h_dir0, add_zero]
    exact h_vol_pos
  have hsymm_split : ∀ (a : ℝ) (δ' : ℝ → ℝ), IsRandomizedTest δ' →
      Integrable (fun y ↦ δ' y * ((1 / 2 : ℝ) * atomGaussianDensity (-a) y +
        (1 / 2 : ℝ) * atomGaussianDensity a y)) atomGaussianMeasure ∧
      ∫ y, δ' y * ((1 / 2 : ℝ) * atomGaussianDensity (-a) y +
        (1 / 2 : ℝ) * atomGaussianDensity a y) ∂atomGaussianMeasure =
        (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ' (-a) +
          (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ' a := by
    intro a δ' hδ'
    have heq : (fun y ↦ δ' y * ((1 / 2 : ℝ) * atomGaussianDensity (-a) y +
        (1 / 2 : ℝ) * atomGaussianDensity a y)) = fun y ↦
        (1 / 2 : ℝ) * (δ' y * atomGaussianDensity (-a) y) +
          (1 / 2 : ℝ) * (δ' y * atomGaussianDensity a y) := by ext y; ring
    have h1 := (atomGaussianDensity_integrable (-a) hδ').const_mul (1 / 2 : ℝ)
    have h2 := (atomGaussianDensity_integrable a hδ').const_mul (1 / 2 : ℝ)
    rw [heq]
    exact ⟨h1.add h2, by rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      powerFun_apply, powerFun_apply]⟩
  have hH0 := hsymm_split 1 δ₀ hδ₀
  have hH1 := hsymm_split 1 δ hδ
  have hf0 := hsymm_split b δ₀ hδ₀
  have hf1 := hsymm_split b δ hδ
  have hsubH : Integrable (fun y ↦ δ₀ y * H_sym y - δ y * H_sym y) atomGaussianMeasure :=
    hH0.1.sub hH1.1
  have hsubf : Integrable (fun y ↦ δ₀ y * f_sym y - δ y * f_sym y) atomGaussianMeasure :=
    hf0.1.sub hf1.1
  have heq : (fun y ↦ (δ₀ y - δ y) * D y) = fun y ↦
      (δ₀ y * H_sym y - δ y * H_sym y) - k * (δ₀ y * f_sym y - δ y * f_sym y) := by
    ext y; dsimp [D]; ring
  rw [heq, integral_sub hsubH (hsubf.const_mul k)] at h_atom_pos
  have hI_H : ∫ y, (δ₀ y * H_sym y - δ y * H_sym y) ∂atomGaussianMeasure =
      ((1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ₀ (-1) +
        (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ₀ 1) -
      ((1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ (-1) +
        (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ 1) := by
    dsimp only [H_sym]; rw [integral_sub hH0.1 hH1.1, hH0.2, hH1.2]
  have hI_f : ∫ y, (δ₀ y * f_sym y - δ y * f_sym y) ∂atomGaussianMeasure =
      ((1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ₀ (-b) +
        (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ₀ b) -
      ((1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ (-b) +
        (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ b) := by
    dsimp only [f_sym]; rw [integral_sub hf0.1 hf1.1, hf0.2, hf1.2]
  rw [integral_const_mul, hI_H, hI_f] at h_atom_pos
  have h_ep := atomGaussian_powerFun_atomOpt_at_endpoints hb
  have hk_nonneg : 0 ≤ k *
      ((1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ₀ (-b) +
        (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ₀ b -
       ((1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ (-b) +
        (1 / 2 : ℝ) * powerFun atomGaussianMeasure atomGaussianDensity δ b)) :=
    mul_nonneg hk_pos.le (by linarith [h_ep.1, h_ep.2.1])
  linarith

private lemma symmTwoPointPrior_integral {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (Θ₁ : Set Θ) (θNeg θPos : Θ₁) (φ : Θ₁ → ℝ) :
    let Λ₁ : Measure Θ₁ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac θNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac θPos
    ∫ θ : Θ₁, φ θ ∂Λ₁ = (1 / 2 : ℝ) * φ θNeg + (1 / 2 : ℝ) * φ θPos := by
  intro Λ₁
  rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
      ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure,
    MeasureTheory.integral_dirac φ θNeg, MeasureTheory.integral_dirac φ θPos]
  simp [smul_eq_mul]

private lemma symmTwoPointPrior_isProbabilityMeasure {Θ : Type*} [MeasurableSpace Θ]
    (Θ₁ : Set Θ) (θNeg θPos : Θ₁) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac θNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac θPos) := by
  rw [isProbabilityMeasure_iff]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
  simpa using ENNReal.add_halves 1

private lemma powerFun_atom_coe {Θ : Set ℝ} (δ : ℝ → ℝ) (θ : Θ) :
    powerFun atomGaussianMeasure (fun η : Θ ↦ atomGaussianDensity η) δ θ =
      powerFun atomGaussianMeasure atomGaussianDensity δ (θ : ℝ) := by
  rw [powerFun_apply, powerFun_apply]

/-- **Counterexample to strict `ℓ < u` in Corollary 6 (`simpleNull`)**: on `atomGaussianMeasure`
with `Θ = [-1, 1]`, `θ₀ = 0`, `Θ₁ = Θ \ {0}`, `g = id`, `α = 1 / 10`, and symmetric prior
`Λ₁ = (1/2) δ_{-1} + (1/2) δ_1`, NO two-sided rule `twoSidedStatRule id ℓ u γ` with `ℓ < u` is
optimal for `IsOptimalSimpleNull` (while `ℓ = u = 0` achieves optimality). -/
theorem not_strict_lt_twoSidedStatRule_simpleNull_atom :
    let Θ := Icc (-1 : ℝ) 1
    let θ₀ : Θ := ⟨0, by norm_num, by norm_num⟩
    let Θ₁ : Set Θ := {θ₀}ᶜ
    let θNeg : Θ₁ := ⟨⟨-1, le_rfl, by norm_num⟩, fun h ↦ by
      have := congrArg Subtype.val h; norm_num at this⟩
    let θPos : Θ₁ := ⟨⟨1, by norm_num, le_rfl⟩, fun h ↦ by
      have := congrArg Subtype.val h; norm_num at this⟩
    let Λ₁ : Measure Θ₁ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac θNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac θPos
    IsProbabilityMeasure Λ₁ ∧
      (∀ ℓ u : EReal, ℓ < u → ∀ γ : ℝ → ℝ,
        ¬ IsOptimalSimpleNull atomGaussianMeasure
          (fun θ : Θ ↦ atomGaussianDensity θ) θ₀ Θ₁ id Λ₁ (1 / 10 : ℝ)
          (twoSidedStatRule id ℓ u γ)) := by
  intro Θ θ₀ Θ₁ θNeg θPos Λ₁
  refine ⟨symmTwoPointPrior_isProbabilityMeasure Θ₁ θNeg θPos, fun ℓ u hℓu γ hopt ↦ ?_⟩
  obtain ⟨hδ, hfeas, hmax⟩ := isOptimalSimpleNull_iff.mp hopt
  let δ₀ := twoSidedStatRule id 0 0 (constDecisionRule (atomOptProb 0))
  have hδ₀ : IsRandomizedTest δ₀ := isRandomizedTest_twoSidedStatRule measurable_id 0 0
    (isRandomizedTest_constDecisionRule
      (Ioo_subset_Icc_self (atomOptProb_mem_Ioo (b := 0) (by norm_num))))
  have hδ₀_feas : powerFun atomGaussianMeasure (fun θ : Θ ↦ atomGaussianDensity θ) δ₀ θ₀ ≤
      1 / 10 := by
    rw [powerFun_atom_coe]
    exact (atomGaussian_powerFun_atomOpt_at_endpoints (b := 0) (by norm_num)).1.le
  have hopt_le := hmax δ₀ hδ₀ hδ₀_feas
  rw [symmTwoPointPrior_integral Θ₁ θNeg θPos, symmTwoPointPrior_integral Θ₁ θNeg θPos]
    at hopt_le
  simp only [id_eq, powerFun_atom_coe] at hopt_le
  have hfeas' : powerFun atomGaussianMeasure atomGaussianDensity (twoSidedStatRule id ℓ u γ) 0 ≤
      1 / 10 := by rwa [powerFun_atom_coe] at hfeas
  exact (not_lt_of_ge hopt_le) (atomGaussian_symm_strict_improvement (b := 0) (by norm_num)
    hℓu hδ hfeas' (by simpa using hfeas'))

/-- **Counterexample to strict `ℓ < u` in Theorem 9 (`compositeAvg`)**: on `atomGaussianMeasure`
with `Θ = [-1, 1]`, `Θ₀ = [-1/5, 1/5]`, `Λ₀ = δ_0`, `Θ₁ = Θ₀ᶜ`, `g = id`, `α = 1 / 10`, and
symmetric prior `Λ₁ = (1/2) δ_{-1} + (1/2) δ_1`, NO `twoSidedStatRule id ℓ u γ` with `ℓ < u` is
optimal for `IsOptimalCompositeAvg`. -/
theorem not_strict_lt_twoSidedStatRule_compositeAvg_atom :
    let Θ := Icc (-1 : ℝ) 1
    let Θ₀ : Set Θ := {θ : Θ | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}
    let Θ₁ : Set Θ := Θ₀ᶜ
    let θ₀ : Θ₀ := ⟨⟨0, by norm_num, by norm_num⟩, by constructor <;> norm_num⟩
    let Λ₀ : Measure Θ₀ := Measure.dirac θ₀
    let θNeg : Θ₁ := ⟨⟨-1, le_rfl, by norm_num⟩, fun h ↦ by simp [Θ₀] at h; norm_num at h⟩
    let θPos : Θ₁ := ⟨⟨1, by norm_num, le_rfl⟩, fun h ↦ by simp [Θ₀] at h; norm_num at h⟩
    let Λ₁ : Measure Θ₁ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac θNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac θPos
    IsProbabilityMeasure Λ₀ ∧ IsProbabilityMeasure Λ₁ ∧
      (∀ ℓ u : EReal, ℓ < u → ∀ γ : ℝ → ℝ,
        ¬ IsOptimalCompositeAvg atomGaussianMeasure
          (fun θ : Θ ↦ atomGaussianDensity θ) Θ₀ Θ₁ id Λ₀ Λ₁ (1 / 10 : ℝ)
          (twoSidedStatRule id ℓ u γ)) := by
  intro Θ Θ₀ Θ₁ θ₀ Λ₀ θNeg θPos Λ₁
  refine ⟨inferInstance, symmTwoPointPrior_isProbabilityMeasure Θ₁ θNeg θPos,
    fun ℓ u hℓu γ hopt ↦ ?_⟩
  obtain ⟨hδ, hfeas, hmax⟩ := isOptimalCompositeAvg_iff.mp hopt
  let δ₀ := twoSidedStatRule id 0 0 (constDecisionRule (atomOptProb 0))
  have hδ₀ : IsRandomizedTest δ₀ := isRandomizedTest_twoSidedStatRule measurable_id 0 0
    (isRandomizedTest_constDecisionRule
      (Ioo_subset_Icc_self (atomOptProb_mem_Ioo (b := 0) (by norm_num))))
  have hfeas_δ : powerFun atomGaussianMeasure atomGaussianDensity (twoSidedStatRule id ℓ u γ) 0 ≤
      1 / 10 := by
    rw [MeasureTheory.integral_dirac _ θ₀, powerFun_atom_coe] at hfeas; exact hfeas
  have hδ₀_feas : (∫ θ : Θ₀,
      powerFun atomGaussianMeasure (fun η : Θ ↦ atomGaussianDensity η) δ₀ θ ∂Λ₀) ≤ 1 / 10 := by
    rw [MeasureTheory.integral_dirac _ θ₀, powerFun_atom_coe]
    exact (atomGaussian_powerFun_atomOpt_at_endpoints (b := 0) (by norm_num)).1.le
  have hopt_le := hmax δ₀ hδ₀ hδ₀_feas
  rw [symmTwoPointPrior_integral Θ₁ θNeg θPos, symmTwoPointPrior_integral Θ₁ θNeg θPos]
    at hopt_le
  simp only [id_eq, powerFun_atom_coe] at hopt_le
  exact (not_lt_of_ge hopt_le) (atomGaussian_symm_strict_improvement (b := 0) (by norm_num)
    hℓu hδ hfeas_δ (by simpa using hfeas_δ))

/-- **Counterexample to strict `ℓ < u` in Theorem 11 (`compositeSup`)**: on `atomGaussianMeasure`
with `Θ = [-1, 1]`, `Θ₀ = [-1/5, 1/5]`, `Θ₁ = Θ₀ᶜ`, `g = id`, `α = 1 / 10`, and symmetric prior
`Λ₁ = (1/2) δ_{-1} + (1/2) δ_1`, NO `twoSidedStatRule id ℓ u γ` with `ℓ < u` is optimal for
`IsOptimalCompositeSup`. -/
theorem not_strict_lt_twoSidedStatRule_compositeSup_atom :
    let Θ := Icc (-1 : ℝ) 1
    let Θ₀ : Set Θ := {θ : Θ | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}
    let Θ₁ : Set Θ := Θ₀ᶜ
    let θNeg : Θ₁ := ⟨⟨-1, le_rfl, by norm_num⟩, fun h ↦ by simp [Θ₀] at h; norm_num at h⟩
    let θPos : Θ₁ := ⟨⟨1, by norm_num, le_rfl⟩, fun h ↦ by simp [Θ₀] at h; norm_num at h⟩
    let Λ₁ : Measure Θ₁ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac θNeg + (1 / 2 : ℝ≥0∞) • Measure.dirac θPos
    IsProbabilityMeasure Λ₁ ∧
      (∀ ℓ u : EReal, ℓ < u → ∀ γ : ℝ → ℝ,
        ¬ IsOptimalCompositeSup atomGaussianMeasure
          (fun θ : Θ ↦ atomGaussianDensity θ) Θ₀ Θ₁ id Λ₁ (1 / 10 : ℝ)
          (twoSidedStatRule id ℓ u γ)) := by
  intro Θ Θ₀ Θ₁ θNeg θPos Λ₁
  refine ⟨symmTwoPointPrior_isProbabilityMeasure Θ₁ θNeg θPos, fun ℓ u hℓu γ hopt ↦ ?_⟩
  obtain ⟨hδ, hfeas, hmax⟩ := isOptimalCompositeSup_iff.mp hopt
  let δ₀ := twoSidedStatRule id 0 0 (constDecisionRule (atomOptProb (1 / 5)))
  have hδ₀ : IsRandomizedTest δ₀ := isRandomizedTest_twoSidedStatRule measurable_id 0 0
    (isRandomizedTest_constDecisionRule
      (Ioo_subset_Icc_self (atomOptProb_mem_Ioo (b := 1 / 5) (by norm_num))))
  have h_ep := atomGaussian_powerFun_atomOpt_at_endpoints (b := 1 / 5) (by norm_num)
  have hfeas_a : powerFun atomGaussianMeasure atomGaussianDensity (twoSidedStatRule id ℓ u γ)
      (1 / 5) ≤ 1 / 10 := by
    have ha := hfeas ⟨1 / 5, by norm_num, by norm_num⟩ (by constructor <;> norm_num)
    rwa [powerFun_atom_coe] at ha
  have hfeas_b : powerFun atomGaussianMeasure atomGaussianDensity (twoSidedStatRule id ℓ u γ)
      (-1 / 5) ≤ 1 / 10 := by
    have hb := hfeas ⟨-1 / 5, by norm_num, by norm_num⟩ (by constructor <;> norm_num)
    rwa [powerFun_atom_coe] at hb
  have hδ₀_feas : ∀ θ ∈ Θ₀,
      powerFun atomGaussianMeasure (fun η : Θ ↦ atomGaussianDensity η) δ₀ θ ≤ 1 / 10 := by
    intro θ hθ
    rw [powerFun_atom_coe]
    have hθ' : θ.1 ∈ Icc (-(1 / 5 : ℝ)) (1 / 5) := ⟨by linarith [hθ.1], hθ.2⟩
    exact h_ep.2.2 θ.1 (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)])
  have hopt_le := hmax δ₀ hδ₀ hδ₀_feas
  rw [symmTwoPointPrior_integral Θ₁ θNeg θPos, symmTwoPointPrior_integral Θ₁ θNeg θPos]
    at hopt_le
  simp only [id_eq, powerFun_atom_coe] at hopt_le
  exact (not_lt_of_ge hopt_le) (atomGaussian_symm_strict_improvement (b := 1 / 5) (by norm_num)
    hℓu hδ hfeas_a (by simpa [neg_div] using hfeas_b))

end AtomicCounterexamples

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

private noncomputable def toNullSub (x : ℝ) :
    {θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)} :=
  let y := max (-1 / 5 : ℝ) (min (1 / 5) x)
  have hy₀ : y ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ) :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  ⟨⟨y, by linarith [hy₀.1], by linarith [hy₀.2]⟩, hy₀⟩

private noncomputable def toAltSub (x : ℝ) :
    ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}ᶜ :
      Set (Icc (-1 : ℝ) 1)) :=
  if hx : x ∈ Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1 then
    ⟨⟨x, hx.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩,
      fun hc ↦ hx.elim (fun h ↦ not_le_of_gt h.2 hc.1) (fun h ↦ not_le_of_gt h.1 hc.2)⟩
  else
    ⟨⟨1, by norm_num, le_rfl⟩, fun hc ↦ by norm_num [mem_ofPred_eq, mem_Icc] at hc⟩

private lemma measurable_toNullSub : Measurable toNullSub :=
  ((continuous_const.max (continuous_const.min continuous_id)).measurable.subtype_mk).subtype_mk

private lemma measurable_toAltSub : Measurable toAltSub := by
  have hmem : MeasurableSet (Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1) :=
    measurableSet_Ico.union measurableSet_Ioc
  have heq : (fun x : ℝ ↦ ((toAltSub x : Icc (-1 : ℝ) 1) : ℝ)) =
      fun x ↦ if x ∈ Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1 then x else 1 := by
    ext x; dsimp [toAltSub]; split_ifs <;> rfl
  have hcoe : Measurable (fun x : ℝ ↦ ((toAltSub x : Icc (-1 : ℝ) 1) : ℝ)) := by
    rw [heq]; exact Measurable.ite hmem measurable_id measurable_const
  exact (hcoe.subtype_mk).subtype_mk

/-- Normalized uniform Lebesgue prior on `Θ₀ = [-1/5, 1/5]` inside `Θ = [-1, 1]`. -/
noncomputable def uniformNullPrior :
    Measure {θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)} :=
  ((5 / 2 : ℝ≥0∞) • volume.restrict (Icc (-1 / 5 : ℝ) (1 / 5 : ℝ))).map toNullSub

/-- Normalized uniform Lebesgue prior on `Θ₁ = [-1, -1/5) ∪ (1/5, 1]` inside `Θ = [-1, 1]`. -/
noncomputable def uniformAltPrior :
    Measure ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}ᶜ :
      Set (Icc (-1 : ℝ) 1)) :=
  ((5 / 8 : ℝ≥0∞) • volume.restrict (Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1)).map toAltSub

/-- **Joint Intended-Domain Non-Vacuity**: on `Θ = [-1, 1]`, `Θ₀ = [-1/5, 1/5]`, `Θ₁ = Θ₀ᶜ`,
`N(θ, 1)`, uniform `Λ₀` on `Θ₀`, uniform `Λ₁` on `Θ₁`, `prospectWeight (69/100)`, and
`α = 1 / 10`, every standing hypothesis of Theorems 5, 8, 9, 10, and 11 holds simultaneously. -/
theorem normalProspect_joint_nonvacuity :
    let Θ := Icc (-1 : ℝ) 1
    let Θ₀ : Set Θ := {θ : Θ | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}
    let _Θ₁ : Set Θ := Θ₀ᶜ
    let f : Θ → ℝ → ℝ := fun θ ↦ gaussianLocationDensity 1 θ
    let g : ℝ → ℝ := prospectWeight (69 / 100)
    let α : ℝ := 1 / 10
    IsDensityFamily volume f ∧
      HasTVContinuousMutuallyAbsCont volume f ∧
      IsRegularUtility g ∧
      HasPosDerivOnOpenUnit g ∧
      IsClosed Θ₀ ∧
      Θ₀.Nonempty ∧
      Icc (-1 : ℝ) 1 ⊆ expFamilyDomain volume (gaussianBaseMeasureDensity 1) id ∧
      α ∈ Ioo (0 : ℝ) 1 ∧
      IsProbabilityMeasure uniformNullPrior ∧
      IsProbabilityMeasure uniformAltPrior ∧
      (∀ c : ℝ, volume {y : ℝ | (id : ℝ → ℝ) y = c} = 0) := by
  intro Θ Θ₀ _ f g α
  have h52 : (5 / 2 : ℝ≥0∞) = ENNReal.ofReal (5 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h58 : (5 / 8 : ℝ≥0∞) = ENNReal.ofReal (5 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hprob₀ : IsProbabilityMeasure uniformNullPrior := by
    refine (Measure.isProbabilityMeasure_map_iff measurable_toNullSub.aemeasurable).mpr ?_
    rw [isProbabilityMeasure_iff, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
      show (1 / 5 : ℝ) - (-1 / 5 : ℝ) = 2 / 5 by norm_num, h52,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hprob₁ : IsProbabilityMeasure uniformAltPrior := by
    refine (Measure.isProbabilityMeasure_map_iff measurable_toAltSub.aemeasurable).mpr ?_
    let S₁ : Set ℝ := Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1
    have hdisj : Disjoint (Ico (-1 : ℝ) (-1 / 5)) (Ioc (1 / 5 : ℝ) 1) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [isProbabilityMeasure_iff, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      show volume S₁ = volume (Ico (-1 : ℝ) (-1 / 5)) + volume (Ioc (1 / 5 : ℝ) 1) from
        measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
      show (-1 / 5 : ℝ) - (-1 : ℝ) = 4 / 5 by norm_num,
      show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      h58, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hDom : Icc (-1 : ℝ) 1 ⊆ expFamilyDomain volume (gaussianBaseMeasureDensity 1) id := by
    have hdom' := expFamilyDomain_gaussian_eq_univ zero_lt_one
    rw [show gaussianSuffStat 1 = (id : ℝ → ℝ) from
      funext fun z ↦ by simp [gaussianSuffStat_apply]] at hdom'
    rw [hdom']; exact subset_univ _
  have hh_meas : Measurable (gaussianBaseMeasureDensity 1) := by
    simp_rw [gaussianBaseMeasureDensity_def]; fun_prop
  have hh_nn : ∀ y, 0 ≤ gaussianBaseMeasureDensity 1 y := fun y ↦ by
    rw [gaussianBaseMeasureDensity_apply]; positivity
  have hh_pos : volume {y : ℝ | 0 < gaussianBaseMeasureDensity 1 y} ≠ 0 := by
    have huniv : {y : ℝ | 0 < gaussianBaseMeasureDensity 1 y} = univ :=
      eq_univ_of_forall fun y ↦ by
        simp only [mem_ofPred_eq, gaussianBaseMeasureDensity_apply]; positivity
    rw [huniv, Real.volume_univ]; exact ENNReal.top_ne_zero
  have hf_eq : (fun θ : Θ ↦ expFamilyDensity volume (gaussianBaseMeasureDensity 1) id θ) = f := by
    ext θ y
    have h1 := gaussianLocationDensity_one_eq_expFamilyDensity_id θ y
    have hbase : gaussianBaseMeasureDensity 1 =
        fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
      ext z; simp [gaussianBaseMeasureDensity_apply]
    rw [← hbase] at h1
    exact h1.symm
  refine ⟨?_, ?_, isRegularUtility_prospectWeight (by norm_num),
    hasPosDerivOnOpenUnit_prospectWeight_of_half_le (by norm_num),
    isClosed_Icc.preimage continuous_subtype_val,
    ⟨⟨0, by norm_num, by norm_num⟩, by constructor <;> norm_num⟩,
    hDom, ⟨by norm_num, by norm_num⟩, hprob₀, hprob₁, fun c ↦ by simp⟩
  · rw [← hf_eq]; exact isDensityFamily_expFamilyDensity hh_meas hh_nn measurable_id hh_pos hDom
  · rw [← hf_eq]
    exact hasTVContinuousMutuallyAbsCont_expFamilyDensity hh_nn hh_pos isCompact_Icc hDom

end JointNonVacuity

end Papers.arxiv_2505_17851
