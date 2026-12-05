module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import Papers.arxiv_2511_18750.GeneralizedDoob
import Papers.arxiv_2511_18750.OptimalVarianceProxy
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Sub-Gaussian Sample-Mean Maximal Inequalities

This module formalizes the sub-Gaussian sample-mean first absolute moment bound (`lemma-subG`),
the repaired sample-mean maximal inequality (`lemma-maximal`), an erratum counterexample for the
unscaled `1 / √N` form of `lemma-maximal`, and the limsup maximal bound for negated empirical
means plus exploration bonuses (`lemma-max2`) from Appendices A and D of `arXiv:2511.18750v1`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.18750».lemma_subG`,
  `Papers.«arxiv-2511.18750».counterexample_lemma_maximal_unscaled`,
  `Papers.«arxiv-2511.18750».lemma_maximal`, `Papers.«arxiv-2511.18750».lemma_max2`:
  sub-Gaussian sample-mean first absolute moment bound, unscaled `1 / √N` counterexample,
  repaired sample-mean maximal inequality, and limsup bound for negated pseudo-UCB processes.

## Source correspondence

* `lemma-subG` (`main.tex:1548-1554`), `lemma-maximal` (`main.tex:1339-1347, 1492-1500`),
  `lemma-max2` (`main.tex:1320-1325`): `lemma_subG`, `lemma_maximal`, `lemma_max2`.

## Formalization notes

* `lemma-maximal` (`main.tex:1343-1345, 1496-1498`): the literal unscaled `1 / √N` term and
  unscaled `k`-sum fail for small fixed `[α N, β N]` as `N → ∞`, witnessed by
  `counterexample_lemma_maximal_unscaled`; `lemma_maximal` proves the corrected bound on `[a, b]`
  using `√b` and `(k + 1) * √k`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators NNReal

namespace Papers.arxiv_2511_18750

section SubGaussianSampleMean

variable {Ω : Type*}

private lemma hasSubgaussianMGF_centered_of_ident [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_ident : ∀ i, IdentDistrib (X i) (X 0) P P) {μ : ℝ}
    (h_subG : HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) 1 P) (i : ℕ) :
    HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P :=
  h_subG.congr_identDistrib ((h_ident i).symm.sub_const μ)

private lemma hasSubgaussianMGF_centered_mean [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_ident : ∀ i, IdentDistrib (X i) (X 0) P P) {μ : ℝ}
    (h_subG : HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) 1 P) :
    HasSubgaussianMGF (fun ω ↦ (∑ i ∈ Finset.range n, (X i ω - μ)) / (n : ℝ))
      (⟨(n : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg n)⟩ : ℝ≥0) P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - μ
  have hsum : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) (n : ℝ≥0) P := by
    convert HasSubgaussianMGF.sum_of_iIndepFun
      (h_indep.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const _)
      (s := Finset.range n) (c := fun _ ↦ (1 : ℝ≥0)) fun i _ ↦
        hasSubgaussianMGF_centered_of_ident h_ident h_subG i using 1 <;>
      simp [Y]
  have hmul := hsum.const_mul (n : ℝ)⁻¹
  have heq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) =
      fun ω ↦ (∑ i ∈ Finset.range n, (X i ω - μ)) / (n : ℝ) := by
    ext ω; simp [Y, div_eq_inv_mul]
  have hcn : (⟨(n : ℝ)⁻¹ ^ 2, sq_nonneg _⟩ * (n : ℝ≥0) : ℝ≥0) =
      ⟨(n : ℝ)⁻¹, inv_nonneg.mpr hn_pos.le⟩ := by
    ext; refine (NNReal.coe_mul (⟨(n : ℝ)⁻¹ ^ 2, sq_nonneg _⟩ : ℝ≥0) (n : ℝ≥0)).trans ?_
    change (n : ℝ)⁻¹ ^ 2 * (n : ℝ) = (n : ℝ)⁻¹; rw [sq]; field_simp [hn_pos.ne']
  rwa [heq, hcn] at hmul

private lemma variance_centered_mean [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_ident : ∀ i, IdentDistrib (X i) (X 0) P P) {μ : ℝ}
    (h_subG : HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) 1 P) :
    variance (fun ω ↦ (∑ i ∈ Finset.range n, (X i ω - μ)) / (n : ℝ)) P =
      variance (X 0) P / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - μ
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const _
  have hMeq : (fun ω ↦ (∑ i ∈ Finset.range n, (X i ω - μ)) / (n : ℝ)) =
      fun ω ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * Y i.1 ω := by
    ext ω; simp only [Y, div_eq_inv_mul, Finset.mul_sum]
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ (n : ℝ)⁻¹ * Y i ω) n).symm
  have hvar_Y : ∀ i : Fin n, variance (fun ω ↦ X i.1 ω - μ) P = variance (X 0) P := fun i ↦ by
    rw [((h_ident i.1).sub_const μ).variance_eq]
    simpa only [sub_add_cancel] using
      variance_sub_const (h_subG.aestronglyMeasurable.add_const μ) μ
  rw [hMeq, TauCeti.Probability.variance_weighted_coordinate_sum
    (fun _ : Fin n ↦ (n : ℝ)⁻¹)
    (fun i ↦ (hasSubgaussianMGF_centered_of_ident h_ident h_subG i.1).memLp 2)
    (fun i j hij ↦ hY_indep.indepFun (Fin.val_injective.ne hij))]
  simp only [hvar_Y, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

private lemma integral_abs_centered_mean_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_ident : ∀ i, IdentDistrib (X i) (X 0) P P) {μ : ℝ}
    (h_subG : HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) 1 P) :
    ∫ ω, |(∑ i ∈ Finset.range n, (X i ω - μ)) / (n : ℝ)| ∂P ≤
      √(variance (X 0) P / (n : ℝ)) := by
  let M : Ω → ℝ := fun ω ↦ (∑ i ∈ Finset.range n, (X i ω - μ)) / (n : ℝ)
  have hM_sub := hasSubgaussianMGF_centered_mean hn h_indep h_ident h_subG
  have hM_mem2 : MemLp M 2 P := hM_sub.memLp 2
  have hcs := MeasureTheory.integral_le_sqrt_integral_sq hM_mem2.abs
  change ∫ x, |M x| ∂P ≤ √(∫ x, |M x| ^ 2 ∂P) at hcs
  rwa [show ∫ ω, |M ω| ^ 2 ∂P = variance M P by simpa only [sq_abs] using
      (variance_of_integral_eq_zero hM_mem2.aestronglyMeasurable.aemeasurable
        hM_sub.integral_eq_zero).symm,
    variance_centered_mean hn h_indep h_ident h_subG] at hcs

/-- **Sub-Gaussian sample mean first absolute moment bound (`lemma-subG`, `main.tex:1548-1554`)**:
for i.i.d. `X` with mean `μ`, centered `1`-sub-Gaussian marginal, and positive variance `σ_X²`,
`E|X̄_n| ≤ n⁻¹/² (C_tilde √(2/π) exp(-μ² n / 2) + 2 C_tilde) + μ (1 - 2 Φ(-μ √n / σ_X))`. -/
theorem lemma_subG :
    ∃ C_tilde > 0, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (_hn : 1 ≤ n) (X : ℕ → Ω → ℝ) (_h_indep : iIndepFun X P)
      (_h_ident : ∀ i, IdentDistrib (X i) (X 0) P P) (μ : ℝ)
      (_h_mean : ∫ ω, X 0 ω ∂P = μ) (_h_subG : HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) 1 P)
      (_hσ_pos : 0 < √(variance (X 0) P)),
      ∫ ω, |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ)| ∂P ≤
        (√(n : ℝ))⁻¹ *
            (C_tilde * √(2 / Real.pi) * Real.exp (-μ ^ 2 * (n : ℝ) / 2) + 2 * C_tilde) +
          μ * (1 - 2 * cdf (gaussianReal 0 1) (-μ * √(n : ℝ) / √(variance (X 0) P))) := by
  refine ⟨1, one_pos, fun Ω mΩ P hP n hn X h_indep h_ident μ _h_mean h_subG hσ_pos ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Xbar0 : Ω → ℝ := fun ω ↦ (∑ i ∈ Finset.range n, (X i ω - μ)) / (n : ℝ)
  have hXbar0_sub := hasSubgaussianMGF_centered_mean hn h_indep h_ident h_subG
  have hXbar0_mean : ∫ ω, Xbar0 ω ∂P = 0 := hXbar0_sub.integral_eq_zero
  have hvar_eq : variance Xbar0 P = variance (X 0) P / (n : ℝ) :=
    variance_centered_mean hn h_indep h_ident h_subG
  have hv_opt_le : optVarProxy P Xbar0 ≤ (n : ℝ)⁻¹ :=
    (optVarProxy_le_of_hasSubgaussianMGF
      (by simpa only [hXbar0_mean, sub_zero] using hXbar0_sub)).trans_eq rfl
  have hv_opt_ge : variance (X 0) P / (n : ℝ) ≤ optVarProxy P Xbar0 := by
    rw [← hvar_eq]
    exact variance_le_optVarProxy (by simpa only [hXbar0_mean, sub_zero] using hXbar0_sub)
  have hσX_sq_pos : 0 < variance (X 0) P := by
    by_contra! hle; have h0 := Real.sqrt_eq_zero_of_nonpos hle; linarith
  let v : ℝ := optVarProxy P Xbar0
  have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hσX_sq_pos hn_pos) hv_opt_ge
  let vnn : ℝ≥0 := ⟨v, hv_pos.le⟩; let σv : ℝ := √v
  have hσv_pos : 0 < σv := Real.sqrt_pos.mpr hv_pos
  have hσv_sq : σv ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hZ_law :
      HasLaw (fun p : Ω × ℝ ↦ p.2) (gaussianReal 0 vnn) (P.prod (gaussianReal 0 vnn)) :=
    (measurePreserving_snd (μ := P) (ν := gaussianReal 0 vnn)).hasLaw
  have hZ_norm := eqn_norm_mean hσv_pos (show HasLaw (fun p : Ω × ℝ ↦ p.2 + μ)
      (gaussianReal μ ⟨σv ^ 2, sq_nonneg σv⟩) (P.prod (gaussianReal 0 vnn)) by
    simpa only [zero_add,
        show vnn = ⟨σv ^ 2, sq_nonneg σv⟩ from Subtype.ext hσv_sq.symm] using
      gaussianReal_add_const hZ_law μ)
  have hXbar_eq : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) = fun ω ↦ Xbar0 ω + μ := by
    ext ω; simp only [Xbar0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]; field_simp [hn_pos.ne']; ring
  have hXbar0_mem2 : MemLp Xbar0 2 P := hXbar0_sub.memLp 2
  have hZ_mem2 : MemLp (fun p : Ω × ℝ ↦ p.2) 2 (P.prod (gaussianReal 0 vnn)) :=
    hZ_law.memLp (memLp_id_gaussianReal (2 : ℝ≥0))
  have hXbar0_fst_mem2 : MemLp (fun p : Ω × ℝ ↦ Xbar0 p.1) 2 (P.prod (gaussianReal 0 vnn)) :=
    hXbar0_mem2.comp_fst (gaussianReal 0 vnn)
  have hdiff_int :
      Integrable (fun p : Ω × ℝ ↦ Xbar0 p.1 - p.2) (P.prod (gaussianReal 0 vnn)) :=
    (hXbar0_mem2.integrable one_le_two).comp_fst (gaussianReal 0 vnn) |>.sub
      (hZ_law.integrable (memLp_id_gaussianReal 1 |>.integrable le_rfl))
  have hdiff_abs_le : ∫ p : Ω × ℝ, |Xbar0 p.1 - p.2| ∂(P.prod (gaussianReal 0 vnn)) ≤
      2 * (√(n : ℝ))⁻¹ := by
    have hdiff_mem2 : MemLp (fun p : Ω × ℝ ↦ Xbar0 p.1 - p.2) 2
        (P.prod (gaussianReal 0 vnn)) := hXbar0_fst_mem2.sub hZ_mem2
    have hdiff_mean0 : ∫ p : Ω × ℝ, (Xbar0 p.1 - p.2) ∂(P.prod (gaussianReal 0 vnn)) = 0 := by
      have hid_int : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 vnn) :=
        (memLp_id_gaussianReal (1 : ℝ≥0)).integrable le_rfl
      rw [integral_sub ((hXbar0_mem2.integrable one_le_two).comp_fst (gaussianReal 0 vnn))
          (hid_int.comp_snd P), integral_fun_fst (μ := P) (ν := gaussianReal 0 vnn) Xbar0,
        integral_fun_snd (μ := P) (ν := gaussianReal 0 vnn) (fun x : ℝ ↦ x),
        probReal_univ, probReal_univ, one_smul, one_smul, hXbar0_mean]
      have hid0 : ∫ x : ℝ, x ∂gaussianReal 0 vnn = 0 := integral_id_gaussianReal
      simp [hid0]
    have hcs := MeasureTheory.integral_le_sqrt_integral_sq hdiff_mem2.abs
    have hvar_sum :
        variance (fun p : Ω × ℝ ↦ Xbar0 p.1 - p.2) (P.prod (gaussianReal 0 vnn)) =
        variance (fun p : Ω × ℝ ↦ Xbar0 p.1) (P.prod (gaussianReal 0 vnn)) +
          variance (fun p : Ω × ℝ ↦ (-p.2)) (P.prod (gaussianReal 0 vnn)) := by
      have hadd :=
        ((indepFun_prod₀ hXbar0_sub.aemeasurable measurable_id.aemeasurable).neg_right
          ).variance_fun_add hXbar0_fst_mem2 hZ_mem2.neg
      change
        variance (fun p : Ω × ℝ ↦ Xbar0 p.1 + (-p.2)) (P.prod (gaussianReal 0 vnn)) =
        variance (fun p : Ω × ℝ ↦ Xbar0 p.1) (P.prod (gaussianReal 0 vnn)) +
          variance (fun p : Ω × ℝ ↦ (-p.2)) (P.prod (gaussianReal 0 vnn)) at hadd
      simpa only [sub_eq_add_neg] using hadd
    have hvar_snd : variance (fun p : Ω × ℝ ↦ (-p.2)) (P.prod (gaussianReal 0 vnn)) = v := by
      rw [variance_fun_neg]
      have hmp :=
        (measurePreserving_snd (μ := P) (ν := gaussianReal 0 vnn)).variance_fun_comp
          (measurable_id : Measurable (fun x : ℝ ↦ x)).aemeasurable
      change variance (fun p : Ω × ℝ ↦ p.2) (P.prod (gaussianReal 0 vnn)) =
        variance id (gaussianReal 0 vnn) at hmp; rw [hmp, variance_id_gaussianReal]; rfl
    change ∫ x : Ω × ℝ, |Xbar0 x.1 - x.2| ∂(P.prod (gaussianReal 0 vnn)) ≤
      √(∫ x : Ω × ℝ, |Xbar0 x.1 - x.2| ^ 2 ∂(P.prod (gaussianReal 0 vnn))) at hcs
    rw [show ∫ p : Ω × ℝ, (|Xbar0 p.1 - p.2|) ^ 2 ∂(P.prod (gaussianReal 0 vnn)) =
          variance (fun p : Ω × ℝ ↦ Xbar0 p.1 - p.2) (P.prod (gaussianReal 0 vnn)) by
        simpa only [sq_abs] using
          (variance_of_integral_eq_zero hdiff_mem2.aestronglyMeasurable.aemeasurable
            hdiff_mean0).symm,
      hvar_sum,
      (measurePreserving_fst).variance_fun_comp hXbar0_sub.aemeasurable, hvar_snd] at hcs
    have hv_sum_le : variance Xbar0 P + v ≤ 4 * (n : ℝ)⁻¹ := by
      have h1 : variance Xbar0 P ≤ v :=
        variance_le_optVarProxy (by simpa only [hXbar0_mean, sub_zero] using hXbar0_sub)
      linarith
    refine (hcs.trans (Real.sqrt_le_sqrt hv_sum_le)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have h_tri : ∫ ω, |Xbar0 ω + μ| ∂P ≤
      ∫ p : Ω × ℝ, |p.2 + μ| ∂(P.prod (gaussianReal 0 vnn)) +
        ∫ p : Ω × ℝ, |Xbar0 p.1 - p.2| ∂(P.prod (gaussianReal 0 vnn)) := by
    have hZ_int : Integrable (fun p : Ω × ℝ ↦ |p.2 + μ|) (P.prod (gaussianReal 0 vnn)) :=
      (((memLp_id_gaussianReal (1 : ℝ≥0) |>.integrable le_rfl).add
        (integrable_const μ)).comp_snd P).abs
    rw [show ∫ ω, |Xbar0 ω + μ| ∂P =
        ∫ p : Ω × ℝ, |Xbar0 p.1 + μ| ∂(P.prod (gaussianReal 0 vnn)) by
      rw [integral_fun_fst (μ := P) (ν := gaussianReal 0 vnn) (fun ω ↦ |Xbar0 ω + μ|),
        probReal_univ, one_smul], ← integral_add hZ_int hdiff_int.abs]
    exact integral_mono (((hXbar0_mem2.integrable one_le_two).add
        (integrable_const μ)).abs.comp_fst (gaussianReal 0 vnn))
      (hZ_int.add hdiff_int.abs) fun p ↦ (congrArg abs
        (by ring : Xbar0 p.1 + μ = (p.2 + μ) + (Xbar0 p.1 - p.2))).trans_le (abs_add_le _ _)
  have hexp_le : σv * √(2 / Real.pi) * Real.exp (-μ ^ 2 / (2 * σv ^ 2)) ≤
      (√(n : ℝ))⁻¹ * (1 * √(2 / Real.pi) * Real.exp (-μ ^ 2 * (n : ℝ) / 2)) := by
    have hexp_arg : -μ ^ 2 / (2 * σv ^ 2) ≤ -μ ^ 2 * (n : ℝ) / 2 := by
      rw [hσv_sq]
      have hvn : v * (n : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_right hv_opt_le hn_pos.le).trans_eq
        (inv_mul_cancel₀ hn_pos.ne')
      have h1 : μ ^ 2 * (n : ℝ) / 2 ≤ μ ^ 2 / (2 * v) := by
        rw [div_le_div_iff₀ zero_lt_two (by positivity)]; nlinarith [sq_nonneg μ]
      rw [neg_div, neg_mul, neg_div]; exact neg_le_neg h1
    have hmul := mul_le_mul ((Real.sqrt_le_sqrt hv_opt_le).trans_eq (Real.sqrt_inv n))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg)
        (Real.sqrt_nonneg (2 / Real.pi)))
      (by positivity) (by positivity)
    linarith [show σv * (√(2 / Real.pi) * Real.exp (-μ ^ 2 / (2 * σv ^ 2))) =
        σv * √(2 / Real.pi) * Real.exp (-μ ^ 2 / (2 * σv ^ 2)) by ring,
      show (√(n : ℝ))⁻¹ * (√(2 / Real.pi) * Real.exp (-μ ^ 2 * (n : ℝ) / 2)) =
        (√(n : ℝ))⁻¹ * (1 * √(2 / Real.pi) * Real.exp (-μ ^ 2 * (n : ℝ) / 2)) by ring]
  have hμ_le : μ * (1 - 2 * cdf (gaussianReal 0 1) (-μ / σv)) ≤
      μ * (1 - 2 * cdf (gaussianReal 0 1) (-μ * √(n : ℝ) / √(variance (X 0) P))) := by
    have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    have hinv : σv⁻¹ ≤ √(n : ℝ) / √(variance (X 0) P) := by
      simpa only [inv_div] using inv_anti₀ (div_pos hσ_pos (Real.sqrt_pos.mpr hn_pos))
        ((Real.sqrt_div (variance_nonneg _ _) _).symm.trans_le (Real.sqrt_le_sqrt hv_opt_ge))
    rcases le_total 0 μ with hμ | hμ
    · have hcdf := hmono (show -μ * √(n : ℝ) / √(variance (X 0) P) ≤ -μ / σv by
        have := mul_le_mul_of_nonneg_left hinv hμ
        linarith [show -μ * √(n : ℝ) / √(variance (X 0) P) =
            -(μ * (√(n : ℝ) / √(variance (X 0) P))) by ring,
          show -μ / σv = -(μ * σv⁻¹) by ring])
      exact mul_le_mul_of_nonneg_left (by linarith) hμ
    · have hcdf := hmono (show -μ / σv ≤ -μ * √(n : ℝ) / √(variance (X 0) P) by
        have := mul_le_mul_of_nonneg_left hinv (neg_nonneg.mpr hμ)
        linarith [show -μ / σv = (-μ) * σv⁻¹ by ring,
          show -μ * √(n : ℝ) / √(variance (X 0) P) =
            (-μ) * (√(n : ℝ) / √(variance (X 0) P)) by ring])
      nlinarith
  rw [integral_congr_ae (ae_of_all P fun ω ↦ congrArg abs (congrFun hXbar_eq ω))]
  linarith [h_tri, hZ_norm, hdiff_abs_le, hexp_le, hμ_le]

end SubGaussianSampleMean

section SampleMeanMaximalInequality

variable {Ω : Type*}

private lemma hasLaw_finset_sum_gaussianReal [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    ∀ n : ℕ, HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (gaussianReal 0 n) P
  | 0 => by
      have h : HasLaw (fun _ : Ω ↦ (0 : ℝ)) (Measure.dirac 0) P :=
        hasLaw_dirac_of_ae_eq (P := P) (X := fun _ : Ω ↦ (0 : ℝ)) (x := 0)
          (ae_of_all P fun _ ↦ rfl)
      rw [← gaussianReal_zero_var 0] at h
      simpa only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero] using h
  | n + 1 => by
      have ih := hasLaw_finset_sum_gaussianReal h_indep hX_meas hX n
      have hind_fn := h_indep.indepFun_finset (Finset.range n) {n}
        (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hX_meas
      have hind : (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) ⟂ᵢ[P] X n := by
        have hcomp := hind_fn.comp
          (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _ :
            Measurable fun f : Finset.range n → ℝ ↦ ∑ i : Finset.range n, f i)
          (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
        exact hcomp.congr (ae_of_all P fun ω ↦
          Finset.sum_coe_sort (Finset.range n) (fun i ↦ X i ω)) (ae_of_all P fun _ ↦ rfl)
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind ih (hX n)
      refine ⟨(Finset.measurable_sum _ fun i _ ↦ hX_meas i).aemeasurable, ?_⟩
      simpa only [Pi.add_def, zero_add, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]
        using hmap

/-- **Source erratum counterexample (`lemma-maximal`, `main.tex:1343-1345, 1496-1498`)**:
the literal unscaled `1 / √N` endpoint term and unscaled `k`-sum fail for small windows
`[α * N, β * N]` with fixed endpoints `100 = α * N`, `101 = β * N` as `N → ∞`. On i.i.d.
standard Gaussians `ν = gaussianReal 0 1` (`g = 0`, `λ = 1 / 20`), for any `C_tilde > 0`
taking `N` large with `α = 100 / N` and `β = 101 / N` violates the literal `main.tex` bound. -/
theorem counterexample_lemma_maximal_unscaled :
    ¬ ∃ C_tilde > 0,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (_h_indep : iIndepFun X P)
        (_h_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
        (_h_subG : HasSubgaussianMGF (X 0) 1 P) (_h_mean : ∫ ω, X 0 ω ∂P = 0)
        (_h_var : variance (X 0) P = 1) (g : ℕ → ℝ) (_hg : Antitone g) (lam : ℝ)
        (_hlam : 0 < lam) (N : ℕ) (_hN : 1 ≤ N) (α β : ℝ) (_hα : 0 < α)
        (_hαβ : α < β) (_hβ : β ≤ 1) (_ha : (1 : ℝ) ≤ α * (N : ℝ)),
        lam * P.real {ω | ∃ n ∈ Finset.Icc ⌈α * (N : ℝ)⌉₊ ⌊β * (N : ℝ)⌋₊,
            lam ≤ (∑ i ∈ Finset.range (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ) + g (n + 1)} ≤
          (√(N : ℝ))⁻¹ * (C_tilde * √(2 / Real.pi) *
              Real.exp (-(N : ℝ) * g ⌊β * (N : ℝ)⌋₊ ^ 2 / 2) + 2 * C_tilde) +
            (g ⌈α * (N : ℝ)⌉₊ - g ⌊β * (N : ℝ)⌋₊) +
            g ⌊β * (N : ℝ)⌋₊ * (1 - 2 * cdf (gaussianReal 0 1)
              (-√(N : ℝ) * g ⌊β * (N : ℝ)⌋₊ / √(variance (X 0) P))) +
            ∑ k ∈ Finset.Ico ⌈α * (N : ℝ)⌉₊ ⌊β * (N : ℝ)⌋₊,
              ((k + 1 : ℝ) * √(k : ℝ))⁻¹ * √(2 / Real.pi) := by
  rintro ⟨C_tilde, hC_pos, hbound⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have h_indep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hX_meas i).aemeasurable, Measure.infinitePi_map_eval (μ := fun _ ↦ gaussianReal 0 1) i⟩
  have h_subG : HasSubgaussianMGF (X 0) 1 P :=
    ⟨fun t ↦ (hX_law 0).integrable_comp (integrable_exp_mul_gaussianReal t), fun t ↦ by
      have hmgf := mgf_gaussianReal (hX_law 0) t
      simp only [zero_mul, zero_add] at hmgf
      simpa only [NNReal.coe_one, one_mul] using hmgf.le⟩
  have h_mean : ∫ ω, X 0 ω ∂P = 0 := (hX_law 0).integral_eq.trans integral_id_gaussianReal
  have h_var : variance (X 0) P = 1 := by
    rw [(hX_law 0).variance_eq, variance_id_gaussianReal]; norm_num
  let v101 : ℝ≥0 := ⟨(101 : ℝ)⁻¹, by norm_num⟩
  have hS101 : HasLaw (fun ω ↦ (∑ i ∈ Finset.range 101, X i ω) / (101 : ℝ))
      (gaussianReal 0 v101) P := by
    convert (gaussianReal_div_const
      (hasLaw_finset_sum_gaussianReal h_indep hX_meas hX_law 101) (101 : ℝ)) using 2
    · exact (zero_div 101).symm
    · ext; change (101 : ℝ)⁻¹ = ((101 : ℕ) : ℝ) / (101 : ℝ) ^ 2; norm_num
  have hLHS_lb : (0.003 : ℝ) < (1 / 20 : ℝ) * P.real {ω | (1 / 20 : ℝ) ≤
      (∑ i ∈ Finset.range 101, X i ω) / (101 : ℝ)} := by
    have h1 := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
      (m := 0) (s := 1 / 20) (t := 1 / 20) v101 (by norm_num)
    have hmono : (gaussianReal 0 v101).real (Set.Ioi (1 / 20 : ℝ)) ≤
        P.real {ω | (1 / 20 : ℝ) ≤ (∑ i ∈ Finset.range 101, X i ω) / (101 : ℝ)} := by
      rw [hS101.measureReal_eq (measurableSet_Ici : MeasurableSet {x : ℝ | 1 / 20 ≤ x})]
      exact measureReal_mono fun _ hx ↦ le_of_lt hx
    have hexp_lb : (0.495 : ℝ) ≤
        Real.exp (-((1 / 20 + 1 / 20 : ℝ) - 0) ^ 2 / (2 * (v101 : ℝ))) := by
      rw [show -((1 / 20 + 1 / 20 : ℝ) - 0) ^ 2 / (2 * (v101 : ℝ)) = -(101 / 200 : ℝ) from by
        change -(1 / 20 + 1 / 20 - 0 : ℝ) ^ 2 / (2 * (101 : ℝ)⁻¹) = -(101 / 200 : ℝ); norm_num,
        Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
      have hub := mul_le_mul_of_nonneg_right (Real.exp_bound_div_one_sub_of_interval
        (x := 101 / 200) (by norm_num) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 - 101 / 200)
      norm_num at hub ⊢; linarith
    have hsqrt_ub : √(2 * Real.pi * (v101 : ℝ)) ≤ (3 : ℝ)⁻¹ := by
      have hpi := Real.pi_lt_four
      have hpi_bound : 2 * Real.pi * (101 : ℝ)⁻¹ ≤ (9 : ℝ)⁻¹ := by nlinarith
      change √(2 * Real.pi * (101 : ℝ)⁻¹) ≤ (3 : ℝ)⁻¹
      refine (Real.sqrt_le_sqrt hpi_bound).trans_eq ?_
      rw [show (9 : ℝ)⁻¹ = ((3 : ℝ)⁻¹) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hinv : (3 : ℝ) ≤ (√(2 * Real.pi * (v101 : ℝ)))⁻¹ := (le_inv_comm₀ (by norm_num)
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos)
        (by change (0 : ℝ) < 101⁻¹; norm_num)))).mpr hsqrt_ub
    have hpdf : (3 : ℝ) * 0.495 ≤ gaussianPDFReal 0 v101 (1 / 20 + 1 / 20) := by
      rw [gaussianPDFReal_def]; exact mul_le_mul hinv hexp_lb (by norm_num) (by positivity)
    linarith [hpdf, mul_le_mul_of_nonneg_left (h1.trans hmono) (by norm_num : (0 : ℝ) ≤ 1 / 20)]
  obtain ⟨N, hN_ge⟩ := exists_nat_gt
    (((1000 : ℝ) * (C_tilde * √(2 / Real.pi) + 2 * C_tilde)) ^ 2)
  let N' : ℕ := max 200 N; have hN'_pos : (0 : ℝ) < (N' : ℝ) := by positivity
  have hboundN := hbound (ℕ → ℝ) P X h_indep
    (fun i ↦ (hX_law i).identDistrib (hX_law 0)) h_subG h_mean h_var (fun _ ↦ 0)
    antitone_const (1 / 20) (by norm_num) N' (by omega) (100 / N') (101 / N')
    (by positivity) (div_lt_div_of_pos_right (by norm_num) hN'_pos)
    (div_le_one_of_le₀ (by exact_mod_cast (by omega : 101 ≤ N')) hN'_pos.le)
    (by rw [div_mul_cancel₀ _ hN'_pos.ne']; norm_num)
  rw [show ⌈(100 / (N' : ℝ)) * (N' : ℝ)⌉₊ = 100 by rw [div_mul_cancel₀ _ hN'_pos.ne']; norm_num,
    show ⌊(101 / (N' : ℝ)) * (N' : ℝ)⌋₊ = 101 by rw [div_mul_cancel₀ _ hN'_pos.ne']; norm_num]
    at hboundN
  have hLHS_le : (1 / 20 : ℝ) * P.real {ω | (1 / 20 : ℝ) ≤
      (∑ i ∈ Finset.range 101, X i ω) / (101 : ℝ)} ≤
      (1 / 20 : ℝ) * P.real {ω | ∃ n ∈ Finset.Icc 100 101,
        (1 / 20 : ℝ) ≤ (∑ i ∈ Finset.range (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ) + 0} :=
    mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦
      ⟨100, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa using hω⟩) (by norm_num)
  have hterm1 : (√(N' : ℝ))⁻¹ * (C_tilde * √(2 / Real.pi) * Real.exp (-(N' : ℝ) * 0 ^ 2 / 2) +
      2 * C_tilde) < 0.001 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one]
    have hsqrt_N : (1000 : ℝ) * (C_tilde * √(2 / Real.pi) + 2 * C_tilde) < √(N' : ℝ) := by
      simpa only [Real.sqrt_sq (by positivity :
        0 ≤ (1000 : ℝ) * (C_tilde * √(2 / Real.pi) + 2 * C_tilde))] using
        Real.sqrt_lt_sqrt (sq_nonneg _)
          (lt_of_lt_of_le hN_ge (by exact_mod_cast le_max_right 200 N))
    rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hN'_pos)]; linarith
  have hterm2 : ∑ k ∈ Finset.Ico (100 : ℕ) 101,
      ((k + 1 : ℝ) * √(k : ℝ))⁻¹ * √(2 / Real.pi) < 0.001 := by
    rw [show Finset.Ico (100 : ℕ) 101 = {100} by decide, Finset.sum_singleton]
    have hpi : √(2 / Real.pi) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
    rw [show ((100 : ℕ) + 1 : ℝ) * √((100 : ℕ) : ℝ) = 1010 by
      rw [show (100 : ℕ) = 10 ^ 2 by norm_num, Nat.cast_pow, Real.sqrt_sq (by norm_num)]
      norm_num]
    nlinarith
  simp only [zero_mul, sub_zero, add_zero] at hboundN
  have hboundN' : (1 / 20 : ℝ) * P.real {ω | ∃ n ∈ Finset.Icc 100 101,
      (1 / 20 : ℝ) ≤ (∑ i ∈ Finset.range (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ) + 0} ≤
      (√(N' : ℝ))⁻¹ * (C_tilde * √(2 / Real.pi) * Real.exp (-(N' : ℝ) * 0 ^ 2 / 2) +
        2 * C_tilde) +
      ∑ k ∈ Finset.Ico (100 : ℕ) 101, ((k + 1 : ℝ) * √(k : ℝ))⁻¹ * √(2 / Real.pi) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one, add_zero] using hboundN
  linarith

/-- **Maximal inequality for sample means of centered sub-Gaussian i.i.d. random variables
(`lemma-maximal`, `main.tex:1339-1347, 1492-1500`)**: for `1 ≤ a ≤ b`, `Antitone g`, `0 < λ`,
and centered `1`-sub-Gaussian i.i.d. `X` with `0 < √(Var(X₀))`,
`λ P(max_{a ≤ k ≤ b} (X̄_k + g(k)) ≥ λ) ≤ b⁻¹/² (C_tilde √(2/π) exp(-b g(b)² / 2) + 2 C_tilde)`
`+ (g(a) - g(b)) + g(b)(1 - 2 Φ(-√b g(b) / σ_X)) + ∑_{k=a}^{b-1} ((k+1)√k)⁻¹`. -/
theorem lemma_maximal :
    ∃ C_tilde > 0, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a b : ℕ) (_ha : 1 ≤ a) (_hab : a ≤ b) (X : ℕ → Ω → ℝ) (_h_indep : iIndepFun X P)
      (_h_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
      (_h_subG : HasSubgaussianMGF (X 0) 1 P) (_h_mean : ∫ ω, X 0 ω ∂P = 0)
      (_hσ_pos : 0 < √(variance (X 0) P)) (g : ℕ → ℝ) (_hg : Antitone g) (lam : ℝ)
      (_hlam : 0 < lam),
      lam * P.real {ω | ∃ k ∈ Finset.Icc a b,
          lam ≤ (∑ i ∈ Finset.range k, X i ω) / (k : ℝ) + g k} ≤
        (√(b : ℝ))⁻¹ * (C_tilde * √(2 / Real.pi) * Real.exp (-(b : ℝ) * g b ^ 2 / 2) +
            2 * C_tilde) +
          (g a - g b) + g b * (1 - 2 * cdf (gaussianReal 0 1)
            (-√(b : ℝ) * g b / √(variance (X 0) P))) +
          ∑ k ∈ Finset.Ico a b, ((k + 1 : ℝ) * √(k : ℝ))⁻¹ := by
  obtain ⟨C_tilde, hC_pos, hsubG_bound⟩ := lemma_subG
  refine ⟨C_tilde, hC_pos,
    fun Ω mΩ P hP a b ha hab X h_indep h_ident h_subG h_mean hσ_pos g hg lam hlam ↦ ?_⟩
  have h_subG_cent : HasSubgaussianMGF (fun ω ↦ X 0 ω - (0 : ℝ)) 1 P := by simpa using h_subG
  have hX_meas : ∀ i, AEStronglyMeasurable (X i) P := fun i ↦
    (hasSubgaussianMGF_centered_of_ident h_ident h_subG_cent i).aestronglyMeasurable.congr
      (ae_of_all P fun ω ↦ sub_zero (X i ω))
  let Y : ℕ → Ω → ℝ := fun i ω ↦ ((hX_meas i).mk (X i)) ω
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX_meas i).measurable_mk
  have hY_ae : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX_meas i).ae_eq_mk
  have hY_indep : iIndepFun Y P := (iIndepFun_congr hY_ae).mp h_indep
  have hY_int : ∀ i, Integrable (Y i) P := fun i ↦
    ((hasSubgaussianMGF_centered_of_ident h_ident h_subG_cent i).integrable.congr
      (ae_of_all P fun ω ↦ sub_zero (X i ω))).congr (hY_ae i)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    rw [← integral_congr_ae (hY_ae i), (h_ident i).integral_eq, h_mean]
  let Xbar : ℕ → Ω → ℝ := fun k ω ↦ (∑ i ∈ Finset.range k, Y i ω) / (k : ℝ)
  let Q : ℕ → Ω → ℝ := fun k ω ↦ if k = 0 then 0 else Xbar k ω + g k
  let R : ℕ → Ω → ℝ := fun k ω ↦
    if k = 0 then g 1 else -(Xbar k ω / ((k + 1 : ℕ) : ℝ)) + (g (k + 1) - g k)
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k ↦ ⨆ j < k, MeasurableSpace.comap (Y j) inferInstance
      mono' := fun i j hij ↦
        iSup₂_le fun k hk ↦ le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
      le' := fun k ↦ iSup₂_le fun j _ ↦ measurable_iff_comap_le.mp (hY_meas j) }
  have hXbar_meas : ∀ k, Measurable[ℱ k] (Xbar k) := fun k ↦
    (Finset.measurable_sum (Finset.range k) fun j hj ↦ measurable_iff_comap_le.mpr
      (le_iSup₂ (f := fun j (_ : j < k) ↦ MeasurableSpace.comap (Y j) inferInstance) j
        (Finset.mem_range.mp hj))).div_const (k : ℝ)
  have hQ_ad : ∀ k ≤ b, Measurable[ℱ k] (Q k) := fun k _ ↦ by
    by_cases hk : k = 0 <;> simp only [Q, hk, ↓reduceIte]
    exacts [measurable_const, (hXbar_meas k).add_const (g k)]
  have hXbar_int : ∀ k, Integrable (Xbar k) P := fun k ↦
    (integrable_finsetSum (Finset.range k) fun j _ ↦ hY_int j).div_const (k : ℝ)
  have hQ_int : ∀ k ≤ b, Integrable (Q k) P := fun k _ ↦ by
    by_cases hk : k = 0 <;> simp only [Q, hk, ↓reduceIte]
    exacts [integrable_const 0, (hXbar_int k).add (integrable_const (g k))]
  have hR_int : ∀ k < b, Integrable (R k) P := fun k _ ↦ by
    by_cases hk : k = 0 <;> simp only [R, hk, ↓reduceIte]
    exacts [integrable_const (g 1),
      ((hXbar_int k).div_const _).neg.add (integrable_const _)]
  have h_decom : ∀ k < b, P[Q (k + 1) | ℱ k] =ᵐ[P] fun ω ↦ Q k ω + R k ω := fun k hk_lt ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      have hind0 : Indep (MeasurableSpace.comap (Y 0) inferInstance) (ℱ 0) P := by
        rw [show ℱ 0 = ⊥ by simp [ℱ]]; exact @indep_bot_right Ω _ mΩ P _
      have hce := condExp_indep_eq (measurable_iff_comap_le.mp (hY_meas 0)) (ℱ.le 0)
        (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable hind0
      rw [show Q 1 = fun ω ↦ Y 0 ω + g 1 by ext ω; simp [Q, Xbar]]
      refine (condExp_add (hY_int 0) (integrable_const (g 1)) (ℱ 0)).trans
        ((hce.add (EventuallyEq.of_eq (condExp_const (ℱ.le 0) (g 1)))).trans ?_)
      filter_upwards with ω; simp [Q, R, hY_mean 0]
    · have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hQ_split : Q (k + 1) = fun ω ↦ (Q k ω - Xbar k ω / ((k + 1 : ℕ) : ℝ) +
          (g (k + 1) - g k)) + Y k ω / ((k + 1 : ℕ) : ℝ) := by
        ext ω; simp only [Q, Xbar, Nat.succ_ne_zero k, hk0, ↓reduceIte, Finset.sum_range_succ]
        push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
      have hleft_meas : StronglyMeasurable[ℱ k] (fun ω ↦ Q k ω - Xbar k ω / ((k + 1 : ℕ) : ℝ) +
          (g (k + 1) - g k)) :=
        (((hQ_ad k hk_lt.le).sub
          ((hXbar_meas k).div_const _)).add_const _).stronglyMeasurable
      have hleft_int : Integrable (fun ω ↦ Q k ω - Xbar k ω / ((k + 1 : ℕ) : ℝ) +
          (g (k + 1) - g k)) P :=
        ((hQ_int k hk_lt.le).sub ((hXbar_int k).div_const _)).add (integrable_const _)
      have hindk : Indep (MeasurableSpace.comap (Y k) inferInstance) (ℱ k) P := by
        have hdisj : Disjoint ({k} : Set ℕ) {j | j < k} := by
          rw [Set.disjoint_singleton_left]; exact lt_irrefl k
        exact indep_of_indep_of_le_left (indep_iSup_of_disjoint
          (fun j ↦ measurable_iff_comap_le.mp (hY_meas j)) hY_indep.iIndep hdisj)
          (le_iSup₂ (f := fun j (_ : j ∈ ({k} : Set ℕ)) ↦
            MeasurableSpace.comap (Y j) inferInstance) k rfl)
      have hYk_sm : StronglyMeasurable[MeasurableSpace.comap (Y k) inferInstance]
          (fun ω ↦ Y k ω / ((k + 1 : ℕ) : ℝ)) :=
        ((measurable_iff_comap_le.mpr le_rfl).div_const _).stronglyMeasurable
      have hright_ce := condExp_indep_eq (measurable_iff_comap_le.mp (hY_meas k)) (ℱ.le k)
        hYk_sm hindk
      have hright_mean : ∫ ω, Y k ω / ((k + 1 : ℕ) : ℝ) ∂P = 0 := by
        rw [integral_div, hY_mean k, zero_div]
      rw [hQ_split]
      refine (condExp_add hleft_int ((hY_int k).div_const _) (ℱ k)).trans ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le k) hleft_meas hleft_int]
      refine (EventuallyEq.add (EventuallyEq.refl _ _) hright_ce).trans ?_
      filter_upwards with ω
      simp only [Pi.add_apply, hright_mean, add_zero, R, hk0, ↓reduceIte]; ring
  have hmax := thm_maximal hab hlam hQ_int hR_int hQ_ad h_decom
  have hall_xy : ∀ᵐ ω ∂P, ∀ i < b, X i ω = Y i ω :=
    ae_all_iff.mpr fun i ↦ (hY_ae i).mono fun _ h _ ↦ h
  have hP_eq : P.real {ω | ∃ k ∈ Finset.Icc a b,
      lam ≤ (∑ i ∈ Finset.range k, X i ω) / (k : ℝ) + g k} =
      P.real {ω | ∃ k ∈ Finset.Icc a b, lam ≤ Q k ω} := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr (hall_xy.mono fun ω hω ↦
      exists_congr fun k ↦ and_congr_right fun hk ↦ ?_))
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk_eq : Xbar k ω = (∑ i ∈ Finset.range k, X i ω) / (k : ℝ) := by
      simp only [Xbar]; congr 1; exact Finset.sum_congr rfl fun i hi ↦
        (hω i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Finset.mem_Icc.mp hk).2)).symm
    simp only [Q, hk0, ↓reduceIte, hk_eq]
  have hQb_le : ∫ ω, |Q b ω| ∂P ≤
      (√(b : ℝ))⁻¹ * (C_tilde * √(2 / Real.pi) * Real.exp (-(b : ℝ) * g b ^ 2 / 2) +
          2 * C_tilde) +
        g b * (1 - 2 * cdf (gaussianReal 0 1) (-√(b : ℝ) * g b / √(variance (X 0) P))) := by
    have hb0 : b ≠ 0 := by omega
    let Z : ℕ → Ω → ℝ := fun i ω ↦ X i ω + g b
    have hZ_var : variance (Z 0) P = variance (X 0) P := by
      simpa [Z] using variance_add_const ((h_ident 0).aestronglyMeasurable_iff.mp
        ((hY_int 0).congr (hY_ae 0).symm).aestronglyMeasurable) (g b)
    have hZ_mean : ∫ ω, Z 0 ω ∂P = g b := by
      rw [integral_add ((h_ident 0).integrable_iff.mp ((hY_int 0).congr (hY_ae 0).symm))
        (integrable_const (g b)), h_mean, zero_add, integral_const, smul_eq_mul, probReal_univ,
        one_mul]
    have hsub := hsubG_bound Ω P b (le_trans ha hab) Z
      (h_indep.comp (fun _ x ↦ x + g b) fun _ ↦ measurable_id.add_const _)
      (fun i ↦ (h_ident i).add_const (g b)) (g b) hZ_mean (by simpa [Z] using h_subG)
      (by rwa [hZ_var])
    have hZ_eq : (fun ω ↦ |(∑ i ∈ Finset.range b, Z i ω) / (b : ℝ)|) =ᵐ[P] fun ω ↦ |Q b ω| := by
      refine hall_xy.mono fun ω hω ↦ congrArg abs ?_
      simp only [Q, hb0, ↓reduceIte, Xbar, Z, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hb0)]
      congr 2; exact Finset.sum_congr rfl fun i hi ↦ hω i (Finset.mem_range.mp hi)
    rw [← integral_congr_ae hZ_eq]
    simpa only [hZ_var, neg_mul, mul_comm (g b ^ 2) (b : ℝ),
      mul_comm (g b) (√(b : ℝ))] using hsub
  have hR_sum_le : ∑ k ∈ Finset.Ico a b, ∫ ω, |R k ω| ∂P ≤
      (g a - g b) + ∑ k ∈ Finset.Ico a b, ((k + 1 : ℝ) * √(k : ℝ))⁻¹ := by
    have hterm : ∀ k ∈ Finset.Ico a b,
        ∫ ω, |R k ω| ∂P ≤ ((k + 1 : ℝ) * √(k : ℝ))⁻¹ + (g k - g (k + 1)) := fun k hk ↦ by
      have hk_mem := Finset.mem_Ico.mp hk; have hk0 : k ≠ 0 := by omega
      have h1 : ∫ ω, |R k ω| ∂P ≤
          ∫ ω, (|Xbar k ω| / ((k + 1 : ℕ) : ℝ) + (g k - g (k + 1))) ∂P :=
        integral_mono (hR_int k hk_mem.2).abs
          (((hXbar_int k).abs.div_const ((k + 1 : ℕ) : ℝ)).add
            (integrable_const (g k - g (k + 1)))) fun ω ↦ by
          simp only [R, hk0, ↓reduceIte]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_neg, abs_div, Nat.abs_cast,
            abs_of_nonpos (sub_nonpos.mpr (hg (Nat.le_succ k))), neg_sub]
      rw [integral_add ((hXbar_int k).abs.div_const _) (integrable_const _), integral_div,
        integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
      have hX_abs : ∫ ω, |Xbar k ω| ∂P ≤ √(variance (X 0) P / (k : ℝ)) := by
        have heq_ae : (fun ω ↦ |Xbar k ω|) =ᵐ[P]
            fun ω ↦ |(∑ i ∈ Finset.range k, (X i ω - 0)) / (k : ℝ)| := by
          refine hall_xy.mono fun ω hω ↦ congrArg abs ?_; simp only [Xbar, sub_zero]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦
            (hω i (lt_trans (Finset.mem_range.mp hi) hk_mem.2)).symm
        rw [integral_congr_ae heq_ae]
        exact integral_abs_centered_mean_le (le_trans ha hk_mem.1) h_indep h_ident h_subG_cent
      have hvar_le : variance (X 0) P ≤ 1 := by
        have hsub0 : HasSubgaussianMGF (fun ω ↦ X 0 ω - ∫ ω', X 0 ω' ∂P) 1 P := by
          simpa [h_mean] using h_subG
        simpa using
          (variance_le_optVarProxy hsub0).trans (optVarProxy_le_of_hasSubgaussianMGF hsub0)
      have hX_abs' : ∫ ω, |Xbar k ω| ∂P ≤ (√(k : ℝ))⁻¹ :=
        hX_abs.trans ((Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvar_le
          (Nat.cast_nonneg k))).trans_eq
          (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]))
      have hdiv_le : (∫ ω, |Xbar k ω| ∂P) / ((k + 1 : ℕ) : ℝ) ≤
          ((k + 1 : ℝ) * √(k : ℝ))⁻¹ :=
        (div_le_div_of_nonneg_right hX_abs' (Nat.cast_nonneg (k + 1))).trans_eq
          (by push_cast; rw [div_eq_mul_inv, mul_inv, mul_comm])
      linarith
    have h_tele :
        ∀ b' : ℕ, a ≤ b' → ∑ k ∈ Finset.Ico a b', (g k - g (k + 1)) = g a - g b' := by
      intro b' hb'; induction b', hb' using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_add_distrib, h_tele b hab]; ring
  rw [← mul_le_mul_iff_right₀ hlam] at hmax
  have hmax' := hmax.trans_eq (by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul])
  rw [hP_eq]; linarith [hmax', hQb_le, hR_sum_le]

/-- **Limsup bound for negated empirical-mean plus bonus processes (`lemma-max2`,
`main.tex:1320-1325`)**: for any `α_prob ∈ (0, 1)`, `γ₁ : ℝ`, and window ratio `0 < r ≤ 1`,
there exists `c_α > 0` such that for any probability space `(Ω, P)` and centered `1`-sub-Gaussian
i.i.d. process `X` with `0 < √(Var(X₀))`,
`limsup_{T → ∞} P(max_{max 1 ⌈r T⌉₊ ≤ t ≤ T} (-(X̄_t + γ₁ / √t)) ≥ c_α / √T) ≤ α_prob`. -/
theorem lemma_max2 {α_prob : ℝ} (hα_pos : 0 < α_prob) (_hα_lt : α_prob < 1) (γ₁ : ℝ)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1) :
    ∃ c_α > 0, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ) (_h_indep : iIndepFun X P)
      (_h_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
      (_h_subG : HasSubgaussianMGF (X 0) 1 P) (_h_mean : ∫ ω, X 0 ω ∂P = 0)
      (_hσ_pos : 0 < √(variance (X 0) P)),
      Filter.limsup (fun T : ℕ ↦
          P.real {ω | ∃ t ∈ Finset.Icc (max 1 ⌈r * (T : ℝ)⌉₊) T,
            c_α / √(T : ℝ) ≤ -((∑ i ∈ Finset.range t, X i ω) / (t : ℝ) + γ₁ / √(t : ℝ))})
        Filter.atTop ≤ α_prob := by
  obtain ⟨C_tilde, hC_pos, hmax_bound⟩ := lemma_maximal
  let B : ℝ := (C_tilde * √(2 / Real.pi) + 2 * C_tilde) + max 0 (-γ₁) / √r + |γ₁| + r⁻¹ / √r
  have hB_pos : 0 < B := by positivity
  refine ⟨B / α_prob, div_pos hB_pos hα_pos,
    fun Ω mΩ P hP X h_indep h_ident h_subG h_mean hσ_pos ↦ ?_⟩
  have hc_pos : 0 < B / α_prob := div_pos hB_pos hα_pos
  let f : ℕ → ℝ := fun T ↦ P.real {ω | ∃ t ∈ Finset.Icc (max 1 ⌈r * (T : ℝ)⌉₊) T,
    (B / α_prob) / √(T : ℝ) ≤ -((∑ i ∈ Finset.range t, X i ω) / (t : ℝ) + γ₁ / √(t : ℝ))}
  change Filter.limsup f Filter.atTop ≤ α_prob
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦
    measureReal_nonneg) (Filter.eventually_atTop.mpr ?_)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (r⁻¹)
  refine ⟨max 1 T₀, fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 T₀) hT))
  have hT_r : 1 < r * (T : ℝ) := by
    have hlt : r⁻¹ < (T : ℝ) :=
      lt_of_lt_of_le hT₀ (by exact_mod_cast le_trans (le_max_right 1 T₀) hT)
    simpa [mul_inv_cancel₀ hr_pos.ne'] using mul_lt_mul_of_pos_left hlt hr_pos
  have ha_eq : max 1 ⌈r * (T : ℝ)⌉₊ = ⌈r * (T : ℝ)⌉₊ :=
    max_eq_right (Nat.one_le_ceil_iff.mpr (zero_lt_one.trans hT_r))
  let a : ℕ := max 1 ⌈r * (T : ℝ)⌉₊
  have ha1 : 1 ≤ a := le_max_left 1 _
  have ha0 : a ≠ 0 := by omega
  have hT0' : T ≠ 0 := by omega
  have hab : a ≤ T := by
    change max 1 ⌈r * (T : ℝ)⌉₊ ≤ T; rw [ha_eq]; exact Nat.ceil_le.mpr (by nlinarith)
  have ha_real : r * (T : ℝ) ≤ (a : ℝ) := by
    change r * (T : ℝ) ≤ ((max 1 ⌈r * (T : ℝ)⌉₊ : ℕ) : ℝ); rw [ha_eq]; exact Nat.le_ceil _
  let Y : ℕ → Ω → ℝ := fun i ω ↦ -X i ω
  have hY_var : variance (Y 0) P = variance (X 0) P := by simp only [Y]; rw [variance_fun_neg]
  let g : ℕ → ℝ := if γ₁ < 0 then fun t ↦ if t = 0 then -γ₁ else -γ₁ / √(t : ℝ) else fun _ ↦ 0
  have hg_anti : Antitone g := by
    by_cases hγ : γ₁ < 0 <;> simp only [g, hγ, ↓reduceIte]
    · intro m n hmn; rcases eq_or_ne m 0 with rfl | hm0
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · simp only [↓reduceIte, hn0]
          have hn1 : (1 : ℝ) ≤ √(n : ℝ) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
          exact div_le_self (by linarith) hn1
      · have hn0 : n ≠ 0 := by omega
        simp only [hm0, hn0, ↓reduceIte]
        exact div_le_div_of_nonneg_left (by linarith)
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)))
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn))
    · exact antitone_const
  have hlam : 0 < (B / α_prob) / √(T : ℝ) := div_pos hc_pos (Real.sqrt_pos.mpr hT_pos)
  have hbound := hmax_bound Ω P a T ha1 hab Y
    (h_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)
    (fun i ↦ (h_ident i).neg) h_subG.neg
    (by change ∫ ω, -X 0 ω ∂P = 0; rw [integral_neg, h_mean, neg_zero])
    (by rwa [hY_var]) g hg_anti ((B / α_prob) / √(T : ℝ)) hlam
  have h_sub : {ω | ∃ t ∈ Finset.Icc a T,
      (B / α_prob) / √(T : ℝ) ≤ -((∑ i ∈ Finset.range t, X i ω) / (t : ℝ) + γ₁ / √(t : ℝ))} ⊆
      {ω | ∃ k ∈ Finset.Icc a T,
        (B / α_prob) / √(T : ℝ) ≤ (∑ i ∈ Finset.range k, Y i ω) / (k : ℝ) + g k} := by
    rintro ω ⟨t, ht, hle⟩; refine ⟨t, ht, ?_⟩
    have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
    rw [show (∑ i ∈ Finset.range t, Y i ω) / (t : ℝ) = -((∑ i ∈ Finset.range t, X i ω) / (t : ℝ))
      by simp only [Y, Finset.sum_neg_distrib, neg_div]]
    by_cases hγ : γ₁ < 0 <;> simp only [g, hγ, ht0, ↓reduceIte]
    · linarith [show -((∑ i ∈ Finset.range t, X i ω) / (t : ℝ)) + -γ₁ / √(t : ℝ) =
        -((∑ i ∈ Finset.range t, X i ω) / (t : ℝ) + γ₁ / √(t : ℝ)) by ring]
    · have : 0 ≤ γ₁ / √(t : ℝ) := div_nonneg (not_lt.mp hγ) (Real.sqrt_nonneg _); linarith
  have hLHS : ((B / α_prob) / √(T : ℝ)) * f T ≤
      ((B / α_prob) / √(T : ℝ)) * P.real {ω | ∃ k ∈ Finset.Icc a T,
        (B / α_prob) / √(T : ℝ) ≤ (∑ i ∈ Finset.range k, Y i ω) / (k : ℝ) + g k} :=
    mul_le_mul_of_nonneg_left (measureReal_mono h_sub) hlam.le
  have ht1 : (√(T : ℝ))⁻¹ *
      (C_tilde * √(2 / Real.pi) * Real.exp (-(T : ℝ) * g T ^ 2 / 2) + 2 * C_tilde) ≤
      (√(T : ℝ))⁻¹ * (C_tilde * √(2 / Real.pi) + 2 * C_tilde) := by
    have hexp : Real.exp (-(T : ℝ) * g T ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_div]; exact neg_nonpos.mpr (by positivity))
    have hmul :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hC_pos.le (Real.sqrt_nonneg (2 / Real.pi)))
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have ht2 : g a - g T ≤ (√(T : ℝ))⁻¹ * (max 0 (-γ₁) / √r) := by
    have hsq_rT : √r * √(T : ℝ) ≤ √(a : ℝ) := by
      rw [← Real.sqrt_mul hr_pos.le]; exact Real.sqrt_le_sqrt ha_real
    by_cases hγ : γ₁ < 0
    · simp only [g, hγ, ha0, hT0', ↓reduceIte]
      have hγ_nn : 0 ≤ -γ₁ := by linarith
      have h1 := div_le_div_of_nonneg_left hγ_nn (by positivity) hsq_rT
      have h2 : 0 ≤ -γ₁ / √(T : ℝ) := div_nonneg hγ_nn (Real.sqrt_nonneg _)
      have h3 : (√(T : ℝ))⁻¹ * (-γ₁ / √r) = -γ₁ / (√r * √(T : ℝ)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [max_eq_right hγ_nn]; linarith
    · simp only [g, hγ, ↓reduceIte, sub_zero]; positivity
  have ht3 : g T * (1 - 2 * cdf (gaussianReal 0 1)
      (-√(T : ℝ) * g T / √(variance (Y 0) P))) ≤ (√(T : ℝ))⁻¹ * |γ₁| := by
    by_cases hγ : γ₁ < 0
    · simp only [g, hγ, hT0', ↓reduceIte]
      have hcdf_pos := cdf_gaussianReal_pos 0 one_ne_zero
        (-√(T : ℝ) * (-γ₁ / √(T : ℝ)) / √(variance (Y 0) P))
      have hle1 : 1 - 2 * cdf (gaussianReal 0 1)
          (-√(T : ℝ) * (-γ₁ / √(T : ℝ)) / √(variance (Y 0) P)) ≤ 1 := by linarith
      refine (mul_le_mul_of_nonneg_left hle1
        (div_nonneg (by linarith) (Real.sqrt_nonneg _))).trans ?_
      rw [show (-γ₁ / √(T : ℝ)) * 1 = (√(T : ℝ))⁻¹ * (-γ₁) by ring]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · simp only [g, hγ, ↓reduceIte, zero_mul]; positivity
  have ht4 : ∑ k ∈ Finset.Ico a T, ((k + 1 : ℝ) * √(k : ℝ))⁻¹ ≤ (√(T : ℝ))⁻¹ * (r⁻¹ / √r) := by
    have hk_le : ∀ k ∈ Finset.Ico a T, ((k + 1 : ℝ) * √(k : ℝ))⁻¹ ≤
        (r⁻¹ / √r) * ((T : ℝ) * √(T : ℝ))⁻¹ := fun k hk ↦ by
      have hkm := Finset.mem_Ico.mp hk
      have hk_ge_a : r * (T : ℝ) ≤ (k : ℝ) := ha_real.trans (Nat.cast_le.mpr hkm.1)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans ha1 hkm.1)
      have h_mul := mul_le_mul (by linarith : r * (T : ℝ) ≤ k + 1) (Real.sqrt_le_sqrt hk_ge_a)
        (Real.sqrt_nonneg _) (by positivity)
      exact ((inv_le_inv₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hk_pos))
        (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hr_pos hT_pos)))).mpr h_mul).trans_eq
        (by rw [Real.sqrt_mul hr_pos.le, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]; ring)
    have hsum_le : ∑ _ ∈ Finset.Ico a T, (r⁻¹ / √r) * ((T : ℝ) * √(T : ℝ))⁻¹ ≤
        (T : ℝ) * ((r⁻¹ / √r) * ((T : ℝ) * √(T : ℝ))⁻¹) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (by rw [Nat.card_Ico]; omega : (Finset.Ico a T).card ≤ T)) (by positivity)
    refine ((Finset.sum_le_sum hk_le).trans hsum_le).trans_eq ?_
    rw [mul_inv, show (T : ℝ) * (r⁻¹ / √r * ((T : ℝ)⁻¹ * (√(T : ℝ))⁻¹)) =
        ((T : ℝ) * (T : ℝ)⁻¹) * ((√(T : ℝ))⁻¹ * (r⁻¹ / √r)) by ring,
      mul_inv_cancel₀ hT_pos.ne', one_mul]
  have hRHS_B : ((B / α_prob) / √(T : ℝ)) * f T ≤ (√(T : ℝ))⁻¹ * B := by
    change ((B / α_prob) / √(T : ℝ)) * P.real {ω | ∃ t ∈ Finset.Icc a T,
        (B / α_prob) / √(T : ℝ) ≤ -((∑ i ∈ Finset.range t, X i ω) / (t : ℝ) + γ₁ / √(t : ℝ))} ≤
      (√(T : ℝ))⁻¹ * B
    linarith [hLHS, hbound, ht1, ht2, ht3, ht4]
  have h1 : (B / α_prob) * f T ≤ B := (mul_le_mul_iff_right₀
    (inv_pos.mpr (Real.sqrt_pos.mpr hT_pos))).mp (by
      linarith [hRHS_B, show (B / α_prob) / √(T : ℝ) * f T =
        (√(T : ℝ))⁻¹ * ((B / α_prob) * f T) by ring])
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hB_pos).le
  rw [show (B / α_prob) * f T * B⁻¹ = f T / α_prob by field_simp [hB_pos.ne'],
    mul_inv_cancel₀ hB_pos.ne'] at h2
  exact (div_le_one hα_pos).mp h2

end SampleMeanMaximalInequality

end Papers.arxiv_2511_18750
