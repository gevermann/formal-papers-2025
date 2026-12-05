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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz

import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Optimal Sub-Gaussian Variance Proxy

This module formalizes the optimal sub-Gaussian variance proxy `optVarProxy` (`Var_G`), its
scaling, variance domination, subadditivity under independence, `ψ₂`-Orlicz norm equivalence
(`lemma-vopt`), and a counterexample showing that subadditivity fails without independence, from
Appendix D of `arXiv:2511.18750v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.18750».optVarProxy`,
  `Papers.«arxiv-2511.18750».hasSubgaussianMGF_optVarProxy`,
  `Papers.«arxiv-2511.18750».optVarProxy_const_mul`,
  `Papers.«arxiv-2511.18750».variance_le_optVarProxy`,
  `Papers.«arxiv-2511.18750».optVarProxy_sum_le_of_iIndepFun`,
  `Papers.«arxiv-2511.18750».counterexample_lemma_vopt_part3_dependent`,
  `Papers.«arxiv-2511.18750».lemma_vopt_orlicz_equiv`: optimal sub-Gaussian variance proxy,
  scaling/variance/subadditivity/`ψ₂`-Orlicz equivalence properties, and counterexample for
  dependent summands.

## Source correspondence

* `lemma-vopt` (`main.tex:1565-1579`): `optVarProxy`, `hasSubgaussianMGF_optVarProxy`,
  `optVarProxy_const_mul`, `variance_le_optVarProxy`, `optVarProxy_sum_le_of_iIndepFun`,
  `lemma_vopt_orlicz_equiv`.

## Formalization notes

* `lemma-vopt` part 3 (`main.tex:1576`): subadditivity `Var_G(∑ X_i) ≤ ∑ Var_G(X_i)` requires
  independence; `counterexample_lemma_vopt_part3_dependent` exhibits `X_0 = X_1 = id` under
  `gaussianReal 0 1` with `Var_G(X_0 + X_1) = 4 > 1 + 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2511_18750

section OptimalVarianceProxy

variable {Ω : Type*}

/-- Optimal sub-Gaussian variance proxy `Var_G(X)` (`main.tex:1564-1566`,
`arbel2020strict`, `vershynin2018high`): infimum of nonnegative variance parameters `v` such that
`X - E[X]` satisfies `HasSubgaussianMGF · v.toNNReal P`. -/
noncomputable def optVarProxy [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  sInf {v : ℝ | 0 ≤ v ∧ HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) v.toNNReal P}

theorem optVarProxy_def [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    optVarProxy P X =
      sInf {v : ℝ | 0 ≤ v ∧ HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) v.toNNReal P} := by
  rfl

theorem optVarProxy_nonneg [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    0 ≤ optVarProxy P X := Real.sInf_nonneg fun _ hv ↦ hv.1

theorem optVarProxy_le_of_hasSubgaussianMGF [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {c : ℝ≥0} (hX : HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) c P) :
    optVarProxy P X ≤ (c : ℝ) :=
  csInf_le ⟨0, fun _ hv ↦ hv.1⟩ ⟨c.2, by simpa [Real.toNNReal_coe] using hX⟩

theorem optVarProxy_le_of_hasSubgaussianMGF_centered [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c P) :
    optVarProxy P X ≤ (c : ℝ) :=
  optVarProxy_le_of_hasSubgaussianMGF
    (by simpa [HasSubgaussianMGF.integral_eq_zero hX] using hX)

/-- The optimal variance proxy infimum is attained: if `X - E[X]` has some sub-Gaussian variance
proxy, then `X - E[X]` is `(optVarProxy P X).toNNReal`-sub-Gaussian. -/
theorem hasSubgaussianMGF_optVarProxy [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {c₀ : ℝ≥0} (hX₀ : HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) c₀ P) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) (optVarProxy P X).toNNReal P := by
  let Y : Ω → ℝ := fun ω ↦ X ω - ∫ ω', X ω' ∂P
  have hS_ne : {v : ℝ | 0 ≤ v ∧ HasSubgaussianMGF Y v.toNNReal P}.Nonempty :=
    ⟨(c₀ : ℝ), c₀.2, by simpa [Y, Real.toNNReal_coe] using hX₀⟩
  refine ⟨hX₀.integrable_exp_mul, fun t ↦ ?_⟩
  have hle_clo : mgf Y P t ≤ Real.exp (optVarProxy P X * t ^ 2 / 2) :=
    ContinuousWithinAt.closure_le (csInf_mem_closure hS_ne ⟨0, fun _ hv ↦ hv.1⟩)
      continuousWithinAt_const
      (Real.continuous_exp.comp
        ((continuous_id.mul continuous_const).div_const 2)).continuousWithinAt
      fun v hv ↦ by have h := hv.2.mgf_le t; rwa [Real.coe_toNNReal v hv.1] at h
  simpa [Y, Real.coe_toNNReal _ (optVarProxy_nonneg P X)] using hle_clo

/-- **Optimal variance proxy scaling (`lemma-vopt` part 1, `main.tex:1574`)**:
`Var_G(c X) = c^2 Var_G(X)` for any sub-Gaussian `X` and `c : ℝ`. -/
theorem optVarProxy_const_mul [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {c₀ : ℝ≥0}
    (hX₀ : HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) c₀ P) (c : ℝ) :
    optVarProxy P (fun ω ↦ c * X ω) = c ^ 2 * optVarProxy P X := by
  have hint : ∫ ω', c * X ω' ∂P = c * ∫ ω', X ω' ∂P := integral_const_mul c X
  have hshift :
      (fun ω ↦ c * X ω - ∫ ω', c * X ω' ∂P) = fun ω ↦ c * (X ω - ∫ ω', X ω' ∂P) := by
    ext ω; rw [hint]; ring
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine le_antisymm ?_ (optVarProxy_nonneg P _)
    exact (optVarProxy_le_of_hasSubgaussianMGF (by
      simpa only [integral_zero, sub_zero] using (HasSubgaussianMGF.fun_zero :
        HasSubgaussianMGF (fun _ : Ω ↦ (0 : ℝ)) 0 P))).trans_eq (by simp)
  · refine le_antisymm ?_ ?_
    · have hmul := (hasSubgaussianMGF_optVarProxy hX₀).const_mul c; rw [← hshift] at hmul
      exact (optVarProxy_le_of_hasSubgaussianMGF hmul).trans_eq ((NNReal.coe_mul
        ⟨c ^ 2, sq_nonneg c⟩ _).trans
        (congrArg (c ^ 2 * ·) (Real.coe_toNNReal _ (optVarProxy_nonneg P X))))
    · rw [← le_div_iff₀' (sq_pos_of_ne_zero hc), div_eq_inv_mul]
      have hdiv := (hasSubgaussianMGF_optVarProxy (show HasSubgaussianMGF
          (fun ω ↦ c * X ω - ∫ ω', c * X ω' ∂P) (⟨c ^ 2, sq_nonneg c⟩ * c₀) P by
        rw [hshift]; exact hX₀.const_mul c)).const_mul c⁻¹
      rw [show (fun ω ↦ c⁻¹ * (c * X ω - ∫ ω', c * X ω' ∂P)) =
          fun ω ↦ X ω - ∫ ω', X ω' ∂P by ext ω; rw [hint]; field_simp [hc]] at hdiv
      exact (optVarProxy_le_of_hasSubgaussianMGF hdiv).trans_eq ((NNReal.coe_mul
        (⟨c⁻¹ ^ 2, sq_nonneg c⁻¹⟩ : ℝ≥0) _).trans
        (congrArg₂ (· * ·) (inv_pow c 2) (Real.coe_toNNReal _ (optVarProxy_nonneg P _))))

/-- **Variance is bounded by optimal variance proxy (`lemma-vopt` part 2, `main.tex:1575`)**:
`Var(X) ≤ Var_G(X)` for any sub-Gaussian random variable `X`. -/
theorem variance_le_optVarProxy [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {c₀ : ℝ≥0}
    (hX₀ : HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) c₀ P) :
    variance X P ≤ optVarProxy P X := by
  let Y : Ω → ℝ := fun ω ↦ X ω - ∫ ω', X ω' ∂P
  have hY := hasSubgaussianMGF_optVarProxy hX₀
  have hY_mean : ∫ ω, Y ω ∂P = 0 := hY.integral_eq_zero
  have hX_meas : AEMeasurable X P :=
    (show AEStronglyMeasurable X P from by
      simpa [Y] using hX₀.aestronglyMeasurable.add_const (∫ ω', X ω' ∂P)).aemeasurable
  rw [variance_eq_integral hX_meas]
  let v : ℝ := optVarProxy P X
  have hexp_eq : integrableExpSet Y P = Set.univ := hY.integrableExpSet_eq_univ
  have hcgf_d2 : iteratedDeriv 2 (cgf Y P) 0 = ∫ ω, Y ω ^ 2 ∂P := by
    rw [iteratedDeriv_two_cgf (by simp [hexp_eq]), deriv_cgf_zero (by simp [hexp_eq]),
      hY_mean, zero_div, sq, mul_zero, sub_zero]
    simp
  have hcont2 : ContinuousAt (iteratedDeriv 2 (cgf Y P)) 0 := by
    rw [show iteratedDeriv 2 (cgf Y P) = deriv (deriv (cgf Y P)) from
      funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (analyticAt_cgf (by simp [hexp_eq])).deriv.deriv.continuousAt
  by_contra! hgt
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont2
    ((∫ ω, Y ω ^ 2 ∂P - v) / 2) (by linarith)
  obtain ⟨u, hu_mem, hu_eq⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul (half_pos hδ_pos)
    hY_mean (by simp [hexp_eq] : Set.Icc 0 (δ / 2) ⊆ interior (integrableExpSet Y P))
  have hval := hδ_lt (show dist u 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_mem.1]
    exact hu_mem.2.trans (half_lt_self hδ_pos))
  rw [Real.dist_eq, hcgf_d2] at hval
  have hvu : v < iteratedDeriv 2 (cgf Y P) u := by
    have : (∫ ω, Y ω ^ 2 ∂P + v) / 2 < iteratedDeriv 2 (cgf Y P) u := by
      linarith [abs_lt.mp hval]
    change v < _ at hgt ⊢; linarith
  exact absurd (show cgf Y P (δ / 2) ≤ v * (δ / 2) ^ 2 / 2 by
    have h := hY.cgf_le (δ / 2); rwa [Real.coe_toNNReal v (optVarProxy_nonneg P X)] at h)
    (not_le_of_gt (by
      rw [hu_eq]; nlinarith [show (0 : ℝ) < (δ / 2) ^ 2 / 2 by positivity]))

/-- **Subadditivity of optimal variance proxy for independent sums (`lemma-vopt` part 3,
`main.tex:1576`, with required independence assumption)**: for mutually independent sub-Gaussian
variables, `Var_G(∑_{i ∈ s} X_i) ≤ ∑_{i ∈ s} Var_G(X_i)`. -/
theorem optVarProxy_sum_le_of_iIndepFun [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    {s : Finset ι} {c₀ : ι → ℝ≥0}
    (h_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - ∫ ω', X i ω' ∂P) (c₀ i) P) :
    optVarProxy P (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, optVarProxy P (X i) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
  have hsum_subG := HasSubgaussianMGF.sum_of_iIndepFun
    (h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂P) fun _ ↦ measurable_id.sub_const _)
    (s := s) fun i hi ↦ hasSubgaussianMGF_optVarProxy (h_subG i hi)
  have hsum_int : ∫ ω', (∑ i ∈ s, X i ω') ∂P = ∑ i ∈ s, ∫ ω', X i ω' ∂P :=
    integral_finsetSum s fun i hi ↦ by
      have hadd : Integrable (fun ω ↦ (X i ω - ∫ ω', X i ω' ∂P) + ∫ ω', X i ω' ∂P) P :=
        (h_subG i hi).integrable.add (integrable_const (∫ ω', X i ω' ∂P))
      simpa only [sub_add_cancel] using hadd
  have hsub_fin :
      HasSubgaussianMGF (fun ω ↦ (∑ i ∈ s, X i ω) - ∫ ω', (∑ i ∈ s, X i ω') ∂P)
        (∑ i ∈ s, (optVarProxy P (X i)).toNNReal) P := by
    rw [show (fun ω ↦ (∑ i ∈ s, X i ω) - ∫ ω', (∑ i ∈ s, X i ω') ∂P) =
        fun ω ↦ ∑ i ∈ s, Y i ω by ext ω; rw [hsum_int, ← Finset.sum_sub_distrib]]
    exact hsum_subG
  refine (optVarProxy_le_of_hasSubgaussianMGF hsub_fin).trans_eq ?_; simp only [NNReal.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Real.coe_toNNReal _ (optVarProxy_nonneg P (X i))

/-- **Source erratum counterexample (`lemma-vopt` part 3, `main.tex:1576`)**:
without independence of the summands, subadditivity `Var_G(X₀ + X₁) ≤ Var_G(X₀) + Var_G(X₁)`
fails. For standard normal `P = gaussianReal 0 1` and `X₀ = X₁ = id`, both are centered
`1`-sub-Gaussian with `Var_G(X₀) = Var_G(X₁) = 1`, yet `Var_G(X₀ + X₁) = 4 > 1 + 1`. -/
theorem counterexample_lemma_vopt_part3_dependent :
    let P : Measure ℝ := gaussianReal 0 1
    let X₀ : ℝ → ℝ := id
    let X₁ : ℝ → ℝ := id
    HasSubgaussianMGF X₀ 1 P ∧ HasSubgaussianMGF X₁ 1 P ∧
      ∫ x, X₀ x ∂P = 0 ∧ ∫ x, X₁ x ∂P = 0 ∧
      optVarProxy P X₀ = 1 ∧ optVarProxy P X₁ = 1 ∧
      optVarProxy P (fun x ↦ X₀ x + X₁ x) = 4 ∧
      optVarProxy P X₀ + optVarProxy P X₁ < optVarProxy P (fun x ↦ X₀ x + X₁ x) := by
  intro P X₀ X₁
  have hmean : ∫ x, (id x : ℝ) ∂P = 0 := integral_id_gaussianReal
  have hsub : HasSubgaussianMGF id 1 P :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have hsub0 : HasSubgaussianMGF (fun x ↦ id x - ∫ y, id y ∂P) (1 : ℝ≥0) P := by
    rw [show (fun x : ℝ ↦ id x - ∫ y, id y ∂P) = id by
      ext x; simp only [id_eq, sub_eq_self]; exact hmean]; exact hsub
  have hopt1 : optVarProxy P id = 1 := le_antisymm
    (by simpa using optVarProxy_le_of_hasSubgaussianMGF hsub0)
    (by simpa [show variance id P = 1 by simp [P, variance_id_gaussianReal]] using
      variance_le_optVarProxy hsub0)
  have hadd : optVarProxy P (fun x ↦ id x + id x) = 4 := by
    rw [show (fun x : ℝ ↦ id x + id x) = fun x ↦ (2 : ℝ) * id x by ext x; ring,
      optVarProxy_const_mul hsub0 2, hopt1]; norm_num
  exact ⟨hsub, hsub, hmean, hmean, hopt1, hopt1, hadd, by rw [hopt1, hadd]; norm_num⟩

private lemma real_exp_le_one_add_add_sq_mul_exp_sq (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp (u ^ 2) := by
  rcases le_total u 0 with hu | hu
  · have := Real.exp_le_one_add_add_sq_div_two_of_nonpos hu
    nlinarith [sq_nonneg u, Real.one_le_exp (sq_nonneg u)]
  · rcases le_total u 1 with hu1 | hu1
    · have h1 : Real.exp u ≤ 1 + u + u ^ 2 := by
        linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hu]))).2]
      nlinarith [sq_nonneg u, Real.one_le_exp (sq_nonneg u)]
    · have := (Real.exp_le_exp.mpr (by nlinarith : u ≤ u ^ 2)).trans
        (le_mul_of_one_le_left (Real.exp_nonneg _) (by nlinarith : 1 ≤ u ^ 2))
      linarith

private lemma real_mul_exp_half_le_two_mul_exp_sub_one {s : ℝ} (hs : 0 ≤ s) :
    s * Real.exp (s / 2) ≤ 2 * (Real.exp s - 1) := by
  have h1 : 1 + s / 2 ≤ Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
  rw [show Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) by rw [← Real.exp_add]; ring_nf]
  nlinarith [mul_nonneg (show 0 ≤ Real.exp (s / 2) - (1 + s / 2) by linarith)
    (show 0 ≤ Real.exp (s / 2) - 1 by linarith)]

private lemma tail_bound_of_hasSubgaussianMGF [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {v : ℝ} (hv_pos : 0 < v)
    (hX : HasSubgaussianMGF X v.toNNReal P) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t ≤ ‖X ω‖} ≤ ENNReal.ofReal (2 * Real.exp (-((t / √(2 * v)) ^ 2))) := by
  have hpos_tail := hX.measure_ge_le ht; have hneg_tail := hX.neg.measure_ge_le ht
  rw [Real.coe_toNNReal _ hv_pos.le] at hpos_tail hneg_tail
  have hunion : {ω | t ≤ ‖X ω‖} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, le_abs] at hω
    rcases hω with h | h <;> [exact Or.inl h; exact Or.inr (by simpa using h)]
  have hrb : P.real {ω | t ≤ ‖X ω‖} ≤ 2 * Real.exp (-((t / √(2 * v)) ^ 2)) := by
    refine ((measureReal_mono hunion).trans (measureReal_union_le _ _)).trans ?_
    refine (add_le_add hpos_tail hneg_tail).trans_eq ?_
    rw [div_pow, Real.sq_sqrt (by positivity), ← neg_div]; ring
  exact (ofReal_measureReal (μ := P)).symm.trans_le (ENNReal.ofReal_le_ofReal hrb)

/-- **Optimal variance proxy vs. `ψ₂`-Orlicz norm equivalence (`lemma-vopt` part 4,
`main.tex:1577`, Vershynin 2018 Proposition 2.5.2)**: there exist universal constants `c₁, c₂ > 0`
such that for every probability space and every centered sub-Gaussian `X`,
`c₁ * orliczPsiNorm 2 X P ≤ √(optVarProxy P X) ≤ c₂ * orliczPsiNorm 2 X P`. -/
theorem lemma_vopt_orlicz_equiv :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → ℝ) (_hmean : ∫ ω, X ω ∂P = 0) {c₀ : ℝ≥0}
        (_hX : HasSubgaussianMGF X c₀ P),
        c₁ * orliczPsiNorm 2 X P ≤ √(optVarProxy P X) ∧
          √(optVarProxy P X) ≤ c₂ * orliczPsiNorm 2 X P := by
  refine ⟨1 / √6, 2, by positivity, by norm_num, fun Ω mΩ P hP X hmean c₀ hX ↦ ?_⟩
  have hopt' : HasSubgaussianMGF X (optVarProxy P X).toNNReal P := by
    simpa [hmean] using hasSubgaussianMGF_optVarProxy (by simpa [hmean] using hX :
      HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) c₀ P)
  have hv_nn : 0 ≤ optVarProxy P X := optVarProxy_nonneg P X
  constructor
  · by_cases hv0 : optVarProxy P X = 0
    · have hae : X =ᵐ[P] 0 :=
        (by simpa [hv0] using hopt' :
          HasSubgaussianMGF X 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
      have hle : orliczPsiNorm 2 X P ≤ orliczPsiNorm 2 (0 : Ω → ℝ) P :=
        orliczPsiNorm_mono_ae (by norm_num)
          (hae.mono fun ω hω ↦ by simp [hω]) (by simp)
      have hge := orliczPsiNorm_nonneg 2 X P
      simp only [orliczPsiNorm_zero (by norm_num : (0 : ℝ) < 2)] at hle
      rw [hv0, Real.sqrt_zero, show orliczPsiNorm 2 X P = 0 by linarith, mul_zero]
    · have hv_pos : 0 < optVarProxy P X := lt_of_le_of_ne hv_nn (Ne.symm hv0)
      have horlicz := orliczPsiNorm_two_le_of_tail hX.aestronglyMeasurable (by norm_num)
        (Real.sqrt_pos.mpr (by positivity)) fun _ ht ↦
          tail_bound_of_hasSubgaussianMGF hv_pos hopt' ht
      rw [show √(1 + 2 : ℝ) * √(2 * optVarProxy P X) = √6 * √(optVarProxy P X) by
        rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
        congr 1; ring] at horlicz
      rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6))]; linarith
  · have h_fin_orlicz :
        ∃ c > 0, ∫⁻ ω, ENNReal.ofReal (Real.exp ((‖X ω‖ / c) ^ 2) - 1) ∂P ≤ 1 := by
      by_cases hv0 : optVarProxy P X = 0
      · have hae : X =ᵐ[P] 0 :=
          (by simpa [hv0] using hopt' :
            HasSubgaussianMGF X 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
        refine ⟨1, one_pos, ?_⟩
        calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((‖X ω‖ / 1) ^ 2) - 1) ∂P
            = ∫⁻ ω, 0 ∂P := lintegral_congr_ae (hae.mono fun ω hω ↦ by simp [hω])
          _ = 0 := lintegral_zero
          _ ≤ 1 := zero_le_one
      · have hv_pos : 0 < optVarProxy P X := lt_of_le_of_ne hv_nn (Ne.symm hv0)
        refine ⟨√(6 * optVarProxy P X), Real.sqrt_pos.mpr (by positivity), ?_⟩
        have helux := eLuxemburgNorm_expPowerYoung_two_le_of_tail hX.aestronglyMeasurable
          (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr (by positivity)) fun _ ht ↦
            tail_bound_of_hasSubgaussianMGF hv_pos hopt' ht
        rw [show √(1 + 2 : ℝ) * √(2 * optVarProxy P X) = √(6 * optVarProxy P X) by
          rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring,
          show ENNReal.ofReal √(6 * optVarProxy P X) =
            ((Real.toNNReal √(6 * optVarProxy P X) : ℝ≥0) : ℝ≥0∞) from by
            rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _)],
          MeasureTheory.eLuxemburgNorm_le_coe_iff
            (isYoungFunction_expPowerYoung (by norm_num)) hX.aestronglyMeasurable
            (Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr (by positivity)))] at helux
        refine helux.trans_eq' (lintegral_congr fun ω ↦ ?_)
        simp only [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm,
          Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.rpow_two]
    have h_le_c : ∀ c : ℝ, 0 < c →
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((‖X ω‖ / c) ^ 2) - 1) ∂P ≤ 1 →
        √(optVarProxy P X) ≤ 2 * c := fun c hc hlint ↦ by
      have hexp_int : Integrable (fun ω ↦ Real.exp ((X ω / c) ^ 2) - 1) P := by
        refine (lintegral_ofReal_ne_top_iff_integrable
          (((Real.continuous_exp.comp
            ((continuous_id.div_const c).pow 2)).sub
              continuous_const).aestronglyMeasurable.comp_aemeasurable hX.aemeasurable)
          (ae_of_all P fun ω ↦ sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _)))).mp ?_
        exact ((lintegral_mono fun ω ↦ by
          simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply, id_eq, Real.norm_eq_abs,
            div_pow, sq_abs]
          exact le_rfl).trans_lt (hlint.trans_lt ENNReal.one_lt_top)).ne
      have hexp_int' : Integrable (fun ω ↦ Real.exp ((X ω / c) ^ 2)) P :=
        (hexp_int.add (integrable_const (1 : ℝ))).congr (ae_of_all P fun ω ↦ by
          change (Real.exp ((X ω / c) ^ 2) - 1) + 1 = Real.exp ((X ω / c) ^ 2); ring)
      have h_int_sub : ∫ ω, (Real.exp ((X ω / c) ^ 2) - 1) ∂P ≤ 1 := by
        let fnn : Ω → ℝ≥0 := fun ω ↦ Real.toNNReal (Real.exp ((X ω / c) ^ 2) - 1)
        have hnn_eq : ∀ ω, (fnn ω : ℝ) = Real.exp ((X ω / c) ^ 2) - 1 := fun ω ↦
          Real.coe_toNNReal _ (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _)))
        simpa only [hnn_eq, NNReal.coe_one] using
          MeasureTheory.integral_coe_le_of_lintegral_coe_le (f := fnn) (μ := P)
            (hlint.trans_eq' (lintegral_congr fun ω ↦ by
              rw [← ENNReal.ofReal_coe_nnreal, hnn_eq ω]
              simp [Real.norm_eq_abs, div_pow, sq_abs]))
      have h_int_exp_sq : ∫ ω, Real.exp ((X ω / c) ^ 2) ∂P ≤ 2 := by
        rw [integral_sub hexp_int' (integrable_const 1), integral_const, smul_eq_mul,
          probReal_univ, one_mul] at h_int_sub; linarith
      have hsubG_c : HasSubgaussianMGF X (4 * c ^ 2).toNNReal P := by
        refine ⟨hX.integrable_exp_mul, fun t ↦ ?_⟩; rw [Real.coe_toNNReal _ (by positivity)]
        by_cases ht : |t * c| ≤ 1 / √2
        · have ht_sq : (t * c) ^ 2 ≤ 1 / 2 := by
            have h1 : |t * c| ^ 2 ≤ (1 / √2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
            rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h1
          have hpt : ∀ ω, Real.exp (t * X ω) ≤
              1 + t * X ω + 2 * (t * c) ^ 2 * (Real.exp ((X ω / c) ^ 2) - 1) := fun ω ↦ by
            have := real_exp_le_one_add_add_sq_mul_exp_sq (t * X ω)
            have h2 : (t * X ω) ^ 2 = (t * c) ^ 2 * (X ω / c) ^ 2 := by field_simp [hc.ne']
            have h4 : (t * X ω) ^ 2 * Real.exp ((t * X ω) ^ 2) ≤
                (t * c) ^ 2 * ((X ω / c) ^ 2 * Real.exp ((X ω / c) ^ 2 / 2)) := by
              rw [h2, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (X ω / c)])) (sq_nonneg _))
                (sq_nonneg _)
            have := mul_le_mul_of_nonneg_left
              (real_mul_exp_half_le_two_mul_exp_sub_one (sq_nonneg (X ω / c)))
              (sq_nonneg (t * c))
            linarith
          have ha : Integrable (fun ω ↦ 1 + t * X ω) P :=
            (integrable_const (1 : ℝ)).add (hX.integrable.const_mul t)
          have h_int_ub : ∫ ω, Real.exp (t * X ω) ∂P ≤
              ∫ ω, (1 + t * X ω + 2 * (t * c) ^ 2 * (Real.exp ((X ω / c) ^ 2) - 1)) ∂P :=
            integral_mono (hX.integrable_exp_mul t)
              (ha.add (hexp_int.const_mul (2 * (t * c) ^ 2))) hpt
          rw [integral_add ha (hexp_int.const_mul _), integral_add (integrable_const 1)
            (hX.integrable.const_mul t), integral_const, smul_eq_mul, probReal_univ, one_mul,
            integral_const_mul, integral_const_mul, hmean, mul_zero, add_zero] at h_int_ub
          have h_ub2 : 1 + 2 * (t * c) ^ 2 * ∫ ω, (Real.exp ((X ω / c) ^ 2) - 1) ∂P ≤
              1 + (4 * c ^ 2) * t ^ 2 / 2 := by
            have := mul_le_mul_of_nonneg_left h_int_sub (by positivity : 0 ≤ 2 * (t * c) ^ 2)
            linarith [show 1 + (4 * c ^ 2) * t ^ 2 / 2 = 1 + 2 * (t * c) ^ 2 * 1 by ring]
          exact (h_int_ub.trans h_ub2).trans (by
            linarith [Real.add_one_le_exp ((4 * c ^ 2) * t ^ 2 / 2)])
        · have ht_sq : 1 / 2 < (t * c) ^ 2 := by
            have h1 : (1 / √2) ^ 2 < |t * c| ^ 2 :=
              pow_lt_pow_left₀ (lt_of_not_ge ht) (by positivity) (by norm_num)
            rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h1
          have hpt : ∀ ω, Real.exp (t * X ω) ≤
              Real.exp ((t * c) ^ 2 / 4) * Real.exp ((X ω / c) ^ 2) := fun ω ↦ by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have := sq_nonneg (t * c / 2 - X ω / c)
            have hid : t * X ω = (t * c) * (X ω / c) := by field_simp [hc.ne']
            linarith
          have hmgf_le : mgf X P t ≤ 2 * Real.exp ((t * c) ^ 2 / 4) := by
            refine ((integral_mono (hX.integrable_exp_mul t)
              (hexp_int'.const_mul _) hpt).trans_eq (integral_const_mul _ _)).trans ?_
            rw [mul_comm (2 : ℝ)]
            exact mul_le_mul_of_nonneg_left h_int_exp_sq (Real.exp_nonneg _)
          refine hmgf_le.trans ((mul_le_mul_of_nonneg_right (by
            linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 8 by norm_num)] :
            (2 : ℝ) ≤ Real.exp (7 / 8 : ℝ)) (Real.exp_nonneg _)).trans ?_)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by
            linarith [show (4 * c ^ 2) * t ^ 2 / 2 = 2 * (t * c) ^ 2 by ring])
      exact (Real.sqrt_le_sqrt (by
        simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * c ^ 2)] using
          optVarProxy_le_of_hasSubgaussianMGF_centered hsubG_c)).trans_eq
        ((congrArg Real.sqrt (by ring : 4 * c ^ 2 = (2 * c) ^ 2)).trans
          (Real.sqrt_sq (by positivity)))
    rw [orliczPsiNorm_eq_sInf]; rcases h_fin_orlicz with ⟨c₀', hc₀', hlint₀'⟩
    rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    refine le_csInf ⟨c₀', hc₀', by simpa [Real.rpow_two] using hlint₀'⟩ fun c hc ↦
      (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr
        (h_le_c c hc.1 (by simpa [Real.rpow_two] using hc.2))

end OptimalVarianceProxy

end Papers.arxiv_2511_18750
