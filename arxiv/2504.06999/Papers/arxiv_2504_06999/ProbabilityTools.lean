module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Extremal Planar
   Matchings of Inhomogenous Random Bipartite Graphs", arXiv:2504.06999v1,
   https://arxiv.org/abs/2504.06999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06999.Defs
public import PaperLib.Probability.Distributions.UniformSphere
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Martingale.BurkholderDavisGundy
import PaperLib.Probability.Martingale.SteinDualDoob
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Moments.Variance

/-!
# Probabilistic Concentration, Variance, and Uniqueness Tools

This module develops the probabilistic inequalities and almost-sure uniqueness lemmas used
across Sections 2 and 3 of Ganesan (`arXiv:2504.06999v1`), built directly on `Mathlib`, `TauCeti`,
and `PaperLib`.

## Main declarations

* `Papers.arxiv_2504_06999.measurePreserving_update_eval_swap`: coordinate-update involution
  preserving `(Measure.pi μ).prod (μ j)`.
* `Papers.arxiv_2504_06999.variance_le_half_sum_efronStein`,
  `Papers.arxiv_2504_06999.variance_le_two_sum_efronStein_bound_ae`,
  `Papers.arxiv_2504_06999.variance_le_two_sum_efronStein_bound`,
  `Papers.arxiv_2504_06999.iIndepFun_variance_le_two_sum_efronStein_bound_on`,
  `Papers.arxiv_2504_06999.iIndepFun_variance_le_two_sum_efronStein_bound`: symmetric-copy
  Efron--Stein variance bounds (Eqs. (2.3), (2.6), (2.8), (3.17), (3.18), (3.20)).
* `Papers.arxiv_2504_06999.iIndepFun_bernoulli_chernoff_twoSided`,
  `Papers.arxiv_2504_06999.iIndepFun_sum_ge_exp_chernoff`: two-sided Alon--Spencer Corollary
  A.1.14 multiplicative Chernoff bound (Eq. (2.5)) and Poissonian upper-tail
  Chernoff bound (Eq. (3.15)).
* `Papers.arxiv_2504_06999.chatterjeeDeyConst`,
  `Papers.arxiv_2504_06999.chatterjeeDey_fourth_moment_bound`,
  `Papers.arxiv_2504_06999.exists_chatterjeeDey_fourth_moment_bound`,
  `Papers.arxiv_2504_06999.iIndepFun_chatterjeeDey_fourth_moment_bound`: Chatterjee--Dey
  fourth-moment inequality (Eq. (3.32)), proved via Burkholder--Davis--Gundy and
  Stein's dual Doob inequality.
* `Papers.arxiv_2504_06999.measure_finset_sum_eq_zero_of_hasContinuousCDF`,
  `Papers.arxiv_2504_06999.ae_card_pivotalEdges_eq_of_hasContinuousCDF`: almost-sure uniqueness
  of minimum-weight planar matchings and coincidence of `pivotalEdges` with `optPlanarMatching`
  under `ProbabilityTheory.HasContinuousCDF`, together with quantile and `MemLp` helpers.

## Source correspondence

* Section 2, Eqs. (2.3), (2.5), (2.6), and (2.8) in `arXiv:2504.06999v1`.
* Section 3, Eqs. (3.2), (3.15), (3.17), (3.18), and (3.32) in `arXiv:2504.06999v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06999

private lemma integrable_of_bounded_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ :=
  integrable_of_bounded_abs hf fun x ↦ by rw [abs_of_nonneg (hf01 x).1]; exact (hf01 x).2

/-! ### 1. Symmetric-Copy Efron--Stein Variance Inequalities -/

section EfronStein

/-- Swapping a single coordinate `x j` of a product configuration `x` with an independent copy `y`
via `(x, y) ↦ (Function.update x j y, x j)` preserves `(Measure.pi μ).prod (μ j)`. -/
theorem measurePreserving_update_eval_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) :
    MeasurePreserving (fun p : (∀ i, α i) × α j ↦ (Function.update p.1 j p.2, p.1 j))
      ((Measure.pi μ).prod (μ j)) ((Measure.pi μ).prod (μ j)) := by
  let φ : (∀ i, α i) × α j → (∀ i, α i) × α j :=
    fun p ↦ (Function.update p.1 j p.2, p.1 j)
  have hφ_meas : Measurable φ :=
    measurable_update'.prodMk ((measurable_pi_apply j).comp measurable_fst)
  refine ⟨hφ_meas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hφ_meas (hs.prod ht)]
  let ν₁ : Measure (∀ i, α i) :=
    (((Measure.pi μ).prod (μ j)).restrict (φ ⁻¹' (Set.univ ×ˢ t))).map
      (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2)
  let ν₂ : Measure (∀ i, α i) :=
    (((Measure.pi μ).prod (μ j)).restrict (Set.univ ×ˢ t)).map Prod.fst
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_pi fun u hu ↦ ?_
    have hpre₁ : (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2) ⁻¹' (Set.univ.pi u) ∩
        (φ ⁻¹' (Set.univ ×ˢ t)) = (Set.univ.pi (Function.update u j t)) ×ˢ (u j) := by
      ext ⟨x, y⟩
      simp only [φ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_prod, true_and]
      constructor
      · rintro ⟨hu', hxt⟩
        refine ⟨fun i ↦ ?_, by simpa using hu' j⟩
        by_cases hij : i = j
        · subst hij; simpa using hxt
        · simpa [Function.update_of_ne hij] using hu' i
      · rintro ⟨hx, hy⟩
        refine ⟨fun i ↦ ?_, by simpa using hx j⟩
        by_cases hij : i = j
        · subst hij; simpa using hy
        · simpa [Function.update_of_ne hij] using hx i
    have hpre₂ : Prod.fst ⁻¹' (Set.univ.pi u) ∩ (Set.univ ×ˢ t) = (Set.univ.pi u) ×ˢ t := by
      ext ⟨x, y⟩; simp
    rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hu),
      Measure.map_apply measurable_fst (MeasurableSet.univ_pi hu),
      Measure.restrict_apply (measurable_update' (MeasurableSet.univ_pi hu)),
      Measure.restrict_apply (measurable_fst (MeasurableSet.univ_pi hu)),
      hpre₁, hpre₂, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (Function.update u j t i))
        (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (u i)) (Finset.mem_univ j)]
    have hprod : ∏ i ∈ Finset.univ.erase j, μ i (Function.update u j t i) =
        ∏ i ∈ Finset.univ.erase j, μ i (u i) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [Function.update_self, hprod]
    ring
  have heval := congrArg (fun m : Measure (∀ i, α i) ↦ m s) hν_eq
  dsimp only [ν₁, ν₂] at heval
  rw [Measure.map_apply measurable_update' hs, Measure.map_apply measurable_fst hs,
    Measure.restrict_apply (measurable_update' hs),
    Measure.restrict_apply (measurable_fst hs)] at heval
  have h1 : (fun p : (∀ i, α i) × α j ↦ Function.update p.1 j p.2) ⁻¹' s ∩
      (φ ⁻¹' (Set.univ ×ˢ t)) = φ ⁻¹' (s ×ˢ t) := by ext ⟨x, y⟩; simp [φ]
  have h2 : Prod.fst ⁻¹' s ∩ (Set.univ ×ˢ t) = s ×ˢ t := by ext ⟨x, y⟩; simp
  rw [h1, h2] at heval
  simpa [Measure.prod_prod] using heval

/-- Symmetric-copy Efron--Stein variance inequality on `Measure.pi μ`:
`Var[f; Measure.pi μ] ≤ (1 / 2) ∑ j, ∫ x, ∫ y, (f x - f (Function.update x j y)) ^ 2`. -/
theorem variance_le_half_sum_efronStein {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤
      (1 / 2 : ℝ) * ∑ j : ι,
        ∫ x, ∫ y, (f x - f (Function.update x j y)) ^ 2 ∂(μ j) ∂(Measure.pi μ) := by
  have hefron := TauCeti.Probability.efronStein μ hf hL
  have hterm : ∀ j : ι,
      ∫⁻ x, evariance (fun y ↦ f (Function.update x j y)) (μ j) ∂(Measure.pi μ) =
        ENNReal.ofReal ((1 / 2 : ℝ) *
          ∫ x, ∫ y, (f x - f (Function.update x j y)) ^ 2 ∂(μ j) ∂(Measure.pi μ)) := by
    intro j
    have hsq_int : Integrable
        (fun p : (∀ i, α i) × α j ↦ (f p.1 - f (Function.update p.1 j p.2)) ^ 2)
        ((Measure.pi μ).prod (μ j)) :=
      ((hL.comp_measurePreserving measurePreserving_fst).sub
        (hL.comp_measurePreserving (TauCeti.measurePreserving_update_prod_pi μ j))).integrable_sq
    let F : (∀ i, α i) → ℝ := fun x ↦ ∫ y, (f x - f (Function.update x j y)) ^ 2 ∂(μ j)
    have hF_int : Integrable F (Measure.pi μ) := hsq_int.integral_prod_left
    have hF_outer_int : Integrable (fun x ↦ ∫ y, F (Function.update x j y) ∂(μ j))
        (Measure.pi μ) :=
      ((TauCeti.measurePreserving_update_prod_pi μ j).integrable_comp_of_integrable
        hF_int).integral_prod_left
    have hae_var : (fun x ↦ evariance (fun y ↦ f (Function.update x j y)) (μ j)) =ᵐ[Measure.pi μ]
        fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ y, F (Function.update x j y) ∂(μ j)) := by
      filter_upwards [TauCeti.ae_memLp_pi_update μ j hL] with x hx
      let g : α j → ℝ := fun y ↦ f (Function.update x j y)
      have hprod : ∫ p : α j × α j, (g p.1 - g p.2) ^ 2 ∂((μ j).prod (μ j)) =
          2 * (∫ y, g y ^ 2 ∂(μ j) - (∫ y, g y ∂(μ j)) ^ 2) := by
        simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, Real.norm_eq_abs,
          sq_abs] using TauCeti.integral_norm_sub_sq_prod (μ := μ j) hx
      have hprod_iter : ∫ p : α j × α j, (g p.1 - g p.2) ^ 2 ∂((μ j).prod (μ j)) =
          ∫ y₁, ∫ y₂, (g y₁ - g y₂) ^ 2 ∂(μ j) ∂(μ j) := by
        refine integral_prod (fun p : α j × α j ↦ (g p.1 - g p.2) ^ 2) ?_
        simpa only [Real.norm_eq_abs, sq_abs] using hx.integrable_norm_sub_sq_prod
      have hF_sum : ∫ y₁, F (Function.update x j y₁) ∂(μ j) =
          ∫ y₁, ∫ y₂, (g y₁ - g y₂) ^ 2 ∂(μ j) ∂(μ j) :=
        integral_congr_ae (.of_forall fun y₁ ↦ by simp [F, g, Function.update_idem])
      have hvar_half : Var[g; μ j] = (1 / 2 : ℝ) * ∫ y₁, F (Function.update x j y₁) ∂(μ j) := by
        rw [hF_sum, ← hprod_iter, hprod, ProbabilityTheory.variance_eq_sub hx]
        simp only [Pi.pow_apply]; ring
      rw [← ProbabilityTheory.ofReal_variance hx, hvar_half]
    rw [lintegral_congr_ae hae_var,
      ← ofReal_integral_eq_lintegral_ofReal (hF_outer_int.const_mul (1 / 2 : ℝ))
        (.of_forall fun x ↦ mul_nonneg (by positivity)
          (integral_nonneg fun y ↦ integral_nonneg fun y' ↦ sq_nonneg _)),
      integral_const_mul, TauCeti.integral_integral_update_pi μ j hF_int]
  have hsum : ∑ j : ι, ∫⁻ x, evariance (fun y ↦ f (Function.update x j y)) (μ j) ∂(Measure.pi μ) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ j : ι,
        ∫ x, ∫ y, (f x - f (Function.update x j y)) ^ 2 ∂(μ j) ∂(Measure.pi μ)) := by
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (by positivity)
        (integral_nonneg fun x ↦ integral_nonneg fun y ↦ sq_nonneg _)), Finset.mul_sum]
  rw [← ProbabilityTheory.ofReal_variance hL, hsum] at hefron
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun x ↦
      integral_nonneg fun y ↦ sq_nonneg _))).mp hefron

/-- General symmetric-copy Efron--Stein upper bound on `Measure.pi μ` under a.e.
coordinate-difference bounds. -/
theorem variance_le_two_sum_efronStein_bound_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ))
    {h : ∀ j : ι, α j → ℝ} (hh2 : ∀ j, MemLp (h j) 2 (μ j))
    {g : ι → (∀ i, α i) → ℝ} (hgm : ∀ j, Measurable (g j))
    (hg01 : ∀ j x, 0 ≤ g j x ∧ g j x ≤ 1)
    (hdiff : ∀ j, ∀ᵐ p ∂((Measure.pi μ).prod (μ j)),
      |f p.1 - f (Function.update p.1 j p.2)| ≤
        h j (p.1 j) * g j (Function.update p.1 j p.2) + h j p.2 * g j p.1) :
    Var[f; Measure.pi μ] ≤
      2 * ∑ j : ι, (∫ v, h j v ^ 2 ∂(μ j)) * (∫ x, g j x ∂(Measure.pi μ)) := by
  refine (variance_le_half_sum_efronStein μ hf hL).trans ?_
  have hterm : ∀ j : ι,
      ∫ x, ∫ y, (f x - f (Function.update x j y)) ^ 2 ∂(μ j) ∂(Measure.pi μ) ≤
        4 * (∫ v, h j v ^ 2 ∂(μ j)) * (∫ x, g j x ∂(Measure.pi μ)) := by
    intro j
    let ρ : Measure ((∀ i, α i) × α j) := (Measure.pi μ).prod (μ j)
    let φ : (∀ i, α i) × α j → (∀ i, α i) × α j :=
      fun p ↦ (Function.update p.1 j p.2, p.1 j)
    have hLHS_int : Integrable
        (fun p : (∀ i, α i) × α j ↦ (f p.1 - f (Function.update p.1 j p.2)) ^ 2) ρ :=
      ((hL.comp_measurePreserving measurePreserving_fst).sub
        (hL.comp_measurePreserving (TauCeti.measurePreserving_update_prod_pi μ j))).integrable_sq
    have hg_int : Integrable (g j) (Measure.pi μ) := integrable_of_mem_Icc (hgm j) (hg01 j)
    have hterm2_int : Integrable (fun p : (∀ i, α i) × α j ↦ g j p.1 * h j p.2 ^ 2) ρ :=
      hg_int.mul_prod (hh2 j).integrable_sq
    have hswap : MeasurePreserving φ ρ ρ := measurePreserving_update_eval_swap μ j
    have hterm1_int : Integrable
        (fun p : (∀ i, α i) × α j ↦ g j (Function.update p.1 j p.2) * h j (p.1 j) ^ 2) ρ :=
      hswap.integrable_comp_of_integrable hterm2_int
    have hterm2_eq : ∫ p, g j p.1 * h j p.2 ^ 2 ∂ρ =
        (∫ v, h j v ^ 2 ∂(μ j)) * (∫ x, g j x ∂(Measure.pi μ)) := by
      dsimp only [ρ]
      rw [integral_prod _ hterm2_int]
      simp_rw [integral_const_mul]
      rw [integral_mul_const, mul_comm]
    have hterm1_eq : ∫ p, g j (Function.update p.1 j p.2) * h j (p.1 j) ^ 2 ∂ρ =
        (∫ v, h j v ^ 2 ∂(μ j)) * (∫ x, g j x ∂(Measure.pi μ)) := by
      have hasm : AEStronglyMeasurable
          (fun q : (∀ i, α i) × α j ↦ g j q.1 * h j q.2 ^ 2) (ρ.map φ) :=
        hswap.map_eq.symm ▸ hterm2_int.aestronglyMeasurable
      rw [← integral_map hswap.measurable.aemeasurable hasm, hswap.map_eq]
      exact hterm2_eq
    have hae_le : (fun p : (∀ i, α i) × α j ↦ (f p.1 - f (Function.update p.1 j p.2)) ^ 2) ≤ᵐ[ρ]
        fun p ↦ 2 * (g j (Function.update p.1 j p.2) * h j (p.1 j) ^ 2) +
          2 * (g j p.1 * h j p.2 ^ 2) := by
      filter_upwards [hdiff j] with p hp
      set a := h j (p.1 j) * g j (Function.update p.1 j p.2)
      set b := h j p.2 * g j p.1
      have hab : (f p.1 - f (Function.update p.1 j p.2)) ^ 2 ≤ (a + b) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
      have hsq2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      have hg1 : g j (Function.update p.1 j p.2) ^ 2 ≤ g j (Function.update p.1 j p.2) := by
        nlinarith [(hg01 j (Function.update p.1 j p.2)).1, (hg01 j (Function.update p.1 j p.2)).2]
      have hg2 : g j p.1 ^ 2 ≤ g j p.1 := by nlinarith [(hg01 j p.1).1, (hg01 j p.1).2]
      have ha2 : a ^ 2 ≤ g j (Function.update p.1 j p.2) * h j (p.1 j) ^ 2 := by
        dsimp only [a]; rw [mul_pow, mul_comm (h j (p.1 j) ^ 2)]
        exact mul_le_mul_of_nonneg_right hg1 (sq_nonneg _)
      have hb2 : b ^ 2 ≤ g j p.1 * h j p.2 ^ 2 := by
        dsimp only [b]; rw [mul_pow, mul_comm (h j p.2 ^ 2)]
        exact mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)
      linarith
    rw [← integral_prod _ hLHS_int]
    calc ∫ p, (f p.1 - f (Function.update p.1 j p.2)) ^ 2 ∂ρ
        ≤ ∫ p, (2 * (g j (Function.update p.1 j p.2) * h j (p.1 j) ^ 2) +
            2 * (g j p.1 * h j p.2 ^ 2)) ∂ρ :=
          integral_mono_ae hLHS_int ((hterm1_int.const_mul 2).add (hterm2_int.const_mul 2)) hae_le
      _ = 2 * ∫ p, g j (Function.update p.1 j p.2) * h j (p.1 j) ^ 2 ∂ρ +
            2 * ∫ p, g j p.1 * h j p.2 ^ 2 ∂ρ := by
          rw [integral_add (hterm1_int.const_mul 2) (hterm2_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 4 * (∫ v, h j v ^ 2 ∂(μ j)) * (∫ x, g j x ∂(Measure.pi μ)) := by
          rw [hterm1_eq, hterm2_eq]; ring
  calc (1 / 2 : ℝ) * ∑ j : ι, ∫ x, ∫ y, (f x - f (Function.update x j y)) ^ 2 ∂(μ j) ∂(Measure.pi μ)
      ≤ (1 / 2 : ℝ) * ∑ j : ι, 4 * (∫ v, h j v ^ 2 ∂(μ j)) * (∫ x, g j x ∂(Measure.pi μ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
    _ = 2 * ∑ j : ι, (∫ v, h j v ^ 2 ∂(μ j)) * (∫ x, g j x ∂(Measure.pi μ)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetric-copy Efron--Stein upper bound on `Measure.pi μ` from a pointwise difference
bound. -/
theorem variance_le_two_sum_efronStein_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ))
    {h : ∀ j : ι, α j → ℝ} (hh2 : ∀ j, MemLp (h j) 2 (μ j))
    {g : ι → (∀ i, α i) → ℝ} (hgm : ∀ j, Measurable (g j))
    (hg01 : ∀ j x, 0 ≤ g j x ∧ g j x ≤ 1)
    (hdiff : ∀ j x y, |f x - f (Function.update x j y)| ≤
      h j (x j) * g j (Function.update x j y) + h j y * g j x) :
    Var[f; Measure.pi μ] ≤
      2 * ∑ j : ι, (∫ v, h j v ^ 2 ∂(μ j)) * (∫ x, g j x ∂(Measure.pi μ)) :=
  variance_le_two_sum_efronStein_bound_ae μ hf hL hh2 hgm hg01
    fun j ↦ .of_forall fun p ↦ hdiff j p.1 p.2

/-- Symmetric-copy Efron--Stein upper bound for mutually independent random variables on a general
probability space `(Ω, P)`, restricted to measurable coordinate supports `S i`. -/
theorem iIndepFun_variance_le_two_sum_efronStein_bound_on {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    {S : ∀ i, Set (α i)} (hSm : ∀ i, MeasurableSet (S i)) (hS : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ S i)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P)
    {h : ∀ j : ι, α j → ℝ} (hhm : ∀ j, Measurable (h j))
    (hh2 : ∀ j, MemLp (fun ω ↦ h j (X j ω)) 2 P)
    {g : ι → (∀ i, α i) → ℝ} (hgm : ∀ j, Measurable (g j))
    (hg01 : ∀ j x, 0 ≤ g j x ∧ g j x ≤ 1)
    (hdiff : ∀ j x y, (∀ i, x i ∈ S i) → y ∈ S j →
      |f x - f (Function.update x j y)| ≤
        h j (x j) * g j (Function.update x j y) + h j y * g j x) :
    Var[fun ω ↦ f (fun i ↦ X i ω); P] ≤
      2 * ∑ j : ι, (∫ ω, h j (X j ω) ^ 2 ∂P) * (∫ ω, g j (fun i ↦ X i ω) ∂P) := by
  let μ : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have hmap : P.map (fun ω i ↦ X i ω) = Measure.pi μ := hindep.map_fun_eq_pi_map hX
  have hX_vec : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX
  have hf_pi : MemLp f 2 (Measure.pi μ) := by
    rw [← hmap]; exact (memLp_map_measure_iff hf.aestronglyMeasurable hX_vec).mpr hL
  have hh_pi : ∀ j, MemLp (h j) 2 (μ j) := fun j ↦
    (memLp_map_measure_iff (hhm j).aestronglyMeasurable (hX j)).mpr (hh2 j)
  have hvar_eq : Var[fun ω ↦ f (fun i ↦ X i ω); P] = Var[f; Measure.pi μ] := by
    rw [← hmap, ProbabilityTheory.variance_map hf.aemeasurable hX_vec]; rfl
  have hS_coord : ∀ i, ∀ᵐ v ∂(μ i), v ∈ S i := fun i ↦ (ae_map_iff (hX i) (hSm i)).mpr (hS i)
  have hS_pi : ∀ᵐ x ∂(Measure.pi μ), ∀ i, x i ∈ S i := by
    rw [ae_iff, show {x : ∀ i, α i | ¬ ∀ i, x i ∈ S i} = ⋃ i : ι, {x | x i ∉ S i} by
      ext x; simp]
    refine measure_iUnion_null fun i ↦ ?_
    have hpre : {x : ∀ i, α i | x i ∉ S i} = (Function.eval i) ⁻¹' (S i)ᶜ := rfl
    rw [hpre, (measurePreserving_eval μ i).measure_preimage (hSm i).compl.nullMeasurableSet]
    exact ae_iff.mp (hS_coord i)
  have hdiff_ae : ∀ j, ∀ᵐ p ∂((Measure.pi μ).prod (μ j)),
      |f p.1 - f (Function.update p.1 j p.2)| ≤
        h j (p.1 j) * g j (Function.update p.1 j p.2) + h j p.2 * g j p.1 := fun j ↦ by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hS_pi,
      measurePreserving_snd.quasiMeasurePreserving.ae (hS_coord j)] with p hp1 hp2
    exact hdiff j p.1 p.2 hp1 hp2
  have hbd := variance_le_two_sum_efronStein_bound_ae μ hf hf_pi hh_pi hgm hg01 hdiff_ae
  have hh_eq : ∀ j, ∫ v, h j v ^ 2 ∂(μ j) = ∫ ω, h j (X j ω) ^ 2 ∂P := fun j ↦
    integral_map (hX j) ((hhm j).pow_const 2).aestronglyMeasurable
  have hg_eq : ∀ j, ∫ x, g j x ∂(Measure.pi μ) = ∫ ω, g j (fun i ↦ X i ω) ∂P := fun j ↦ by
    rw [← hmap]; exact integral_map hX_vec (hgm j).aestronglyMeasurable
  simp_rw [hh_eq, hg_eq] at hbd
  rwa [hvar_eq]

/-- Symmetric-copy Efron--Stein upper bound for mutually independent random variables on a general
probability space `(Ω, P)` with a pointwise difference bound. -/
theorem iIndepFun_variance_le_two_sum_efronStein_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {X : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P)
    {h : ∀ j : ι, α j → ℝ} (hhm : ∀ j, Measurable (h j))
    (hh2 : ∀ j, MemLp (fun ω ↦ h j (X j ω)) 2 P)
    {g : ι → (∀ i, α i) → ℝ} (hgm : ∀ j, Measurable (g j))
    (hg01 : ∀ j x, 0 ≤ g j x ∧ g j x ≤ 1)
    (hdiff : ∀ j x y, |f x - f (Function.update x j y)| ≤
      h j (x j) * g j (Function.update x j y) + h j y * g j x) :
    Var[fun ω ↦ f (fun i ↦ X i ω); P] ≤
      2 * ∑ j : ι, (∫ ω, h j (X j ω) ^ 2 ∂P) * (∫ ω, g j (fun i ↦ X i ω) ∂P) :=
  iIndepFun_variance_le_two_sum_efronStein_bound_on hX hindep (fun _ ↦ MeasurableSet.univ)
    (fun _ ↦ .of_forall fun _ ↦ Set.mem_univ _) hf hL hhm hh2 hgm hg01
    fun j x y _ _ ↦ hdiff j x y

end EfronStein

/-! ### 2. Multiplicative Chernoff Bounds -/

section Chernoff

/-- Alon--Spencer two-sided multiplicative Chernoff bound for sums of mutually independent
`[0, 1]`-valued random variables. -/
theorem iIndepFun_bernoulli_chernoff_twoSided {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hX01 : ∀ j ∈ s, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hindep : iIndepFun X P) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) :
    let T : Ω → ℝ := fun ω ↦ ∑ j ∈ s, X j ω
    let θ : ℝ := ∑ j ∈ s, ∫ ω, X j ω ∂P
    P.real {ω | θ * γ ≤ |T ω - θ|} ≤ 2 * Real.exp (-(γ ^ 2 / 4) * θ) := by
  intro T θ
  have hθ_nn : 0 ≤ θ := Finset.sum_nonneg fun j hj ↦
    integral_nonneg_of_ae ((hX01 j hj).mono fun _ hω ↦ hω.1)
  have hsub : {ω | θ * γ ≤ |T ω - θ|} ⊆
      {ω | (1 + γ) * θ ≤ T ω} ∪ {ω | T ω ≤ (1 - γ) * θ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total θ (T ω) with hge | hle
    · left; rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hω; linarith
    · right; rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hω; linarith
  have hupper := hindep.measureReal_sum_ge_one_add_mul_le_exp hX hX01 hγ0
  have hlower := hindep.measureReal_sum_le_one_sub_mul_le_exp hX hX01 hγ0
  have hrate_up : Real.exp (-θ * γ ^ 2 / (2 + 2 * γ / 3)) ≤ Real.exp (-(γ ^ 2 / 4) * θ) := by
    rw [show -θ * γ ^ 2 / (2 + 2 * γ / 3) = -(θ * γ ^ 2 / (2 + 2 * γ / 3)) by ring,
      show -(γ ^ 2 / 4) * θ = -(θ * γ ^ 2 / 4) by ring]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
      (mul_nonneg hθ_nn (sq_nonneg γ)) (by linarith) (by linarith)))
  have hrate_lo : Real.exp (-θ * γ ^ 2 / 2) ≤ Real.exp (-(γ ^ 2 / 4) * θ) := by
    rw [show -θ * γ ^ 2 / 2 = -(θ * γ ^ 2 / 2) by ring,
      show -(γ ^ 2 / 4) * θ = -(θ * γ ^ 2 / 4) by ring]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
      (mul_nonneg hθ_nn (sq_nonneg γ)) two_pos (by norm_num)))
  calc P.real {ω | θ * γ ≤ |T ω - θ|}
      ≤ P.real ({ω | (1 + γ) * θ ≤ T ω} ∪ {ω | T ω ≤ (1 - γ) * θ}) := measureReal_mono hsub
    _ ≤ P.real {ω | (1 + γ) * θ ≤ T ω} + P.real {ω | T ω ≤ (1 - γ) * θ} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-θ * γ ^ 2 / (2 + 2 * γ / 3)) + Real.exp (-θ * γ ^ 2 / 2) :=
        add_le_add hupper hlower
    _ ≤ Real.exp (-(γ ^ 2 / 4) * θ) + Real.exp (-(γ ^ 2 / 4) * θ) :=
        add_le_add hrate_up hrate_lo
    _ = 2 * Real.exp (-(γ ^ 2 / 4) * θ) := by ring

/-- Exponential upper-tail Chernoff bound for mutually independent `[0, 1]`-valued random
variables: if `∑ j ∈ s, ∫ ω, X j ω ∂P ≤ m`, then
`P.real {ω | c ≤ ∑ j ∈ s, X j ω} ≤ exp (-c + m * (exp 1 - 1))`. -/
theorem iIndepFun_sum_ge_exp_chernoff {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1)
    (hindep : iIndepFun X P) {m : ℝ} (hm : ∑ j ∈ s, ∫ ω, X j ω ∂P ≤ m) (c : ℝ) :
    P.real {ω | c ≤ ∑ j ∈ s, X j ω} ≤ Real.exp (-c + m * (Real.exp 1 - 1)) := by
  have hch := measure_ge_le_exp_mul_mgf (μ := P) c zero_le_one
    (hindep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 1)
  have hmgf := hindep.mgf_sum_le_exp_mul_exp_sub_one hX h01 1
  have hexp1 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  calc P.real {ω | c ≤ ∑ j ∈ s, X j ω}
      ≤ Real.exp (-1 * c) * mgf (fun ω ↦ ∑ j ∈ s, X j ω) P 1 := hch
    _ ≤ Real.exp (-1 * c) * Real.exp ((∑ j ∈ s, ∫ ω, X j ω ∂P) * (Real.exp 1 - 1)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ ≤ Real.exp (-1 * c) * Real.exp (m * (Real.exp 1 - 1)) := by gcongr
    _ = Real.exp (-c + m * (Real.exp 1 - 1)) := by rw [← Real.exp_add]; ring_nf

end Chernoff

/-! ### 3. Chatterjee--Dey Fourth-Moment Inequality -/

section ChatterjeeDey

/-- Universal constant `C₁ > 0` in the Chatterjee--Dey fourth-moment inequality. -/
noncomputable def chatterjeeDeyConst : ℝ :=
  96 * MeasureTheory.discreteBdgConst 4

/-- Positivity of `chatterjeeDeyConst`. -/
theorem chatterjeeDeyConst_pos : 0 < chatterjeeDeyConst :=
  mul_pos (by norm_num) (MeasureTheory.discreteBdgConst_pos 4)

private def prefixProj (N k : ℕ) (x : Fin N → ℝ) : {i : Fin N // i.1 < k} → ℝ :=
  fun i ↦ x i.1

private lemma measurable_prefixProj (N k : ℕ) : Measurable (prefixProj N k) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

private def prefixFiltration (N : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Fin N → ℝ)) where
  seq k := MeasurableSpace.comap (prefixProj N k) MeasurableSpace.pi
  mono' k m hkm := by
    let r : ({i : Fin N // i.1 < m} → ℝ) → ({i : Fin N // i.1 < k} → ℝ) :=
      fun z i ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩
    have hr : Measurable r := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    exact ⟨r ⁻¹' t, hr ht, rfl⟩
  le' k := (measurable_prefixProj N k).comap_le

private lemma prefixFiltration_zero (N : ℕ) : prefixFiltration N 0 = ⊥ := by
  refine le_bot_iff.mp fun s hs ↦ ?_
  rcases hs with ⟨t, _, rfl⟩
  have hsub : Subsingleton ({i : Fin N // i.1 < 0} → ℝ) :=
    ⟨fun a b ↦ funext fun i ↦ absurd i.2 (Nat.not_lt_zero _)⟩
  rcases Set.eq_empty_or_nonempty t with rfl | ⟨z, hz⟩
  · simp [MeasurableSet.empty]
  · have ht : t = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦ Subsingleton.elim w z ▸ hz
    rw [ht]; simp [MeasurableSet.univ]

private lemma prefixFiltration_self (N : ℕ) : prefixFiltration N N = MeasurableSpace.pi := by
  refine le_antisymm ((prefixFiltration N).le N) (iSup_le fun i s hs ↦ ?_)
  rcases hs with ⟨t, ht, rfl⟩
  exact ⟨(fun z : {j : Fin N // j.1 < N} → ℝ ↦ z ⟨i, i.isLt⟩) ⁻¹' t,
    (measurable_pi_apply (⟨i, i.isLt⟩ : {j : Fin N // j.1 < N})) ht, rfl⟩

private def spliceVec (N k : ℕ) (x z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if i.1 < k then x i else z i

private lemma spliceVec_update_of_ge {N k : ℕ} {i₀ : Fin N} (hi : k ≤ i₀.1)
    (x z : Fin N → ℝ) (v : ℝ) :
    spliceVec N k (Function.update x i₀ v) z = spliceVec N k x z := by
  ext i; dsimp only [spliceVec]
  split_ifs with hlt
  · exact Function.update_of_ne (fun heq ↦ by subst heq; omega) _ _
  · rfl

private lemma spliceVec_succ_eq_update {N k : ℕ} (hk : k < N) (x z : Fin N → ℝ) :
    spliceVec N (k + 1) x z = Function.update (spliceVec N k x z) ⟨k, hk⟩ (x ⟨k, hk⟩) := by
  ext i; dsimp only [spliceVec]
  by_cases heq : i = ⟨k, hk⟩
  · subst heq; simp
  · have hne : i.1 ≠ k := fun h ↦ heq (Fin.ext h)
    rw [Function.update_of_ne heq]
    by_cases h1 : i.1 < k
    · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
      dsimp only [spliceVec]; simp [h1, h2]
    · have h2 : ¬ i.1 < k + 1 := by omega
      dsimp only [spliceVec]; simp [h1, h2]

private lemma spliceVec_succ_update_snd {N k : ℕ} (hk : k < N) (x z : Fin N → ℝ) (v : ℝ) :
    spliceVec N (k + 1) x (Function.update z ⟨k, hk⟩ v) = spliceVec N (k + 1) x z := by
  ext i; dsimp only [spliceVec]
  split_ifs with hlt
  · rfl
  · exact Function.update_of_ne (fun heq ↦ by subst heq; exact hlt (by simp)) _ _

private lemma measurable_spliceVec (N k : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ spliceVec N k p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  dsimp only [spliceVec]
  by_cases h : i.1 < k
  · simp only [h, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [h, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_snd

private lemma measurePreserving_spliceVec {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) :
    MeasurePreserving (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ spliceVec N k p.1 p.2)
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := by
  let ψ : (Fin N → ℝ) × (Fin N → ℝ) → Fin N → ℝ := fun p ↦ spliceVec N k p.1 p.2
  have hmeas : Measurable ψ := measurable_spliceVec N k
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : ψ ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i : Fin N ↦ if i.1 < k then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i : Fin N ↦ if i.1 < k then Set.univ else s i) := by
    ext ⟨x, z⟩
    simp only [ψ, spliceVec, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> have hi' := h i <;> by_cases hi : i.1 < k
      · simpa [hi] using hi'
      · simp [hi]
      · simp [hi]
      · simpa [hi] using hi'
    · rintro ⟨hx, hz⟩ i
      by_cases hi : i.1 < k
      · simpa [hi] using hx i
      · simpa [hi] using hz i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 < k <;> simp [hi]

private lemma stronglyMeasurable_integral_spliceVec {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) {h : (Fin N → ℝ) → ℝ} (hh : Measurable h) :
    StronglyMeasurable[prefixFiltration N k]
      (fun x ↦ ∫ z, h (spliceVec N k x z) ∂Measure.pi ν) := by
  let G : ({i : Fin N // i.1 < k} → ℝ) → ℝ :=
    fun u ↦ ∫ z, h (fun i ↦ if hi : i.1 < k then u ⟨i, hi⟩ else z i) ∂Measure.pi ν
  have hmap : Measurable (fun p : ({i : Fin N // i.1 < k} → ℝ) × (Fin N → ℝ) ↦
      fun i : Fin N ↦ if hi : i.1 < k then p.1 ⟨i, hi⟩ else p.2 i) := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hi⟩ : {i : Fin N // i.1 < k})).comp measurable_fst
    · simp only [hi, ↓reduceDIte]; exact (measurable_pi_apply i).comp measurable_snd
  have hG : StronglyMeasurable G := (hh.comp hmap).stronglyMeasurable.integral_prod_right'
  have heq : (fun x ↦ ∫ z, h (spliceVec N k x z) ∂Measure.pi ν) = G ∘ prefixProj N k := rfl
  rw [heq]
  exact hG.comp_measurable fun _ ht ↦ ⟨_, ht, rfl⟩

private lemma condExp_prefixFiltration_ae_eq {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) {h : (Fin N → ℝ) → ℝ}
    (hh : Measurable h) (hhi : Integrable h (Measure.pi ν)) :
    (Measure.pi ν)[h | prefixFiltration N k] =ᵐ[Measure.pi ν]
      fun x ↦ ∫ z, h (spliceVec N k x z) ∂Measure.pi ν := by
  let μ : Measure (Fin N → ℝ) := Measure.pi ν
  let g : (Fin N → ℝ) → ℝ := fun x ↦ ∫ z, h (spliceVec N k x z) ∂μ
  have hg_int : Integrable g μ :=
    ((measurePreserving_spliceVec ν k).integrable_comp_of_integrable hhi).integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration N).le k) hhi
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_integral_spliceVec ν k hh).aestronglyMeasurable).symm
  have hs_pi : MeasurableSet s := (prefixFiltration N).le k s hs
  have hsplice_mem : ∀ x z : Fin N → ℝ, spliceVec N k x z ∈ s ↔ x ∈ s := fun x z ↦ by
    rcases hs with ⟨t, _, rfl⟩
    have hp : prefixProj N k (spliceVec N k x z) = prefixProj N k x := by
      ext ⟨i, hi⟩; simp [prefixProj, spliceVec, hi]
    simp [Set.mem_preimage, hp]
  have hind : (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      (s ×ˢ Set.univ).indicator (fun q ↦ h (spliceVec N k q.1 q.2)) p) =
      fun p ↦ s.indicator h (spliceVec N k p.1 p.2) := by
    ext ⟨x, z⟩
    by_cases hx : x ∈ s <;> simp [hx, hsplice_mem x z]
  calc ∫ x in s, g x ∂μ
      = ∫ x in s, ∫ z in Set.univ, h (spliceVec N k x z) ∂μ ∂μ := by simp [g]
    _ = ∫ p in s ×ˢ Set.univ, h (spliceVec N k p.1 p.2) ∂(μ.prod μ) :=
        (setIntegral_prod (fun p ↦ h (spliceVec N k p.1 p.2))
          ((measurePreserving_spliceVec ν k).integrable_comp_of_integrable hhi).integrableOn).symm
    _ = ∫ p, (s ×ˢ Set.univ).indicator (fun q ↦ h (spliceVec N k q.1 q.2)) p ∂(μ.prod μ) :=
        (integral_indicator (hs_pi.prod MeasurableSet.univ)).symm
    _ = ∫ p, s.indicator h (spliceVec N k p.1 p.2) ∂(μ.prod μ) := by rw [hind]
    _ = ∫ y, s.indicator h y ∂μ := by
        have hsp := measurePreserving_spliceVec ν k
        have hasm : AEStronglyMeasurable (s.indicator h)
            ((μ.prod μ).map fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ spliceVec N k p.1 p.2) :=
          hsp.map_eq.symm ▸ (hh.indicator hs_pi).aestronglyMeasurable
        rw [← integral_map hsp.measurable.aemeasurable hasm, hsp.map_eq]
    _ = ∫ y in s, h y ∂μ := integral_indicator hs_pi

private lemma abs_condExp_prefixFiltration_succ_sub_le {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (hν_nn : ∀ i, ∀ᵐ v ∂(ν i), 0 ≤ v)
    (hν_int : ∀ i, Integrable (id : ℝ → ℝ) (ν i))
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) (hfi : Integrable f (Measure.pi ν))
    {g : Fin N → (Fin N → ℝ) → ℝ} (hg : ∀ k, Measurable (g k))
    (hg01 : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1)
    (hdiff_up : ∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y → f (Function.update x k y) - f x ≤ y * g k x)
    (hdiff_dn : ∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      f x - f (Function.update x k y) ≤ x k * g k (Function.update x k y))
    {k : ℕ} (hk : k < N) :
    let μ : Measure (Fin N → ℝ) := Measure.pi ν
    let k₀ : Fin N := ⟨k, hk⟩
    ∀ᵐ x ∂μ,
      |μ[f | prefixFiltration N (k + 1)] x - μ[f | prefixFiltration N k] x| ≤
        x k₀ * (∫ z, g k₀ (spliceVec N k x z) ∂μ) +
          (∫ v, v ∂(ν k₀)) * (∫ z, g k₀ (spliceVec N (k + 1) x z) ∂μ) := by
  let μ : Measure (Fin N → ℝ) := Measure.pi ν
  let k₀ : Fin N := ⟨k, hk⟩
  have hpi_nn : ∀ᵐ x ∂μ, ∀ i : Fin N, 0 ≤ x i := by
    rw [ae_iff, show {x : Fin N → ℝ | ¬ ∀ i, 0 ≤ x i} = ⋃ i : Fin N, {x | ¬ 0 ≤ x i} by
      ext x; simp]
    refine measure_iUnion_null fun i ↦ ?_
    have hpre : {x : Fin N → ℝ | ¬ 0 ≤ x i} = (Function.eval i) ⁻¹' (Set.Ici 0)ᶜ := by
      ext x; simp
    rw [hpre, (measurePreserving_eval ν i).measure_preimage
      (measurableSet_Ici.compl.nullMeasurableSet)]
    exact ae_iff.mp (hν_nn i)
  have hf_sp_k : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ f (spliceVec N k p.1 p.2))
      (μ.prod μ) :=
    (measurePreserving_spliceVec ν k).integrable_comp_of_integrable hfi
  have hf_sp_k1 :
      Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ f (spliceVec N (k + 1) p.1 p.2))
        (μ.prod μ) :=
    (measurePreserving_spliceVec ν (k + 1)).integrable_comp_of_integrable hfi
  filter_upwards [hpi_nn, condExp_prefixFiltration_ae_eq ν k hf hfi,
    condExp_prefixFiltration_ae_eq ν (k + 1) hf hfi,
    hf_sp_k.prod_right_ae, hf_sp_k1.prod_right_ae] with x hx_nn hfk hfk1 hfk_int hfk1_int
  have hupper : ∫ z, f (spliceVec N (k + 1) x z) ∂μ - ∫ z, f (spliceVec N k x z) ∂μ ≤
      x k₀ * ∫ z, g k₀ (spliceVec N k x z) ∂μ := by
    have hg_sp_k_x : Integrable (fun z ↦ g k₀ (spliceVec N k x z)) μ :=
      integrable_of_mem_Icc
        ((hg k₀).comp ((measurable_spliceVec N k).comp (measurable_const.prodMk measurable_id)))
        fun z ↦ hg01 k₀ _
    rw [← integral_sub hfk1_int hfk_int, ← integral_const_mul]
    refine integral_mono_ae (hfk1_int.sub hfk_int) (hg_sp_k_x.const_mul _) ?_
    filter_upwards [hpi_nn] with z hz_nn
    have hu_nn : ∀ i : Fin N, 0 ≤ spliceVec N k x z i := fun i ↦ by
      dsimp only [spliceVec]; split_ifs <;> [exact hx_nn i; exact hz_nn i]
    rw [spliceVec_succ_eq_update hk x z]
    exact hdiff_up k₀ (spliceVec N k x z) (x k₀) hu_nn (hx_nn k₀)
  have hlower : ∫ z, f (spliceVec N k x z) ∂μ - ∫ z, f (spliceVec N (k + 1) x z) ∂μ ≤
      (∫ v, v ∂(ν k₀)) * ∫ z, g k₀ (spliceVec N (k + 1) x z) ∂μ := by
    have hzk_int : Integrable (fun z : Fin N → ℝ ↦ z k₀ * g k₀ (spliceVec N (k + 1) x z)) μ := by
      have hk0 : Integrable (fun z : Fin N → ℝ ↦ z k₀) μ :=
        (measurePreserving_eval ν k₀).integrable_comp_of_integrable (hν_int k₀)
      have hm : Measurable (fun z : Fin N → ℝ ↦ z k₀ * g k₀ (spliceVec N (k + 1) x z)) :=
        (measurable_pi_apply k₀).mul ((hg k₀).comp
          ((measurable_spliceVec N (k + 1)).comp (measurable_const.prodMk measurable_id)))
      refine hk0.norm.mono' hm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg01 k₀ _).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg01 k₀ _).2
    have hsplit : ∫ z, z k₀ * g k₀ (spliceVec N (k + 1) x z) ∂μ =
        (∫ v, v ∂(ν k₀)) * ∫ z, g k₀ (spliceVec N (k + 1) x z) ∂μ := by
      rw [← TauCeti.integral_integral_update_pi ν k₀ hzk_int]
      have hinner : ∀ z : Fin N → ℝ,
          ∫ v, Function.update z k₀ v k₀ *
              g k₀ (spliceVec N (k + 1) x (Function.update z k₀ v)) ∂(ν k₀) =
            (∫ v, v ∂(ν k₀)) * g k₀ (spliceVec N (k + 1) x z) := fun z ↦ by
        have hpt : ∀ v : ℝ, Function.update z k₀ v k₀ *
            g k₀ (spliceVec N (k + 1) x (Function.update z k₀ v)) =
            v * g k₀ (spliceVec N (k + 1) x z) := fun v ↦ by
          rw [Function.update_self, show k₀ = ⟨k, hk⟩ from rfl,
            spliceVec_succ_update_snd hk x z v]
        simp_rw [hpt, integral_mul_const]
      simp_rw [hinner]
      exact integral_const_mul _ _
    rw [← integral_sub hfk_int hfk1_int, ← hsplit]
    refine integral_mono_ae (hfk_int.sub hfk1_int) hzk_int ?_
    filter_upwards [hpi_nn] with z hz_nn
    have hu_nn : ∀ i : Fin N, 0 ≤ spliceVec N k x z i := fun i ↦ by
      dsimp only [spliceVec]; split_ifs <;> [exact hx_nn i; exact hz_nn i]
    have hbd := hdiff_dn k₀ (spliceVec N k x z) (x k₀) hu_nn (hx_nn k₀)
    have hsp_k0 : spliceVec N k x z k₀ = z k₀ := by simp [spliceVec, k₀]
    rwa [← spliceVec_succ_eq_update hk x z, hsp_k0] at hbd
  have h1_nn : 0 ≤ x k₀ * ∫ z, g k₀ (spliceVec N k x z) ∂μ :=
    mul_nonneg (hx_nn k₀) (integral_nonneg fun z ↦ (hg01 k₀ _).1)
  have h2_nn : 0 ≤ (∫ v, v ∂(ν k₀)) * ∫ z, g k₀ (spliceVec N (k + 1) x z) ∂μ :=
    mul_nonneg (integral_nonneg_of_ae (hν_nn k₀)) (integral_nonneg fun z ↦ (hg01 k₀ _).1)
  rw [hfk, hfk1, abs_le]
  constructor <;> linarith

private lemma integral_sum_condExp_splice_sq_le {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (shift : ℕ) {M2 : ℝ} (hM2_nn : 0 ≤ M2)
    {c : Fin N → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ M2)
    {g : Fin N → (Fin N → ℝ) → ℝ} (hg : ∀ k, Measurable (g k))
    (hg01 : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1) :
    let μ : Measure (Fin N → ℝ) := Measure.pi ν
    let A : Fin N → (Fin N → ℝ) → ℝ :=
      fun k x ↦ ∫ z, g k (spliceVec N (k.1 + shift) x z) ∂μ
    let T : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, c k * A k x ^ 2
    let L : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, g k x
    Integrable (fun x ↦ T x ^ 2) μ ∧
      ∫ x, T x ^ 2 ∂μ ≤ 4 * M2 ^ 2 * ∫ x, L x ^ 2 ∂μ := by
  intro μ A T L
  have hA_meas : ∀ k : Fin N, Measurable (A k) := fun k ↦
    ((stronglyMeasurable_integral_spliceVec ν (k.1 + shift) (hg k)).mono
      ((prefixFiltration N).le (k.1 + shift))).measurable
  have hA01 : ∀ k : Fin N, ∀ x, 0 ≤ A k x ∧ A k x ≤ 1 := fun k x ↦
    ⟨integral_nonneg fun z ↦ (hg01 k _).1,
      (integral_mono_of_nonneg (.of_forall fun z ↦ (hg01 k _).1) (integrable_const 1)
        (.of_forall fun z ↦ (hg01 k _).2)).trans_eq (by simp [Measure.real])⟩
  have hT_int : Integrable (fun x ↦ T x ^ 2) μ := by
    refine integrable_of_bounded_abs (C := (N * M2) ^ 2)
      ((Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul ((hA_meas k).pow_const 2)).pow_const 2) fun x ↦ ?_
    have hnn : 0 ≤ T x := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k).1 (sq_nonneg _)
    have hle : T x ≤ N * M2 := calc
      ∑ k : Fin N, c k * A k x ^ 2 ≤ ∑ _k : Fin N, M2 := Finset.sum_le_sum fun k _ ↦
        (mul_le_mul (hc k).2 (by nlinarith [(hA01 k x).1, (hA01 k x).2] : A k x ^ 2 ≤ 1)
          (sq_nonneg _) hM2_nn).trans_eq (mul_one M2)
      _ = N * M2 := by simp
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hnn hle 2
  refine ⟨hT_int, ?_⟩
  let ℱ' : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Fin N → ℝ)) :=
    { seq := fun k ↦ prefixFiltration N (k + shift)
      mono' := fun _ _ h ↦ (prefixFiltration N).mono (Nat.add_le_add_right h shift)
      le' := fun k ↦ (prefixFiltration N).le (k + shift) }
  let X_fun : ℕ → (Fin N → ℝ) → ℝ := fun k x ↦ if hk : k < N then g ⟨k, hk⟩ x else 0
  have hX_meas : ∀ k < N, AEStronglyMeasurable (X_fun k) μ := fun k hk ↦ by
    have heq : X_fun k = g ⟨k, hk⟩ := funext fun x ↦ by dsimp only [X_fun]; split_ifs; rfl
    rw [heq]
    exact (hg ⟨k, hk⟩).aestronglyMeasurable
  have hX_nn : ∀ k < N, 0 ≤ᵐ[μ] X_fun k := fun k hk ↦ .of_forall fun x ↦ by
    dsimp only [X_fun]; split_ifs; exact (hg01 ⟨k, hk⟩ x).1
  have hsum_X : (fun x ↦ ∑ k ∈ Finset.range N, X_fun k x) = L := by
    ext x
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ X_fun k x) N]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [X_fun, k.isLt, ↓reduceDIte]
  have hsum_X_pt : ∀ x, ∑ k ∈ Finset.range N, X_fun k x = L x := congrFun hsum_X
  have hL_meas : Measurable L := Finset.measurable_sum _ fun k _ ↦ hg k
  have hsum_int : Integrable (fun x ↦ (∑ k ∈ Finset.range N, X_fun k x) ^ (2 : ℝ)) μ := by
    simp_rw [hsum_X_pt]
    refine integrable_of_bounded_abs (C := (N : ℝ) ^ 2) (hL_meas.pow_const (2 : ℝ)) fun x ↦ ?_
    have hnn : 0 ≤ L x := Finset.sum_nonneg fun k _ ↦ (hg01 k x).1
    have hle : L x ≤ N := (Finset.sum_le_sum fun k _ ↦ (hg01 k x).2).trans_eq (by simp)
    rw [abs_of_nonneg (Real.rpow_nonneg hnn 2), show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact pow_le_pow_left₀ hnn hle 2
  have hstein := MeasureTheory.integral_sum_condExp_rpow_le (ℱ := ℱ')
    (by norm_num : (1 : ℝ) ≤ 2) N hX_meas hX_nn hsum_int
  have hsum_A : (fun x ↦ ∑ k ∈ Finset.range N, μ[X_fun k | ℱ' k] x) =ᵐ[μ]
      fun x ↦ ∑ k : Fin N, A k x := by
    have hae_k : ∀ k : Fin N, μ[X_fun k.1 | ℱ' k.1] =ᵐ[μ] A k := fun k ↦ by
      rw [show X_fun k.1 = g k from funext fun x ↦ by simp only [X_fun, k.isLt, ↓reduceDIte]]
      exact condExp_prefixFiltration_ae_eq ν (k.1 + shift) (hg k)
        (integrable_of_mem_Icc (hg k) (hg01 k))
    filter_upwards [ae_all_iff.mpr hae_k] with x hx
    have hA_eq : ∑ k : Fin N, A k x =
        ∑ k ∈ Finset.range N, (if hk : k < N then A ⟨k, hk⟩ x else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < N then A ⟨k, hk⟩ x else 0) N]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [k.isLt, ↓reduceDIte]
    rw [hA_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    split_ifs
    exact hx ⟨k, hk'⟩
  have hA_sum_int : Integrable (fun x ↦ (∑ k : Fin N, A k x) ^ 2) μ := by
    refine integrable_of_bounded_abs (C := (N : ℝ) ^ 2)
      ((Finset.measurable_sum _ fun k _ ↦ hA_meas k).pow_const 2) fun x ↦ ?_
    have hnn : 0 ≤ ∑ k : Fin N, A k x := Finset.sum_nonneg fun k _ ↦ (hA01 k x).1
    have hle : ∑ k : Fin N, A k x ≤ N :=
      (Finset.sum_le_sum fun k _ ↦ (hA01 k x).2).trans_eq (by simp)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hnn hle 2
  have hT_pt : ∀ x, T x ^ 2 ≤ M2 ^ 2 * (∑ k : Fin N, A k x) ^ 2 := fun x ↦ by
    have h1 : 0 ≤ T x := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k).1 (sq_nonneg _)
    have h2 : T x ≤ M2 * ∑ k : Fin N, A k x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul (hc k).2 (by nlinarith [(hA01 k x).1, (hA01 k x).2]) (sq_nonneg _) hM2_nn
    calc T x ^ 2 ≤ (M2 * ∑ k : Fin N, A k x) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = M2 ^ 2 * (∑ k : Fin N, A k x) ^ 2 := by ring
  have hstein_r : ∫ x, (∑ k : Fin N, A k x) ^ 2 ∂μ ≤ 4 * ∫ x, L x ^ 2 ∂μ := by
    have hcongr : (fun x ↦ (∑ k ∈ Finset.range N, μ[X_fun k | ℱ' k] x) ^ (2 : ℝ)) =ᵐ[μ]
        fun x ↦ (∑ k : Fin N, A k x) ^ 2 := by
      filter_upwards [hsum_A] with x hx
      rw [hx, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [integral_congr_ae hcongr] at hstein
    simp_rw [hsum_X_pt] at hstein
    simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      show (fun x ↦ L x ^ (2 : ℝ)) = fun x ↦ L x ^ 2 by
        ext x; rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]] using hstein
  calc ∫ x, T x ^ 2 ∂μ
      ≤ ∫ x, M2 ^ 2 * (∑ k : Fin N, A k x) ^ 2 ∂μ :=
        integral_mono hT_int (hA_sum_int.const_mul _) hT_pt
    _ = M2 ^ 2 * ∫ x, (∑ k : Fin N, A k x) ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ M2 ^ 2 * (4 * ∫ x, L x ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hstein_r (sq_nonneg _)
    _ = 4 * M2 ^ 2 * ∫ x, L x ^ 2 ∂μ := by ring

private lemma integral_sq_sum_orthog_condExp_le {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (hν4 : ∀ i, MemLp (id : ℝ → ℝ) 4 (ν i))
    {M4 : ℝ} (hM4 : ∀ i, ∫ v, v ^ 4 ∂(ν i) ≤ M4)
    {g : Fin N → (Fin N → ℝ) → ℝ} (hg : ∀ k, Measurable (g k))
    (hg01 : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1) :
    let μ : Measure (Fin N → ℝ) := Measure.pi ν
    let A : Fin N → (Fin N → ℝ) → ℝ := fun k x ↦ ∫ z, g k (spliceVec N k.1 x z) ∂μ
    let s : Fin N → ℝ := fun k ↦ ∫ v, v ^ 2 ∂(ν k)
    let T3 : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, (x k ^ 2 - s k) * A k x ^ 2
    Integrable (fun x ↦ T3 x ^ 2) μ ∧
      ∫ x, T3 x ^ 2 ∂μ ≤ M4 * ∫ x, ∑ k : Fin N, g k x ∂μ := by
  intro μ A s T3
  have hA_meas : ∀ k : Fin N, Measurable (A k) := fun k ↦
    ((stronglyMeasurable_integral_spliceVec ν k.1 (hg k)).mono
      ((prefixFiltration N).le k.1)).measurable
  have hA01 : ∀ k : Fin N, ∀ x, 0 ≤ A k x ∧ A k x ≤ 1 := fun k x ↦
    ⟨integral_nonneg fun z ↦ (hg01 k _).1,
      (integral_mono_of_nonneg (.of_forall fun z ↦ (hg01 k _).1) (integrable_const 1)
        (.of_forall fun z ↦ (hg01 k _).2)).trans_eq (by simp [Measure.real])⟩
  have hxsq2 : ∀ k : Fin N, MemLp (fun x : Fin N → ℝ ↦ x k ^ 2) 2 μ := fun k ↦ by
    have h4 : Integrable (fun x : Fin N → ℝ ↦ ‖x k ^ 2‖ ^ (2 : ℝ≥0∞).toReal) μ := by
      rw [show (fun x : Fin N → ℝ ↦ ‖x k ^ 2‖ ^ (2 : ℝ≥0∞).toReal) = fun x ↦ ‖x k‖ ^ 4 by
        ext x
        rw [ENNReal.toReal_ofNat, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
          Even.pow_abs (by decide : Even 4)]
        ring]
      exact ((hν4 k).comp_measurePreserving (measurePreserving_eval ν k)).integrable_norm_pow
        (by norm_num : 4 ≠ 0)
    exact (integrable_norm_rpow_iff ((measurable_pi_apply k).pow_const 2).aestronglyMeasurable
      (by norm_num) (by norm_num)).mp h4
  let Z : Fin N → (Fin N → ℝ) → ℝ := fun k x ↦ (x k ^ 2 - s k) * A k x ^ 2
  have hZ2 : ∀ k : Fin N, MemLp (Z k) 2 μ := fun k ↦ by
    refine (((hxsq2 k).sub (memLp_const (s k))).norm).mono'
      ((((measurable_pi_apply k).pow_const 2).sub measurable_const).mul
        ((hA_meas k).pow_const 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (A k x)), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [(hA01 k x).1, (hA01 k x).2])
  have hT3_int : Integrable (fun x ↦ T3 x ^ 2) μ :=
    (memLp_finsetSum Finset.univ fun k _ ↦ hZ2 k).integrable_sq
  refine ⟨hT3_int, ?_⟩
  have hZ_int : ∀ j k : Fin N, Integrable (fun x ↦ Z j x * Z k x) μ :=
    fun j k ↦ (hZ2 j).integrable_mul (hZ2 k)
  have hsq_exp : (fun x ↦ T3 x ^ 2) = fun x ↦ ∑ j : Fin N, ∑ k : Fin N, Z j x * Z k x := by
    ext x; dsimp only [T3]; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hcross : ∀ j k : Fin N, j ≠ k → ∫ x, Z j x * Z k x ∂μ = 0 := by
    suffices hlt : ∀ j k : Fin N, j < k → ∫ x, Z j x * Z k x ∂μ = 0 by
      intro j k hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt j k h
      · rw [show (fun x ↦ Z j x * Z k x) = fun x ↦ Z k x * Z j x by ext x; ring]; exact hlt k j h
    intro j k hjk
    have hA_j_upd : ∀ x v, A j (Function.update x k v) = A j x := fun x v ↦ by
      dsimp only [A]; congr 1; ext z; rw [spliceVec_update_of_ge (le_of_lt hjk)]
    have hA_k_upd : ∀ x v, A k (Function.update x k v) = A k x := fun x v ↦ by
      dsimp only [A]; congr 1; ext z; rw [spliceVec_update_of_ge le_rfl]
    rw [← TauCeti.integral_integral_update_pi ν k (hZ_int j k)]
    have hinner : ∀ x : Fin N → ℝ,
        ∫ v, Z j (Function.update x k v) * Z k (Function.update x k v) ∂(ν k) = 0 := fun x ↦ by
      have hupd : (fun v ↦ Z j (Function.update x k v) * Z k (Function.update x k v)) =
          fun v ↦ (Z j x * A k x ^ 2) * (v ^ 2 - s k) := by
        ext v; dsimp only [Z]
        rw [Function.update_of_ne hjk.ne, Function.update_self, hA_j_upd, hA_k_upd]; ring
      have hmean : ∫ v, (v ^ 2 - s k) ∂(ν k) = 0 := by
        have hv2 : Integrable (fun v : ℝ ↦ v ^ 2) (ν k) := by
          simpa using ((hν4 k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
        rw [integral_sub hv2 (integrable_const (s k))]
        simp [s, Measure.real]
      rw [hupd, integral_const_mul, hmean, mul_zero]
    simp [hinner]
  have hdiag : ∀ k : Fin N, ∫ x, Z k x * Z k x ∂μ ≤ M4 * ∫ x, g k x ∂μ := fun k ↦ by
    have hv4 : Integrable (fun v : ℝ ↦ v ^ 4) (ν k) := by
      simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using
        (hν4 k).integrable_norm_pow (by norm_num : 4 ≠ 0)
    have hv2 : Integrable (fun v : ℝ ↦ v ^ 2) (ν k) := by
      simpa using ((hν4 k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
    have hvar_sq : ∫ v, (v ^ 2 - s k) ^ 2 ∂(ν k) ≤ M4 := by
      have hint1 : Integrable (fun v : ℝ ↦ v ^ 4 - 2 * s k * v ^ 2) (ν k) :=
        hv4.sub (hv2.const_mul (2 * s k))
      rw [show (fun v : ℝ ↦ (v ^ 2 - s k) ^ 2) = fun v ↦ v ^ 4 - 2 * s k * v ^ 2 + s k ^ 2 by
          ext v; ring,
        integral_add hint1 (integrable_const _),
        integral_sub hv4 (hv2.const_mul (2 * s k)), integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hsk_eq : ∫ v, v ^ 2 ∂(ν k) = s k := rfl
      rw [hsk_eq]; nlinarith [hM4 k, sq_nonneg (s k)]
    rw [← TauCeti.integral_integral_update_pi ν k (hZ_int k k)]
    have hA_k_upd : ∀ x v, A k (Function.update x k v) = A k x := fun x v ↦ by
      dsimp only [A]; congr 1; ext z; rw [spliceVec_update_of_ge le_rfl]
    have hinner : ∀ x : Fin N → ℝ,
        ∫ v, Z k (Function.update x k v) * Z k (Function.update x k v) ∂(ν k) =
          A k x ^ 4 * ∫ v, (v ^ 2 - s k) ^ 2 ∂(ν k) := fun x ↦ by
      rw [show (fun v ↦ Z k (Function.update x k v) * Z k (Function.update x k v)) =
          fun v ↦ A k x ^ 4 * (v ^ 2 - s k) ^ 2 by
        ext v; dsimp only [Z]; rw [Function.update_self, hA_k_upd]; ring, integral_const_mul]
    simp_rw [hinner, integral_mul_const]
    have hA4_le : ∫ x, A k x ^ 4 ∂μ ≤ ∫ x, A k x ∂μ := by
      refine integral_mono (integrable_of_mem_Icc ((hA_meas k).pow_const 4) fun x ↦
          ⟨pow_nonneg (hA01 k x).1 4, pow_le_one₀ (hA01 k x).1 (hA01 k x).2⟩)
        (integrable_of_mem_Icc (hA_meas k) (hA01 k)) fun x ↦ ?_
      have hx0 := (hA01 k x).1; have hx1 := (hA01 k x).2
      have h3 : A k x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
      nlinarith
    have hA_eq_g : ∫ x, A k x ∂μ = ∫ x, g k x ∂μ := by
      rw [← integral_congr_ae (condExp_prefixFiltration_ae_eq ν k.1 (hg k)
        (integrable_of_mem_Icc (hg k) (hg01 k))), integral_condExp ((prefixFiltration N).le k.1)]
    calc (∫ x, A k x ^ 4 ∂μ) * ∫ v, (v ^ 2 - s k) ^ 2 ∂(ν k)
        ≤ (∫ x, A k x ∂μ) * M4 :=
          mul_le_mul hA4_le hvar_sq (integral_nonneg fun _ ↦ sq_nonneg _)
            (integral_nonneg fun x ↦ (hA01 k x).1)
      _ = M4 * ∫ x, g k x ∂μ := by rw [hA_eq_g, mul_comm]
  rw [hsq_exp, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hZ_int j k]
  have hsum_eq : (∑ j : Fin N, ∫ x, ∑ k : Fin N, Z j x * Z k x ∂μ) =
      ∑ k : Fin N, ∫ x, Z k x * Z k x ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hZ_int j k,
      Finset.sum_eq_single j (fun k _ hkj ↦ hcross j k hkj.symm) (by simp)]
  rw [hsum_eq]
  refine (Finset.sum_le_sum fun k _ ↦ hdiag k).trans_eq ?_
  rw [← Finset.mul_sum,
    ← integral_finsetSum _ fun k _ ↦ integrable_of_mem_Icc (hg k) (hg01 k)]

/-- **Chatterjee--Dey fourth-moment inequality** on a finite product of nonnegative probability
measures `Measure.pi ν`: if every coordinate jump satisfies the one-sided influence bounds
`f (update x k y) - f x ≤ y * g k x` and `f x - f (update x k y) ≤ x k * g k (update x k y)`
on `{x ≥ 0} × {y ≥ 0}` with `0 ≤ g k ≤ 1` and `L x = ∑ k, g k x`, then
`E[(f - E[f])^4] ≤ C₁ * E[L^2] * M2^2 + C₁ * E[L] * M4`. -/
theorem chatterjeeDey_fourth_moment_bound {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hν_nn : ∀ i, ∀ᵐ v ∂(ν i), 0 ≤ v) (hν4 : ∀ i, MemLp (id : ℝ → ℝ) 4 (ν i))
    {M2 M4 : ℝ} (hM2_nn : 0 ≤ M2) (hM4_nn : 0 ≤ M4)
    (hM2 : ∀ i, ∫ v, v ^ 2 ∂(ν i) ≤ M2) (hM4 : ∀ i, ∫ v, v ^ 4 ∂(ν i) ≤ M4)
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) (hf4 : MemLp f 4 (Measure.pi ν))
    {g : Fin N → (Fin N → ℝ) → ℝ} (hg : ∀ k, Measurable (g k))
    (hg01 : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1)
    (hdiff_up : ∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y → f (Function.update x k y) - f x ≤ y * g k x)
    (hdiff_dn : ∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      f x - f (Function.update x k y) ≤ x k * g k (Function.update x k y)) :
    let μ := Measure.pi ν
    let L : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, g k x
    ∫ x, (f x - ∫ x', f x' ∂μ) ^ 4 ∂μ ≤
      chatterjeeDeyConst * (∫ x, L x ^ 2 ∂μ) * M2 ^ 2 +
        chatterjeeDeyConst * (∫ x, L x ∂μ) * M4 := by
  intro μ L
  have hfi : Integrable f μ := hf4.integrable (by norm_num)
  have hν_int : ∀ i : Fin N, Integrable (id : ℝ → ℝ) (ν i) := fun i ↦
    (hν4 i).integrable (by norm_num)
  let ℱ := prefixFiltration N
  let M : ℕ → (Fin N → ℝ) → ℝ := fun n x ↦ μ[f | ℱ n] x - ∫ x', f x' ∂μ
  have hM_mg : Martingale M ℱ μ :=
    (martingale_condExp f ℱ μ).sub (martingale_const ℱ μ _)
  have hM0 : M 0 =ᵐ[μ] 0 := .of_forall fun x ↦ by
    dsimp only [M]
    rw [show ℱ 0 = ⊥ from prefixFiltration_zero N, condExp_bot]
    exact sub_self _
  have hM_L4 : ∀ n, MemLp (M n) 4 μ := fun n ↦
    (hf4.condExp (by norm_num : (1 : ℝ≥0∞) ≤ 4)).sub (memLp_const _)
  have hqv_L2 : MemLp (quadraticVariation M N) 2 μ := by
    rw [show quadraticVariation M N =
        ∑ k ∈ Finset.range N, fun x ↦ (M (k + 1) x - M k x) ^ 2 by
      ext x; simp [quadraticVariation_def, Real.norm_eq_abs]]
    refine memLp_finsetSum' (Finset.range N) fun k _ ↦ ?_
    have hd := (hM_L4 (k + 1)).sub (hM_L4 k)
    have h4 : Integrable (fun x ↦ ‖((M (k + 1) - M k) ^ 2) x‖ ^ (2 : ℝ≥0∞).toReal) μ := by
      rw [show (fun x ↦ ‖((M (k + 1) - M k) ^ 2) x‖ ^ (2 : ℝ≥0∞).toReal) =
          fun x ↦ ‖(M (k + 1) - M k) x‖ ^ 4 by
        ext x
        simp only [Pi.pow_apply]
        rw [ENNReal.toReal_ofNat, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
          Even.pow_abs (by decide : Even 4)]
        ring]
      exact hd.integrable_norm_pow (by norm_num : 4 ≠ 0)
    exact (integrable_norm_rpow_iff (hd.aestronglyMeasurable.pow 2)
      (by norm_num) (by norm_num)).mp h4
  have hqv_int : Integrable (fun ω ↦ quadraticVariation M N ω ^ ((4 : ℝ) / 2)) μ := by
    rw [show (fun ω ↦ quadraticVariation M N ω ^ ((4 : ℝ) / 2)) =
        fun ω ↦ quadraticVariation M N ω ^ 2 by
      ext ω; rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]]
    exact hqv_L2.integrable_sq
  have hbdg :=
    hM_mg.integral_abs_rpow_le_quadraticVariation hM0 (by norm_num : (1 : ℝ) ≤ 4) N hqv_int
  have hMN_ae : (fun x ↦ |M N x| ^ (4 : ℝ)) =ᵐ[μ] fun x ↦ (f x - ∫ x', f x' ∂μ) ^ 4 := by
    have hN : μ[f | ℱ N] =ᵐ[μ] f := .of_eq (condExp_of_stronglyMeasurable (ℱ.le N)
      (by
        rw [show ℱ N = MeasurableSpace.pi from prefixFiltration_self N]
        exact hf.stronglyMeasurable)
      hfi)
    filter_upwards [hN] with x hx
    dsimp only [M]
    rw [hx, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Even.pow_abs (by decide : Even 4)]
  rw [integral_congr_ae hMN_ae] at hbdg
  rw [show (fun ω ↦ quadraticVariation M N ω ^ ((4 : ℝ) / 2)) =
      fun ω ↦ quadraticVariation M N ω ^ 2 by
    ext ω; rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]] at hbdg
  let A : Fin N → (Fin N → ℝ) → ℝ := fun k x ↦ ∫ z, g k (spliceVec N k.1 x z) ∂μ
  let B : Fin N → (Fin N → ℝ) → ℝ := fun k x ↦ ∫ z, g k (spliceVec N (k.1 + 1) x z) ∂μ
  let s : Fin N → ℝ := fun k ↦ ∫ v, v ^ 2 ∂(ν k)
  let m : Fin N → ℝ := fun k ↦ ∫ v, v ∂(ν k)
  have hs_le : ∀ k : Fin N, 0 ≤ s k ∧ s k ≤ M2 := fun k ↦
    ⟨integral_nonneg fun v ↦ sq_nonneg v, hM2 k⟩
  have hm_sq_le : ∀ k : Fin N, 0 ≤ m k ^ 2 ∧ m k ^ 2 ≤ M2 := fun k ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    have hle := MeasureTheory.integral_le_sqrt_integral_sq
      ((hν4 k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    calc m k ^ 2 ≤ (Real.sqrt (s k)) ^ 2 :=
          pow_le_pow_left₀ (integral_nonneg_of_ae (hν_nn k)) hle 2
      _ = s k := Real.sq_sqrt (hs_le k).1
      _ ≤ M2 := hM2 k
  let T1 : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, s k * A k x ^ 2
  let T2 : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, m k ^ 2 * B k x ^ 2
  let T3 : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, (x k ^ 2 - s k) * A k x ^ 2
  have hdiff_ae : ∀ k : Fin N, ∀ᵐ x ∂μ,
      |M (k.1 + 1) x - M k.1 x| ≤ x k * A k x + m k * B k x := fun k ↦ by
    filter_upwards [abs_condExp_prefixFiltration_succ_sub_le ν hν_nn hν_int hf hfi hg hg01
      hdiff_up hdiff_dn k.isLt] with x hx
    simpa [M, A, B] using hx
  have hqv_ae : ∀ᵐ x ∂μ,
      quadraticVariation M N x ^ 2 ≤ 12 * (T1 x ^ 2 + T2 x ^ 2 + T3 x ^ 2) := by
    filter_upwards [ae_all_iff.mpr hdiff_ae] with x hx
    have hsum_le : quadraticVariation M N x ≤ 2 * (T1 x + T2 x + T3 x) := by
      rw [quadraticVariation_def,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ ‖M (k + 1) x - M k x‖ ^ 2) N]
      dsimp only [T1, T2, T3]
      calc ∑ k : Fin N, ‖M (k.1 + 1) x - M k.1 x‖ ^ 2
          ≤ ∑ k : Fin N, (x k * A k x + m k * B k x) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
        _ ≤ ∑ k : Fin N, (2 * (x k ^ 2 * A k x ^ 2) + 2 * (m k ^ 2 * B k x ^ 2)) :=
            Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (x k * A k x - m k * B k x)]
        _ = 2 * (∑ k : Fin N, s k * A k x ^ 2 + ∑ k : Fin N, m k ^ 2 * B k x ^ 2 +
              ∑ k : Fin N, (x k ^ 2 - s k) * A k x ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hsplit : ∑ k : Fin N, x k ^ 2 * A k x ^ 2 =
                ∑ k : Fin N, s k * A k x ^ 2 + ∑ k : Fin N, (x k ^ 2 - s k) * A k x ^ 2 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hsplit]; ring
    have h3sq : (T1 x + T2 x + T3 x) ^ 2 ≤ 3 * (T1 x ^ 2 + T2 x ^ 2 + T3 x ^ 2) := by
      nlinarith [sq_nonneg (T1 x - T2 x), sq_nonneg (T2 x - T3 x), sq_nonneg (T3 x - T1 x)]
    have hqv_sq : quadraticVariation M N x ^ 2 ≤ (2 * (T1 x + T2 x + T3 x)) ^ 2 :=
      pow_le_pow_left₀ (quadraticVariation_nonneg M N x) hsum_le 2
    linarith
  obtain ⟨hT1_int, hT1_bound⟩ := integral_sum_condExp_splice_sq_le ν 0 hM2_nn hs_le hg hg01
  obtain ⟨hT2_int, hT2_bound⟩ := integral_sum_condExp_splice_sq_le ν 1 hM2_nn hm_sq_le hg hg01
  obtain ⟨hT3_int, hT3_bound⟩ := integral_sq_sum_orthog_condExp_le ν hν4 hM4 hg hg01
  have hT1_int' : Integrable (fun x ↦ T1 x ^ 2) μ := hT1_int
  have hT2_int' : Integrable (fun x ↦ T2 x ^ 2) μ := hT2_int
  have hT3_int' : Integrable (fun x ↦ T3 x ^ 2) μ := hT3_int
  have hT1_bound' : ∫ x, T1 x ^ 2 ∂μ ≤ 4 * M2 ^ 2 * ∫ x, L x ^ 2 ∂μ := hT1_bound
  have hT2_bound' : ∫ x, T2 x ^ 2 ∂μ ≤ 4 * M2 ^ 2 * ∫ x, L x ^ 2 ∂μ := hT2_bound
  have hT3_bound' : ∫ x, T3 x ^ 2 ∂μ ≤ M4 * ∫ x, L x ∂μ := hT3_bound
  have hqv_int_bound : ∫ x, quadraticVariation M N x ^ 2 ∂μ ≤
      12 * (8 * M2 ^ 2 * ∫ x, L x ^ 2 ∂μ + M4 * ∫ x, L x ∂μ) := by
    have hT123_int : Integrable (fun x ↦ T1 x ^ 2 + T2 x ^ 2 + T3 x ^ 2) μ :=
      (hT1_int'.add hT2_int').add hT3_int'
    have hmono := integral_mono_ae hqv_L2.integrable_sq (hT123_int.const_mul 12) hqv_ae
    rw [integral_const_mul] at hmono
    have hadd : ∫ x, (T1 x ^ 2 + T2 x ^ 2 + T3 x ^ 2) ∂μ =
        ∫ x, T1 x ^ 2 ∂μ + ∫ x, T2 x ^ 2 ∂μ + ∫ x, T3 x ^ 2 ∂μ :=
      (integral_add (hT1_int'.add hT2_int') hT3_int').trans
        (congrArg (· + ∫ x, T3 x ^ 2 ∂μ) (integral_add hT1_int' hT2_int'))
    rw [hadd] at hmono
    linarith
  have hBdg_pos := (MeasureTheory.discreteBdgConst_pos 4).le
  calc ∫ x, (f x - ∫ x', f x' ∂μ) ^ 4 ∂μ
      ≤ MeasureTheory.discreteBdgConst 4 * ∫ x, quadraticVariation M N x ^ 2 ∂μ := hbdg
    _ ≤ MeasureTheory.discreteBdgConst 4 *
          (12 * (8 * M2 ^ 2 * ∫ x, L x ^ 2 ∂μ + M4 * ∫ x, L x ∂μ)) :=
        mul_le_mul_of_nonneg_left hqv_int_bound hBdg_pos
    _ ≤ chatterjeeDeyConst * (∫ x, L x ^ 2 ∂μ) * M2 ^ 2 +
          chatterjeeDeyConst * (∫ x, L x ∂μ) * M4 := by
        have hL_nn : 0 ≤ ∫ x, L x ∂μ :=
          integral_nonneg fun x ↦ Finset.sum_nonneg fun k _ ↦ (hg01 k x).1
        have hconst : MeasureTheory.discreteBdgConst 4 * 12 ≤ chatterjeeDeyConst := by
          rw [chatterjeeDeyConst]; linarith
        have hterm3 : MeasureTheory.discreteBdgConst 4 * 12 * (M4 * ∫ x, L x ∂μ) ≤
            chatterjeeDeyConst * (∫ x, L x ∂μ) * M4 := by
          rw [show chatterjeeDeyConst * (∫ x, L x ∂μ) * M4 =
              chatterjeeDeyConst * (M4 * ∫ x, L x ∂μ) by ring]
          exact mul_le_mul_of_nonneg_right hconst (mul_nonneg hM4_nn hL_nn)
        have hterm12 : MeasureTheory.discreteBdgConst 4 * 12 * (8 * M2 ^ 2 * ∫ x, L x ^ 2 ∂μ) =
            chatterjeeDeyConst * (∫ x, L x ^ 2 ∂μ) * M2 ^ 2 := by
          rw [chatterjeeDeyConst]; ring
        linarith

/-- Existential form of `chatterjeeDey_fourth_moment_bound` with an absolute constant `C₁ > 0`
independent of `N`, `ν`, `f`, `g`, `M2`, and `M4`. -/
theorem exists_chatterjeeDey_fourth_moment_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {N : ℕ} (ν : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ∀ᵐ v ∂(ν i), 0 ≤ v) → (∀ i, MemLp (id : ℝ → ℝ) 4 (ν i)) →
      ∀ {M2 M4 : ℝ}, 0 ≤ M2 → 0 ≤ M4 →
      (∀ i, ∫ v, v ^ 2 ∂(ν i) ≤ M2) → (∀ i, ∫ v, v ^ 4 ∂(ν i) ≤ M4) →
      ∀ {f : (Fin N → ℝ) → ℝ}, Measurable f → MemLp f 4 (Measure.pi ν) →
      ∀ {g : Fin N → (Fin N → ℝ) → ℝ}, (∀ k, Measurable (g k)) →
      (∀ k x, 0 ≤ g k x ∧ g k x ≤ 1) →
      (∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y → f (Function.update x k y) - f x ≤ y * g k x) →
      (∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
        f x - f (Function.update x k y) ≤ x k * g k (Function.update x k y)) →
      let μ := Measure.pi ν
      let L : (Fin N → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, g k x
      ∫ x, (f x - ∫ x', f x' ∂μ) ^ 4 ∂μ ≤
        C₁ * (∫ x, L x ^ 2 ∂μ) * M2 ^ 2 + C₁ * (∫ x, L x ∂μ) * M4 :=
  ⟨chatterjeeDeyConst, chatterjeeDeyConst_pos, fun ν _ hν_nn hν4 _ _ hM2_nn hM4_nn hM2 hM4 _ hf hf4
    _ hg hg01 hup hdn ↦
      chatterjeeDey_fourth_moment_bound ν hν_nn hν4 hM2_nn hM4_nn hM2 hM4 hf hf4 hg hg01 hup hdn⟩

/-- **Chatterjee--Dey fourth-moment inequality** transferred to arbitrary mutually independent
nonnegative random variables `X : ι → Ω → ℝ` on `(Ω, P)` with `[Fintype ι]`. -/
theorem iIndepFun_chatterjeeDey_fourth_moment_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    (hX_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) (hX4 : ∀ i, MemLp (X i) 4 P)
    {M2 M4 : ℝ} (hM2_nn : 0 ≤ M2) (hM4_nn : 0 ≤ M4)
    (hM2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ M2) (hM4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ M4)
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf4 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 4 P)
    {g : ι → (ι → ℝ) → ℝ} (hg : ∀ k, Measurable (g k)) (hg01 : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1)
    (hdiff_up : ∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y → f (Function.update x k y) - f x ≤ y * g k x)
    (hdiff_dn : ∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      f x - f (Function.update x k y) ≤ x k * g k (Function.update x k y)) :
    let L : (ι → ℝ) → ℝ := fun x ↦ ∑ k : ι, g k x
    ∫ ω, (f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P) ^ 4 ∂P ≤
      chatterjeeDeyConst * (∫ ω, L (fun i ↦ X i ω) ^ 2 ∂P) * M2 ^ 2 +
        chatterjeeDeyConst * (∫ ω, L (fun i ↦ X i ω) ∂P) * M4 := by
  intro L
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let Φ : (Fin N → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  let ν : Fin N → Measure ℝ := fun k ↦ P.map (X (e k))
  let μ_ι : Measure (ι → ℝ) := Measure.pi (fun i ↦ P.map (X i))
  have hmp : MeasurePreserving Φ (Measure.pi ν) μ_ι :=
    measurePreserving_piCongrLeft (fun i ↦ P.map (X i)) e
  have hmap : P.map (fun ω i ↦ X i ω) = μ_ι := hindep.map_fun_eq_pi_map hX
  have hX_vec : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX
  have hν_nn : ∀ k, ∀ᵐ v ∂(ν k), 0 ≤ v := fun k ↦
    (ae_map_iff (hX (e k)) measurableSet_Ici).mpr (hX_nn (e k))
  have hν4 : ∀ k, MemLp (id : ℝ → ℝ) 4 (ν k) := fun k ↦
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hX (e k))).mpr (hX4 (e k))
  have hM2' : ∀ k, ∫ v, v ^ 2 ∂(ν k) ≤ M2 := fun k ↦ by
    rw [integral_map (hX (e k)) (by fun_prop)]; exact hM2 (e k)
  have hM4' : ∀ k, ∫ v, v ^ 4 ∂(ν k) ≤ M4 := fun k ↦ by
    rw [integral_map (hX (e k)) (by fun_prop)]; exact hM4 (e k)
  have hf4' : MemLp (f ∘ Φ) 4 (Measure.pi ν) :=
    (by rw [← hmap]; exact (memLp_map_measure_iff hf.aestronglyMeasurable hX_vec).mpr hf4 :
      MemLp f 4 μ_ι).comp_measurePreserving hmp
  have hupd : ∀ (k : Fin N) (x : Fin N → ℝ) (y : ℝ),
      Φ (Function.update x k y) = Function.update (Φ x) (e k) y := fun k x y ↦ by
    simpa [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using
      Function.piCongrLeft'_symm_update (fun _ ↦ ℝ) e.symm x k y
  have hΦ_nonneg : ∀ {x : Fin N → ℝ}, (∀ i, 0 ≤ x i) → ∀ j : ι, 0 ≤ Φ x j := fun hx j ↦ by
    rw [← e.apply_symm_apply j]
    dsimp only [Φ]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact hx (e.symm j)
  have hup' : ∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      (f ∘ Φ) (Function.update x k y) - (f ∘ Φ) x ≤ y * (g (e k) ∘ Φ) x := fun k x y hx hy ↦ by
    simp only [Function.comp_apply, hupd]
    exact hdiff_up (e k) (Φ x) y (hΦ_nonneg hx) hy
  have hdn' : ∀ k x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      (f ∘ Φ) x - (f ∘ Φ) (Function.update x k y) ≤
        x k * (g (e k) ∘ Φ) (Function.update x k y) := fun k x y hx hy ↦ by
    simp only [Function.comp_apply, hupd]
    have hx_eq : Φ x (e k) = x k :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e x k
    rw [← hx_eq]
    exact hdiff_dn (e k) (Φ x) y (hΦ_nonneg hx) hy
  have hbd := chatterjeeDey_fourth_moment_bound ν hν_nn hν4 hM2_nn hM4_nn hM2' hM4'
    (hf.comp Φ.measurable) hf4' (fun k ↦ (hg (e k)).comp Φ.measurable)
    (fun k x ↦ hg01 (e k) (Φ x)) hup' hdn'
  have hL_eq : (fun x ↦ ∑ k : Fin N, (g (e k) ∘ Φ) x) = fun x ↦ L (Φ x) :=
    funext fun x ↦ e.sum_comp (fun i ↦ g i (Φ x))
  have hL_pt : ∀ x, ∑ k : Fin N, (g (e k) ∘ Φ) x = L (Φ x) := congrFun hL_eq
  have htrans : ∀ {φ : (ι → ℝ) → ℝ}, Measurable φ →
      ∫ x, φ (Φ x) ∂(Measure.pi ν) = ∫ ω, φ (fun i ↦ X i ω) ∂P := fun {φ} hφ ↦ by
    rw [hmp.integral_comp' (g := φ), ← hmap, integral_map hX_vec hφ.aestronglyMeasurable]
  have hm_f : ∫ x', (f ∘ Φ) x' ∂(Measure.pi ν) = ∫ ω', f (fun i ↦ X i ω') ∂P := htrans hf
  have hLHS : ∫ x, ((f ∘ Φ) x - ∫ x', (f ∘ Φ) x' ∂(Measure.pi ν)) ^ 4 ∂(Measure.pi ν) =
      ∫ ω, (f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P) ^ 4 ∂P := by
    rw [hm_f]
    exact htrans ((hf.sub measurable_const).pow_const 4)
  have hL2_eq : ∫ x, (∑ k : Fin N, (g (e k) ∘ Φ) x) ^ 2 ∂(Measure.pi ν) =
      ∫ ω, L (fun i ↦ X i ω) ^ 2 ∂P := by
    simp_rw [hL_pt]
    exact htrans ((Finset.measurable_sum _ fun k _ ↦ hg k).pow_const 2)
  have hL1_eq : ∫ x, (∑ k : Fin N, (g (e k) ∘ Φ) x) ∂(Measure.pi ν) =
      ∫ ω, L (fun i ↦ X i ω) ∂P := by
    simp_rw [hL_pt]
    exact htrans (Finset.measurable_sum _ fun k _ ↦ hg k)
  simpa only [hLHS, hL2_eq, hL1_eq] using hbd

end ChatterjeeDey

/-! ### 4. Almost-Sure Uniqueness under `HasContinuousCDF`, Quantiles, and `MemLp` Helpers -/

section UniquenessAndQuantiles

private lemma measure_finset_sum_eq_zero_fintype {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Finite ι]
    {w : ι → Ω → ℝ} (hw_indep : iIndepFun w P)
    (hw_cdf : ∀ e, ProbabilityTheory.HasContinuousCDF (w e) P)
    {M₁ M₂ : Finset ι} {e₀ : ι} (he₁ : e₀ ∈ M₁) (he₂ : e₀ ∉ M₂) :
    P {ω | ∑ e ∈ M₁, w e ω = ∑ e ∈ M₂, w e ω} = 0 := by
  have _ : Fintype ι := Fintype.ofFinite ι
  classical
  let μ : ι → Measure ℝ := fun e ↦ P.map (w e)
  let w' : ι → Ω → ℝ := fun e ↦ (hw_cdf e).aemeasurable.mk (w e)
  have hw'_m : ∀ e, Measurable (w' e) := fun e ↦ (hw_cdf e).aemeasurable.measurable_mk
  have hvec_ae : (fun ω e ↦ w e ω) =ᵐ[P] fun ω e ↦ w' e ω := by
    filter_upwards [ae_all_iff.mpr fun e ↦ (hw_cdf e).aemeasurable.ae_eq_mk] with ω hω
    ext e; exact hω e
  have hmap : P.map (fun ω e ↦ w' e ω) = Measure.pi μ := by
    rw [← Measure.map_congr hvec_ae]
    exact hw_indep.map_fun_eq_pi_map fun e ↦ (hw_cdf e).aemeasurable
  let S : Set (ι → ℝ) := {x | ∑ e ∈ M₁, x e = ∑ e ∈ M₂, x e}
  have hS_m : MeasurableSet S := measurableSet_eq_fun
    (Finset.measurable_sum _ fun e _ ↦ measurable_pi_apply e)
    (Finset.measurable_sum _ fun e _ ↦ measurable_pi_apply e)
  have hcongr : P {ω | ∑ e ∈ M₁, w e ω = ∑ e ∈ M₂, w e ω} =
      P {ω | ∑ e ∈ M₁, w' e ω = ∑ e ∈ M₂, w' e ω} :=
    measure_congr (by
      filter_upwards [hvec_ae] with ω hω
      rw [Finset.sum_congr rfl fun e _ ↦ congrFun hω e,
        Finset.sum_congr rfl fun e _ ↦ congrFun hω e])
  rw [hcongr, show {ω | ∑ e ∈ M₁, w' e ω = ∑ e ∈ M₂, w' e ω} = (fun ω e ↦ w' e ω) ⁻¹' S from rfl,
    ← Measure.map_apply (Measurable.of_eval hw'_m) hS_m, hmap]
  have hmp := TauCeti.measurePreserving_update_prod_pi μ e₀
  rw [← hmp.measure_preimage hS_m.nullMeasurableSet,
    Measure.prod_apply (measurable_update' hS_m)]
  have hns : NullSingletonClass (μ e₀) := (hw_cdf e₀).nullSingletonClass_map
  have hslice : ∀ x : ι → ℝ, μ e₀ {y | Function.update x e₀ y ∈ S} = 0 := fun x ↦ by
    let c : ℝ := ∑ e ∈ M₂, x e - ∑ e ∈ M₁.erase e₀, x e
    have hset : {y : ℝ | Function.update x e₀ y ∈ S} = {c} := by
      ext y
      simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hs1 : ∑ e ∈ M₁, Function.update x e₀ y e = y + ∑ e ∈ M₁.erase e₀, x e := by
        rw [← Finset.add_sum_erase M₁ _ he₁, Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (Finset.ne_of_mem_erase he) _ _
      have hs2 : ∑ e ∈ M₂, Function.update x e₀ y e = ∑ e ∈ M₂, x e :=
        Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (fun h ↦ by subst h; exact he₂ he) _ _
      rw [hs1, hs2]; constructor <;> intro h <;> linarith
    rw [hset, measure_singleton]
  simp_rw [show ∀ x : ι → ℝ,
      Prod.mk x ⁻¹' ((fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 e₀ p.2) ⁻¹' S) =
        {y | Function.update x e₀ y ∈ S} from fun _ ↦ rfl,
    hslice, lintegral_zero]

/-- For mutually independent real random variables `w : ι → Ω → ℝ` each having a continuous CDF
(`ProbabilityTheory.HasContinuousCDF`), any two distinct finite subsets `M₁ ≠ M₂` of `ι` have
equal weight sums with probability `0`. -/
theorem measure_finset_sum_eq_zero_of_hasContinuousCDF {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ι → Ω → ℝ} (hw_indep : iIndepFun w P)
    (hw_cdf : ∀ e, ProbabilityTheory.HasContinuousCDF (w e) P)
    {M₁ M₂ : Finset ι} (hne : M₁ ≠ M₂) :
    P {ω | ∑ e ∈ M₁, w e ω = ∑ e ∈ M₂, w e ω} = 0 := by
  classical
  let S₀ : Finset ι := M₁ ∪ M₂
  let M₁' : Finset ↥S₀ := S₀.attach.filter (fun k ↦ k.1 ∈ M₁)
  let M₂' : Finset ↥S₀ := S₀.attach.filter (fun k ↦ k.1 ∈ M₂)
  have hsum_eq : ∀ (A : Finset ι) (hA : A ⊆ S₀) (ω : Ω),
      ∑ k ∈ S₀.attach.filter (fun k ↦ k.1 ∈ A), w k.1 ω = ∑ e ∈ A, w e ω := fun A hA ω ↦
    Finset.sum_bij (fun k _ ↦ k.1) (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, hA he⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have heq_set : {ω | ∑ e ∈ M₁, w e ω = ∑ e ∈ M₂, w e ω} =
      {ω | ∑ k ∈ M₁', w k.1 ω = ∑ k ∈ M₂', w k.1 ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [hsum_eq M₁ Finset.subset_union_left ω, hsum_eq M₂ Finset.subset_union_right ω]
  rw [heq_set]
  have hw_sub : iIndepFun (fun k : ↥S₀ ↦ w k.1) P := hw_indep.precomp Subtype.coe_injective
  have hcdf_sub : ∀ k : ↥S₀, ProbabilityTheory.HasContinuousCDF (w k.1) P := fun k ↦ hw_cdf k.1
  have hne' : M₁' ≠ M₂' := by
    intro heq
    apply hne; ext e; constructor <;> intro he
    · have hm : ⟨e, Finset.mem_union_left _ he⟩ ∈ M₁' :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he⟩
      rw [heq] at hm; exact (Finset.mem_filter.mp hm).2
    · have hm : ⟨e, Finset.mem_union_right _ he⟩ ∈ M₂' :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he⟩
      rw [← heq] at hm; exact (Finset.mem_filter.mp hm).2
  have hex : ∃ k₀ : ↥S₀, (k₀ ∈ M₁' ∧ k₀ ∉ M₂') ∨ (k₀ ∈ M₂' ∧ k₀ ∉ M₁') := by
    by_contra h; push Not at h
    exact hne' (Finset.ext fun k ↦ ⟨fun hk ↦ (h k).1 hk, fun hk ↦ (h k).2 hk⟩)
  rcases hex with ⟨k₀, ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩⟩
  · exact measure_finset_sum_eq_zero_fintype hw_sub hcdf_sub hk1 hk2
  · rw [show {ω | ∑ k ∈ M₁', w k.1 ω = ∑ k ∈ M₂', w k.1 ω} =
        {ω | ∑ k ∈ M₂', w k.1 ω = ∑ k ∈ M₁', w k.1 ω} by ext ω; simp [eq_comm]]
    exact measure_finset_sum_eq_zero_fintype hw_sub hcdf_sub hk2 hk1

/-- Under independent edge weights with continuous CDFs (`ProbabilityTheory.HasContinuousCDF`),
almost surely all distinct edge subsets have distinct total weights, so `pivotalEdges n τ w`
coincides with `optPlanarMatching n τ w` and
`numPivotalEdges n τ w = (optPlanarMatching n τ w).card` whenever `τ ≤ n`. -/
theorem ae_card_pivotalEdges_eq_of_hasContinuousCDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ} (hτ : τ ≤ (n : ℝ))
    {w : (Fin n × Fin n) → Ω → ℝ} (hw_indep : iIndepFun w P)
    (hw_cdf : ∀ e, ProbabilityTheory.HasContinuousCDF (w e) P) :
    (∀ᵐ ω ∂P, ∀ M₁ M₂ : Finset (Fin n × Fin n), M₁ ≠ M₂ →
      matchingWeight (fun e ↦ w e ω) M₁ ≠ matchingWeight (fun e ↦ w e ω) M₂) ∧
    (∀ᵐ ω ∂P, pivotalEdges n τ (fun e ↦ w e ω) = optPlanarMatching n τ (fun e ↦ w e ω)) ∧
    (∀ᵐ ω ∂P, numPivotalEdges n τ (fun e ↦ w e ω) =
      (optPlanarMatching n τ (fun e ↦ w e ω)).card) := by
  have hae_uniq : ∀ᵐ ω ∂P, ∀ M₁ M₂ : Finset (Fin n × Fin n), M₁ ≠ M₂ →
      matchingWeight (fun e ↦ w e ω) M₁ ≠ matchingWeight (fun e ↦ w e ω) M₂ := by
    rw [ae_all_iff]; intro M₁; rw [ae_all_iff]; intro M₂
    by_cases hne : M₁ ≠ M₂
    · have h0 := measure_finset_sum_eq_zero_of_hasContinuousCDF hw_indep hw_cdf hne
      have hnull : ∀ᵐ ω ∂P, ∑ e ∈ M₁, w e ω ≠ ∑ e ∈ M₂, w e ω := by
        rw [ae_iff]; simpa [Set.compl_ofPred] using h0
      filter_upwards [hnull] with ω hω _; simpa [matchingWeight_def] using hω
    · exact .of_forall fun _ h ↦ (hne h).elim
  have hae_set :
      ∀ᵐ ω ∂P, pivotalEdges n τ (fun e ↦ w e ω) = optPlanarMatching n τ (fun e ↦ w e ω) := by
    filter_upwards [hae_uniq] with ω hω
    refine Finset.Subset.antisymm (pivotalEdges_subset_optPlanarMatching hτ _) fun e he ↦ ?_
    rw [mem_pivotalEdges]
    intro M _ _ hwt
    have hspec := optPlanarMatching_spec hτ (fun e ↦ w e ω)
    have hMeq : M = optPlanarMatching n τ (fun e ↦ w e ω) := by
      by_contra hne
      exact hω M (optPlanarMatching n τ (fun e ↦ w e ω)) hne (hwt.trans hspec.2.2.1.symm)
    exact hMeq ▸ he
  refine ⟨hae_uniq, hae_set, ?_⟩
  filter_upwards [hae_set] with ω hω
  rw [numPivotalEdges_def, hω]

/-- Upper quantile threshold property: if `0 < minWeightUpperQuantile n τ F_low < ∞`, then
`(8 * τ / n) ^ 2 < F_low (2 * (minWeightUpperQuantile n τ F_low).toReal)`. -/
theorem minWeightUpperQuantile_lt_cdf {n : ℕ} {τ : ℝ} {F_low : ℝ → ℝ}
    (ht_pos : 0 < minWeightUpperQuantile n τ F_low)
    (ht_fin : minWeightUpperQuantile n τ F_low ≠ ∞) :
    (8 * τ / (n : ℝ)) ^ 2 < F_low (2 * (minWeightUpperQuantile n τ F_low).toReal) := by
  let t : ℝ≥0∞ := minWeightUpperQuantile n τ F_low
  have h2t_gt : t < 2 * t := by
    have ht_real_pos : 0 < t.toReal := ENNReal.toReal_pos ht_pos.ne' ht_fin
    have hfin : t ≠ ∞ := ht_fin
    have h2 : ENNReal.ofReal t.toReal < ENNReal.ofReal (2 * t.toReal) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hfin,
      show ENNReal.ofReal 2 = 2 by norm_num] at h2
  have hnot : 2 * t ∉ {x : ℝ≥0∞ | 0 < x ∧ x ≠ ∞ ∧ F_low x.toReal ≤ (8 * τ / (n : ℝ)) ^ 2} := by
    intro hmem
    have hle := le_sSup hmem
    rw [← minWeightUpperQuantile_def] at hle
    exact not_le_of_gt h2t_gt hle
  simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
  have hres :=
    hnot (ENNReal.mul_pos (by norm_num) ht_pos.ne') (ENNReal.mul_ne_top (by norm_num) ht_fin)
  rwa [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hres

/-- Lower quantile threshold property: if `0 < minWeightLowerQuantile n τ F_up < ∞`, then
`F_up ((minWeightLowerQuantile n τ F_up).toReal / 2) < (τ / (64 * n)) ^ 2`. -/
theorem minWeightLowerQuantile_cdf_lt {n : ℕ} {τ : ℝ} {F_up : ℝ → ℝ}
    (hs_pos : 0 < minWeightLowerQuantile n τ F_up)
    (hs_fin : minWeightLowerQuantile n τ F_up ≠ ∞) :
    F_up ((minWeightLowerQuantile n τ F_up).toReal / 2) < (τ / (64 * (n : ℝ))) ^ 2 := by
  let s : ℝ≥0∞ := minWeightLowerQuantile n τ F_up
  have hhalf_lt : s / 2 < s := by
    have hs_real_pos : 0 < s.toReal := ENNReal.toReal_pos hs_pos.ne' hs_fin
    have hfin : s ≠ ∞ := hs_fin
    have hlt : ENNReal.ofReal (s.toReal / 2) < ENNReal.ofReal s.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hs_real_pos).mpr (by linarith)
    rwa [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hfin,
      show ENNReal.ofReal 2 = 2 by norm_num] at hlt
  have hnot : s / 2 ∉ {x : ℝ≥0∞ | 0 < x ∧ x ≠ ∞ ∧ (τ / (64 * (n : ℝ))) ^ 2 ≤ F_up x.toReal} := by
    intro hmem
    have hle := sInf_le hmem
    rw [← minWeightLowerQuantile_def] at hle
    exact not_le_of_gt hhalf_lt hle
  simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
  have hres := hnot (ENNReal.div_pos hs_pos.ne' (by norm_num))
    (ENNReal.div_ne_top hs_fin (by norm_num))
  rwa [ENNReal.toReal_div, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hres

/-- Order comparison `s_n ≤ t_n` in `ℝ≥0∞` whenever `F_low ≤ F_up`. -/
theorem minWeightLowerQuantile_le_upperQuantile (n : ℕ) (τ : ℝ) {F_low F_up : ℝ → ℝ}
    (hF : ∀ x, F_low x ≤ F_up x) :
    minWeightLowerQuantile n τ F_up ≤ minWeightUpperQuantile n τ F_low := by
  refine le_of_forall_lt fun x hx ↦ ?_
  obtain ⟨z, hxz, hz⟩ := exists_between hx
  have hz_pos : 0 < z := lt_of_le_of_lt (zero_le : 0 ≤ x) hxz
  have hz_fin : z ≠ ∞ := hz.ne_top
  have hz_not : z ∉ {y : ℝ≥0∞ | 0 < y ∧ y ≠ ∞ ∧ (τ / (64 * (n : ℝ))) ^ 2 ≤ F_up y.toReal} := by
    intro hmem
    have hle := sInf_le hmem
    rw [← minWeightLowerQuantile_def] at hle
    exact not_le_of_gt hz hle
  simp only [Set.mem_ofPred_eq, not_and, not_le] at hz_not
  have hlt_up : F_up z.toReal < (τ / (64 * (n : ℝ))) ^ 2 := hz_not hz_pos hz_fin
  have hsq_le : (τ / (64 * (n : ℝ))) ^ 2 ≤ (8 * τ / (n : ℝ)) ^ 2 := by
    rw [show τ / (64 * (n : ℝ)) = (1 / 512) * (8 * τ / (n : ℝ)) by ring, mul_pow]
    nlinarith [sq_nonneg (8 * τ / (n : ℝ))]
  have hz_le : z ≤ minWeightUpperQuantile n τ F_low := by
    rw [minWeightUpperQuantile_def]
    exact le_sSup ⟨hz_pos, hz_fin, (hF z.toReal).trans (hlt_up.le.trans hsq_le)⟩
  exact lt_of_lt_of_le hxz hz_le

/-- `MemLp` transfer for `minWeightPlanarMatching n τ (fun e ↦ w e ω)`: if each edge weight
belongs to `Lᵖ(P)`, so does the minimum planar matching weight. -/
theorem memLp_minWeightPlanarMatching {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (τ : ℝ) {p : ℝ≥0∞} {w : (Fin n × Fin n) → Ω → ℝ}
    (hw_m : ∀ e, Measurable (w e)) (hw_p : ∀ e, MemLp (w e) p P) :
    MemLp (fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω)) p P := by
  have hsum : MemLp (fun ω ↦ ∑ e : Fin n × Fin n, ‖w e ω‖) p P :=
    memLp_finsetSum Finset.univ fun e _ ↦ (hw_p e).norm
  have hm : Measurable (fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω)) :=
    (measurable_minWeightPlanarMatching n τ).comp (Measurable.of_eval hw_m)
  refine hsum.mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hτ : τ ≤ (n : ℝ)
  · have hspec := optPlanarMatching_spec hτ (fun e ↦ w e ω)
    rw [← hspec.2.2.1, matchingWeight_def]
    calc |∑ e ∈ optPlanarMatching n τ (fun e ↦ w e ω), w e ω|
        ≤ ∑ e ∈ optPlanarMatching n τ (fun e ↦ w e ω), |w e ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Fin n × Fin n, |w e ω| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  · have hempty : ¬ (planarMatchingsOfSizeAtLeast n τ).Nonempty := by
      rintro ⟨M, hM⟩
      rw [mem_planarMatchingsOfSizeAtLeast] at hM
      exact hτ (hM.2.trans (Nat.cast_le.mpr hM.1.card_le))
    rw [minWeightPlanarMatching_def]
    split_ifs
    rw [abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `MemLp` membership for `(numPivotalEdges n τ (fun e ↦ w e ω) : ℝ)` on any finite measure
space. -/
theorem memLp_numPivotalEdges {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n : ℕ} (τ : ℝ) (p : ℝ≥0∞) {w : (Fin n × Fin n) → Ω → ℝ}
    (hw_m : ∀ e, Measurable (w e)) :
    MemLp (fun ω ↦ (numPivotalEdges n τ (fun e ↦ w e ω) : ℝ)) p P := by
  have hm : Measurable (fun ω ↦ (numPivotalEdges n τ (fun e ↦ w e ω) : ℝ)) :=
    (measurable_numPivotalEdges n τ).comp (Measurable.of_eval hw_m)
  refine (memLp_const ((n * n : ℕ) : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), numPivotalEdges_def]
  exact_mod_cast (Finset.card_le_univ (pivotalEdges n τ (fun e ↦ w e ω))).trans_eq
    (by simp [Fintype.card_prod])

end UniquenessAndQuantiles

end Papers.arxiv_2504_06999
