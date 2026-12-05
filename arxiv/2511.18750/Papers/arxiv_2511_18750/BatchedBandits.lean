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

public import Papers.arxiv_2511_18750.BatchedBanditDefs
public import Papers.arxiv_2511_18750.BatchedJointCLT
public import TauCeti.Probability.Distributions.Uniform.Basic

import Papers.arxiv_2511_18750.BatchedConcentration
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Batched Bandit Joint Limits, Asymptotic Uniformity, and Instability (Appendix B)

This module proves the Epoch-1 asymptotic Gaussian vector limit, Proposition 1 of Zhang et al.
(2020) on asymptotic uniformity of the Thompson posterior superiority probability, the joint 3-tuple
weak limits for `ε`-greedy ETC, batched UCB, and batched Thompson sampling, and the Appendix B
instability theorems (`lemma-batched-unstable`, `main.tex:1699-1827`) of `arXiv:2511.18750v1`.

## Main declarations

* `Papers.«arxiv-2511.18750».tendstoInDistribution_ep1_zVec`,
  `Papers.«arxiv-2511.18750».prob_stdGaussian_fin2_diag_zero`: Epoch-1 standardized mean CLT and
  null diagonal probability under `stdGaussian (EuclideanSpace ℝ (Fin 2))`.
* `Papers.«arxiv-2511.18750».thompson_postProb_tendstoInDistribution_uniform`: asymptotic
  `U(0, 1)` convergence of `thompsonPostDiffProb` under identical unit-variance arms.
* `Papers.«arxiv-2511.18750».batched_p2_local_of_ep1`,
  `Papers.«arxiv-2511.18750».etcProb2_local`, `Papers.«arxiv-2511.18750».batchedUCBProb2_local`,
  `Papers.«arxiv-2511.18750».thompsonProb2_local`: Epoch-1 locality decompositions.
* `Papers.«arxiv-2511.18750».etc_joint3_tendstoInDistribution`,
  `Papers.«arxiv-2511.18750».ucb_joint3_tendstoInDistribution`,
  `Papers.«arxiv-2511.18750».thompson_joint3_tendstoInDistribution`: joint 3-tuple limits.
* `Papers.«arxiv-2511.18750».etc_batched_unstable`,
  `Papers.«arxiv-2511.18750».ucb_batched_unstable`,
  `Papers.«arxiv-2511.18750».thompson_batched_unstable`,
  `Papers.«arxiv-2511.18750».lemma_batched_unstable`: instability of all three batched policies.

## Source correspondence

* Zhang et al. (2020) Proposition 1 (`main.tex:1803-1808`):
  `thompson_postProb_tendstoInDistribution_uniform`.
* `lemma-batched-unstable` (`main.tex:1718-1827`): `etc_batched_unstable`, `ucb_batched_unstable`,
  `thompson_batched_unstable`, `lemma_batched_unstable`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section BatchedBandits

variable {Ω : Type*}

/-- Epoch-1 joint central limit theorem for the two-arm standardized mean vector
`(Z_{1,0}(T), Z_{1,1}(T))` around `n*_{a,T} = T / 4`. -/
theorem tendstoInDistribution_ep1_zVec [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {μ σ : Fin 2 → ℝ} (hσ : ∀ a, 0 < σ a) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 ![
        √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
        √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have hclt := tendstoInDistribution_empMean_div_sqrt_nStar (K := 2)
    (nPull := fun T a ω ↦ pullCount ep1Act a (T / 2) ω)
    (nStar := fun _ T ↦ (T : ℝ) / 4) hσ htape_law htape_indep hmemLp hmean hvar
    (fun T a ↦ measurable_pullCount ep1Act (T / 2) (fun s _ ↦ hep1_meas s) a)
    (fun _ ↦ tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
    (fun a ε hε ↦ ep1_pullCount_stable_quarter hep1_meas hep1_law hep1_indep a hε)
  refine hclt.congr (fun T ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  ext a; fin_cases a <;> simp [empMean_def]

/-- The diagonal `{x | x₀ - x₁ = 0}` has probability zero under
`stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem prob_stdGaussian_fin2_diag_zero :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))) {x | x.ofLp 0 - x.ofLp 1 = 0} = 0 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.proj 0 - EuclideanSpace.proj 1
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 - x.ofLp 1 = 0} = L ⁻¹' {0} := by
    ext x; simp [L, sub_eq_zero]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin 2))) L
  have hL_ne : L ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      f (WithLp.toLp 2 ![1, -1])) h0
    simp [L] at hval
  have hvar_pos : 0 < Var[L; stdGaussian (EuclideanSpace ℝ (Fin 2))] := by
    rw [variance_dual_stdGaussian]
    exact sq_pos_of_pos (norm_pos_iff.mpr hL_ne)
  have hv_ne : (Var[L; stdGaussian (EuclideanSpace ℝ (Fin 2))]).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr hvar_pos)
  have : NullSingletonClass
      (gaussianReal (∫ x, L x ∂stdGaussian (EuclideanSpace ℝ (Fin 2)))
        (Var[L; stdGaussian (EuclideanSpace ℝ (Fin 2))]).toNNReal) :=
    nullSingletonClass_gaussianReal hv_ne
  rw [hpre, ← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap,
    measure_singleton]

private theorem stdGaussian_fin2_proj_diff_div_sqrt2 :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z.ofLp 0 - z.ofLp 1) / √2) = gaussianReal 0 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, -(1 / √2)]
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) v
  have hL_apply (z : EuclideanSpace ℝ (Fin 2)) : L z = (z.ofLp 0 - z.ofLp 1) / √2 := by
    change inner ℝ v z = (z.ofLp 0 - z.ofLp 1) / √2
    simp only [v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner, RCLike.re_to_real, star_trivial]
    ring
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hL_norm : ‖L‖ = 1 := by simp [L, hv_norm]
  have hvar : Var[L; stdGaussian (EuclideanSpace ℝ (Fin 2))] = 1 := by
    rw [variance_dual_stdGaussian, hL_norm, one_pow]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin 2))) L
  simp only [integral_strongDual_stdGaussian, hvar, Real.toNNReal_one] at hmap
  simpa only [show (fun z ↦ (z.ofLp 0 - z.ofLp 1) / √2) = ⇑L from
    funext fun z ↦ (hL_apply z).symm] using hmap

private theorem stdGaussian_fin2_halfspace_measureReal :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {z | z.ofLp 1 < z.ofLp 0} = 1 / 2 ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {z | z.ofLp 0 < z.ofLp 1} = 1 / 2 := by
  let swapLin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
      invFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let swapL : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.ofBounds swapLin
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        exact le_of_eq (add_comm _ _))
      (fun y ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        exact le_of_eq (add_comm _ _))
  have hswap_apply (z : EuclideanSpace ℝ (Fin 2)) :
      swapL z = WithLp.toLp 2 ![z.ofLp 1, z.ofLp 0] := rfl
  have hpres : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map swapL =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
    stdGaussian_map swapL
  have hpre : swapL ⁻¹' {z | z.ofLp 1 < z.ofLp 0} = {z | z.ofLp 0 < z.ofLp 1} := by
    ext z; simp [hswap_apply]
  have heq : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {z | z.ofLp 1 < z.ofLp 0} =
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {z | z.ofLp 0 < z.ofLp 1} := by
    conv_lhs => rw [← hpres, map_measureReal_apply swapL.continuous.measurable
      (measurableSet_lt (PiLp.continuous_apply 2 _ 1).measurable
        (PiLp.continuous_apply 2 _ 0).measurable), hpre]
  have huniv : {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 1 < z.ofLp 0} ∪
      {z | z.ofLp 0 < z.ofLp 1} ∪ {z | z.ofLp 0 - z.ofLp 1 = 0} = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (z.ofLp 0) (z.ofLp 1) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (sub_eq_zero.mpr h)
    · exact Or.inl (Or.inl h)
  have hdisj : Disjoint {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 1 < z.ofLp 0}
      {z | z.ofLp 0 < z.ofLp 1} :=
    Set.disjoint_left.mpr fun z (h1 : z.ofLp 1 < z.ofLp 0) (h2 : z.ofLp 0 < z.ofLp 1) ↦
      lt_asymm h1 h2
  have hm_eq : (stdGaussian (EuclideanSpace ℝ (Fin 2))) {z | z.ofLp 1 < z.ofLp 0} +
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) {z | z.ofLp 0 < z.ofLp 1} = 1 := by
    have hsum : (stdGaussian (EuclideanSpace ℝ (Fin 2)))
        ({z | z.ofLp 1 < z.ofLp 0} ∪ {z | z.ofLp 0 < z.ofLp 1}) = 1 := by
      have hsub : Set.univ ⊆ ({z : EuclideanSpace ℝ (Fin 2) | z.ofLp 1 < z.ofLp 0} ∪
          {z | z.ofLp 0 < z.ofLp 1}) ∪ {z | z.ofLp 0 - z.ofLp 1 = 0} := fun z _ ↦ by
        rw [huniv]; exact Set.mem_univ z
      have hle : 1 ≤ (stdGaussian (EuclideanSpace ℝ (Fin 2)))
          ({z | z.ofLp 1 < z.ofLp 0} ∪ {z | z.ofLp 0 < z.ofLp 1}) +
          (stdGaussian (EuclideanSpace ℝ (Fin 2))) {z | z.ofLp 0 - z.ofLp 1 = 0} :=
        (measure_univ (μ := stdGaussian (EuclideanSpace ℝ (Fin 2)))).symm ▸
          (measure_mono hsub).trans (measure_union_le _ _)
      rw [prob_stdGaussian_fin2_diag_zero, add_zero] at hle
      exact le_antisymm prob_le_one hle
    rw [← hsum]
    exact (measure_union hdisj
      (measurableSet_lt (PiLp.continuous_apply 2 _ 0).measurable
        (PiLp.continuous_apply 2 _ 1).measurable)).symm
  have hreal_sum : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {z | z.ofLp 1 < z.ofLp 0} +
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {z | z.ofLp 0 < z.ofLp 1} = 1 := by
    have := congrArg ENNReal.toReal hm_eq
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  exact ⟨by linarith, by linarith⟩

private noncomputable def thompsonScalePsi (q : ℝ × ℝ × ℝ) : ℝ :=
  (q.1 / (q.1 + q.2.2)) / √((q.1 + q.2.2)⁻¹ + (q.2.1 + q.2.2)⁻¹)

private theorem thompson_arg_bound {n₀ n₁ T m₀ m₁ μ₀ δ₀ ε M : ℝ}
    (hT_ge : 8 ≤ T) (hδ₀_le : δ₀ ≤ 1 / 2) (hM_pos : 0 < M) (hε : 0 < ε)
    (h4_T : 4 / T < δ₀) (hr0_lt : |n₀ / (T / 4) - 1| < δ₀) (hr1_lt : |n₁ / (T / 4) - 1| < δ₀)
    (hz0_le : |√(T / 4) * (m₀ - μ₀)| < M) (hz1_le : |√(T / 4) * (m₁ - μ₀)| < M)
    (hψ0 : |thompsonScalePsi (n₀ / (T / 4), (n₁ / (T / 4), 4 / T)) - 1 / √2| < ε / (6 * M))
    (hψ1 : |thompsonScalePsi (n₁ / (T / 4), (n₀ / (T / 4), 4 / T)) - 1 / √2| < ε / (6 * M))
    (hbias : 8 * |μ₀| / √T < ε / 3) :
    |((n₀ * m₀ / (n₀ + 1) - n₁ * m₁ / (n₁ + 1)) / √((n₀ + 1)⁻¹ + (n₁ + 1)⁻¹)) -
      (√(T / 4) * (m₀ - μ₀) - √(T / 4) * (m₁ - μ₀)) / √2| < ε := by
  set r₀ := n₀ / (T / 4)
  set r₁ := n₁ / (T / 4)
  set h := 4 / T
  set z₀ := √(T / 4) * (m₀ - μ₀)
  set z₁ := √(T / 4) * (m₁ - μ₀)
  have hT_pos : 0 < T := by linarith
  have hT4_pos : 0 < T / 4 := by positivity
  have hsT4_pos : 0 < √(T / 4) := Real.sqrt_pos.mpr hT4_pos
  have hr0_bd : 1 / 2 ≤ r₀ ∧ r₀ ≤ 3 / 2 := by
    have := abs_lt.mp (lt_of_lt_of_le hr0_lt hδ₀_le); constructor <;> linarith
  have hr1_bd : 1 / 2 ≤ r₁ ∧ r₁ ≤ 3 / 2 := by
    have := abs_lt.mp (lt_of_lt_of_le hr1_lt hδ₀_le); constructor <;> linarith
  have hh_bd : 0 < h ∧ h ≤ 1 / 2 := ⟨by positivity, (div_le_iff₀ hT_pos).mpr (by linarith)⟩
  have hr0h : 0 < r₀ + h := by linarith [hr0_bd.1, hh_bd.1]
  have hr1h : 0 < r₁ + h := by linarith [hr1_bd.1, hh_bd.1]
  set d := √((r₀ + h)⁻¹ + (r₁ + h)⁻¹)
  have hd_ge : 1 ≤ d := by
    rw [← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
    have h1 : (1 / 2 : ℝ) ≤ (r₀ + h)⁻¹ :=
      (le_inv_comm₀ (by positivity) hr0h).mpr (by linarith [hr0_bd.2, hh_bd.2])
    have h2 : (1 / 2 : ℝ) ≤ (r₁ + h)⁻¹ :=
      (le_inv_comm₀ (by positivity) hr1h).mpr (by linarith [hr1_bd.2, hh_bd.2])
    linarith
  have hn0 : n₀ = (T / 4) * r₀ := by dsimp [r₀]; field_simp [hT4_pos.ne']
  have hn1 : n₁ = (T / 4) * r₁ := by dsimp [r₁]; field_simp [hT4_pos.ne']
  have hn01 : n₀ + 1 = (T / 4) * (r₀ + h) := by dsimp [r₀, h]; field_simp [hT4_pos.ne']
  have hn11 : n₁ + 1 = (T / 4) * (r₁ + h) := by dsimp [r₁, h]; field_simp [hT4_pos.ne']
  have hm0 : m₀ = z₀ / √(T / 4) + μ₀ := by dsimp [z₀]; field_simp [hsT4_pos.ne']; ring
  have hm1 : m₁ = z₁ / √(T / 4) + μ₀ := by dsimp [z₁]; field_simp [hsT4_pos.ne']; ring
  have hv_sqrt : √((n₀ + 1)⁻¹ + (n₁ + 1)⁻¹) = d / √(T / 4) := by
    rw [hn01, hn11, show ((T / 4 * (r₀ + h))⁻¹ + (T / 4 * (r₁ + h))⁻¹) =
        (T / 4)⁻¹ * ((r₀ + h)⁻¹ + (r₁ + h)⁻¹) by
          field_simp [hT4_pos.ne', hr0h.ne', hr1h.ne'],
      Real.sqrt_mul (inv_nonneg.mpr hT4_pos.le), Real.sqrt_inv, inv_mul_eq_div]
  have hid : (n₀ * m₀ / (n₀ + 1) - n₁ * m₁ / (n₁ + 1)) / √((n₀ + 1)⁻¹ + (n₁ + 1)⁻¹) -
      (z₀ - z₁) / √2 =
      (thompsonScalePsi (r₀, r₁, h) - 1 / √2) * z₀ -
      (thompsonScalePsi (r₁, r₀, h) - 1 / √2) * z₁ +
      (√(T / 4) * (r₀ / (r₀ + h) - r₁ / (r₁ + h)) * μ₀) / d := by
    have hd_ne : d ≠ 0 := (by linarith : 0 < d).ne'
    have hd0 : √((r₀ + h)⁻¹ + (r₁ + h)⁻¹) = d := rfl
    have hd1 : √((r₁ + h)⁻¹ + (r₀ + h)⁻¹) = d := by rw [add_comm]
    rw [hv_sqrt, hn01, hn11, hn0, hn1, hm0, hm1]
    dsimp [thompsonScalePsi]; rw [hd0, hd1]
    field_simp [hsT4_pos.ne', hT4_pos.ne', hr0h.ne', hr1h.ne', hd_ne]; ring
  have hdiff_c : |r₀ / (r₀ + h) - r₁ / (r₁ + h)| ≤ 4 * h := by
    rw [show r₀ / (r₀ + h) - r₁ / (r₁ + h) = h / (r₁ + h) - h / (r₀ + h) by
      field_simp [hr0h.ne', hr1h.ne']; ring]
    have h1 : |h / (r₁ + h)| ≤ 2 * h := by
      rw [abs_div, abs_of_pos hh_bd.1, abs_of_pos hr1h, div_le_iff₀ hr1h]
      nlinarith [hr1_bd.1, hh_bd.1]
    have h2 : |h / (r₀ + h)| ≤ 2 * h := by
      rw [abs_div, abs_of_pos hh_bd.1, abs_of_pos hr0h, div_le_iff₀ hr0h]
      nlinarith [hr0_bd.1, hh_bd.1]
    exact (abs_sub _ _).trans (by linarith)
  have hbias_lt : |√(T / 4) * (r₀ / (r₀ + h) - r₁ / (r₁ + h)) * μ₀ / d| < ε / 3 := by
    have hcalc : √(T / 4) * (4 * h) = 8 / √T := by
      rw [Real.sqrt_div hT_pos.le, show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      dsimp [h]; field_simp [hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']
      rw [Real.sq_sqrt hT_pos.le]; ring
    have hnum : √(T / 4) * |r₀ / (r₀ + h) - r₁ / (r₁ + h)| * |μ₀| ≤ 8 * |μ₀| / √T := calc
      √(T / 4) * |r₀ / (r₀ + h) - r₁ / (r₁ + h)| * |μ₀|
          ≤ √(T / 4) * (4 * h) * |μ₀| := by gcongr
      _ = 8 * |μ₀| / √T := by rw [hcalc]; ring
    rw [abs_div, abs_of_pos (by linarith : 0 < d), abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ((div_le_self (by positivity) hd_ge).trans hnum).trans_lt hbias
  rw [hid]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_lt ?_
  have h3 : (ε / (6 * M)) * M = ε / 6 := by field_simp [hM_pos.ne']
  have h1' : |(thompsonScalePsi (r₀, r₁, h) - 1 / √2) * z₀| < ε / 6 := by
    rw [abs_mul]; exact (mul_lt_mul' hψ0.le hz0_le (abs_nonneg _) (by positivity)).trans_eq h3
  have h2' : |(thompsonScalePsi (r₁, r₀, h) - 1 / √2) * z₁| < ε / 6 := by
    rw [abs_mul]; exact (mul_lt_mul' hψ1.le hz1_le (abs_nonneg _) (by positivity)).trans_eq h3
  linarith

private theorem thompsonPostDiffProb_sub_cdf_tendsto [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {μ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
      |thompsonPostDiffProb tape ep1Act T ω - cdf (gaussianReal 0 1)
        ((√((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) -
          √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)) / √2)|})
      atTop (𝓝 0) := by
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  have hz := tendstoInDistribution_ep1_zVec (σ := σ) (fun _ ↦ zero_lt_one)
    hep1_meas hep1_law hep1_indep htape_law htape_indep hmemLp hmean
    (fun a ↦ by simpa [σ] using hvar a)
  let ZVec : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun T ω ↦ WithLp.toLp 2 ![
    √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0),
    √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)]
  have hz' : TendstoInDistribution ZVec atTop id (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by simpa [ZVec, σ] using hz
  rw [Metric.tendsto_nhds]; intro η hη
  have htight : Tendsto (fun n : ℕ ↦
      ((stdGaussian (EuclideanSpace ℝ (Fin 2))) {x | (n : ℝ) ≤ ‖x‖}).toReal) atTop (𝓝 0) := by
    have h_ae : Tendsto (fun n : ℕ ↦
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) {x | (n : ℝ) ≤ ‖x‖}) atTop (𝓝 0) := by
      have h_inter : (⋂ n : ℕ, {x : EuclideanSpace ℝ (Fin 2) | (n : ℝ) ≤ ‖x‖}) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_forall, not_le]; exact exists_nat_gt ‖x‖
      rw [← measure_empty (μ := stdGaussian (EuclideanSpace ℝ (Fin 2))), ← h_inter]
      exact tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_le measurable_const continuous_norm.measurable).nullMeasurableSet)
        (fun m n hmn x hx ↦ (Nat.cast_le (α := ℝ).mpr hmn).trans hx) ⟨0, measure_ne_top _ _⟩
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_ae
  obtain ⟨N, hN_prob, hN_pos⟩ :=
    ((htight.eventually (gt_mem_nhds (by positivity : 0 < η / 4))).and
      (eventually_ge_atTop 1)).exists
  let M : ℝ := (N : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  let F : Set (EuclideanSpace ℝ (Fin 2)) := {x | M ≤ ‖x‖}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have hlimsup_F : Filter.limsup (fun T ↦ (P.map (ZVec T)) F) atTop ≤
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) F := by
    simpa [Measure.map_id] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hz'.tendsto hF_closed
  have hF_lt : (stdGaussian (EuclideanSpace ℝ (Fin 2))) F < ENNReal.ofReal (η / 4) := by
    rw [← ofReal_measureReal (s := F)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < η / 4)).mpr hN_prob
  have hev_Z : ∀ᶠ T in atTop, P.real (ZVec T ⁻¹' F) < η / 4 := by
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun T ↦ (P.map (ZVec T)) F) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun T ↦ by
        rw [Measure.map_apply_of_aemeasurable (hz'.forall_aemeasurable T) hF_closed.measurableSet]
        exact prob_le_one)
    filter_upwards [Filter.eventually_lt_of_limsup_lt (hlimsup_F.trans_lt hF_lt) hbdd] with T hT
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable (hz'.forall_aemeasurable T)
      hF_closed.measurableSet]
    exact ENNReal.toReal_lt_of_lt_ofReal hT
  have hψ_cont : ContinuousAt thompsonScalePsi (1, (1, 0)) := by
    have h1 : (1 : ℝ) + 0 ≠ 0 := by norm_num
    refine (ContinuousAt.div continuousAt_fst
      (continuousAt_fst.add (continuousAt_snd.comp continuousAt_snd)) h1).div
      (ContinuousAt.sqrt (((continuousAt_fst.add
        (continuousAt_snd.comp continuousAt_snd)).inv₀ h1).add
        (((continuousAt_fst.comp continuousAt_snd).add
          (continuousAt_snd.comp continuousAt_snd)).inv₀ h1)))
      (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hψ_val : thompsonScalePsi (1, (1, 0)) = 1 / √2 := by
    simp [thompsonScalePsi]; norm_num
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp hψ_cont (ε / (6 * M)) (by positivity)
  let δ₀ : ℝ := min (1 / 2) δ
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) hδ_pos
  have hbias_lim : Tendsto (fun T : ℕ ↦ 8 * |μ 0| / √(T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hev_Z,
    (ep1_pullCount_stable_quarter hep1_meas hep1_law hep1_indep 0 hδ₀_pos).eventually
      (gt_mem_nhds (by positivity : 0 < η / 4)),
    (ep1_pullCount_stable_quarter hep1_meas hep1_law hep1_indep 1 hδ₀_pos).eventually
      (gt_mem_nhds (by positivity : 0 < η / 4)),
    hbias_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)),
    eventually_ge_atTop (max 8 (⌈4 / δ₀⌉₊ + 1))] with T hZT hP0 hP1 hbias hT_ge
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4_T_lt : 4 / (T : ℝ) < δ₀ := by
    have h1 : (4 / δ₀ : ℝ) < (T : ℝ) := lt_of_le_of_lt (Nat.le_ceil (4 / δ₀))
      (by exact_mod_cast (by omega : ⌈4 / δ₀⌉₊ < T))
    exact (div_lt_iff₀ hT_pos).mpr (by rwa [div_lt_iff₀ hδ₀_pos, mul_comm] at h1)
  have h4T_pos : 0 < 4 / (T : ℝ) := div_pos (by norm_num) hT_pos
  let E : Set Ω := {ω | ε ≤ |thompsonPostDiffProb tape ep1Act T ω - cdf (gaussianReal 0 1)
    ((√((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) -
      √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)) / √2)|}
  have h_sub : E ⊆ (ZVec T ⁻¹' F) ∪
      {ω | δ₀ ≤ |(pullCount ep1Act 0 (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1|} ∪
      {ω | δ₀ ≤ |(pullCount ep1Act 1 (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, F, not_or, not_le] at hnot
    rcases hnot with ⟨⟨hZM, hr0⟩, hr1⟩
    have hz₀_le : |√((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0)| < M := by
      have h0_eq : (ZVec T ω).ofLp 0 =
          √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) := rfl
      have hsq : |(ZVec T ω).ofLp 0| ^ 2 ≤ ‖ZVec T ω‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
        linarith [sq_nonneg ((ZVec T ω).ofLp 1)]
      rw [← h0_eq]; nlinarith [abs_nonneg ((ZVec T ω).ofLp 0), norm_nonneg (ZVec T ω)]
    have hz₁_le : |√((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 0)| < M := by
      have h1_eq : (ZVec T ω).ofLp 1 =
          √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) := rfl
      have hsq : |(ZVec T ω).ofLp 1| ^ 2 ≤ ‖ZVec T ω‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
        linarith [sq_nonneg ((ZVec T ω).ofLp 0)]
      rw [hμ, ← h1_eq]; nlinarith [abs_nonneg ((ZVec T ω).ofLp 1), norm_nonneg (ZVec T ω)]
    have hψ_pt {x y : ℝ} (hx : |x - 1| < δ₀) (hy : |y - 1| < δ₀) :
        |thompsonScalePsi (x, (y, 4 / (T : ℝ))) - 1 / √2| < ε / (6 * M) := by
      rw [← hψ_val]; refine hδ_ball ?_
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos h4T_pos]
      exact max_lt (lt_of_lt_of_le hx (min_le_right _ _))
        (max_lt (lt_of_lt_of_le hy (min_le_right _ _))
          (lt_of_lt_of_le h4_T_lt (min_le_right _ _)))
    have hT8 : (8 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans (le_max_left 8 _) hT_ge
    have hdiff_lt := thompson_arg_bound hT8 (min_le_left _ _) hM_pos hε h4_T_lt hr0 hr1
      hz₀_le hz₁_le (hψ_pt hr0 hr1) (hψ_pt hr1 hr0) hbias
    have hlip := abs_cdf_gaussianReal_sub_le 0 one_ne_zero
      ((thompsonPostMean tape ep1Act T 0 ω - thompsonPostMean tape ep1Act T 1 ω) /
        √((thompsonPostVar ep1Act T 0 ω : ℝ) + (thompsonPostVar ep1Act T 1 ω : ℝ)))
      ((√((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) -
        √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)) / √2)
    have hpi : (1 : ℝ) ≤ 2 * π * ((1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_one, mul_one]; linarith [Real.two_le_pi]
    have hc_le : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hpi)
    have harg_lt : |((thompsonPostMean tape ep1Act T 0 ω - thompsonPostMean tape ep1Act T 1 ω) /
        √((thompsonPostVar ep1Act T 0 ω : ℝ) + (thompsonPostVar ep1Act T 1 ω : ℝ))) -
        (√((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) -
          √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)) / √2| < ε := by
      simpa only [thompsonPostMean_def, thompsonPostVar_coe, hμ] using hdiff_lt
    have hlt' : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        |(thompsonPostMean tape ep1Act T 0 ω - thompsonPostMean tape ep1Act T 1 ω) /
          √((thompsonPostVar ep1Act T 0 ω : ℝ) + (thompsonPostVar ep1Act T 1 ω : ℝ)) -
          (√((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) -
            √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)) / √2| < ε :=
      (mul_le_of_le_one_left (abs_nonneg _) hc_le).trans_lt harg_lt
    simp only [E, Set.mem_ofPred_eq] at hω
    rw [thompsonPostDiffProb_eq_cdf] at hω
    exact not_le_of_gt (hlip.trans_lt hlt') hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have htot : P.real E ≤ P.real (ZVec T ⁻¹' F) +
      P.real {ω | δ₀ ≤ |(pullCount ep1Act 0 (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1|} +
      P.real {ω | δ₀ ≤ |(pullCount ep1Act 1 (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1|} :=
    (measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
  exact htot.trans_lt (by linarith)

/-- **Asymptotic Uniformity of Batched Thompson Posterior Probability** (Proposition 1 of
Zhang et al., 2020; `main.tex:1803-1808`): under identical unit-variance arms (`μ 0 = μ 1`,
`variance id (ν a) = 1`), `thompsonPostDiffProb` converges in distribution to `U(0, 1)`. -/
theorem thompson_postProb_tendstoInDistribution_uniform [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {μ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = 1) :
    TendstoInDistribution (thompsonPostDiffProb tape ep1Act) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (uniformMeasure 0 1) := by
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  have hz := tendstoInDistribution_ep1_zVec (σ := σ) (fun _ ↦ zero_lt_one)
    hep1_meas hep1_law hep1_indep htape_law htape_indep hmemLp hmean
    (fun a ↦ by simpa [σ] using hvar a)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    cdf (gaussianReal 0 1) ((z.ofLp 0 - z.ofLp 1) / √2)
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  have hφ_cont : Continuous φ :=
    (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).div_const √2)
  have hφ_dist : TendstoInDistribution
      (fun (T : ℕ) ω ↦ cdf (gaussianReal 0 1)
        ((√((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) -
          √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)) / √2))
      atTop φ (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    (hz.continuous_comp hφ_cont).congr
      (fun T ↦ Eventually.of_forall fun ω ↦ by
        simp only [Function.comp_apply, φ, σ, div_one]; rfl)
      (Eventually.of_forall fun _ ↦ rfl)
  have hlaw_φ : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map φ = uniformMeasure 0 1 := by
    let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z.ofLp 0 - z.ofLp 1) / √2
    have hg₁_meas : Measurable g₁ :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).div_const √2).measurable
    have hφ_eq : φ = cdf (gaussianReal 0 1) ∘ g₁ := rfl
    rw [hφ_eq, ← Measure.map_map (monotone_cdf (gaussianReal 0 1)).measurable hg₁_meas,
      stdGaussian_fin2_proj_diff_div_sqrt2, hasLaw_cdf_gaussianReal_uniformMeasure.map_eq]
  have h_ideal : TendstoInDistribution
      (fun (T : ℕ) ω ↦ cdf (gaussianReal 0 1)
        ((√((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) -
          √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)) / √2))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (uniformMeasure 0 1) := by
    refine ⟨hφ_dist.forall_aemeasurable, aemeasurable_id, ?_⟩
    have heq_law : (⟨(stdGaussian (EuclideanSpace ℝ (Fin 2))).map (φ ∘ id), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(uniformMeasure 0 1).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simpa using hlaw_φ)
    exact heq_law ▸ hφ_dist.tendsto
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_ideal
    (fun T ↦ (measurable_thompsonPostDiffProb htape_meas hep1_meas T).aemeasurable)
    fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    thompsonPostDiffProb_sub_cdf_tendsto hμ hep1_meas hep1_law hep1_indep htape_law
      htape_indep hmemLp hmean hvar hε

/-- General Epoch-1 locality builder: any Epoch-2 probability `p2 T` depending measurably on
`(ep1Act s)_{s < T / 2}` and `(pullCount ep1Act 0 (T / 2), empMean 0, empMean 1)` is measurable
on the local Epoch-1 σ-algebra required by `tendstoInDistribution_batchedFiveTuple`. -/
theorem batched_p2_local_of_ep1
    {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {p2 : ℕ → Ω → ℝ} {F : ℕ → ℕ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ T k, Measurable (fun q : ℝ × ℝ ↦ F T k q.1 q.2))
    (hp2_eq : ∀ T ω, p2 T ω =
      F T (pullCount ep1Act 0 (T / 2) ω)
        (empMean tape ep1Act 0 (T / 2) ω) (empMean tape ep1Act 1 (T / 2) ω)) :
    ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω := by
  intro T k _
  let mLoc : MeasurableSpace Ω :=
    (⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
      ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
       (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))
  let f : Ω → ℝ := fun ω ↦ F T k (tapeMean tape 0 k ω) (tapeMean tape 1 (T / 2 - k) ω)
  have hm_tape : ∀ (a : Fin 2) (r : ℕ),
      (∀ j < r, Measurable[mLoc] (tape a j)) → Measurable[mLoc] (tapeMean tape a r) := by
    intro a r hr
    let _ : MeasurableSpace Ω := mLoc
    by_cases hr0 : r = 0
    · subst hr0; rw [show tapeMean tape a 0 = fun _ ↦ 0 from funext (tapeMean_zero tape a)]
      exact measurable_const
    · rw [show tapeMean tape a r = fun ω ↦ (r : ℝ)⁻¹ * ∑ j ∈ Finset.range r, tape a j ω from
        funext fun ω ↦ by simp [tapeMean_of_pos _ _ (Nat.pos_of_ne_zero hr0), tapeSum_def]]
      exact (Finset.measurable_fun_sum _ fun j hj ↦ hr j (Finset.mem_range.mp hj)).const_mul _
  have hm0 : Measurable[mLoc] (tapeMean tape 0 k) := hm_tape 0 k fun j hj ↦
    (comap_measurable (tape 0 j)).mono ((le_iSup₂ (f := fun r (_ : r < k) ↦
      MeasurableSpace.comap (tape 0 r) inferInstance) j hj).trans
      (le_trans le_sup_left le_sup_right)) le_rfl
  have hm1 : Measurable[mLoc] (tapeMean tape 1 (T / 2 - k)) := hm_tape 1 (T / 2 - k) fun j hj ↦
    (comap_measurable (tape 1 j)).mono ((le_iSup₂ (f := fun r (_ : r < T / 2 - k) ↦
      MeasurableSpace.comap (tape 1 r) inferInstance) j hj).trans
      (le_trans le_sup_right le_sup_right)) le_rfl
  refine ⟨f, (hF_meas T k).comp (hm0.prodMk hm1), fun ω hk ↦ ?_⟩
  have hsum := sum_pullCount ep1Act (T / 2) ω; rw [Fin.sum_univ_two, hk] at hsum
  have hk1 : pullCount ep1Act 1 (T / 2) ω = T / 2 - k := by omega
  rw [hp2_eq T ω, hk]; dsimp [f]; simp [empMean_def, hk, hk1]

/-- Epoch-1 locality for `etcProb2`. -/
theorem etcProb2_local (eps : ℝ)
    (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) :
    ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → etcProb2 eps tape ep1Act T ω = f ω :=
  batched_p2_local_of_ep1 (F := fun _ _ m₀ m₁ ↦ if m₁ < m₀ then 1 - eps / 2 else eps / 2)
    (fun _ _ ↦ Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const measurable_const)
    (fun T ω ↦ etcProb2_def eps tape ep1Act T ω)

/-- Epoch-1 locality for `batchedUCBProb2`. -/
theorem batchedUCBProb2_local (piMax : ℝ)
    (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) :
    ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → batchedUCBProb2 piMax tape ep1Act T ω = f ω :=
  batched_p2_local_of_ep1
    (F := fun T k m₀ m₁ ↦
      if m₁ + √(Real.log ((T / 2 : ℕ) : ℝ) / ((T / 2 - k : ℕ) : ℝ)) <
          m₀ + √(Real.log ((T / 2 : ℕ) : ℝ) / (k : ℝ))
      then piMax else 1 - piMax)
    (fun T k ↦ Measurable.ite
      (measurableSet_lt (measurable_snd.add measurable_const) (measurable_fst.add measurable_const))
      measurable_const measurable_const)
    (fun T ω ↦ by
      have hsum := sum_pullCount ep1Act (T / 2) ω
      rw [Fin.sum_univ_two] at hsum
      have hk1 : pullCount ep1Act 1 (T / 2) ω = T / 2 - pullCount ep1Act 0 (T / 2) ω := by omega
      simp [batchedUCBProb2_def, batchedUCBIndex_def, hk1])

/-- Epoch-1 locality for `thompsonProb2`. -/
theorem thompsonProb2_local (piMin piMax : ℝ)
    (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) :
    ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → thompsonProb2 piMin piMax tape ep1Act T ω = f ω :=
  batched_p2_local_of_ep1
    (F := fun T k m₀ m₁ ↦
      let c := cdf (gaussianReal 0 1)
        (((k : ℝ) * m₀ / ((k : ℝ) + 1) -
          ((T / 2 - k : ℕ) : ℝ) * m₁ / (((T / 2 - k : ℕ) : ℝ) + 1)) /
          √(((k : ℝ) + 1)⁻¹ + (((T / 2 - k : ℕ) : ℝ) + 1)⁻¹))
      if piMax ≤ c then piMax else if piMin < c then c else piMin)
    (fun T k ↦ by
      have hc : Measurable fun q : ℝ × ℝ ↦ cdf (gaussianReal 0 1)
          (((k : ℝ) * q.1 / ((k : ℝ) + 1) -
            ((T / 2 - k : ℕ) : ℝ) * q.2 / (((T / 2 - k : ℕ) : ℝ) + 1)) /
            √(((k : ℝ) + 1)⁻¹ + (((T / 2 - k : ℕ) : ℝ) + 1)⁻¹)) :=
        (monotone_cdf (gaussianReal 0 1)).measurable.comp
          ((((measurable_fst.const_mul _).div_const _).sub
            ((measurable_snd.const_mul _).div_const _)).div_const _)
      exact Measurable.ite (measurableSet_le measurable_const hc) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const hc) hc measurable_const))
    (fun T ω ↦ by
      have hsum := sum_pullCount ep1Act (T / 2) ω
      rw [Fin.sum_univ_two] at hsum
      have hk1 : pullCount ep1Act 1 (T / 2) ω = T / 2 - pullCount ep1Act 0 (T / 2) ω := by omega
      simp [thompsonProb2_def, thompsonPostDiffProb_eq_cdf, thompsonPostMean_def,
        thompsonPostVar_coe, hk1])

/-- Joint 3-tuple limit for `ε`-greedy Explore-Then-Commit (`(Z_{1,0}, Z_{1,1}, p_2)`). -/
theorem etc_joint3_tendstoInDistribution [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {μ σ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) (hσ : ∀ a, 0 < σ a) (hσ_eq : σ 0 = σ 1)
    {ν : Fin 2 → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2) (eps : ℝ) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 ![
        √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
        √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1,
        etcProb2 eps tape ep1Act T ω])
      atTop
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![
        z.ofLp 0, z.ofLp 1, if z.ofLp 1 < z.ofLp 0 then 1 - eps / 2 else eps / 2])
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  let ZVec : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun T ω ↦ WithLp.toLp 2 ![
    √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
    √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1]
  have hz : TendstoInDistribution ZVec atTop id (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    tendstoInDistribution_ep1_zVec hσ hep1_meas hep1_law hep1_indep
      htape_law htape_indep hmemLp hmean hvar
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z.ofLp 0 - z.ofLp 1
  have hh : Continuous h := (PiLp.continuous_apply 2 _ 0).sub (PiLp.continuous_apply 2 _ 1)
  have hzero : ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map id) {x | h x = 0} = 0 := by
    simpa [h] using prob_stdGaussian_fin2_diag_zero
  have hite := tendstoInDistribution_ite_gt hz hh hzero (1 - eps / 2) (eps / 2)
  let Φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦
    WithLp.toLp 2 ![q.1.ofLp 0, q.1.ofLp 1, q.2]
  have hΦ : Continuous Φ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  have hcomp := hite.continuous_comp hΦ
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun T ω ↦
    WithLp.toLp 2 ![(ZVec T ω).ofLp 0, (ZVec T ω).ofLp 1, etcProb2 eps tape ep1Act T ω]
  have hW_aem : ∀ T, AEMeasurable (W T) P := fun T ↦
    (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ by
      fin_cases i
      · exact ((((measurable_empMean htape_meas hep1_meas 0 (T / 2)).sub_const _).const_mul
          _).div_const _).aemeasurable
      · exact ((((measurable_empMean htape_meas hep1_meas 1 (T / 2)).sub_const _).const_mul
          _).div_const _).aemeasurable
      · exact (measurable_etcProb2 eps htape_meas hep1_meas T).aemeasurable)
  refine (tendstoInDistribution_of_tendsto_measure_dist_ge hcomp hW_aem fun ε hε ↦ ?_).congr
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun z ↦ by
      simp [Φ, h, sub_pos])
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with T hT
  have hc_pos : 0 < √((T : ℝ) / 4) / σ 0 :=
    div_pos (Real.sqrt_pos.mpr (by positivity : 0 < (T : ℝ) / 4)) (hσ 0)
  have heq : ∀ ω, W T ω =
      Φ (ZVec T ω, if 0 < h (ZVec T ω) then 1 - eps / 2 else eps / 2) := fun ω ↦ by
    have hiff : empMean tape ep1Act 1 (T / 2) ω < empMean tape ep1Act 0 (T / 2) ω ↔
        0 < h (ZVec T ω) := by
      have hid : h (ZVec T ω) = (√((T : ℝ) / 4) / σ 0) *
          (empMean tape ep1Act 0 (T / 2) ω - empMean tape ep1Act 1 (T / 2) ω) := by
        simp only [h, ZVec, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hμ, hσ_eq]; ring
      rw [hid, mul_pos_iff_of_pos_left hc_pos, sub_pos]
    ext i; fin_cases i <;> simp [W, Φ, etcProb2_def, hiff]
  have h_eq : {ω | ε ≤ dist (W T ω)
      (Φ (ZVec T ω, if 0 < h (ZVec T ω) then 1 - eps / 2 else eps / 2))} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hge ↦ by
      simp only [Set.mem_ofPred_eq] at hge; rw [heq ω, dist_self] at hge
      exact not_lt_of_ge hge hε
  dsimp only [Function.comp_apply]; rw [h_eq, measureReal_empty]

private theorem ep1_pullCount_chebyshev [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P) {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |(pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2|} ≤
      1 / (4 * δ ^ 2 * (m : ℝ)) := by
  let X : ℕ → Ω → ℝ := fun s ω ↦ if ep1Act s ω = 0 then 1 else 0
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦
    Measurable.ite ((measurableSet_singleton (0 : Fin 2)).preimage (hep1_meas s))
      measurable_const measurable_const
  have hX_memLp : ∀ s, MemLp (X s) 2 P := fun s ↦
    (memLp_const (1 : ℝ)).mono' (hX_meas s).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simp only [X, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hX_mean : ∀ s, ∫ ω, X s ω ∂P = 1 / 2 := fun s ↦ by
    have hs_meas : MeasurableSet {ω | ep1Act s ω = 0} :=
      (measurableSet_singleton (0 : Fin 2)).preimage (hep1_meas s)
    have heq : X s = {ω | ep1Act s ω = 0}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : ep1Act s ω = 0 <;> simp [X, h]
    rw [heq, integral_indicator_const _ hs_meas, smul_eq_mul, mul_one, hep1_law s]
  have hX_var : ∀ s, Var[X s; P] = 1 / 4 := fun s ↦ by
    rw [variance_eq_sub (hX_memLp s), hX_mean s, show X s ^ 2 = X s by
      ext ω; simp only [Pi.pow_apply, X]; split_ifs <;> norm_num, hX_mean s]; norm_num
  have hX_ind : iIndepFun X P :=
    hep1_indep.comp (fun _ a ↦ if a = 0 then (1 : ℝ) else 0) fun _ ↦ measurable_of_finite _
  have hsum_eq : (∑ s ∈ Finset.range m, X s) = fun ω ↦ (pullCount ep1Act 0 m ω : ℝ) := by
    ext ω; simp [Finset.sum_apply, pullCount_def, X]
  have hsum_pt : ∀ ω, (pullCount ep1Act 0 m ω : ℝ) = ∑ s ∈ Finset.range m, X s ω := fun ω ↦ by
    simp [pullCount_def, X]
  have hsum_mean : ∫ ω, (pullCount ep1Act 0 m ω : ℝ) ∂P = (m : ℝ) / 2 := by
    simp_rw [hsum_pt]
    rw [integral_finsetSum _ fun s _ ↦ (hX_memLp s).integrable one_le_two]
    simp [hX_mean, div_eq_mul_inv]
  have hsum_var : Var[fun ω ↦ (pullCount ep1Act 0 m ω : ℝ); P] = (m : ℝ) / 4 := by
    rw [← hsum_eq, IndepFun.variance_sum (fun s _ ↦ hX_memLp s)
      (fun s _ t _ hst ↦ hX_ind.indepFun hst)]
    simp [hX_var, div_eq_mul_inv]
  have hpc_memLp : MemLp (fun ω ↦ (pullCount ep1Act 0 m ω : ℝ)) 2 P :=
    (memLp_const (m : ℝ)).mono' (measurable_pullCount_cast hep1_meas 0 m).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (pullCount_le _ _ _ _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcheb := meas_ge_le_variance_div_sq hpc_memLp (show 0 < δ * (m : ℝ) by positivity)
  have hset : {ω | δ ≤ |(pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2|} =
      {ω | δ * (m : ℝ) ≤ |(pullCount ep1Act 0 m ω : ℝ) -
        ∫ ω', (pullCount ep1Act 0 m ω' : ℝ) ∂P|} := by
    ext ω; simp only [Set.mem_ofPred_eq, hsum_mean]
    have hid : (pullCount ep1Act 0 m ω : ℝ) - (m : ℝ) / 2 =
        (m : ℝ) * ((pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2) := by
      field_simp [hm_pos.ne']
    rw [hid, abs_mul, abs_of_pos hm_pos, mul_comm (m : ℝ)]
    exact (mul_le_mul_iff_left₀ hm_pos).symm
  have hreal : P.real {ω | δ ≤ |(pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2|} ≤
      Var[fun ω ↦ (pullCount ep1Act 0 m ω : ℝ); P] / (δ * (m : ℝ)) ^ 2 := by
    rw [hset, Measure.real]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hto
  refine hreal.trans_eq ?_; rw [hsum_var]; field_simp [hm_pos.ne', hδ.ne']

private theorem tendsto_sqrt_log_div_sqrt_sqrt :
    Tendsto (fun x : ℝ ↦ √(Real.log x) / √(√x)) atTop (𝓝 0) := by
  have h_log_id : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ ↦ Real.exp (Real.log y) / (Real.log y) ^ 1) atTop atTop :=
      (Real.tendsto_exp_div_pow_atTop 1).comp Real.tendsto_log_atTop
    have hinv : Tendsto (fun y : ℝ ↦ y / Real.log y) atTop atTop := hexp.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy; simp [Real.exp_log hy])
    simpa [one_div, Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hinv
  have h_sq : Tendsto (fun x : ℝ ↦ Real.log x / √x) atTop (𝓝 0) := by
    have hcomp := (h_log_id.comp Real.tendsto_sqrt_atTop).const_mul 2
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [Function.comp_def]
    rw [show x = (√x) ^ 2 from (Real.sq_sqrt hx.le).symm, Real.log_pow,
      Real.sqrt_sq (Real.sqrt_nonneg _)]
    push_cast; ring
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact Real.sqrt_div (Real.log_nonneg hx) (√x))

private theorem ucb_err_bound {n₀ n₁ m T σ₀ η : ℝ}
    (hm_ge : 1 ≤ m) (hT_le : T ≤ 4 * m) (hT_nn : 0 ≤ T) (hσ0 : 0 < σ₀)
    (hsum : n₀ + n₁ = m) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hbd : |n₀ / m - 1 / 2| < η) :
    |(√(T / 4) / σ₀) * (√(Real.log m / n₀) - √(Real.log m / n₁))| ≤
      (16 / σ₀) * (√(Real.log m) * η) := by
  have hm_pos : 0 < m := by linarith
  have hp0_bd : 1 / 4 ≤ n₀ / m ∧ n₀ / m ≤ 3 / 4 := by
    have := abs_lt.mp hbd; constructor <;> linarith
  have hp1_lt : |n₁ / m - 1 / 2| < η := by
    rwa [show n₁ / m - 1 / 2 = -(n₀ / m - 1 / 2) by field_simp [hm_pos.ne']; linarith, abs_neg]
  have hp1_bd : 1 / 4 ≤ n₁ / m ∧ n₁ / m ≤ 3 / 4 := by
    have := abs_lt.mp hp1_lt; constructor <;> linarith
  have hn0_pos : 0 < n₀ := by have := (le_div_iff₀ hm_pos).mp hp0_bd.1; linarith
  have hn1_pos : 0 < n₁ := by have := (le_div_iff₀ hm_pos).mp hp1_bd.1; linarith
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm_ge
  have hid : (√(T / 4) / σ₀) * (√(Real.log m / n₀) - √(Real.log m / n₁)) =
      (√(T / 4) / σ₀) * √(Real.log m / m) * (√(m / n₀) - √(m / n₁)) := by
    have heq0 : Real.log m / n₀ = (Real.log m / m) * (m / n₀) := by
      field_simp [hm_pos.ne', hn0_pos.ne']
    have heq1 : Real.log m / n₁ = (Real.log m / m) * (m / n₁) := by
      field_simp [hm_pos.ne', hn1_pos.ne']
    rw [heq0, heq1, Real.sqrt_mul (div_nonneg hlog_nn hm_pos.le),
      Real.sqrt_mul (div_nonneg hlog_nn hm_pos.le)]; ring
  have hdiff_sqrt : |√(m / n₀) - √(m / n₁)| ≤ 16 * η := by
    have hsum_ge : 2 ≤ √(m / n₀) + √(m / n₁) := by
      have hn0_le : n₀ ≤ m := by have := (div_le_iff₀ hm_pos).mp hp0_bd.2; linarith
      have hn1_le : n₁ ≤ m := by have := (div_le_iff₀ hm_pos).mp hp1_bd.2; linarith
      have h1 : 1 ≤ √(m / n₀) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hn0_pos).mpr hn0_le)
      have h2 : 1 ≤ √(m / n₁) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hn1_pos).mpr hn1_le)
      linarith
    have hmul_eq : (√(m / n₀) - √(m / n₁)) * (√(m / n₀) + √(m / n₁)) = m / n₀ - m / n₁ := by
      rw [show (√(m / n₀) - √(m / n₁)) * (√(m / n₀) + √(m / n₁)) =
          √(m / n₀) ^ 2 - √(m / n₁) ^ 2 by ring,
        Real.sq_sqrt (div_nonneg hm_pos.le hn0_pos.le),
        Real.sq_sqrt (div_nonneg hm_pos.le hn1_pos.le)]
    have hnum_bd : |m / n₀ - m / n₁| ≤ 32 * η := by
      have hdiv_eq : m / n₀ - m / n₁ =
          ((n₁ / m - 1 / 2) - (n₀ / m - 1 / 2)) / ((n₀ / m) * (n₁ / m)) := by
        field_simp [hm_pos.ne', hn0_pos.ne', hn1_pos.ne']; ring
      have hq0 : 0 < n₀ / m := by linarith [hp0_bd.1]
      have hq1 : 0 < n₁ / m := by linarith [hp1_bd.1]
      rw [hdiv_eq, abs_div, abs_of_pos (mul_pos hq0 hq1), div_le_iff₀ (mul_pos hq0 hq1)]
      have htop : |(n₁ / m - 1 / 2) - (n₀ / m - 1 / 2)| ≤ 2 * η :=
        (abs_sub _ _).trans (by linarith)
      have hbot : (1 / 16 : ℝ) ≤ (n₀ / m) * (n₁ / m) := by nlinarith [hp0_bd.1, hp1_bd.1]
      exact htop.trans ((by ring : 2 * η = (32 * η) * (1 / 16)) ▸
        mul_le_mul_of_nonneg_left hbot (by positivity))
    have hpos_sum : 0 < √(m / n₀) + √(m / n₁) := by linarith
    have hdiv_s : |√(m / n₀) - √(m / n₁)| = |m / n₀ - m / n₁| / (√(m / n₀) + √(m / n₁)) := by
      rw [← hmul_eq, abs_mul, abs_of_pos hpos_sum, mul_div_cancel_right₀ _ hpos_sum.ne']
    rw [hdiv_s, div_le_iff₀ hpos_sum]
    exact hnum_bd.trans ((by ring : 32 * η = (16 * η) * 2) ▸
      mul_le_mul_of_nonneg_left hsum_ge (by positivity))
  have hpre_bd : √(T / 4) * √(Real.log m / m) ≤ √(Real.log m) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ T / 4),
      show (T / 4) * (Real.log m / m) = Real.log m * ((T / 4) / m) by ring]
    exact Real.sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_left ((div_le_one hm_pos).mpr (by linarith)) hlog_nn).trans_eq
        (mul_one _))
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)]
  calc (√(T / 4) / σ₀) * √(Real.log m / m) * |√(m / n₀) - √(m / n₁)|
      ≤ (√(T / 4) / σ₀) * √(Real.log m / m) * (16 * η) := by gcongr
    _ = 16 / σ₀ * (√(T / 4) * √(Real.log m / m)) * η := by ring
    _ ≤ 16 / σ₀ * √(Real.log m) * η := by gcongr
    _ = (16 / σ₀) * (√(Real.log m) * η) := by ring

/-- Joint 3-tuple limit for batched UCB (`(Z_{1,0}, Z_{1,1}, p_2)`). -/
theorem ucb_joint3_tendstoInDistribution [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {μ σ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) (hσ : ∀ a, 0 < σ a) (hσ_eq : σ 0 = σ 1)
    {ν : Fin 2 → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2) (piMax : ℝ) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 ![
        √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
        √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1,
        batchedUCBProb2 piMax tape ep1Act T ω])
      atTop
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![
        z.ofLp 0, z.ofLp 1, if z.ofLp 1 < z.ofLp 0 then piMax else 1 - piMax])
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  let ZVec : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun T ω ↦ WithLp.toLp 2 ![
    √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / σ 0,
    √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / σ 1]
  have hz : TendstoInDistribution ZVec atTop id (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    tendstoInDistribution_ep1_zVec hσ hep1_meas hep1_law hep1_indep
      htape_law htape_indep hmemLp hmean hvar
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z.ofLp 0 - z.ofLp 1
  have hh : Continuous h := (PiLp.continuous_apply 2 _ 0).sub (PiLp.continuous_apply 2 _ 1)
  have hzero : ((stdGaussian (EuclideanSpace ℝ (Fin 2))).map id) {x | h x = 0} = 0 := by
    simpa [h] using prob_stdGaussian_fin2_diag_zero
  let err : ℕ → Ω → ℝ := fun T ω ↦ (√((T : ℝ) / 4) / σ 0) *
    (√(Real.log ((T / 2 : ℕ) : ℝ) / (pullCount ep1Act 0 (T / 2) ω : ℝ)) -
     √(Real.log ((T / 2 : ℕ) : ℝ) / (pullCount ep1Act 1 (T / 2) ω : ℝ)))
  have herr : ∀ δ > 0, Tendsto (fun T ↦ P.real {ω | δ ≤ |err T ω|}) atTop (𝓝 0) := by
    intro δ hδ
    have hdiv_top : Tendsto (fun T : ℕ ↦ ((T / 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by decide))
    have h_rate : Tendsto (fun T : ℕ ↦ (16 / σ 0) * (√(Real.log ((T / 2 : ℕ) : ℝ)) /
        √(√((T / 2 : ℕ) : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_sqrt_log_div_sqrt_sqrt.comp hdiv_top).const_mul (16 / σ 0)
    have h_cheb_lim : Tendsto (fun T : ℕ ↦ 1 / (4 * √((T / 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      rw [show (fun T : ℕ ↦ 1 / (4 * √((T / 2 : ℕ) : ℝ))) =
          fun T ↦ (1 / 4 : ℝ) / √((T / 2 : ℕ) : ℝ) from by ext T; ring]
      exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hdiv_top)
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h_rate.eventually (gt_mem_nhds hδ),
      h_cheb_lim.eventually (gt_mem_nhds hε),
      eventually_ge_atTop 512] with T hT_rate hT_cheb hT512
    let m : ℕ := T / 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by dsimp [m]; omega)
    let η : ℝ := (√(√(m : ℝ)))⁻¹
    have hm_ge_4 : (16 : ℝ) ≤ √(m : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast show 16 ^ 2 ≤ m by omega)
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 4 := by
      have h1 : (4 : ℝ) ≤ √(√(m : ℝ)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
      dsimp [η]; rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    have hcheb := ep1_pullCount_chebyshev hep1_meas hep1_law hep1_indep (by omega : 0 < m) hη_pos
    have hcheb_eq : 1 / (4 * η ^ 2 * (m : ℝ)) = 1 / (4 * √(m : ℝ)) := by
      dsimp [η]; rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']; rw [Real.sq_sqrt hm_pos.le]
    have hsub : {ω | δ ≤ |err T ω|} ⊆
        {ω | η ≤ |(pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2|} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_ofPred_eq, not_le] at hnot hω
      have hsum : (pullCount ep1Act 0 m ω : ℝ) + (pullCount ep1Act 1 m ω : ℝ) = (m : ℝ) := by
        have hs := sum_pullCount ep1Act m ω; rw [Fin.sum_univ_two] at hs; exact_mod_cast hs
      have hTm : (T : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show T ≤ 4 * m by dsimp [m]; omega)
      have herr_bd := ucb_err_bound (by exact_mod_cast (show 1 ≤ m by omega)) hTm
        (Nat.cast_nonneg T) (hσ 0) hsum hη_pos hη_le hnot
      have herr_bd' : |err T ω| ≤ (16 / σ 0) * (√(Real.log (m : ℝ)) / √(√(m : ℝ))) := by
        simpa [err, m, η, ← div_eq_mul_inv] using herr_bd
      exact not_le_of_gt (herr_bd'.trans_lt hT_rate) hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact ((measureReal_mono hsub).trans hcheb).trans_lt (hcheb_eq ▸ hT_cheb)
  have hprob_ne := tendsto_prob_ite_perturb_ne hz hh hzero herr piMax (1 - piMax)
  have hite := tendstoInDistribution_ite_gt hz hh hzero piMax (1 - piMax)
  let Φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦
    WithLp.toLp 2 ![q.1.ofLp 0, q.1.ofLp 1, q.2]
  have hΦ : Continuous Φ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  have hcomp := hite.continuous_comp hΦ
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun T ω ↦
    WithLp.toLp 2 ![(ZVec T ω).ofLp 0, (ZVec T ω).ofLp 1, batchedUCBProb2 piMax tape ep1Act T ω]
  have hW_aem : ∀ T, AEMeasurable (W T) P := fun T ↦
    (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ by
      fin_cases i
      · exact ((((measurable_empMean htape_meas hep1_meas 0 (T / 2)).sub_const _).const_mul
          _).div_const _).aemeasurable
      · exact ((((measurable_empMean htape_meas hep1_meas 1 (T / 2)).sub_const _).const_mul
          _).div_const _).aemeasurable
      · exact (measurable_batchedUCBProb2 piMax htape_meas hep1_meas T).aemeasurable)
  refine (tendstoInDistribution_of_tendsto_measure_dist_ge hcomp hW_aem fun ε hε ↦ ?_).congr
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun z ↦ by
      simp [Φ, h, sub_pos])
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [hprob_ne.eventually (gt_mem_nhds hη), eventually_ge_atTop 4] with T hTp hT4
  have hc_pos : 0 < √((T : ℝ) / 4) / σ 0 :=
    div_pos (Real.sqrt_pos.mpr (by positivity : 0 < (T : ℝ) / 4)) (hσ 0)
  have hsub : {ω | ε ≤ dist (W T ω)
      (Φ (ZVec T ω, if 0 < h (ZVec T ω) then piMax else 1 - piMax))} ⊆
      {ω | (if 0 < h (ZVec T ω) + err T ω then piMax else 1 - piMax) ≠
        (if 0 < h (ZVec T ω) then piMax else 1 - piMax)} := by
    intro ω hω; by_contra heq; simp only [Set.mem_ofPred_eq, not_not] at heq hω
    have hiff : batchedUCBIndex tape ep1Act T 1 ω < batchedUCBIndex tape ep1Act T 0 ω ↔
        0 < h (ZVec T ω) + err T ω := by
      have hid : h (ZVec T ω) + err T ω = (√((T : ℝ) / 4) / σ 0) *
          (batchedUCBIndex tape ep1Act T 0 ω - batchedUCBIndex tape ep1Act T 1 ω) := by
        simp only [h, ZVec, Matrix.cons_val_zero, Matrix.cons_val_one, batchedUCBIndex_def, err]
        rw [hμ, hσ_eq]; ring
      rw [hid, mul_pos_iff_of_pos_left hc_pos, sub_pos]
    have hp_eq : batchedUCBProb2 piMax tape ep1Act T ω =
        if 0 < h (ZVec T ω) then piMax else 1 - piMax := by
      simp only [batchedUCBProb2_def, hiff]; exact heq
    have hvec_eq : W T ω = Φ (ZVec T ω, if 0 < h (ZVec T ω) then piMax else 1 - piMax) := by
      ext i; fin_cases i <;> simp [W, Φ, hp_eq]
    rw [hvec_eq, dist_self] at hω; exact not_le_of_gt hε hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hTp

/-- Joint 3-tuple limit for clipped batched Thompson sampling (`(Z_{1,0}, Z_{1,1}, p_2)`). -/
theorem thompson_joint3_tendstoInDistribution [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {μ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = 1)
    {piMin piMax : ℝ} (hle : piMin ≤ piMax) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 ![
        √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / 1,
        √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / 1,
        thompsonProb2 piMin piMax tape ep1Act T ω])
      atTop
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![
        z.ofLp 0, z.ofLp 1,
        max piMin (min piMax (cdf (gaussianReal 0 1) ((z.ofLp 0 - z.ofLp 1) / √2)))])
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  let ZVec : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun T ω ↦ WithLp.toLp 2 ![
    √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0) / 1,
    √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1) / 1]
  have hz : TendstoInDistribution ZVec atTop id (fun _ ↦ P)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    tendstoInDistribution_ep1_zVec (σ := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      hep1_meas hep1_law hep1_indep htape_law htape_indep hmemLp hmean (by simpa using hvar)
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun z ↦
    WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1,
      max piMin (min piMax (cdf (gaussianReal 0 1) ((z.ofLp 0 - z.ofLp 1) / √2)))]
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  have hΦ_cont : Continuous Φ := by
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
        max piMin (min piMax (cdf (gaussianReal 0 1) ((z.ofLp 0 - z.ofLp 1) / √2))) :=
      continuous_const.max (continuous_const.min
        ((Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).comp
          (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).div_const √2)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  have h_ideal := hz.continuous_comp hΦ_cont
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun T ω ↦
    WithLp.toLp 2 ![(ZVec T ω).ofLp 0, (ZVec T ω).ofLp 1, thompsonProb2 piMin piMax tape ep1Act T ω]
  have hW_aem : ∀ T, AEMeasurable (W T) P := fun T ↦
    (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ by
      fin_cases i
      · exact ((((measurable_empMean htape_meas hep1_meas 0 (T / 2)).sub_const _).const_mul
          _).div_const _).aemeasurable
      · exact ((((measurable_empMean htape_meas hep1_meas 1 (T / 2)).sub_const _).const_mul
          _).div_const _).aemeasurable
      · exact (measurable_thompsonProb2 piMin piMax htape_meas hep1_meas T).aemeasurable)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_ideal hW_aem fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
    (thompsonPostDiffProb_sub_cdf_tendsto hμ hep1_meas hep1_law hep1_indep
      htape_law htape_indep hmemLp hmean hvar hε)
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at hω ⊢
  let z₀ : ℝ := √((T : ℝ) / 4) * (empMean tape ep1Act 0 (T / 2) ω - μ 0)
  let z₁ : ℝ := √((T : ℝ) / 4) * (empMean tape ep1Act 1 (T / 2) ω - μ 1)
  have hdist_eq : dist (W T ω) (Φ (ZVec T ω)) =
      |thompsonProb2 piMin piMax tape ep1Act T ω -
        max piMin (min piMax (cdf (gaussianReal 0 1) ((z₀ - z₁) / √2)))| := by
    rw [dist_eq_norm, ← Real.sqrt_sq (abs_nonneg _), EuclideanSpace.norm_eq]
    congr 1; simp [W, Φ, ZVec, z₀, z₁, Fin.sum_univ_three, sq_abs]
  have hclip_lip : |max piMin (min piMax (thompsonPostDiffProb tape ep1Act T ω)) -
      max piMin (min piMax (cdf (gaussianReal 0 1) ((z₀ - z₁) / √2)))| ≤
      |thompsonPostDiffProb tape ep1Act T ω - cdf (gaussianReal 0 1) ((z₀ - z₁) / √2)| := by
    have h1 (a b : ℝ) : |min piMax a - min piMax b| ≤ |a - b| := by
      simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have h2 (a b : ℝ) : |max piMin a - max piMin b| ≤ |a - b| := by
      simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    exact (h2 _ _).trans (h1 _ _)
  change ε ≤ dist (W T ω) (Φ (ZVec T ω)) at hω
  rw [hdist_eq, thompsonProb2_eq_max_min hle] at hω
  exact hω.trans hclip_lip

private theorem meas_finset_sum_wrt {Ω ι β : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β]
    (s : Finset ι) {f : ι → Ω → β} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] fun ω ↦ ∑ i ∈ s, f i ω :=
  let _ : MeasurableSpace Ω := m; Finset.measurable_fun_sum s hf

private theorem meas_ite_wrt {Ω β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω})
    {f g : Ω → β} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] fun ω ↦ if p ω then f ω else g ω :=
  let _ : MeasurableSpace Ω := m; Measurable.ite hp hf hg

private theorem meas_const_wrt {Ω β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    (b : β) : Measurable[m] fun _ : Ω ↦ b :=
  let _ : MeasurableSpace Ω := m; measurable_const

private theorem measSet_eq_const_wrt {Ω β : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : Ω → β} (hf : Measurable[m] f)
    (b : β) : MeasurableSet[m] {ω | f ω = b} :=
  let _ : MeasurableSpace Ω := m; (measurableSet_singleton b).preimage hf

private theorem unstable_of_p2_two_targets [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p2 : ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2} {U : ℕ → Ω → ℝ}
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    {mPast : MeasurableSpace Ω} (hmPast : mPast ≤ mΩ)
    (hp2_meas : ∀ T, Measurable[mPast] (p2 T))
    (hind_past_U : Indep mPast (⨆ j : ℕ, MeasurableSpace.comap (U j) inferInstance) P)
    {pLo pHi q₀ : ℝ} (hpLH : pLo < pHi) (hq₀ : 0 < q₀)
    (hLo : ∀ δ > 0, ∀ᶠ T in atTop, q₀ ≤ P.real {ω | |p2 T ω - pLo| ≤ δ})
    (hHi : ∀ δ > 0, ∀ᶠ T in atTop, q₀ ≤ P.real {ω | |p2 T ω - pHi| ≤ δ}) :
    ¬ @IsStableBandit 2 Ω mΩ P (fun T a ω ↦ pullCount (batchedAct p2 ep1Act U T) a T ω) := by
  have hpLo_nn : 0 ≤ pLo := by
    by_contra! hneg
    obtain ⟨T, hT⟩ := (hLo ((-pLo) / 2) (by linarith)).exists
    have hpos : 0 < P.real {ω | |p2 T ω - pLo| ≤ (-pLo) / 2} := lt_of_lt_of_le hq₀ hT
    have hne : {ω | |p2 T ω - pLo| ≤ (-pLo) / 2}.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos
    obtain ⟨ω, hω⟩ := hne
    have hω' : |p2 T ω - pLo| ≤ (-pLo) / 2 := hω
    linarith [(abs_le.mp hω').2, (hp2_bounds T ω).1]
  let c₁ : ℝ := 1 / 4 + pLo / 2
  let c₂ : ℝ := 1 / 4 + pHi / 2
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; linarith
  have hc : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have htarget : ∀ pTgt : ℝ,
      (∀ δ > 0, ∀ᶠ T in atTop, q₀ ≤ P.real {ω | |p2 T ω - pTgt| ≤ δ}) →
      ∀ δ > 0, ∀ᶠ T in atTop, q₀ / 2 ≤ P.real {ω |
        |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + pTgt / 2)| ≤ δ} := fun pTgt hpTgt δ hδ ↦ by
    have hconc := batchedAct_pull_div_sub_tendsto (mΩ := mΩ) hp2_bounds hep1_meas hep1_law
      hep1_indep hU_meas hU_law hU_indep hmPast hp2_meas hind_past_U (by positivity : 0 < δ / 2)
    filter_upwards [hpTgt δ hδ, hconc.eventually (gt_mem_nhds (half_pos hq₀))]
      with T hTp hTc
    have hsub : {ω | |p2 T ω - pTgt| ≤ δ} ⊆
        {ω | |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + pTgt / 2)| ≤ δ} ∪
        {ω | δ / 2 ≤ |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + p2 T ω / 2)|} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
      have htri : (pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + pTgt / 2) =
          ((pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
            (1 / 4 + p2 T ω / 2)) + (p2 T ω - pTgt) / 2 := by ring
      have hdiv : |(p2 T ω - pTgt) / 2| = |p2 T ω - pTgt| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + p2 T ω / 2)| < δ / 2 := hnot.2
      have h2 : |p2 T ω - pTgt| / 2 ≤ δ / 2 := by linarith [hω]
      have hlt : |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + pTgt / 2)| < δ :=
        htri ▸ (abs_add_le _ _).trans_lt (by linarith [hdiv, h1, h2])
      exact absurd hlt (not_lt.mpr hnot.1.le)
    have hle := hTp.trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
    linarith [hTc]
  exact instability_of_two_asymptotic_limits (mΩ := mΩ) hc₁ hc (half_pos hq₀)
    (htarget pLo hLo) (htarget pHi hHi)

private theorem unstable_of_p2_factor_two_targets [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p2 : ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2}
    {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hp2_local : ∀ T k, k ≤ T / 2 → ∃ f : Ω → ℝ,
      Measurable[(⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
        ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
         (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance))] f ∧
      ∀ ω, pullCount ep1Act 0 (T / 2) ω = k → p2 T ω = f ω)
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {pLo pHi q₀ : ℝ} (hpLH : pLo < pHi) (hq₀ : 0 < q₀)
    (hLo : ∀ δ > 0, ∀ᶠ T in atTop, q₀ ≤ P.real {ω | |p2 T ω - pLo| ≤ δ})
    (hHi : ∀ δ > 0, ∀ᶠ T in atTop, q₀ ≤ P.real {ω | |p2 T ω - pHi| ≤ δ}) :
    ¬ @IsStableBandit 2 Ω mΩ P (fun T a ω ↦ pullCount (batchedAct p2 ep1Act U T) a T ω) := by
  let mEp1 : MeasurableSpace Ω := ⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance
  let mTape : MeasurableSpace Ω :=
    ⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mPast : MeasurableSpace Ω := mEp1 ⊔ mTape
  have hmEp1 : mEp1 ≤ mΩ := iSup_le fun s ↦ measurable_iff_comap_le.mp (hep1_meas s)
  have hmTape : mTape ≤ mΩ := iSup_le fun p ↦ measurable_iff_comap_le.mp (htape_meas p.1 p.2)
  have hmPast : mPast ≤ mΩ := sup_le hmEp1 hmTape
  have hp2_meas : ∀ T, Measurable[mPast] (p2 T) := fun T ↦ by
    have hpc0 : Measurable[mPast] (pullCount ep1Act 0 (T / 2)) :=
      (@measurable_pullCount 2 Ω mEp1 ep1Act (T / 2)
        (fun s _ ↦ (comap_measurable (ep1Act s)).mono
          (le_iSup (fun r ↦ MeasurableSpace.comap (ep1Act r) inferInstance) s) le_rfl) 0).mono
        le_sup_left le_rfl
    have heq : p2 T = fun ω ↦ ∑ k ∈ Finset.range (T / 2 + 1),
        if hk : k ≤ T / 2 then
          if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk).choose ω else 0
        else 0 := by
      ext ω; rw [Finset.sum_eq_single (pullCount ep1Act 0 (T / 2) ω)]
      · rw [dite_eq_left (pullCount_le ep1Act 0 (T / 2) ω), ite_eq_left rfl]
        exact (hp2_local T _ (pullCount_le _ _ _ _)).choose_spec.2 ω rfl
      · intro k _ hk; split_ifs with h1 h2 <;> [exact absurd h2.symm hk; rfl; rfl]
      · exact fun hnot ↦ absurd
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le _ _ _ _))) hnot
    rw [heq]
    refine meas_finset_sum_wrt mPast (Finset.range (T / 2 + 1)) fun k _ ↦ ?_
    by_cases hk : k ≤ T / 2
    · rw [show (fun ω ↦ if hk' : k ≤ T / 2 then
          if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk').choose ω else 0
        else 0) = fun ω ↦ if pullCount ep1Act 0 (T / 2) ω = k then
          (hp2_local T k hk).choose ω else 0 from funext fun ω ↦ dite_eq_left hk]
      have hm_le : (⨆ s < T / 2, MeasurableSpace.comap (ep1Act s) inferInstance) ⊔
          ((⨆ j < k, MeasurableSpace.comap (tape 0 j) inferInstance) ⊔
           (⨆ j < T / 2 - k, MeasurableSpace.comap (tape 1 j) inferInstance)) ≤ mPast :=
        sup_le ((iSup₂_le fun s _ ↦ le_iSup (fun r ↦
          MeasurableSpace.comap (ep1Act r) inferInstance) s).trans le_sup_left)
          ((sup_le (iSup₂_le fun j _ ↦ le_iSup (fun p : Fin 2 × ℕ ↦
              MeasurableSpace.comap (tape p.1 p.2) inferInstance) (0, j))
            (iSup₂_le fun j _ ↦ le_iSup (fun p : Fin 2 × ℕ ↦
              MeasurableSpace.comap (tape p.1 p.2) inferInstance) (1, j))).trans le_sup_right)
      exact meas_ite_wrt mPast (measSet_eq_const_wrt mPast hpc0 k)
        ((hp2_local T k hk).choose_spec.1.mono hm_le le_rfl) (meas_const_wrt mPast 0)
    · rw [show (fun ω ↦ if hk' : k ≤ T / 2 then
          if pullCount ep1Act 0 (T / 2) ω = k then (hp2_local T k hk').choose ω else 0
        else 0) = fun _ ↦ (0 : ℝ) from funext fun ω ↦ dite_eq_right hk]
      exact meas_const_wrt mPast 0
  have hind := indep_sup_of_indep_right (mΩ := mΩ) hmEp1 hmTape
    (iSup_le fun j ↦ measurable_iff_comap_le.mp (hU_meas j)) hind_ep1_tape_U hind_tape_U
  exact unstable_of_p2_two_targets (mΩ := mΩ) hp2_bounds hep1_meas hep1_law hep1_indep hU_meas
    hU_law hU_indep hmPast hp2_meas hind hpLH hq₀ hLo hHi

private theorem p2_target_prob_of_joint3 [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p2 : ℕ → Ω → ℝ} {pLim : Ω' → ℝ}
    (hp2 : TendstoInDistribution p2 atTop pLim (fun _ ↦ P) P')
    {pTgt q₀ : ℝ}
    (hball : ∀ δ > 0, ENNReal.ofReal q₀ < (P'.map pLim) (Metric.ball pTgt δ)) :
    ∀ δ > 0, ∀ᶠ T in atTop, q₀ ≤ P.real {ω | |p2 T ω - pTgt| ≤ δ} := by
  intro δ hδ
  have hliminf : (P'.map pLim) (Metric.ball pTgt δ) ≤
      Filter.liminf (fun T ↦ (P.map (p2 T)) (Metric.ball pTgt δ)) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp2.tendsto Metric.isOpen_ball
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun T ↦ (P.map (p2 T)) (Metric.ball pTgt δ)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ bot_le)
  filter_upwards [Filter.eventually_lt_of_lt_liminf ((hball δ hδ).trans_le hliminf) hbdd]
    with T hT
  rw [Measure.map_apply_of_aemeasurable (hp2.forall_aemeasurable T)
    Metric.isOpen_ball.measurableSet] at hT
  have hsub : p2 T ⁻¹' Metric.ball pTgt δ ⊆ {ω | |p2 T ω - pTgt| ≤ δ} := fun ω hω ↦ by
    simpa [Metric.mem_ball, Real.dist_eq] using le_of_lt hω
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    (hT.le.trans (measure_mono hsub))

private theorem halfspace_ite_target_prob [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z10 Z11 p2 : ℕ → Ω → ℝ} {a b : ℝ}
    (hjoint : TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 ![Z10 T ω, Z11 T ω, p2 T ω])
      atTop
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, if z.ofLp 1 < z.ofLp 0 then a else b])
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 2)))) :
    (∀ δ > 0, ∀ᶠ T in atTop, (1 / 4 : ℝ) ≤ P.real {ω | |p2 T ω - a| ≤ δ}) ∧
      (∀ δ > 0, ∀ᶠ T in atTop, (1 / 4 : ℝ) ≤ P.real {ω | |p2 T ω - b| ≤ δ}) := by
  let proj2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ v.ofLp 2
  have hproj2 : Continuous proj2 := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hp2 : TendstoInDistribution p2 atTop
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ if z.ofLp 1 < z.ofLp 0 then a else b)
      (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    (hjoint.continuous_comp hproj2).congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ rfl)
  let μ2 := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hm_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      if z.ofLp 1 < z.ofLp 0 then a else b) :=
    Measurable.ite (measurableSet_lt (PiLp.continuous_apply 2 _ 1).measurable
      (PiLp.continuous_apply 2 _ 0).measurable) measurable_const measurable_const
  refine ⟨p2_target_prob_of_joint3 hp2 fun δ hδ ↦ ?_, p2_target_prob_of_joint3 hp2 fun δ hδ ↦ ?_⟩
  · rw [Measure.map_apply hm_meas Metric.isOpen_ball.measurableSet]
    have hsub : {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 1 < z.ofLp 0} ⊆
        (fun z ↦ if z.ofLp 1 < z.ofLp 0 then a else b) ⁻¹' Metric.ball a δ := fun z hz ↦ by
      have hz' : z.ofLp 1 < z.ofLp 0 := hz; simp [hz', Metric.mem_ball, hδ]
    have hhalf : μ2 {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 1 < z.ofLp 0} =
        ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_measureReal (μ := μ2), stdGaussian_fin2_halfspace_measureReal.1]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))
      (hhalf ▸ measure_mono hsub)
  · rw [Measure.map_apply hm_meas Metric.isOpen_ball.measurableSet]
    have hsub : {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 < z.ofLp 1} ⊆
        (fun z ↦ if z.ofLp 1 < z.ofLp 0 then a else b) ⁻¹' Metric.ball b δ := fun z hz ↦ by
      have hz' : z.ofLp 0 < z.ofLp 1 := hz; simp [not_lt_of_gt hz', Metric.mem_ball, hδ]
    have hhalf : μ2 {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 < z.ofLp 1} =
        ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_measureReal (μ := μ2), stdGaussian_fin2_halfspace_measureReal.2]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))
      (hhalf ▸ measure_mono hsub)

/-- **Instability of batched `ε`-greedy ETC (`lemma-batched-unstable`,
`main.tex:1718-1777`)**: for `ε ∈ (0, 2)` with `ε ≠ 1`, `ε`-greedy Explore-Then-Commit is
unstable under identical positive-variance arms. -/
theorem etc_batched_unstable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    {μ σ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) (hσ : ∀ a, 0 < σ a) (hσ_eq : σ 0 = σ 1)
    {ν : Fin 2 → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {eps : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 2) (heps1 : eps ≠ 1) :
    ¬ @IsStableBandit 2 Ω mΩ P
      (fun T a ω ↦ pullCount (batchedAct (etcProb2 eps tape ep1Act) ep1Act U T) a T ω) := by
  have htargets := halfspace_ite_target_prob (etc_joint3_tendstoInDistribution hμ hσ hσ_eq
    hep1_meas hep1_law hep1_indep htape_meas htape_law htape_indep hmemLp hmean hvar eps)
  rcases lt_or_gt_of_ne heps1 with hlt | hgt
  · exact unstable_of_p2_factor_two_targets (fun T ω ↦ etcProb2_mem_Icc heps.1.le heps.2.le _ _ T ω)
      (etcProb2_local eps tape ep1Act) hep1_meas hep1_law hep1_indep htape_meas hU_meas hU_law
      hU_indep hind_ep1_tape_U hind_tape_U (show eps / 2 < 1 - eps / 2 by linarith)
      (by norm_num : (0 : ℝ) < 1 / 4) htargets.2 htargets.1
  · exact unstable_of_p2_factor_two_targets (fun T ω ↦ etcProb2_mem_Icc heps.1.le heps.2.le _ _ T ω)
      (etcProb2_local eps tape ep1Act) hep1_meas hep1_law hep1_indep htape_meas hU_meas hU_law
      hU_indep hind_ep1_tape_U hind_tape_U (show 1 - eps / 2 < eps / 2 by linarith)
      (by norm_num : (0 : ℝ) < 1 / 4) htargets.1 htargets.2

/-- **Instability of batched UCB (`lemma-batched-unstable`, `main.tex:1778-1801`)**: for
`π_max ∈ (1/2, 1]`, batched UCB is unstable under identical positive-variance arms. -/
theorem ucb_batched_unstable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    {μ σ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) (hσ : ∀ a, 0 < σ a) (hσ_eq : σ 0 = σ 1)
    {ν : Fin 2 → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = σ a ^ 2)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {piMax : ℝ} (hpiMax : piMax ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ¬ @IsStableBandit 2 Ω mΩ P
      (fun T a ω ↦ pullCount (batchedAct (batchedUCBProb2 piMax tape ep1Act) ep1Act U T) a T ω) :=
  let htargets := halfspace_ite_target_prob (ucb_joint3_tendstoInDistribution hμ hσ hσ_eq
    hep1_meas hep1_law hep1_indep htape_meas htape_law htape_indep hmemLp hmean hvar piMax)
  unstable_of_p2_factor_two_targets
    (fun T ω ↦ batchedUCBProb2_mem_Icc (by linarith [hpiMax.1]) hpiMax.2 _ _ T ω)
    (batchedUCBProb2_local piMax tape ep1Act) hep1_meas hep1_law hep1_indep htape_meas hU_meas
    hU_law hU_indep hind_ep1_tape_U hind_tape_U (show 1 - piMax < piMax by linarith [hpiMax.1])
    (by norm_num : (0 : ℝ) < 1 / 4) htargets.2 htargets.1

/-- **Instability of clipped batched Thompson sampling (`lemma-batched-unstable`,
`main.tex:1802-1827`)**: for `0 < π_min < π_max < 1`, clipped batched Thompson sampling is
unstable under identical unit-variance arms. -/
theorem thompson_batched_unstable [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ}
    {U : ℕ → Ω → ℝ} {μ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = 1)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {piMin piMax : ℝ} (hpiMin : 0 < piMin) (hlt : piMin < piMax) (hpiMax : piMax < 1) :
    ¬ @IsStableBandit 2 Ω mΩ P
      (fun T a ω ↦ pullCount (batchedAct (thompsonProb2 piMin piMax tape ep1Act) ep1Act U T)
        a T ω) := by
  have hunif := thompson_postProb_tendstoInDistribution_uniform hμ hep1_meas hep1_law hep1_indep
    htape_meas htape_law htape_indep hmemLp hmean hvar
  let clip : ℝ → ℝ := fun u ↦ max piMin (min piMax u)
  have hclip_cont : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hp2_dist : TendstoInDistribution (thompsonProb2 piMin piMax tape ep1Act) atTop clip
      (fun _ ↦ P) (uniformMeasure 0 1) :=
    (hunif.continuous_comp hclip_cont).congr (fun T ↦ Eventually.of_forall fun ω ↦
      (thompsonProb2_eq_max_min hlt.le tape ep1Act T ω).symm) (Eventually.of_forall fun _ ↦ rfl)
  let q₀ : ℝ := min (piMin / 2) ((1 - piMax) / 4)
  have hq₀ : 0 < q₀ := lt_min (half_pos hpiMin) (by linarith)
  have hLo : ∀ δ > 0, ∀ᶠ T in atTop, q₀ ≤ P.real {ω | |thompsonProb2 piMin piMax tape ep1Act T ω -
      piMin| ≤ δ} := p2_target_prob_of_joint3 hp2_dist fun δ hδ ↦ by
    rw [Measure.map_apply hclip_cont.measurable Metric.isOpen_ball.measurableSet]
    have hsub : Set.Iio piMin ⊆ clip ⁻¹' Metric.ball piMin δ := fun u (hu : u < piMin) ↦ by
      have hclip : clip u = piMin := by
        dsimp [clip]; rw [min_eq_right (hu.le.trans hlt.le), max_eq_left hu.le]
      simp [hclip, Metric.mem_ball, hδ]
    have hm_iio : (uniformMeasure 0 1) (Set.Iio piMin) = ENNReal.ofReal piMin := by
      simpa using uniformMeasure_Iio zero_lt_one (hlt.le.trans hpiMax.le)
    exact ((ENNReal.ofReal_lt_ofReal_iff hpiMin).mpr
      ((min_le_left _ _).trans_lt (by linarith))).trans_le (hm_iio ▸ measure_mono hsub)
  have hHi : ∀ δ > 0, ∀ᶠ T in atTop, q₀ ≤ P.real {ω | |thompsonProb2 piMin piMax tape ep1Act T ω -
      piMax| ≤ δ} := p2_target_prob_of_joint3 hp2_dist fun δ hδ ↦ by
    rw [Measure.map_apply hclip_cont.measurable Metric.isOpen_ball.measurableSet]
    let u₀ : ℝ := (piMax + 1) / 2
    have hsub : Set.Ici u₀ ⊆ clip ⁻¹' Metric.ball piMax δ := fun u hu ↦ by
      have hu' : piMax ≤ u := (show piMax ≤ u₀ by dsimp [u₀]; linarith).trans hu
      have hclip : clip u = piMax := by
        dsimp [clip]; rw [min_eq_left hu', max_eq_right hlt.le]
      simp [hclip, Metric.mem_ball, hδ]
    have hm_ici : (uniformMeasure 0 1) (Set.Ici u₀) = ENNReal.ofReal ((1 - piMax) / 2) := by
      rw [uniformMeasure_Ici zero_lt_one (by dsimp [u₀]; linarith), sub_zero, div_one]
      congr 1; dsimp [u₀]; ring
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
      ((min_le_right _ _).trans_lt (by linarith))).trans_le (hm_ici ▸ measure_mono hsub)
  exact unstable_of_p2_factor_two_targets
    (fun T ω ↦ thompsonProb2_mem_Icc hpiMin.le hlt.le hpiMax.le _ _ T ω)
    (thompsonProb2_local piMin piMax tape ep1Act) hep1_meas hep1_law hep1_indep htape_meas
    hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U hlt hq₀ hLo hHi

/-- **Instability of batched bandit policies (`lemma-batched-unstable`, `main.tex:1718-1827`)**:
under identical unit-variance arms, batched `ε`-greedy ETC (`ε ∈ (0, 2) \ {1}`), batched UCB
(`π_max ∈ (1/2, 1]`), and clipped batched Thompson sampling (`0 < π_min < π_max < 1`) are all
unstable. -/
theorem lemma_batched_unstable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ep1Act : ℕ → Ω → Fin 2} {tape : Fin 2 → ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ}
    {μ : Fin 2 → ℝ} (hμ : μ 0 = μ 1) {ν : Fin 2 → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)]
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (htape_meas : ∀ a j, Measurable (tape a j))
    (htape_law : ∀ a j, HasLaw (tape a j) (ν a) P)
    (htape_indep : iIndepFun (fun p : Fin 2 × ℕ ↦ tape p.1 p.2) P)
    (hmemLp : ∀ a, MemLp id 2 (ν a))
    (hmean : ∀ a, ∫ x, x ∂(ν a) = μ a)
    (hvar : ∀ a, variance id (ν a) = 1)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    (hind_ep1_tape_U : Indep (⨆ s, MeasurableSpace.comap (ep1Act s) inferInstance)
      ((⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) ⊔
        (⨆ j, MeasurableSpace.comap (U j) inferInstance)) P)
    (hind_tape_U : Indep (⨆ p : Fin 2 × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (⨆ j, MeasurableSpace.comap (U j) inferInstance) P)
    {eps piMaxUCB piMinTS piMaxTS : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 2) (heps1 : eps ≠ 1)
    (hpiMaxUCB : piMaxUCB ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hpiMinTS : 0 < piMinTS) (hltTS : piMinTS < piMaxTS) (hpiMaxTS : piMaxTS < 1) :
    (¬ @IsStableBandit 2 Ω mΩ P
      (fun T a ω ↦ pullCount (batchedAct (etcProb2 eps tape ep1Act) ep1Act U T) a T ω)) ∧
    (¬ @IsStableBandit 2 Ω mΩ P
      (fun T a ω ↦ pullCount (batchedAct (batchedUCBProb2 piMaxUCB tape ep1Act) ep1Act U T)
        a T ω)) ∧
    (¬ @IsStableBandit 2 Ω mΩ P
      (fun T a ω ↦ pullCount (batchedAct (thompsonProb2 piMinTS piMaxTS tape ep1Act) ep1Act U T)
        a T ω)) :=
  ⟨etc_batched_unstable hμ (fun _ ↦ zero_lt_one) rfl hep1_meas hep1_law hep1_indep
      htape_meas htape_law htape_indep hmemLp hmean (fun a ↦ by simpa using hvar a)
      hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U heps heps1,
    ucb_batched_unstable hμ (fun _ ↦ zero_lt_one) rfl hep1_meas hep1_law hep1_indep
      htape_meas htape_law htape_indep hmemLp hmean (fun a ↦ by simpa using hvar a)
      hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U hpiMaxUCB,
    thompson_batched_unstable hμ hep1_meas hep1_law hep1_indep htape_meas htape_law htape_indep
      hmemLp hmean hvar hU_meas hU_law hU_indep hind_ep1_tape_U hind_tape_U
      hpiMinTS hltTS hpiMaxTS⟩

end BatchedBandits

end Papers.arxiv_2511_18750
