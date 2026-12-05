module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krisanu Sarkar, "Learning Beyond Euclid:
   Curvature-Adaptive Generalization for Neural Networks on Manifolds", arXiv:2507.02999 (v1),
   https://arxiv.org/abs/2507.02999. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02999.Rademacher

import PaperLib.Geometry.Riemannian.FlatTorus
import PaperLib.Geometry.Riemannian.LipschitzSmoothApprox
import PaperLib.Geometry.Riemannian.NashChartFrame
import PaperLib.Probability.EmpiricalProcess.TorusFourierRademacher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Dimension $d = 2$ Torus Reduction and Unified Theorem 3 (`arXiv:2507.02999v1`)

Completes Theorem 3 (`\label{thm:rademacher}`) from Krisanu Sarkar, *Learning Beyond Euclid:
Curvature-Adaptive Generalization for Neural Networks on Manifolds* (`arXiv:2507.02999v1`,
Section 3.3 and Appendix Proof of Theorem 3):

1. **Dimension $d = 2$ partition-of-unity torus reduction**: because the $d = 2$ truncated Dudley
   integral diverges by an extra $\sqrt{\log n}$ factor (`Errata.lean`), we establish the
   $\mathcal{O}(n^{-1/2} \sqrt{2 \log(L \sqrt{n}) + \psi(\kappa_{\max}, L)})$ rate directly on
   every compact smooth boundaryless Riemannian $2$-manifold using a finite smooth partition of
   unity subordinate to adapted charts mapped into `UnitAddTorus (Fin 2)` and the Fourier–Fejér
   Rademacher bound `TorusFourierRademacher`.
2. **Unified $d \ge 2$ Theorem 3**: combines the $d = 2$ torus reduction and the $d \ge 3$ Dudley
   rate cleanly for both `curvaturePenalty` and `negCurvaturePenalty`.

## Main declarations (in `Papers.«arxiv-2507.02999»`)

- `populationRademacherComplexity_le_of_dim_two`
- `populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_two`
- `populationRademacherComplexity_isBigO_rademacherRateTerm`
- `populationRademacherComplexity_isBigO_negCurvaturePenalty`

## Source correspondence

- `main.tex` (`arXiv:2507.02999v1`): lines 124–135
  (`\label{thm:rademacher}`), line 488 (`negCurvaturePenalty`), and lines 557–568.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_02999

open Asymptotics Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  ProbabilityTheory Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  TauCeti Topology

/-! ### Dimension $d = 2$ Partition-of-Unity Torus Reduction & Unified Theorem 3 -/

section DimTwoRademacher

private lemma nonempty_of_isProb {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] : Nonempty M := by
  by_contra hne
  have h0 : μ (univ : Set M) = 0 := by
    rw [univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty]
  exact zero_ne_one (h0.symm.trans measure_univ)

private lemma p_out_not_mem_torusBall :
    UnitAddTorus.ofEuclidean 2 (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]) ∉
      UnitAddTorus.torusBall 0 (1 / 4) := by
  intro hmem
  rw [UnitAddTorus.mem_torusBall_iff] at hmem
  obtain ⟨v, hv_lt, hv_eq⟩ := hmem
  rw [zero_add] at hv_eq
  have h0 : ((v.ofLp 0 : UnitAddCircle)) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    simpa [UnitAddTorus.ofEuclidean_apply] using congrFun hv_eq 0
  have hsub : ((v.ofLp 0 - 1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    simpa [QuotientAddGroup.mk_sub] using sub_eq_zero.mpr h0
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp hsub)
  have hv0 : |v.ofLp 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hk_lt : |(k : ℝ)| < 1 := by
    have hlt := abs_lt.mp (hv0.trans_lt hv_lt)
    have h1 : |v.ofLp 0 - 1 / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← hk, zsmul_eq_mul, mul_one] at h1
    exact h1
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_lt)
  have hveq : v.ofLp 0 = 1 / 2 := by
    have : v.ofLp 0 - 1 / 2 = 0 := by rw [← hk, hk0, zero_zsmul]
    linarith
  linarith [(abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).symm ▸ hveq ▸ hv0]

private lemma norm_euclideanTwo_le_sqrt_two_mul_dist_torus
    {z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    (hz₁ : z₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))
    (hz₂ : z₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    ‖z₁ - z₂‖ ≤ √2 * dist (UnitAddTorus.ofEuclidean 2 z₁) (UnitAddTorus.ofEuclidean 2 z₂) := by
  have hnorm1 : ‖z₁‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz₁
  have hnorm2 : ‖z₂‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz₂
  have hdiff_le : ‖z₁ - z₂‖ ≤ 1 / 2 := (norm_sub_le z₁ z₂).trans (by linarith)
  have hcoord : ∀ j : Fin 2, |z₁.ofLp j - z₂.ofLp j| ≤
      dist (UnitAddTorus.ofEuclidean 2 z₁) (UnitAddTorus.ofEuclidean 2 z₂) := fun j ↦ by
    have hj_le : |(z₁ - z₂).ofLp j| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) j
    have hj_half : |(z₁ - z₂).ofLp j| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one]; exact hj_le.trans hdiff_le
    have hnorm_eq : ‖((z₁ - z₂).ofLp j : UnitAddCircle)‖ = |(z₁ - z₂).ofLp j| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hj_half
    have hdist_j : |(z₁.ofLp j - z₂.ofLp j)| =
        dist (UnitAddTorus.ofEuclidean 2 z₁ j) (UnitAddTorus.ofEuclidean 2 z₂ j) := by
      rw [dist_eq_norm, UnitAddTorus.ofEuclidean_apply, UnitAddTorus.ofEuclidean_apply,
        ← QuotientAddGroup.mk_sub, ← PiLp.sub_apply]
      exact hnorm_eq.symm
    exact hdist_j ▸
      dist_le_pi_dist (UnitAddTorus.ofEuclidean 2 z₁) (UnitAddTorus.ofEuclidean 2 z₂) j
  let d := dist (UnitAddTorus.ofEuclidean 2 z₁) (UnitAddTorus.ofEuclidean 2 z₂)
  have hd_nn : 0 ≤ d := dist_nonneg
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ (√2 * d) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt zero_le_two]
    have h0 := (sq_le_sq₀ (abs_nonneg (z₁.ofLp 0 - z₂.ofLp 0)) hd_nn).mpr (hcoord 0)
    have h1 := (sq_le_sq₀ (abs_nonneg (z₁.ofLp 1 - z₂.ofLp 1)) hd_nn).mpr (hcoord 1)
    rw [sq_abs] at h0 h1
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hd_nn)).mp hsq

private lemma dist_torus_ge_of_mem_ball_not_mem_torusBall
    {z₁ : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hz₁ : ‖z₁‖ ≤ 1 / 4 - δ)
    {p₂ : UnitAddTorus (Fin 2)} (hp₂ : p₂ ∉ UnitAddTorus.torusBall 0 (1 / 4)) :
    δ / √2 ≤ dist (UnitAddTorus.ofEuclidean 2 z₁) p₂ := by
  let t : Fin 2 → ℝ := fun j ↦
    ((AddCircle.equivIoc (1 : ℝ) (-1 / 2) (p₂ j - UnitAddTorus.ofEuclidean 2 z₁ j) :
      Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) : ℝ)
  have ht_mem : ∀ j : Fin 2, t j ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := fun j ↦ by
    simpa [t, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
      (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (p₂ j - UnitAddTorus.ofEuclidean 2 z₁ j)).2
  have ht_abs : ∀ j : Fin 2, |t j| ≤ 1 / 2 := fun j ↦
    abs_le.mpr ⟨by linarith [(ht_mem j).1], (ht_mem j).2⟩
  have ht_coe : ∀ j : Fin 2, (t j : UnitAddCircle) = p₂ j - UnitAddTorus.ofEuclidean 2 z₁ j :=
    fun j ↦ AddCircle.coe_equivIoc
  have ht_le_dist : ∀ j : Fin 2, |t j| ≤ dist (UnitAddTorus.ofEuclidean 2 z₁) p₂ := fun j ↦ by
    have hnorm : |t j| = ‖(t j : UnitAddCircle)‖ :=
      ((AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
        (by simpa [abs_one] using ht_abs j)).symm
    rw [hnorm, ht_coe j, ← dist_eq_norm, dist_comm]
    exact dist_le_pi_dist _ _ j
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 t
  have hof_add : UnitAddTorus.ofEuclidean 2 (z₁ + v) = p₂ := by
    rw [UnitAddTorus.ofEuclidean_add]
    ext j
    rw [Pi.add_apply, UnitAddTorus.ofEuclidean_apply, UnitAddTorus.ofEuclidean_apply]
    change (z₁.ofLp j : UnitAddCircle) + (t j : UnitAddCircle) = p₂ j
    rw [ht_coe j, UnitAddTorus.ofEuclidean_apply]
    exact add_sub_cancel _ _
  have hz₁v_ge : 1 / 4 ≤ ‖z₁ + v‖ := by
    by_contra hlt
    push Not at hlt
    exact hp₂ (UnitAddTorus.mem_torusBall_iff.mpr ⟨z₁ + v, hlt, by rw [zero_add, hof_add]⟩)
  have hv_ge_δ : δ ≤ ‖v‖ := by
    have htri : ‖z₁ + v‖ ≤ ‖z₁‖ + ‖v‖ := norm_add_le z₁ v
    linarith
  have hv_le : ‖v‖ ≤ √2 * dist (UnitAddTorus.ofEuclidean 2 z₁) p₂ := by
    have hsq : ‖v‖ ^ 2 ≤ (√2 * dist (UnitAddTorus.ofEuclidean 2 z₁) p₂) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt zero_le_two]
      have h0 := (sq_le_sq₀ (abs_nonneg (t 0)) dist_nonneg).mpr (ht_le_dist 0)
      have h1 := (sq_le_sq₀ (abs_nonneg (t 1)) dist_nonneg).mpr (ht_le_dist 1)
      rw [sq_abs] at h0 h1
      simp only [v, Real.norm_eq_abs, sq_abs]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp hsq
  rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
  linarith [mul_comm √2 (dist (UnitAddTorus.ofEuclidean 2 z₁) p₂)]

private lemma lift_torus_of_lipschitz_chart
    {M : Type*} [MetricSpace M]
    {W : Set M} {φ' : EuclideanSpace ℝ (Fin 2) → M} {ψ' : M → EuclideanSpace ℝ (Fin 2)}
    {χ : M → ℝ} {C_χ K δ L B : ℝ}
    (hC_χ : 0 ≤ C_χ) (hK : 0 ≤ K) (hδ : 0 < δ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hχ_range : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχ_supp : tsupport χ ⊆ W)
    (hχ_lip : ∀ x y : M, |χ x - χ y| ≤ C_χ * dist x y)
    (hψ_ball : ∀ x ∈ W, ψ' x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))
    (hφψ : ∀ x ∈ W, φ' (ψ' x) = x)
    (hψφ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4), ψ' (φ' z) = z)
    (hφ_lip : ∀ z₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
      ∀ z₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
      dist (φ' z₁) (φ' z₂) ≤ 2 * K * ‖z₁ - z₂‖)
    (hψ_margin : ∀ x ∈ tsupport χ, ‖ψ' x‖ ≤ 1 / 4 - δ) :
    ∃ (L_T : ℝ) (τ : M → UnitAddTorus (Fin 2)),
      0 ≤ L_T ∧
      ∀ f ∈ Metric.lipschitzBoundedBySet M L B,
        ∃ F ∈ Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L_T B,
          ∀ x : M, F (τ x) = χ x * f x := by
  classical
  let L_T : ℝ := max (√2 * (2 * K * (L + C_χ * B))) (B * √2 / δ)
  have hL_T_nn : 0 ≤ L_T := le_trans (by positivity) (le_max_right _ _)
  let p_out : UnitAddTorus (Fin 2) :=
    UnitAddTorus.ofEuclidean 2 (WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2])
  let τ : M → UnitAddTorus (Fin 2) := fun x ↦
    if hx : x ∈ W then UnitAddTorus.ofEuclidean 2 (ψ' x) else p_out
  refine ⟨L_T, τ, hL_T_nn, fun f hf ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    if z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) then χ (φ' z) * f (φ' z) else 0
  let F : UnitAddTorus (Fin 2) → ℝ := fun p ↦
    if hp : p ∈ UnitAddTorus.torusBall 0 (1 / 4) then
      g (UnitAddTorus.mem_torusBall_iff.mp hp).choose
    else 0
  have hF_eval : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
      F (UnitAddTorus.ofEuclidean 2 z) = g z := fun z hz ↦ by
    have hz_norm : ‖z‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hmem : UnitAddTorus.ofEuclidean 2 z ∈ UnitAddTorus.torusBall 0 (1 / 4) :=
      UnitAddTorus.mem_torusBall_iff.mpr ⟨z, hz_norm, zero_add _⟩
    dsimp only [F]
    split_ifs
    have hch := (UnitAddTorus.mem_torusBall_iff.mp hmem).choose_spec
    have hinj := UnitAddTorus.injOn_add_ofEuclidean_ball (0 : UnitAddTorus (Fin 2))
      (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    have hch_ball : (UnitAddTorus.mem_torusBall_iff.mp hmem).choose ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
      simpa [Metric.mem_ball, dist_zero_right] using hch.1
    have heq : (UnitAddTorus.mem_torusBall_iff.mp hmem).choose = z :=
      hinj hch_ball hz (by simpa [zero_add] using hch.2)
    rw [heq]
  have hF_out : ∀ p ∉ UnitAddTorus.torusBall 0 (1 / 4), F p = 0 := fun p hp ↦ by
    dsimp only [F]
    split_ifs
    rfl
  have hχf_bdd : ∀ x, |χ x * f x| ≤ B := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (hχ_range x).1]
    exact ((mul_le_mul_of_nonneg_right (hχ_range x).2 (abs_nonneg _)).trans_eq
      (one_mul _)).trans (hf.1 x)
  have hχf_lip : ∀ x y : M, |χ x * f x - χ y * f y| ≤ (L + C_χ * B) * dist x y := fun x y ↦ by
    have hid : χ x * f x - χ y * f y = χ x * (f x - f y) + (χ x - χ y) * f y := by ring
    rw [hid]
    calc |χ x * (f x - f y) + (χ x - χ y) * f y|
        ≤ |χ x * (f x - f y)| + |(χ x - χ y) * f y| := abs_add_le _ _
      _ = |χ x| * |f x - f y| + |χ x - χ y| * |f y| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (L * dist x y) + (C_χ * dist x y) * B := by
          gcongr
          · rw [abs_of_nonneg (hχ_range x).1]; exact (hχ_range x).2
          · exact hf.2 x y
          · exact hχ_lip x y
          · exact hf.1 y
      _ = (L + C_χ * B) * dist x y := by ring
  have hg_bdd : ∀ z, |g z| ≤ B := fun z ↦ by
    dsimp only [g]; split_ifs
    · exact hχf_bdd _
    · simpa using hB
  have hg_zero_of_gt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
      1 / 4 - δ < ‖z‖ → g z = 0 := fun z hz hnorm ↦ by
    dsimp only [g]; split_ifs
    have hnot : φ' z ∉ tsupport χ := fun hmem ↦ by
      have hle := hψ_margin (φ' z) hmem
      rw [hψφ z hz] at hle
      linarith
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hF_lip_one_out : ∀ {p₁ p₂ : UnitAddTorus (Fin 2)},
      p₁ ∈ UnitAddTorus.torusBall 0 (1 / 4) → p₂ ∉ UnitAddTorus.torusBall 0 (1 / 4) →
      |F p₁ - F p₂| ≤ L_T * dist p₁ p₂ := fun {p₁ p₂} hp₁ hp₂ ↦ by
    rw [hF_out p₂ hp₂, sub_zero]
    obtain ⟨z₁, hz₁_norm, rfl⟩ := UnitAddTorus.mem_torusBall_iff.mp hp₁
    have hz₁ : z₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
      simpa [Metric.mem_ball, dist_zero_right] using hz₁_norm
    rw [zero_add, hF_eval z₁ hz₁]
    by_cases hmargin : ‖z₁‖ ≤ 1 / 4 - δ
    · have hdist := dist_torus_ge_of_mem_ball_not_mem_torusBall hmargin hp₂
      have hL : B * √2 / δ ≤ L_T := le_max_right _ _
      calc |g z₁| ≤ B := hg_bdd z₁
        _ = (B * √2 / δ) * (δ / √2) := by field_simp [hδ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
        _ ≤ L_T * dist (UnitAddTorus.ofEuclidean 2 z₁) p₂ :=
            mul_le_mul hL hdist (by positivity) hL_T_nn
    · push Not at hmargin
      rw [hg_zero_of_gt z₁ hz₁ hmargin, abs_zero]
      exact mul_nonneg hL_T_nn dist_nonneg
  refine ⟨F, ⟨fun p ↦ ?_, fun p₁ p₂ ↦ ?_⟩, fun x ↦ ?_⟩
  · by_cases hp : p ∈ UnitAddTorus.torusBall 0 (1 / 4)
    · obtain ⟨z, hz_norm, rfl⟩ := UnitAddTorus.mem_torusBall_iff.mp hp
      have hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
        simpa [Metric.mem_ball, dist_zero_right] using hz_norm
      rw [zero_add, hF_eval z hz]; exact hg_bdd z
    · rw [hF_out p hp, abs_zero]; exact hB
  · by_cases hp₁ : p₁ ∈ UnitAddTorus.torusBall 0 (1 / 4) <;>
      by_cases hp₂ : p₂ ∈ UnitAddTorus.torusBall 0 (1 / 4)
    · obtain ⟨z₁, hz₁_norm, rfl⟩ := UnitAddTorus.mem_torusBall_iff.mp hp₁
      obtain ⟨z₂, hz₂_norm, rfl⟩ := UnitAddTorus.mem_torusBall_iff.mp hp₂
      have hz₁ : z₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
        simpa [Metric.mem_ball, dist_zero_right] using hz₁_norm
      have hz₂ : z₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
        simpa [Metric.mem_ball, dist_zero_right] using hz₂_norm
      rw [zero_add, zero_add, hF_eval z₁ hz₁, hF_eval z₂ hz₂]
      dsimp only [g]
      split_ifs
      calc |χ (φ' z₁) * f (φ' z₁) - χ (φ' z₂) * f (φ' z₂)|
          ≤ (L + C_χ * B) * dist (φ' z₁) (φ' z₂) := hχf_lip _ _
        _ ≤ (L + C_χ * B) * (2 * K * ‖z₁ - z₂‖) :=
            mul_le_mul_of_nonneg_left (hφ_lip z₁ hz₁ z₂ hz₂) (by positivity)
        _ ≤ (L + C_χ * B) * (2 * K * (√2 * dist (UnitAddTorus.ofEuclidean 2 z₁)
              (UnitAddTorus.ofEuclidean 2 z₂))) := by
            gcongr; exact norm_euclideanTwo_le_sqrt_two_mul_dist_torus hz₁ hz₂
        _ = (√2 * (2 * K * (L + C_χ * B))) * dist (UnitAddTorus.ofEuclidean 2 z₁)
              (UnitAddTorus.ofEuclidean 2 z₂) := by ring
        _ ≤ L_T * dist (UnitAddTorus.ofEuclidean 2 z₁) (UnitAddTorus.ofEuclidean 2 z₂) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · exact hF_lip_one_out hp₁ hp₂
    · rw [abs_sub_comm, dist_comm]; exact hF_lip_one_out hp₂ hp₁
    · rw [hF_out p₁ hp₁, hF_out p₂ hp₂, sub_self, abs_zero]
      exact mul_nonneg hL_T_nn dist_nonneg
  · by_cases hxW : x ∈ W
    · have hτ : τ x = UnitAddTorus.ofEuclidean 2 (ψ' x) := by dsimp only [τ]; split_ifs; rfl
      have hx_ball := hψ_ball x hxW
      rw [hτ, hF_eval (ψ' x) hx_ball]
      dsimp only [g]
      split_ifs
      rw [hφψ x hxW]
    · have hτ : τ x = p_out := by dsimp only [τ]; split_ifs; rfl
      rw [hτ, hF_out p_out p_out_not_mem_torusBall]
      have hnot : x ∉ tsupport χ := fun hmem ↦ hxW (hχ_supp hmem)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

private lemma empiricalRademacherComplexity_sum_le {M : Type*} {k n : ℕ}
    (χ : Fin k → M → ℝ) (hsum : ∀ x : M, ∑ i : Fin k, χ i x = 1)
    {ℱ : Set (M → ℝ)} {B : ℝ} (hB : 0 ≤ B) (hχ_nonneg : ∀ i x, 0 ≤ χ i x)
    (hχ_le : ∀ i x, χ i x ≤ 1) (hbdd : ∀ f ∈ ℱ, ∀ x : M, |f x| ≤ B) (S : Fin n → M) :
    empiricalRademacherComplexity ℱ S ≤
      ∑ i : Fin k, empiricalRademacherComplexity ((fun f x ↦ χ i x * f x) '' ℱ) S := by
  rcases eq_empty_or_nonempty ℱ with rfl | hne
  · simp [empiricalRademacherComplexity_empty]
  · rw [empiricalRademacherComplexity_def]
    simp_rw [empiricalRademacherComplexity_def]
    have hpt : ∀ ε : Fin n → ℤˣ,
        sSup ((fun f : M → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ j : Fin n, ((ε j : ℤ) : ℝ) * f (S j)) '' ℱ) ≤
          ∑ i : Fin k, sSup ((fun g : M → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ j : Fin n, ((ε j : ℤ) : ℝ) * g (S j)) '' ((fun f x ↦ χ i x * f x) '' ℱ)) := by
      intro ε
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      have hterm : (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin n, ((ε j : ℤ) : ℝ) * f (S j) =
          ∑ i : Fin k, (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ j : Fin n, ((ε j : ℤ) : ℝ) * (χ i (S j) * f (S j)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, hsum (S j), one_mul]
      dsimp only
      rw [hterm]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbdd_i : BddAbove ((fun g : M → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
          ∑ j : Fin n, ((ε j : ℤ) : ℝ) * g (S j)) '' ((fun f x ↦ χ i x * f x) '' ℱ)) := by
        refine ⟨B, ?_⟩
        rintro _ ⟨g, ⟨f', hf', rfl⟩, rfl⟩
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [hB]
        · rw [Fintype.card_fin]
          have hcard : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          calc ((n : ℝ)⁻¹ * ∑ j : Fin n, ((ε j : ℤ) : ℝ) * (χ i (S j) * f' (S j)))
              ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, |((ε j : ℤ) : ℝ) * (χ i (S j) * f' (S j))| := by
                gcongr; exact le_abs_self _
            _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, B := by
                gcongr with j
                rw [abs_mul, abs_mul]
                have hε : |((ε j : ℤ) : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
                rw [hε, one_mul, abs_of_nonneg (hχ_nonneg i (S j))]
                exact ((mul_le_mul_of_nonneg_right (hχ_le i (S j)) (abs_nonneg _)).trans_eq
                  (one_mul _)).trans (hbdd f' hf' (S j))
            _ = B := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn0)]
      exact le_csSup hbdd_i ⟨_, mem_image_of_mem _ hf, rfl⟩
    exact (Finset.expect_le_expect fun ε _ ↦ hpt ε).trans_eq (Finset.expect_sum_comm _ _ _)

private lemma norm_map_le_of_basis_inner_sum_le
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] V) {M_g : ℝ}
    (hsum : ∑ i : Fin d, ∑ j : Fin d,
      |inner ℝ (L (EuclideanSpace.basisFun (Fin d) ℝ i))
        (L (EuclideanSpace.basisFun (Fin d) ℝ j))| ≤ M_g)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖L u‖ ≤ √(max M_g 0) * ‖u‖ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let K : ℝ := √(max M_g 0)
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hK_sq : K ^ 2 = max M_g 0 := Real.sq_sqrt (le_max_right _ _)
  have hu_exp : u = ∑ i : Fin d, u i • b i := by
    ext j; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hLu : L u = ∑ i : Fin d, u i • L (b i) := by
    conv_lhs => rw [hu_exp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul L (u i) (b i)
  have hsq : ‖L u‖ ^ 2 ≤ (K * ‖u‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hLu, sum_inner]
    have hexp_sq :
        (∑ i, inner ℝ (u i • L (b i)) (∑ j, u j • L (b j))) =
          ∑ i, ∑ j, u i * u j * inner ℝ (L (b i)) (L (b j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hexp_sq, mul_pow, hK_sq]
    calc ∑ i, ∑ j, u i * u j * inner ℝ (L (b i)) (L (b j))
        ≤ ∑ i, ∑ j, |u i * u j * inner ℝ (L (b i)) (L (b j))| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ i, ∑ j, (‖u‖ * ‖u‖) * |inner ℝ (L (b i)) (L (b j))| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hui : |u i| ≤ ‖u‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
          have huj : |u j| ≤ ‖u‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
          exact mul_le_mul_of_nonneg_right (mul_le_mul hui huj (abs_nonneg _) (norm_nonneg _))
            (abs_nonneg _)
      _ = ‖u‖ ^ 2 * ∑ i, ∑ j, |inner ℝ (L (b i)) (L (b j))| := by
          simp_rw [← Finset.mul_sum]; rw [sq]
      _ ≤ ‖u‖ ^ 2 * max M_g 0 :=
          mul_le_mul_of_nonneg_left (hsum.trans (le_max_left M_g 0)) (sq_nonneg _)
      _ = max M_g 0 * ‖u‖ ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK_nn (norm_nonneg _))).mp hsq

/-- Finite-sample Fourier–Fejér Rademacher bound on any compact smooth boundaryless Riemannian
2-manifold (`Module.finrank ℝ E = 2`): there exist manifold-and-class constants $C_1, C_2 \ge 0$
such that $\mathrm{Rad}_n(\mathcal{F}) \le (C_1 + C_2 \sqrt{1 + \log n}) / \sqrt{n}$ for all
$n \ge 1$. -/
theorem populationRademacherComplexity_le_of_dim_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim2 : Module.finrank ℝ E = 2)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {n : ℕ}, 0 < n →
      populationRademacherComplexity (Fin n) μ ℱ ≤
        (C₁ + C₂ * √(1 + Real.log (n : ℝ))) / √(n : ℝ) := by
  classical
  have _ : Nonempty M := nonempty_of_isProb μ
  have hdim1 : 1 ≤ Module.finrank ℝ E := by omega
  let Fd := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e₂ : Fd ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim2)
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have hchart : ∀ p : M, ∃ (W : Set M) (φ' : EuclideanSpace ℝ (Fin 2) → M)
      (ψ' : M → EuclideanSpace ℝ (Fin 2)) (K : ℝ),
      0 ≤ K ∧ IsOpen W ∧ p ∈ W ∧
      ContinuousOn ψ' W ∧
      (∀ x ∈ W, ψ' x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) ∧
      (∀ x ∈ W, φ' (ψ' x) = x) ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4), ψ' (φ' z) = z) ∧
      (∀ z₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ∀ z₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        dist (φ' z₁) (φ' z₂) ≤ 2 * K * ‖z₁ - z₂‖) := by
    intro p
    obtain ⟨W, φ, ψ, _, _, hW_open, hpW, hφ_cd, hψ_cd, _, hψ_ball, hψφ, hφψ, hg_cd, _, _⟩ :=
      exists_nash_adapted_chart (I := I) (M := M) hdim1 p
    let dφ := mfderiv 𝓘(ℝ, Fd) I φ
    let gsum : Fd → ℝ := fun z ↦ ∑ i, ∑ j, |inner ℝ (dφ z (b i)) (dφ z (b j))|
    have hgsum_cont : ContinuousOn gsum (Metric.closedBall 0 (1 / 2)) :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        ((hg_cd i j).continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))).abs
    obtain ⟨M_g, hM_g⟩ :=
      (isCompact_closedBall (0 : Fd) (1 / 2)).exists_bound_of_continuousOn hgsum_cont
    let K : ℝ := √(max M_g 0)
    have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
    have hK_sq : K ^ 2 = max M_g 0 := Real.sq_sqrt (le_max_right _ _)
    have hderiv_bd : ∀ z ∈ Metric.closedBall (0 : Fd) (1 / 2), ∀ u : Fd,
        ‖dφ z u‖ ≤ K * ‖u‖ := fun z hz u ↦ by
      have hg_nn : 0 ≤ gsum z :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hz_bd : gsum z ≤ M_g := by
        simpa [Real.norm_of_nonneg hg_nn] using hM_g z hz
      exact norm_map_le_of_basis_inner_sum_le (dφ z) hz_bd u
    have hφ_ball_lip : ∀ w₁ ∈ Metric.ball (0 : Fd) (1 / 2),
        ∀ w₂ ∈ Metric.ball (0 : Fd) (1 / 2),
        dist (φ w₁) (φ w₂) ≤ K * ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦ by
      have hseg_half : segment ℝ w₁ w₂ ⊆ Metric.ball (0 : Fd) (1 / 2) :=
        (convex_ball (0 : Fd) (1 / 2)).segment_subset hw₁ hw₂
      have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I) (M := M)
        (f := φ) (a := w₁) (b := w₂) (C := K * ‖w₂ - w₁‖)
        (fun z hz ↦ (hφ_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (by norm_num) (hseg_half hz)))).of_le (by simp))
        (fun z hz ↦ hderiv_bd z (Metric.ball_subset_closedBall (hseg_half hz)) (w₂ - w₁))
      have hdist := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_nn (norm_nonneg _))).mp
        (edist_dist (φ w₁) (φ w₂) ▸ hed)
      rwa [norm_sub_rev] at hdist
    let φ' : EuclideanSpace ℝ (Fin 2) → M := fun z ↦ φ ((2 : ℝ) • e₂.symm z)
    let ψ' : M → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • e₂ (ψ x)
    have h2_map : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        (2 : ℝ) • e₂.symm z ∈ Metric.ball (0 : Fd) (1 / 2) := fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two,
        e₂.symm.norm_map]
      have hz' : ‖z‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      linarith
    refine ⟨W, φ', ψ', K, hK_nn, hW_open, hpW,
      (e₂.continuous.comp_continuousOn hψ_cd.continuousOn).const_smul (1 / 2 : ℝ),
      fun x hxW ↦ ?_, fun x hxW ↦ ?_, fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      dsimp only [ψ']
      rw [norm_smul, Real.norm_of_nonneg (by positivity), e₂.norm_map]
      have hx' : ‖ψ x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hψ_ball x hxW
      linarith
    · dsimp only [φ', ψ']
      rw [map_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
        e₂.symm_apply_apply, hφψ x hxW]
    · dsimp only [φ', ψ']
      have hw1 : (2 : ℝ) • e₂.symm z ∈ Metric.ball (0 : Fd) 1 :=
        Metric.ball_subset_ball (by norm_num) (h2_map z hz)
      rw [hψφ _ hw1, map_smul, e₂.apply_symm_apply, smul_smul]
      norm_num
    · have hle := hφ_ball_lip _ (h2_map z₁ hz₁) _ (h2_map z₂ hz₂)
      refine hle.trans_eq ?_
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two, ← map_sub, e₂.symm.norm_map]
      ring
  choose W_pt φ_pt ψ_pt K_pt hK_nn hW_open hpW hψ_cont hψ_ball hφψ hψφ hφ_lip using hchart
  obtain ⟨t, htcov⟩ := isCompact_univ.elim_finite_subcover W_pt hW_open fun p _ ↦
    mem_iUnion.mpr ⟨p, hpW p⟩
  let idx : Fin t.card ≃ {p : M // p ∈ t} := t.equivFin.symm
  let c : Fin t.card → M := fun i ↦ (idx i).1
  have hcov_fin : (univ : Set M) ⊆ ⋃ i : Fin t.card, W_pt (c i) := fun x hx ↦ by
    obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp (htcov hx)
    exact mem_iUnion.mpr ⟨idx.symm ⟨p, hpt⟩, by simpa [c] using hxp⟩
  obtain ⟨χ, hχ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : Fin t.card ↦ W_pt (c i)) (fun i ↦ hW_open (c i)) hcov_fin
  have hχ_sum : ∀ x : M, ∑ i : Fin t.card, χ i x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact χ.sum_eq_one (mem_univ x)
  have hchart_i : ∀ i : Fin t.card, ∃ (L_i : ℝ) (τ_i : M → UnitAddTorus (Fin 2)),
      0 ≤ L_i ∧ ∀ f ∈ ℱ, ∃ F ∈ Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L_i B,
        ∀ x : M, F (τ_i x) = χ i x * f x := fun i ↦ by
    have hgrad_cont : Continuous fun x : M ↦ ‖mvfderiv I (χ i) x‖ := by
      have heq : (fun x : M ↦ ‖mvfderiv I (χ i) x‖) =
          fun x : M ↦ ‖mfderiv I 𝓘(ℝ, ℝ) (χ i) x‖ :=
        funext fun x ↦ (TauCeti.Manifold.norm_mfderiv_eq_norm_mvfderiv (χ i) x).symm
      rw [heq]
      exact continuous_norm_mfderiv ((χ i).contMDiff.of_le (by simp))
    obtain ⟨C₀, hC₀⟩ := (isCompact_univ.image hgrad_cont).bddAbove
    let C_χ : ℝ := max C₀ 1
    have hC_χ_pos : 0 < C_χ := zero_lt_one.trans_le (le_max_right _ _)
    let C_χ_nn : ℝ≥0 := ⟨C_χ, hC_χ_pos.le⟩
    have hC_χ_ne0 : C_χ_nn ≠ 0 := by
      intro h0; have := congrArg NNReal.toReal h0; exact hC_χ_pos.ne' this
    have hχ_lip : ∀ x y : M, |χ i x - χ i y| ≤ C_χ * dist x y := fun x y ↦ by
      have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist
        (I := I) (f := (χ i : M → ℝ)) ((χ i).contMDiff.of_le (by simp))
        hC_χ_ne0 (fun z v ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          have hmv : ‖mvfderiv I (χ i) z v‖ ≤ C_χ * ‖v‖ := by
            have hnz : ‖mvfderiv I (χ i) z‖ ≤ C_χ :=
              ((hC₀ ⟨z, mem_univ z, rfl⟩).trans (le_max_left _ _))
            exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hnz
              (norm_nonneg _))
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_χ_nn.coe_nonneg]
          exact ENNReal.ofReal_le_ofReal hmv) x y
      rw [← IsRiemannianManifold.out (I := I) x y, edist_dist, edist_dist,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_χ_nn.coe_nonneg] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_χ_pos.le dist_nonneg)).mp hed
    have hts_compact : IsCompact (tsupport (χ i)) := (isClosed_tsupport _).isCompact
    have hK_euc_compact : IsCompact (ψ_pt (c i) '' tsupport (χ i)) :=
      hts_compact.image_of_continuousOn ((hψ_cont (c i)).mono (hχ_sub i))
    have hmargin : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport (χ i), ‖ψ_pt (c i) x‖ ≤ 1 / 4 - δ := by
      rcases (ψ_pt (c i) '' tsupport (χ i)).eq_empty_or_nonempty with hemp | hne_img
      · refine ⟨1 / 8, by norm_num, fun x hx ↦ ?_⟩
        exfalso; have : ψ_pt (c i) x ∈ (∅ : Set _) := hemp ▸ ⟨x, hx, rfl⟩; exact this
      · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
          hK_euc_compact.exists_isMaxOn hne_img continuous_norm.continuousOn
        obtain ⟨x₀, hx₀, rfl⟩ := hz₀_mem
        have hz₀_lt : ‖ψ_pt (c i) x₀‖ < 1 / 4 := by
          simpa [Metric.mem_ball, dist_zero_right] using hψ_ball (c i) x₀ (hχ_sub i hx₀)
        refine ⟨(1 / 4 - ‖ψ_pt (c i) x₀‖) / 2, by linarith, fun x hx ↦ ?_⟩
        have hle : ‖ψ_pt (c i) x‖ ≤ ‖ψ_pt (c i) x₀‖ := hz₀_max ⟨x, hx, rfl⟩
        linarith
    obtain ⟨δ_i, hδ_pos, hδ_margin⟩ := hmargin
    obtain ⟨L_i, τ_i, hL_i, hF_i⟩ := lift_torus_of_lipschitz_chart hC_χ_pos.le (hK_nn (c i))
      hδ_pos hL hB (fun x ↦ ⟨χ.nonneg i x, χ.le_one i x⟩) (hχ_sub i) hχ_lip
      (hψ_ball (c i)) (hφψ (c i)) (hψφ (c i)) (hφ_lip (c i)) hδ_margin
    exact ⟨L_i, τ_i, hL_i, fun f hf ↦ hF_i f (hℱ hf)⟩
  choose L_i τ_i hL_i hF_i using hchart_i
  let C₁ : ℝ := 12 * (t.card : ℝ) * B
  let C₂ : ℝ := 12 * ∑ i : Fin t.card, L_i i
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hL_i i)
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, fun {n} hn ↦ ?_⟩
  have hsep : HasCountablePointwiseDense ℱ :=
    hasCountablePointwiseDense_of_subset_lipschitzSet (hℱ.trans fun _ hf ↦ hf.2)
  have hmeas : ∀ f ∈ ℱ, Measurable f := fun f hf ↦
    (Metric.continuous_of_mem_lipschitzSet (hℱ hf).2).measurable
  have hbdd : ∀ f ∈ ℱ, ∀ z : M, |f z| ≤ B := fun f hf z ↦ (hℱ hf).1 z
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [populationRademacherComplexity_eq_of_pointwiseDense μ (Fin n) hsub hbdd hlim,
    populationRademacherComplexity_def]
  refine (integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd μ hcnt
      (fun f hf ↦ hmeas f (hsub hf)) hB fun f hf ↦ hbdd f (hsub hf))
    (integrable_const ((C₁ + C₂ * √(1 + Real.log (n : ℝ))) / √(n : ℝ))) fun S ↦ ?_).trans_eq
      (by simp [MeasureTheory.integral_const, probReal_univ])
  rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim S]
  have hsum_le := empiricalRademacherComplexity_sum_le (fun i x ↦ χ i x) hχ_sum hB
    (fun i x ↦ χ.nonneg i x) (fun i x ↦ χ.le_one i x) hbdd S
  have hpiece : ∀ i : Fin t.card,
      empiricalRademacherComplexity ((fun f x ↦ χ i x * f x) '' ℱ) S ≤
        12 * (B + L_i i * √(1 + Real.log (n : ℝ))) / √(n : ℝ) := fun i ↦ by
    let 𝒢_T := Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) (L_i i) B
    have heval_sub : (fun (g : M → ℝ) (j : Fin n) ↦ g (S j)) '' ((fun f x ↦ χ i x * f x) '' ℱ) ⊆
        (fun (F : UnitAddTorus (Fin 2) → ℝ) (j : Fin n) ↦ F (τ_i i (S j))) '' 𝒢_T := by
      rintro _ ⟨g, ⟨f, hf, rfl⟩, rfl⟩
      obtain ⟨F, hF_mem, hF_eq⟩ := hF_i i f hf
      exact ⟨F, hF_mem, funext fun j ↦ hF_eq (S j)⟩
    have hrad_sub : empiricalRademacherComplexity ((fun f x ↦ χ i x * f x) '' ℱ) S ≤
        empiricalRademacherComplexity 𝒢_T (fun j : Fin n ↦ τ_i i (S j)) := by
      rcases eq_empty_or_nonempty ℱ with rfl | hne
      · rw [image_empty, empiricalRademacherComplexity_empty]
        exact empiricalRademacherComplexity_nonneg ⟨B, fun F hF j ↦ hF.1 _⟩
      · rw [empiricalRademacherComplexity_eq_rademacherComplexity,
          empiricalRademacherComplexity_eq_rademacherComplexity,
          rademacherComplexity_def, rademacherComplexity_def]
        refine Finset.expect_le_expect fun ε _ ↦ csSup_le (((hne.image _).image _).image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        have hbdd_T : BddAbove ((fun (v : Fin n → ℝ) ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ j : Fin n, ((ε j : ℤ) : ℝ) * v j) ''
            ((fun (F : UnitAddTorus (Fin 2) → ℝ) (j : Fin n) ↦ F (τ_i i (S j))) '' 𝒢_T)) := by
          refine ⟨B, ?_⟩
          rintro _ ⟨w, ⟨F, hF, rfl⟩, rfl⟩
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          rw [Fintype.card_fin]
          calc (n : ℝ)⁻¹ * ∑ j : Fin n, ((ε j : ℤ) : ℝ) * F (τ_i i (S j))
              ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, |((ε j : ℤ) : ℝ) * F (τ_i i (S j))| := by
                gcongr; exact le_abs_self _
            _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, B := by
                gcongr with j
                rw [abs_mul]
                have hε : |((ε j : ℤ) : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h]
                rw [hε, one_mul]; exact hF.1 _
            _ = B := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn0]
        exact le_csSup hbdd_T ⟨v, heval_sub hv, rfl⟩
    exact hrad_sub.trans
      (empiricalRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le (hL_i i) hB hn _)
  refine hsum_le.trans ((Finset.sum_le_sum fun i _ ↦ hpiece i).trans_eq ?_)
  have hterm_eq : ∀ i : Fin t.card,
      12 * (B + L_i i * √(1 + Real.log (n : ℝ))) / √(n : ℝ) =
        12 * B / √(n : ℝ) + (12 * √(1 + Real.log (n : ℝ)) / √(n : ℝ)) * L_i i :=
    fun i ↦ by ring
  simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  dsimp only [C₁, C₂]
  ring

/-- Asymptotic $\mathcal{O}\!\left(n^{-1/2}\sqrt{2\log(L\sqrt{n}) + \psi(\kappa_{\max}, L)}\right)$
rate bound for `populationRademacherComplexity` on compact smooth boundaryless Riemannian
2-manifolds (`main.tex:132`). -/
theorem populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim2 : Module.finrank ℝ E = 2)
    (κ_max : ℝ) (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    (fun n : ℕ ↦ populationRademacherComplexity (Fin n) μ ℱ) =O[atTop]
      (fun n : ℕ ↦ rademacherRateTerm (Module.finrank ℝ E) κ_max L n) := by
  have _ : Nonempty M := nonempty_of_isProb μ
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    populationRademacherComplexity_le_of_dim_two (I := I) hdim2 μ hL.le hB hℱ
  let C_total : ℝ := C₁ + C₂ * √(2 + 2 * |Real.log L|)
  refine Asymptotics.IsBigO.of_bound C_total ?_
  let N₀ : ℕ := max 2 (max (Nat.ceil (1 / L ^ 2) + 1)
    (Nat.ceil ((2 / L) ^ 2) + 1))
  rw [eventually_atTop]
  refine ⟨N₀, fun n hnN ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hnN
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hLsn_ge2 : 2 ≤ L * √(n : ℝ) := by
    have h1 : (Nat.ceil ((2 / L) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hnN
    have h2 : (2 / L) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by linarith)
    have h3 : 2 / L ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / L)]
      exact Real.sqrt_le_sqrt h2
    exact ((div_le_iff₀ hL).mp h3).trans_eq (mul_comm _ _)
  have hlogLsn_ge : (1 / 2 : ℝ) ≤ Real.log (L * √(n : ℝ)) := by
    have h2e : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := h1 ▸ Real.exp_one_lt_three.trans (by norm_num)
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2
    have hle := Real.log_le_log (Real.exp_pos _) (h2e.le.trans hLsn_ge2)
    rwa [Real.log_exp] at hle
  have harg_ge1 : 1 ≤ (2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L := by
    linarith [curvaturePenalty_nonneg (κ := κ_max) hL.le]
  have hsqrt_ge1 : 1 ≤ √((2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt harg_ge1
  have hlog_eq : 1 + Real.log (n : ℝ) =
      1 - 2 * Real.log L + 2 * Real.log (L * √(n : ℝ)) := by
    rw [Real.log_mul hL.ne' (Real.sqrt_pos.mpr hn_real_pos).ne', Real.log_sqrt hn_real_pos.le]
    ring
  have hlog1_le : 1 + Real.log (n : ℝ) ≤
      (2 + 2 * |Real.log L|) * ((2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) := by
    have h2L : -2 * Real.log L ≤ 2 * |Real.log L| := by linarith [neg_le_abs (Real.log L)]
    have hstep1 : 1 + Real.log (n : ℝ) ≤
        (1 + 2 * |Real.log L|) + 2 * Real.log (L * √(n : ℝ)) := by linarith
    have hstep2 : 1 + 2 * |Real.log L| ≤
        (1 + 2 * |Real.log L|) * (2 * Real.log (L * √(n : ℝ))) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have hstep3 : 2 * Real.log (L * √(n : ℝ)) ≤ 1 * (2 * Real.log (L * √(n : ℝ))) := by linarith
    have hstep4 : (2 + 2 * |Real.log L|) * (2 * Real.log (L * √(n : ℝ))) ≤
        (2 + 2 * |Real.log L|) * ((2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (curvaturePenalty_nonneg hL.le))
        (by positivity)
    linarith
  have hrate_eq : rademacherRateTerm (Module.finrank ℝ E) κ_max L n =
      √((2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) / √(n : ℝ) := by
    rw [rademacherRateTerm_def, hdim2, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
  have hrad_nn : 0 ≤ populationRademacherComplexity (Fin n) μ ℱ := by
    have hsep := hasCountablePointwiseDense_of_subset_lipschitzSet (hℱ.trans fun _ hf ↦ hf.2)
    obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
    have hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ B := fun f hf z ↦ (hℱ hf).1 z
    rw [populationRademacherComplexity_eq_of_pointwiseDense μ (Fin n) hsub hbdd hlim,
      populationRademacherComplexity_def]
    exact integral_nonneg fun x ↦ by
      rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
      exact empiricalRademacherComplexity_nonneg ⟨B, fun f hf i ↦ hbdd f hf (x i)⟩
  have h_fin := hbound hn_pos
  have hsqrt1 : √(1 + Real.log (n : ℝ)) ≤
      √(2 + 2 * |Real.log L|) *
        √((2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hlog1_le
  have hcomb : (C₁ + C₂ * √(1 + Real.log (n : ℝ))) / √(n : ℝ) ≤
      C_total * rademacherRateTerm (Module.finrank ℝ E) κ_max L n := by
    rw [hrate_eq]
    calc (C₁ + C₂ * √(1 + Real.log (n : ℝ))) / √(n : ℝ)
        ≤ (C₁ * √((2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) +
            C₂ * (√(2 + 2 * |Real.log L|) *
              √((2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L))) / √(n : ℝ) := by
          gcongr
          exact le_mul_of_one_le_right hC₁ hsqrt_ge1
      _ = C_total *
            (√((2 : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) / √(n : ℝ)) := by
          dsimp only [C_total]; ring
  rw [Real.norm_of_nonneg hrad_nn,
    Real.norm_of_nonneg (rademacherRateTerm_nonneg (Module.finrank ℝ E) κ_max L n)]
  exact h_fin.trans hcomb

/-- **Theorem 3 (Unified Curvature-Adaptive Rademacher Complexity Bound, `main.tex:124–135`)**:
for any compact smooth boundaryless Riemannian manifold `(M, g)` of intrinsic dimension `d ≥ 2`,
sectional curvature bounds `κ_min ≤ sec ≤ κ_max`, probability measure `μ`, $L > 0$, $B > 0$, and
`ℱ ⊆ Metric.lipschitzBoundedBySet M L B`,
$\mathrm{Rad}_n(\mathcal{F}) =
\mathcal{O}(n^{-1/d}\sqrt{d\log(L\sqrt{n}) + \psi(\kappa_{\max}, L)})$. -/
theorem populationRademacherComplexity_isBigO_rademacherRateTerm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    (fun n : ℕ ↦ populationRademacherComplexity (Fin n) μ ℱ) =O[atTop]
      (fun n : ℕ ↦ rademacherRateTerm (Module.finrank ℝ E) κ_max L n) := by
  rcases eq_or_lt_of_le hdim with h2 | h3
  · exact populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_two (I := I) h2.symm
      κ_max μ hL hB.le hℱ
  · exact populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_ge_three h3 hcurv μ hL hB
      hℱ

/-- Theorem 3 variant using the one-sided negative-curvature penalty
`negCurvaturePenalty κ_max L = √(max 0 (-κ_max)) / L` (`main.tex:488, 632`), which vanishes for
$\kappa_{\max} \ge 0$ (`main.tex:150, 632`). -/
theorem populationRademacherComplexity_isBigO_negCurvaturePenalty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    (fun n : ℕ ↦ populationRademacherComplexity (Fin n) μ ℱ) =O[atTop]
      (fun n : ℕ ↦
        √((Module.finrank ℝ E : ℝ) * Real.log (L * √(n : ℝ)) +
            negCurvaturePenalty κ_max L) /
          (n : ℝ) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  have hmain := populationRademacherComplexity_isBigO_rademacherRateTerm hdim hcurv μ hL hB hℱ
  let d := Module.finrank ℝ E
  let ψ := curvaturePenalty κ_max L
  let ψ_neg := negCurvaturePenalty κ_max L
  have hψ_nn : 0 ≤ ψ := curvaturePenalty_nonneg hL.le
  have hψ_neg_nn : 0 ≤ ψ_neg := by dsimp only [ψ_neg]; rw [negCurvaturePenalty_def]; positivity
  have hcmp :
      (fun n : ℕ ↦ rademacherRateTerm d κ_max L n) =O[atTop]
        (fun n : ℕ ↦
          √((d : ℝ) * Real.log (L * √(n : ℝ)) + ψ_neg) / (n : ℝ) ^ (1 / (d : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound √(1 + ψ) ?_
    let N₀ : ℕ := Nat.ceil ((Real.exp 1 / L) ^ 2) + 1
    rw [eventually_atTop]
    refine ⟨N₀, fun n hnN ↦ ?_⟩
    have hn_pos : 0 < n := by
      have : 1 ≤ N₀ := by omega
      omega
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hLsn : Real.exp 1 ≤ L * √(n : ℝ) := by
      have hceil : (Real.exp 1 / L) ^ 2 ≤ (n : ℝ) := by
        have h1 : (Nat.ceil ((Real.exp 1 / L) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnN
        exact (Nat.le_ceil _).trans (by linarith)
      have h2 : Real.exp 1 / L ≤ √(n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp 1 / L)]
        exact Real.sqrt_le_sqrt hceil
      exact ((div_le_iff₀ hL).mp h2).trans_eq (mul_comm _ _)
    have hlog1 : 1 ≤ Real.log (L * √(n : ℝ)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLsn
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hdlog : 1 ≤ (d : ℝ) * Real.log (L * √(n : ℝ)) := one_le_mul_of_one_le_of_one_le hd1 hlog1
    have hden_pos : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hn_real_pos _
    rw [rademacherRateTerm_def, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hden_pos.le),
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hden_pos.le)]
    calc √((d : ℝ) * Real.log (L * √(n : ℝ)) + ψ) / (n : ℝ) ^ (1 / (d : ℝ))
        ≤ √((1 + ψ) * ((d : ℝ) * Real.log (L * √(n : ℝ)) + ψ_neg)) /
            (n : ℝ) ^ (1 / (d : ℝ)) := by
          gcongr
          nlinarith
      _ = √(1 + ψ) * (√((d : ℝ) * Real.log (L * √(n : ℝ)) + ψ_neg) /
            (n : ℝ) ^ (1 / (d : ℝ))) := by
          rw [Real.sqrt_mul (by linarith)]; ring
  exact hmain.trans hcmp

end DimTwoRademacher

end Papers.arxiv_2507_02999

end
