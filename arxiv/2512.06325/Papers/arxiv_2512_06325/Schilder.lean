module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import Papers.arxiv_2512_06325.CameronMartin
public import TauCeti.Probability.BrownianMotion.NormalizedIncrements

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Schilder's Sample-Path Large Deviation Principle for Rescaled Brownian Motion

This module formalizes Schilder's sample-path large deviation principle for rescaled real Brownian
trajectories $w_n(t) = n^{-1} B(n t)$ ($t \in [0, 1]$) in the uniform topology on
$C([0, 1], \mathbb{R})$ as well as in $L^p([0, 1])$ and $L^1([0, 1])$ (`1 ≤ p`), together with
exponential tightness in all of these spaces.

## Main declarations

- `Papers.«arxiv-2512.06325».rescaledBrownianPath`,
  `Papers.«arxiv-2512.06325».measurable_rescaledBrownianPath`: rescaled Brownian trajectory
  $w_n(t) = n^{-1} B(n t)$ in $C([0, 1], \mathbb{R})$ and its Borel measurability.
- `Papers.«arxiv-2512.06325».isExponentiallyTight_rescaledBrownian_continuous`,
  `Papers.«arxiv-2512.06325».isExponentiallyTight_rescaledBrownian_lp`,
  `Papers.«arxiv-2512.06325».isExponentiallyTight_rescaledBrownian_lpOne`: exponential tightness in
  $C([0, 1], \mathbb{R})$, $L^p([0, 1])$, and $L^1([0, 1])$ (Remark `\label{r.3}`).
- `Papers.«arxiv-2512.06325».hasLDP_rescaledBrownian_continuous`,
  `Papers.«arxiv-2512.06325».hasLDP_rescaledBrownian_lp`,
  `Papers.«arxiv-2512.06325».hasLDP_rescaledBrownian_lpOne`: Schilder's LDP in
  $C([0, 1], \mathbb{R})$, $L^p([0, 1])$, and $L^1([0, 1])$ (Proposition `\label{l.2}`).

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Proposition `\label{l.2}` (lines 436–445): `hasLDP_rescaledBrownian_continuous`,
    `hasLDP_rescaledBrownian_lpOne`, `hasLDP_rescaledBrownian_lp`.
  - Remark `\label{r.3}` (lines 447–449): `isExponentiallyTight_rescaledBrownian_continuous`,
    `isExponentiallyTight_rescaledBrownian_lpOne`, `isExponentiallyTight_rescaledBrownian_lp`.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval InnerProductSpace

/-! ### Piecewise-Linear Approximations and Standard Gaussian Cramér Rate -/

private noncomputable def hatBasis (m : ℕ) (k : Fin (m + 1)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt (m + 1 : ℝ) *
    min (max (t.1 - (k.1 : ℝ) / (m + 1 : ℝ)) 0) ((1 : ℝ) / (m + 1 : ℝ))
  continuous_toFun := by fun_prop

private noncomputable def piecewiseLinear (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∑ k : Fin (m + 1), z k • hatBasis m k
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [smul_smul, Finset.smul_sum] }
    (∑ k : Fin (m + 1), ‖hatBasis m k‖) fun z ↦ by
      refine (norm_sum_le (Finset.univ : Finset (Fin (m + 1)))
        (fun k ↦ z k • hatBasis m k)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z k) (norm_nonneg _)

private lemma piecewiseLinear_apply (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (t : unitInterval) :
    piecewiseLinear m z t = ∑ k : Fin (m + 1), z k * hatBasis m k t := by
  change (∑ k : Fin (m + 1), z k • hatBasis m k) t = _
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  rfl

private lemma piecewiseLinear_step_formula (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (t : unitInterval) :
    let k0 := cmFloorIdx (m + 1) t
    let hk0 := cmFloorIdx_lt (Nat.succ_pos m) t
    piecewiseLinear m z t =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < k0),
        z k / Real.sqrt (m + 1 : ℝ)) +
      ((m + 1 : ℝ) * (t.1 - (k0 : ℝ) / (m + 1 : ℝ))) *
        (z ⟨k0, hk0⟩ / Real.sqrt (m + 1 : ℝ)) := by
  intro k0 hk0
  have hmpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hmem := mem_Icc_cmFloorIdx (Nat.succ_pos m) t
  change (k0 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ t.1 ∧ t.1 ≤ ((k0 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) at hmem
  push_cast at hmem
  rw [piecewiseLinear_apply]
  have hterm : ∀ k : Fin (m + 1), z k * hatBasis m k t =
      if k.1 < k0 then z k / Real.sqrt (m + 1 : ℝ)
      else if k.1 = k0 then
        ((m + 1 : ℝ) * (t.1 - (k0 : ℝ) / (m + 1 : ℝ))) * (z ⟨k0, hk0⟩ / Real.sqrt (m + 1 : ℝ))
      else 0 := by
    intro k
    dsimp only [hatBasis, ContinuousMap.coe_mk]
    split_ifs with hlt heq
    · have hdiff : (1 : ℝ) / (m + 1 : ℝ) ≤ t.1 - (k.1 : ℝ) / (m + 1 : ℝ) := by
        have hle_div : ((k.1 : ℝ) + 1) / (m + 1 : ℝ) ≤ (k0 : ℝ) / (m + 1 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hmpos.le
        have h1 : ((k.1 : ℝ) + 1) / (m + 1 : ℝ) - (k.1 : ℝ) / (m + 1 : ℝ) =
            (1 : ℝ) / (m + 1 : ℝ) := by field_simp; ring
        linarith [hmem.1]
      rw [max_eq_left ((by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m + 1 : ℝ)).trans hdiff),
        min_eq_right hdiff]
      calc z k * (Real.sqrt (m + 1 : ℝ) * ((1 : ℝ) / (m + 1 : ℝ)))
          = z k * (Real.sqrt (m + 1 : ℝ) / (m + 1 : ℝ)) := by ring
        _ = z k / Real.sqrt (m + 1 : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hmpos).ne']
            rw [Real.sq_sqrt hmpos.le]
    · have hk_eq : k = ⟨k0, hk0⟩ := Fin.ext heq
      rw [hk_eq]
      dsimp only
      have hdiff : t.1 - (k0 : ℝ) / (m + 1 : ℝ) ≤ (1 : ℝ) / (m + 1 : ℝ) := by
        have h1 : ((k0 : ℝ) + 1) / (m + 1 : ℝ) - (k0 : ℝ) / (m + 1 : ℝ) =
            (1 : ℝ) / (m + 1 : ℝ) := by field_simp; ring
        linarith [hmem.2]
      rw [max_eq_left (sub_nonneg.mpr hmem.1), min_eq_left hdiff]
      field_simp [(Real.sqrt_pos.mpr hmpos).ne']
      rw [Real.sq_sqrt hmpos.le]
    · have hle_k : k0 + 1 ≤ k.1 := by omega
      have hdiff : t.1 - (k.1 : ℝ) / (m + 1 : ℝ) ≤ 0 := by
        have hle_div : ((k0 : ℝ) + 1) / (m + 1 : ℝ) ≤ (k.1 : ℝ) / (m + 1 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_k) hmpos.le
        linarith [hmem.2]
      rw [max_eq_right hdiff, min_eq_left (by positivity), mul_zero, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (m + 1) ↦ k.1 < k0)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [(Finset.mem_filter.mp hk).2]
  · rw [Finset.sum_eq_single ⟨k0, hk0⟩]
    · simp
    · intro k hk hne
      have hnot_lt : ¬ k.1 < k0 := (Finset.mem_filter.mp hk).2
      have hne_val : k.1 ≠ k0 := Fin.val_ne_of_ne hne
      simp [hnot_lt, hne_val]
    · intro hnot
      exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_irrefl _⟩)

private noncomputable def stdGaussianEuclidean (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.equiv 2 (Fin d → ℝ)).symm

private instance instIsProbabilityMeasureStdGaussianEuclidean (d : ℕ) :
    IsProbabilityMeasure (stdGaussianEuclidean d) := by
  have hm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private lemma mvCramerRate_stdGaussianEuclidean (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    mvCramerRate (stdGaussianEuclidean d) z =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ k : Fin d, (z k) ^ 2) := by
  have hequiv : Measurable (WithLp.equiv 2 (Fin d → ℝ)).symm :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.measurable
  have hmem : ∀ θ : EuclideanSpace ℝ (Fin d),
      θ ∈ mvIntegrableExpSet (stdGaussianEuclidean d) := by
    intro θ
    rw [mem_mvIntegrableExpSet_iff, stdGaussianEuclidean,
      integrable_map_measure (by fun_prop) hequiv.aemeasurable]
    refine (Integrable.fintype_prod fun k ↦ integrable_exp_mul_gaussianReal (θ k)).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]; rw [← Real.exp_sum]; congr 1
    simp [PiLp.inner_apply, mul_comm]
  have hcgf : ∀ θ : EuclideanSpace ℝ (Fin d),
      mvCgf (stdGaussianEuclidean d) θ = ∑ k : Fin d, (θ k) ^ 2 / 2 := by
    intro θ
    rw [mvCgf_def, stdGaussianEuclidean, integral_map hequiv.aemeasurable (by fun_prop)]
    have heq : ∫ x : Fin d → ℝ, Real.exp ⟪θ, (WithLp.equiv 2 (Fin d → ℝ)).symm x⟫_ℝ
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
        ∫ x : Fin d → ℝ, ∏ k : Fin d, Real.exp (θ k * x k)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← Real.exp_sum]; congr 1; simp [PiLp.inner_apply, mul_comm])
    rw [heq,
      MeasureTheory.integral_fintype_prod_eq_prod (fun k (y : ℝ) ↦ Real.exp (θ k * y))]
    simp_rw [TauCeti.Probability.gaussian_exp_integral]
    rw [← Real.exp_sum, Real.log_exp]
  rw [mvCramerRate_def, Set.eq_univ_iff_forall.mpr hmem]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨z, Set.mem_univ _, ?_⟩)
  · rintro _ ⟨θ, _, rfl⟩; dsimp only; rw [hcgf θ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinner : ⟪θ, z⟫_ℝ = ∑ k : Fin d, θ k * z k := by simp [PiLp.inner_apply, mul_comm]
    rw [hinner, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (θ k - z k)]
  · dsimp only; rw [hcgf z]; congr 1
    have hinner : ⟪z, z⟫_ℝ = ∑ k : Fin d, (z k) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma cameronMartinRate_piecewiseLinear_le (m : ℕ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) :
    cameronMartinRate (piecewiseLinear m z) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ k : Fin (m + 1), (z k) ^ 2) := by
  let g : ℝ → ℝ := fun x ↦ ∑ k : Fin (m + 1), (Real.sqrt (m + 1 : ℝ) * z k) *
    (Set.Ico ((k.1 : ℝ) / (m + 1 : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))).indicator
      (fun _ ↦ (1 : ℝ)) x
  have hmpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hg_meas : Measurable g :=
    Finset.measurable_sum _ fun _ _ ↦
      ((measurable_const.indicator measurableSet_Ico).const_mul _)
  have hg2 : MemLp g 2 unitLebesgue :=
    MemLp.of_bound hg_meas.aestronglyMeasurable
      (∑ k : Fin (m + 1), |Real.sqrt (m + 1 : ℝ) * z k|)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        dsimp only [g]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        by_cases hx :
          x ∈ Set.Ico ((k.1 : ℝ) / (m + 1 : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))
        · rw [Set.indicator_of_mem hx, abs_one, mul_one]
        · rw [Set.indicator_of_notMem hx, abs_zero, mul_zero]; exact abs_nonneg _)
  have hrep : ∀ t : unitInterval, piecewiseLinear m z t = ∫ s in (0 : ℝ)..t.1, g s := by
    intro t
    rw [piecewiseLinear_apply, intervalIntegral.integral_of_le t.2.1]
    dsimp only [g]
    rw [integral_finsetSum _ fun k _ ↦
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ico,
      setIntegral_const, Measure.real, smul_eq_mul, mul_one, hatBasis, ContinuousMap.coe_mk]
    have ha0 : (0 : ℝ) ≤ (k.1 : ℝ) / (m + 1 : ℝ) := by positivity
    have hab : (k.1 : ℝ) / (m + 1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.1) hmpos.le
    have hvol_eq : (volume (Set.Ioc (0 : ℝ) t.1 ∩
        Set.Ico ((k.1 : ℝ) / (m + 1 : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)))).toReal =
        max (min t.1 (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) - (k.1 : ℝ) / (m + 1 : ℝ)) 0 := by
      let a : ℝ := (k.1 : ℝ) / (m + 1 : ℝ)
      let b : ℝ := ((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)
      change (volume (Set.Ioc (0 : ℝ) t.1 ∩ Set.Ico a b)).toReal = max (min t.1 b - a) 0
      rcases lt_or_ge t.1 a with hlt | hge
      · have hemp : Set.Ioc (0 : ℝ) t.1 ∩ Set.Ico a b = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro h1 h2 _; linarith [h1.2]
        have hnp : min t.1 b - a ≤ 0 := by linarith [min_le_left t.1 b]
        rw [hemp, measure_empty, ENNReal.toReal_zero, max_eq_right hnp]
      · have hle_min : a ≤ min t.1 b := le_min hge hab
        have hsub1 : Set.Ioo a (min t.1 b) ⊆ Set.Ioc (0 : ℝ) t.1 ∩ Set.Ico a b :=
          fun x hx ↦ ⟨⟨ha0.trans_lt hx.1, hx.2.le.trans (min_le_left _ _)⟩,
            ⟨hx.1.le, hx.2.trans_le (min_le_right _ _)⟩⟩
        have hsub2 : Set.Ioc (0 : ℝ) t.1 ∩ Set.Ico a b ⊆ Set.Icc a (min t.1 b) :=
          fun x hx ↦ ⟨hx.2.1, le_min hx.1.2 hx.2.2.le⟩
        have hvol_ab : volume (Set.Ioc (0 : ℝ) t.1 ∩ Set.Ico a b) =
            ENNReal.ofReal (min t.1 b - a) :=
          le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
            (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
        have hnn : 0 ≤ min t.1 b - a := sub_nonneg.mpr hle_min
        rw [hvol_ab, ENNReal.toReal_ofReal hnn, max_eq_left hnn]
    rw [hvol_eq]
    have hlen : ((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) - (k.1 : ℝ) / (m + 1 : ℝ) =
        (1 : ℝ) / (m + 1 : ℝ) := by
      push_cast; field_simp; ring
    have hvol :
        max (min t.1 (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) - (k.1 : ℝ) / (m + 1 : ℝ)) 0 =
        min (max (t.1 - (k.1 : ℝ) / (m + 1 : ℝ)) 0) ((1 : ℝ) / (m + 1 : ℝ)) := by
      rcases le_total t.1 ((k.1 : ℝ) / (m + 1 : ℝ)) with hle | hge
      · have h1 : min t.1 (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) ≤ (k.1 : ℝ) / (m + 1 : ℝ) :=
          (min_le_left _ _).trans hle
        rw [max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr hle),
          min_eq_left (by positivity)]
      · rcases le_total t.1 (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) with hle2 | hge2
        · rw [min_eq_left hle2, max_eq_left (sub_nonneg.mpr hge), min_eq_left (by linarith)]
        · rw [min_eq_right hge2, max_eq_left (sub_nonneg.mpr hab),
            max_eq_left (sub_nonneg.mpr hge), min_eq_right (by linarith), hlen]
    rw [hvol]; ring
  refine (cameronMartinRate_le_of_memLp hg2 hrep).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsq : ∀ x : ℝ, g x ^ 2 = ∑ k : Fin (m + 1),
      (Real.sqrt (m + 1 : ℝ) * z k) ^ 2 *
        (Set.Ico ((k.1 : ℝ) / (m + 1 : ℝ))
          (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x; dsimp only [g]; rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_eq_single k₁
      (fun k₂ _ hne ↦ by
        by_cases h1 :
          x ∈ Set.Ico ((k₁.1 : ℝ) / (m + 1 : ℝ)) (((k₁.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))
        · have h2 :
              x ∉ Set.Ico ((k₂.1 : ℝ) / (m + 1 : ℝ)) (((k₂.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) := by
            intro hx2
            rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
            · have : (((k₁.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) ≤ (k₂.1 : ℝ) / (m + 1 : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hmpos.le
              linarith [h1.2, hx2.1]
            · exact Fin.val_ne_of_ne hne.symm heq
            · have : (((k₂.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) ≤ (k₁.1 : ℝ) / (m + 1 : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hmpos.le
              linarith [hx2.2, h1.1]
          rw [Set.indicator_of_notMem h2, mul_zero, mul_zero]
        · rw [Set.indicator_of_notMem h1, mul_zero, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ k₁) hnot)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hx : x ∈ Set.Ico ((k.1 : ℝ) / (m + 1 : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))
    · rw [Set.indicator_of_mem hx]; simp [sq]
    · rw [Set.indicator_of_notMem hx]; simp
  simp_rw [hsq]
  rw [integral_finsetSum _ fun k _ ↦
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico).const_mul _]
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : Set.Ico ((k.1 : ℝ) / (m + 1 : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) ⊆
      Set.Icc (0 : ℝ) 1 :=
    fun x hx ↦ ⟨(by positivity : (0 : ℝ) ≤ (k.1 : ℝ) / (m + 1 : ℝ)).trans hx.1,
      hx.2.le.trans (by rw [div_le_one hmpos]; exact_mod_cast Nat.succ_le_of_lt k.2)⟩
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
    setIntegral_const, Measure.real, Real.volume_Ico]
  have hlen : (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) - (k.1 : ℝ) / (m + 1 : ℝ) =
      ((m + 1 : ℝ))⁻¹ := by
    push_cast; field_simp; ring
  rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one, mul_pow,
    Real.sq_sqrt hmpos.le]; field_simp

private lemma expGoodApproxRate_piecewiseLinear_eq :
    expGoodApproxRate (fun m ↦
      contractedRate (piecewiseLinear m) (mvCramerRate (stdGaussianEuclidean (m + 1)))) =
      cameronMartinRate := by
  let I_seq : ℕ → C(unitInterval, ℝ) → ℝ≥0∞ := fun m ↦
    contractedRate (piecewiseLinear m) (mvCramerRate (stdGaussianEuclidean (m + 1)))
  change expGoodApproxRate I_seq = cameronMartinRate
  ext f; refine (le_antisymm ?_ ?_).symm
  · by_contra hnot
    obtain ⟨a, ha_lt, ha_gt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (not_le.mp hnot)
    have ha' : expGoodApproxRate I_seq f < ENNReal.ofReal (a : ℝ) := by
      rwa [ENNReal.ofReal_coe_nnreal]
    rw [expGoodApproxRate_apply] at ha'
    have hex_seq : ∀ k : ℕ, ∃ y : C(unitInterval, ℝ),
        dist y f < ((k + 1 : ℝ))⁻¹ ∧ cameronMartinRate y ≤ ENNReal.ofReal (a : ℝ) := by
      intro k
      have hkpos : (0 : ℝ) < ((k + 1 : ℝ))⁻¹ := by positivity
      have hfreq := frequently_lt_of_liminf_lt
        (u := fun m : ℕ ↦ ⨅ y ∈ Metric.ball f ((k + 1 : ℝ))⁻¹, I_seq m y)
        (by isBoundedDefault) (lt_of_le_of_lt (le_iSup₂_of_le ((k + 1 : ℝ))⁻¹ hkpos le_rfl) ha')
      obtain ⟨m, hm⟩ := hfreq.exists
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hm
      obtain ⟨hy_ball, hy_rate⟩ := iInf_lt_iff.mp hy
      dsimp only [I_seq] at hy_rate
      rw [contractedRate_apply] at hy_rate
      obtain ⟨z, hz⟩ := iInf_lt_iff.mp hy_rate
      obtain ⟨hz_mem, hz_rate⟩ := iInf_lt_iff.mp hz
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz_mem
      subst hz_mem
      rw [mvCramerRate_stdGaussianEuclidean] at hz_rate
      exact ⟨piecewiseLinear m z, hy_ball,
        (cameronMartinRate_piecewiseLinear_le m z).trans hz_rate.le⟩
    choose y hy_dist hy_rate using hex_seq
    have htend : Tendsto y atTop (𝓝 f) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
      refine ⟨K, fun k hk ↦ (hy_dist k).trans ?_⟩
      rw [inv_lt_comm₀ (by positivity) hε]
      linarith [show (K : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    have hclosed :
        IsClosed {g : C(unitInterval, ℝ) | cameronMartinRate g ≤ ENNReal.ofReal (a : ℝ)} :=
      (isGoodRateFunction_cameronMartinRate.isCompact_sublevel _ ENNReal.ofReal_ne_top).isClosed
    have hmem_lim : cameronMartinRate f ≤ ENNReal.ofReal (a : ℝ) :=
      hclosed.mem_of_tendsto htend (Eventually.of_forall hy_rate)
    rw [ENNReal.ofReal_coe_nnreal] at hmem_lim
    exact not_lt_of_ge hmem_lim ha_gt
  · by_contra hnot
    obtain ⟨a, ha_lt, ha_gt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (not_le.mp hnot)
    have ha' : cameronMartinRate f < ENNReal.ofReal (a : ℝ) := by
      rwa [ENNReal.ofReal_coe_nnreal]
    refine not_lt_of_ge ?_ ha_gt
    rw [expGoodApproxRate_apply, ← ENNReal.ofReal_coe_nnreal]
    refine iSup₂_le fun δ hδ ↦ ?_
    refine le_trans (liminf_le_liminf ?_) (tendsto_const_nhds.liminf_eq.le)
    have hf0 : f 0 = 0 :=
      (isACZeroOnIcc_of_cameronMartinRate_lt_top (ha'.trans ENNReal.ofReal_lt_top)).1
    have hmod := abs_sub_le_of_cameronMartinRate_le a.2 ha'.le
    obtain ⟨M, hM⟩ := exists_nat_gt (((2 * Real.sqrt (2 * (a : ℝ)) + 1) / δ) ^ 2)
    refine (eventually_ge_atTop M).mono fun m hm ↦ ?_
    let z : EuclideanSpace ℝ (Fin (m + 1)) := (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
      fun k ↦ Real.sqrt (m + 1 : ℝ) *
        (f (cmGridPt (m + 1) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
          f (cmGridPt (m + 1) k.1 k.2.le))
    have hmpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hsum_z : (1 / 2 : ℝ) * ∑ k : Fin (m + 1), (z k) ^ 2 = discreteEnergy (m + 1) f := by
      simp only [discreteEnergy_def, z, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt hmpos.le]; push_cast; rfl
    have hrate_y : cameronMartinRate (piecewiseLinear m z) ≤ ENNReal.ofReal (a : ℝ) :=
      (cameronMartinRate_piecewiseLinear_le m z).trans (ENNReal.ofReal_le_ofReal
        (hsum_z ▸ discreteEnergy_le_of_cameronMartinRate_le a.2 ha'.le (m + 1)))
    have hball : piecewiseLinear m z ∈ Metric.ball f δ := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, ContinuousMap.norm_lt_iff _ hδ]
      intro t
      let k0 : ℕ := cmFloorIdx (m + 1) t
      have hk0_lt : k0 < m + 1 := cmFloorIdx_lt (Nat.succ_pos m) t
      let gPt : unitInterval := cmGridPt (m + 1) k0 hk0_lt.le
      have hmem := mem_Icc_cmFloorIdx (Nat.succ_pos m) t
      change (k0 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ t.1 ∧
        t.1 ≤ ((k0 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) at hmem
      push_cast at hmem
      have hdt : |(t : ℝ) - gPt| ≤ ((m + 1 : ℝ))⁻¹ := by
        dsimp only [gPt]; rw [cmGridPt_coe]
        push_cast
        rw [abs_of_nonneg (sub_nonneg.mpr hmem.1)]
        have hlen : ((k0 : ℝ) + 1) / (m + 1 : ℝ) - (k0 : ℝ) / (m + 1 : ℝ) =
            ((m + 1 : ℝ))⁻¹ := by
          field_simp; ring
        linarith [hmem.2]
      have hfg : piecewiseLinear m z gPt = f gPt := by
        have hgIdx : cmFloorIdx (m + 1) gPt = k0 := by
          dsimp only [gPt]; rw [cmFloorIdx_def, cmGridPt_coe]
          push_cast
          have hmul : (k0 : ℝ) / (m + 1 : ℝ) * (m + 1 : ℝ) = (k0 : ℝ) :=
            div_mul_cancel₀ _ hmpos.ne'
          rw [hmul, Nat.floor_natCast]; exact min_eq_right (Nat.le_pred_of_lt hk0_lt)
        have hstep := piecewiseLinear_step_formula m z gPt
        dsimp only at hstep
        simp only [hgIdx] at hstep
        have hzero_term : (gPt : ℝ) - (k0 : ℝ) / (m + 1 : ℝ) = 0 := by
          dsimp only [gPt]; rw [cmGridPt_coe]; push_cast; ring
        rw [hstep, hzero_term, mul_zero, zero_mul, add_zero]
        have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < k0),
            z k / Real.sqrt (m + 1 : ℝ) =
            ∑ k ∈ Finset.range k0,
              (f (cmGridPt (m + 1) (min (k + 1) (m + 1)) (min_le_right _ _)) -
                f (cmGridPt (m + 1) (min k (m + 1)) (min_le_right _ _))) := by
          refine Finset.sum_nbij (fun k : Fin (m + 1) ↦ k.1)
            (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) hk0_lt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
            (fun k _ ↦ ?_)
          simp only [z, WithLp.equiv_symm_apply, PiLp.toLp_apply]
          rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hmpos).ne']
          congr 1
          · congr 1; ext; simp only [cmGridPt_coe, min_eq_left (Nat.succ_le_of_lt k.2)]
          · congr 1; ext; simp only [cmGridPt_coe, min_eq_left k.2.le]
        rw [hbij, Finset.sum_range_sub (fun k ↦
          f (cmGridPt (m + 1) (min k (m + 1)) (min_le_right _ _)))]
        have h0' : cmGridPt (m + 1) (min 0 (m + 1)) (min_le_right _ _) = 0 := by
          ext; simp [cmGridPt_coe]
        have hk0' : cmGridPt (m + 1) (min k0 (m + 1)) (min_le_right _ _) = gPt := by
          ext; simp [gPt, cmGridPt_coe, min_eq_left hk0_lt.le]
        rw [h0', hk0', hf0, sub_zero]
      have hosc : |f t - f gPt| ≤ Real.sqrt (2 * (a : ℝ)) / Real.sqrt (m + 1 : ℝ) := by
        refine (hmod gPt t).trans ?_
        rw [div_eq_mul_inv, ← Real.sqrt_inv]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt) (Real.sqrt_nonneg _)
      have hosc_y : |piecewiseLinear m z t - piecewiseLinear m z gPt| ≤
          Real.sqrt (2 * (a : ℝ)) / Real.sqrt (m + 1 : ℝ) := by
        refine (abs_sub_le_of_cameronMartinRate_le a.2 hrate_y gPt t).trans ?_
        rw [div_eq_mul_inv, ← Real.sqrt_inv]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdt) (Real.sqrt_nonneg _)
      have htri : |f t - piecewiseLinear m z t| ≤
          2 * Real.sqrt (2 * (a : ℝ)) / Real.sqrt (m + 1 : ℝ) := by
        have h1 : |f t - piecewiseLinear m z t| ≤
            |f t - f gPt| + |piecewiseLinear m z gPt - piecewiseLinear m z t| := by
          rw [hfg]; exact abs_sub_le _ _ _
        rw [abs_sub_comm (piecewiseLinear m z gPt)] at h1
        linarith [show 2 * Real.sqrt (2 * (a : ℝ)) / Real.sqrt (m + 1 : ℝ) =
          Real.sqrt (2 * (a : ℝ)) / Real.sqrt (m + 1 : ℝ) +
            Real.sqrt (2 * (a : ℝ)) / Real.sqrt (m + 1 : ℝ) by ring]
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
      refine htri.trans_lt ?_
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hmpos)]
      have hM_lt : (2 * Real.sqrt (2 * (a : ℝ)) + 1) / δ < Real.sqrt (m + 1 : ℝ) := by
        rw [← Real.sqrt_sq (x := (2 * Real.sqrt (2 * (a : ℝ)) + 1) / δ) (by positivity)]
        refine Real.sqrt_lt_sqrt (by positivity) (lt_trans hM ?_)
        have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [div_lt_iff₀ hδ] at hM_lt; nlinarith
    refine iInf₂_le_of_le (piecewiseLinear m z) hball (contractedRate_le.trans ?_)
    rw [mvCramerRate_stdGaussianEuclidean, hsum_z]
    exact ENNReal.ofReal_le_ofReal (discreteEnergy_le_of_cameronMartinRate_le a.2 ha'.le (m + 1))

/-! ### Rescaled Brownian Paths and Exponential Tightness -/

/-- Rescaled Brownian trajectory $w_n(t) = n^{-1} B(n t)$ ($t \in [0, 1]$) in
$C([0, 1], \mathbb{R})$. -/
noncomputable def rescaledBrownianPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (B · ω)) (n : ℕ) (ω : Ω) : C(unitInterval, ℝ) where
  toFun t := (n : ℝ)⁻¹ * B ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩ ω
  continuous_toFun :=
    continuous_const.mul ((hcont ω).comp
      (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _))

@[simp]
theorem rescaledBrownianPath_apply {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (B · ω)) (n : ℕ) (ω : Ω) (t : unitInterval) :
    rescaledBrownianPath B hcont n ω t =
      (n : ℝ)⁻¹ * B ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩ ω := by
  rfl

/-- `rescaledBrownianPath` is Borel measurable into $C([0, 1], \mathbb{R})$ whenever each time
slice `B t` is measurable. -/
@[fun_prop]
theorem measurable_rescaledBrownianPath {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) (n : ℕ) :
    Measurable (rescaledBrownianPath B hcont n) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ ↦ (hmeas _).const_mul _

private lemma pow_three_le_eight_mul_two_pow (p : ℕ) : (p + 1 : ℝ) ^ 3 ≤ 8 * (2 ^ p : ℝ) := by
  exact_mod_cast show (p + 1) ^ 3 ≤ 8 * 2 ^ p by
    induction p with
    | zero => norm_num
    | succ p ih =>
      rcases le_or_gt p 3 with hp | hp
      · interval_cases p <;> norm_num
      · calc (p + 1 + 1) ^ 3
            = p ^ 3 + 6 * p ^ 2 + 12 * p + 8 := by ring
          _ ≤ 2 * p ^ 3 + 6 * p ^ 2 + 6 * p + 2 := by
              have hp4 : 4 ≤ p := hp
              nlinarith
          _ = 2 * (p + 1) ^ 3 := by ring
          _ ≤ 2 * (8 * 2 ^ p) := Nat.mul_le_mul_left 2 ih
          _ = 8 * 2 ^ (p + 1) := by rw [pow_succ]; ring

/-- Exponential tightness of rescaled Brownian motion in $C([0, 1], \mathbb{R})$ at speed
$n \to +\infty$ (Remark `\label{r.3}` of `wr1.tex`). -/
theorem isExponentiallyTight_rescaledBrownian_continuous {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) :
    IsExponentiallyTight atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (rescaledBrownianPath B hcont n)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [isExponentiallyTight_iff_forall_real]
  intro M
  let L : ℝ := max (max M 0 + 1) 2
  have hL : 0 < L := by dsimp only [L]; positivity
  let C : ℝ := 4 * Real.sqrt L
  have hC : 0 < C := by positivity
  let K : Set C(unitInterval, ℝ) :=
    {f | f 0 = 0 ∧ ∀ (p : ℕ) (k : Fin (2 ^ p)) (t : unitInterval),
      (k.1 : ℝ) / (2 ^ p : ℝ) ≤ t.1 → t.1 ≤ ((k.1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ) →
      |f t - f (cmGridPt (2 ^ p) k.1 k.2.le)| ≤ C / (p + 1 : ℝ)}
  have hK_closed : IsClosed K := by
    have heq : K = {f : C(unitInterval, ℝ) | f 0 = 0} ∩
        ⋂ (p : ℕ) (k : Fin (2 ^ p)) (t : unitInterval)
          (_ : (k.1 : ℝ) / (2 ^ p : ℝ) ≤ t.1) (_ : t.1 ≤ ((k.1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)),
          {f : C(unitInterval, ℝ) |
            |f t - f (cmGridPt (2 ^ p) k.1 k.2.le)| ≤ C / (p + 1 : ℝ)} := by
      ext f; simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine (isClosed_eq (by fun_prop : Continuous fun f : C(unitInterval, ℝ) ↦ f 0)
        continuous_const).inter
      (isClosed_iInter fun p ↦ isClosed_iInter fun k ↦ isClosed_iInter fun t ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_le (((by fun_prop : Continuous fun f : C(unitInterval, ℝ) ↦ f t).sub
            (by fun_prop : Continuous fun f : C(unitInterval, ℝ) ↦
              f (cmGridPt (2 ^ p) k.1 k.2.le))).abs) continuous_const)
  have hK_compact : IsCompact K := by
    refine isCompact_of_isClosed_of_equicontinuous_unitInterval hK_closed
      (B := C) (fun f hf t ↦ ?_) (fun t₀ ε hε ↦ ?_)
    · have h0 : cmGridPt (2 ^ 0) 0 (by norm_num) = 0 := by ext; simp [cmGridPt_coe]
      have h1 := hf.2 0 ⟨0, by norm_num⟩ t (by simp [t.2.1]) (by simp [t.2.2])
      rw [h0, hf.1, sub_zero] at h1
      linarith [show C / ((0 : ℕ) + 1 : ℝ) = C by simp]
    · obtain ⟨p, hp⟩ := exists_nat_gt (3 * C / ε)
      have h2pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
      refine ⟨((2 ^ p : ℝ))⁻¹, inv_pos.mpr h2pos, fun t ht g hgK ↦ ?_⟩
      change |(t : ℝ) - t₀| < ((2 ^ p : ℝ))⁻¹ at ht
      let k0 : ℕ := cmFloorIdx (2 ^ p) t₀
      let k1 : ℕ := cmFloorIdx (2 ^ p) t
      have hk0_lt : k0 < 2 ^ p := cmFloorIdx_lt (K := 2 ^ p) Nat.one_le_two_pow t₀
      have hk1_lt : k1 < 2 ^ p := cmFloorIdx_lt (K := 2 ^ p) Nat.one_le_two_pow t
      have ht0_in := mem_Icc_cmFloorIdx (K := 2 ^ p) Nat.one_le_two_pow t₀
      have ht_in := mem_Icc_cmFloorIdx (K := 2 ^ p) Nat.one_le_two_pow t
      change (k0 : ℝ) / ((2 ^ p : ℕ) : ℝ) ≤ t₀.1 ∧
        t₀.1 ≤ ((k0 + 1 : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) at ht0_in
      change (k1 : ℝ) / ((2 ^ p : ℕ) : ℝ) ≤ t.1 ∧
        t.1 ≤ ((k1 + 1 : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) at ht_in
      push_cast at ht0_in ht_in
      have hk_adj : k0 ≤ k1 + 1 ∧ k1 ≤ k0 + 1 := by
        constructor <;> by_contra hgt
        · have h1 : (((k1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) + ((2 ^ p : ℝ))⁻¹ ≤
              (k0 : ℝ) / (2 ^ p : ℝ) := by
            have hle_nat : ((k1 + 2 : ℕ) : ℝ) ≤ (k0 : ℝ) := by
              exact_mod_cast show k1 + 2 ≤ k0 by omega
            have hadd : (((k1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) + ((2 ^ p : ℝ))⁻¹ =
                ((k1 + 2 : ℕ) : ℝ) / (2 ^ p : ℝ) := by
              push_cast; field_simp [h2pos.ne']; ring
            rw [hadd]
            exact div_le_div_of_nonneg_right hle_nat h2pos.le
          push_cast at h1
          rw [abs_lt] at ht; linarith [ht0_in.1, ht_in.2]
        · have h1 : (((k0 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) + ((2 ^ p : ℝ))⁻¹ ≤
              (k1 : ℝ) / (2 ^ p : ℝ) := by
            have hle_nat : ((k0 + 2 : ℕ) : ℝ) ≤ (k1 : ℝ) := by
              exact_mod_cast show k0 + 2 ≤ k1 by omega
            have hadd : (((k0 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) + ((2 ^ p : ℝ))⁻¹ =
                ((k0 + 2 : ℕ) : ℝ) / (2 ^ p : ℝ) := by
              push_cast; field_simp [h2pos.ne']; ring
            rw [hadd]
            exact div_le_div_of_nonneg_right hle_nat h2pos.le
          push_cast at h1
          rw [abs_lt] at ht; linarith [ht_in.1, ht0_in.2]
      have hgrid_adj :
          |g (cmGridPt (2 ^ p) k1 hk1_lt.le) - g (cmGridPt (2 ^ p) k0 hk0_lt.le)| ≤
            C / (p + 1 : ℝ) := by
        rcases eq_or_ne k0 k1 with heq | hne
        · have hpt_eq : cmGridPt (2 ^ p) k1 hk1_lt.le = cmGridPt (2 ^ p) k0 hk0_lt.le := by
            ext; simp [cmGridPt_coe, heq]
          rw [hpt_eq, sub_self, abs_zero]; positivity
        · rcases lt_trichotomy k0 k1 with hlt | heq | hgt
          · have hk1_eq : k1 = k0 + 1 := by omega
            have hpt : cmGridPt (2 ^ p) k1 hk1_lt.le =
                ⟨((k0 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ),
                  ⟨by positivity, by rw [div_le_one h2pos]; exact_mod_cast hk0_lt⟩⟩ := by
              ext; simp [cmGridPt_coe, hk1_eq]
            simpa [hpt] using hgK.2 p ⟨k0, hk0_lt⟩
              ⟨((k0 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ),
                ⟨by positivity, by rw [div_le_one h2pos]; exact_mod_cast hk0_lt⟩⟩
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k0) h2pos.le) le_rfl
          · exact absurd heq hne
          · have hk0_eq : k0 = k1 + 1 := by omega
            have hpt : cmGridPt (2 ^ p) k0 hk0_lt.le =
                ⟨((k1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ),
                  ⟨by positivity, by rw [div_le_one h2pos]; exact_mod_cast hk1_lt⟩⟩ := by
              ext; simp [cmGridPt_coe, hk0_eq]
            rw [abs_sub_comm]
            simpa [hpt] using hgK.2 p ⟨k1, hk1_lt⟩
              ⟨((k1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ),
                ⟨by positivity, by rw [div_le_one h2pos]; exact_mod_cast hk1_lt⟩⟩
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k1) h2pos.le) le_rfl
      have h1 := hgK.2 p ⟨k1, hk1_lt⟩ t ht_in.1 (by push_cast; exact ht_in.2)
      have h2 := hgK.2 p ⟨k0, hk0_lt⟩ t₀ ht0_in.1 (by push_cast; exact ht0_in.2)
      rw [abs_sub_comm (g t₀)] at h2
      have htri : |g t - g t₀| ≤ 3 * (C / (p + 1 : ℝ)) := by
        linarith [abs_sub_le (g t) (g (cmGridPt (2 ^ p) k1 hk1_lt.le)) (g t₀),
          abs_sub_le (g (cmGridPt (2 ^ p) k1 hk1_lt.le))
            (g (cmGridPt (2 ^ p) k0 hk0_lt.le)) (g t₀)]
      refine htri.trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hp; nlinarith
  refine ⟨K, hK_compact, ?_⟩
  have hmeas_str : ∀ u : ℝ≥0, StronglyMeasurable (B u) := fun u ↦ (hmeas u).stronglyMeasurable
  let M' : ℝ := max M 0 + 1 / 2
  have hlt_M : (-M' : EReal) < (-M : EReal) := by
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    dsimp only [M']; linarith [le_max_left M 0]
  refine (limsup_mul_ennrealLog_le_of_eventually_le_exp
    (eventually_invSpeed_pos tendsto_natCast_atTop_atTop)
    ((eventually_ge_atTop 16).mono fun n hn ↦ ?_)).trans_lt hlt_M
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [coe_invSpeed_of_nonneg hnpos.le, div_inv_eq_mul,
    Measure.map_apply (measurable_rescaledBrownianPath hmeas hcont n)
      hK_closed.isOpen_compl.measurableSet]
  let E0 : Set Ω := {ω | B 0 ω ≠ 0}
  let Bad (p : ℕ) (k : Fin (2 ^ p)) : Set Ω :=
    {ω | (n : ℝ) * (C / (p + 1 : ℝ)) <
      incrementRunningMaxAbs B
        ⟨(n : ℝ) * ((k.1 : ℝ) / (2 ^ p : ℝ)), by positivity⟩
        ⟨(n : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)), by positivity⟩ ω}
  have hsub : rescaledBrownianPath B hcont n ⁻¹' Kᶜ ⊆
      E0 ∪ ⋃ p : ℕ, ⋃ k : Fin (2 ^ p), Bad p k := by
    intro ω hω
    by_cases h0 : B 0 ω = 0
    · right
      simp only [Set.mem_preimage, Set.mem_compl_iff, K, Set.mem_ofPred_eq, not_and, not_forall,
        not_le] at hω
      have hw0 : rescaledBrownianPath B hcont n ω 0 = 0 := by
        rw [rescaledBrownianPath_apply]
        have hB0' : B ⟨(n : ℝ) * (0 : unitInterval).1,
            mul_nonneg (Nat.cast_nonneg n) (0 : unitInterval).2.1⟩ ω = 0 := by
          have h0_eq : (⟨(n : ℝ) * (0 : unitInterval).1,
              mul_nonneg (Nat.cast_nonneg n) (0 : unitInterval).2.1⟩ : ℝ≥0) = 0 := by
            ext; simp
          exact (congrArg (fun u : ℝ≥0 ↦ B u ω) h0_eq).trans h0
        rw [hB0', mul_zero]
      obtain ⟨p, k, t, ht1, ht2, hgt⟩ := hω hw0
      simp only [Set.mem_iUnion]; refine ⟨p, k, ?_⟩
      dsimp only [Bad, Set.mem_ofPred_eq]
      have hdiff_eq : rescaledBrownianPath B hcont n ω t -
          rescaledBrownianPath B hcont n ω (cmGridPt (2 ^ p) k.1 k.2.le) =
          (n : ℝ)⁻¹ * (B ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩ ω -
            B ⟨(n : ℝ) * ((k.1 : ℝ) / (2 ^ p : ℝ)), by positivity⟩ ω) := by
        rw [rescaledBrownianPath_apply, rescaledBrownianPath_apply, mul_sub]
        congr 3; ext; simp
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hnpos), inv_mul_eq_div,
        lt_div_iff₀ hnpos] at hgt
      have hle_sup := le_incrementRunningMaxAbs_of_mem_Icc (W := B) (hcont ω)
        (s := ⟨(n : ℝ) * ((k.1 : ℝ) / (2 ^ p : ℝ)), by positivity⟩)
        (t := ⟨(n : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)), by positivity⟩)
        (u := ⟨(n : ℝ) * t.1, mul_nonneg (Nat.cast_nonneg n) t.2.1⟩)
        ⟨mul_le_mul_of_nonneg_left ht1 hnpos.le, mul_le_mul_of_nonneg_left ht2 hnpos.le⟩
      linarith
    · exact Or.inl h0
  have hBad_p : ∀ p : ℕ,
      P (⋃ k : Fin (2 ^ p), Bad p k) ≤
        ENNReal.ofReal (4 * Real.exp (-(n : ℝ) * (max M 0 + 1)) * (1 / 2 : ℝ) ^ p) := by
    intro p
    have h2pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_sum
      (g := fun _ ↦ ENNReal.ofReal (4 * Real.exp (-(n : ℝ) * (max M 0 + 1) - 2 * (p : ℝ))))
      fun k _ ↦ ?_).trans ?_
    · let s : ℝ≥0 := ⟨(n : ℝ) * ((k.1 : ℝ) / (2 ^ p : ℝ)), by positivity⟩
      let t : ℝ≥0 := ⟨(n : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)), by positivity⟩
      have hst : s < t := mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.1) h2pos) hnpos
      have hlen : (t : ℝ) - (s : ℝ) = (n : ℝ) / (2 ^ p : ℝ) := by
        change (n : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / (2 ^ p : ℝ)) -
          (n : ℝ) * ((k.1 : ℝ) / (2 ^ p : ℝ)) = (n : ℝ) / (2 ^ p : ℝ)
        push_cast; field_simp; ring
      have htail := hB.measureReal_lt_incrementRunningMaxAbs_le hmeas_str hcont hst
        (by positivity : 0 ≤ (n : ℝ) * (C / (p + 1 : ℝ)))
      rw [Measure.real] at htail
      replace htail :=
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mpr htail
      refine htail.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
      rw [hlen]
      have hexp_simpl :
          -((n : ℝ) * (C / (p + 1 : ℝ))) ^ 2 / (2 * ((n : ℝ) / (2 ^ p : ℝ))) =
          -(n : ℝ) * L * (8 * (2 ^ p : ℝ) / (p + 1 : ℝ) ^ 2) := by
        have hCsq : C ^ 2 = 16 * L := by dsimp only [C]; rw [mul_pow, Real.sq_sqrt hL.le]; ring
        field_simp [hnpos.ne', h2pos.ne']; nlinarith [hCsq]
      have hratio : (p + 1 : ℝ) ≤ 8 * (2 ^ p : ℝ) / (p + 1 : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith [pow_three_le_eight_mul_two_pow p,
          show (p + 1 : ℝ) * (p + 1 : ℝ) ^ 2 = (p + 1 : ℝ) ^ 3 by ring]
      have h1 : (n : ℝ) * L * (p + 1 : ℝ) ≤
          (n : ℝ) * L * (8 * (2 ^ p : ℝ) / (p + 1 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      have h2 : (n : ℝ) * (max M 0 + 1) + 2 * (p : ℝ) ≤ (n : ℝ) * L * (p + 1 : ℝ) := by
        have hL1 : max M 0 + 1 ≤ L := le_max_left _ _
        have hL2 : 2 ≤ L := le_max_right _ _
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast show 1 ≤ n by omega
        have hp1 : (n : ℝ) * (max M 0 + 1) ≤ (n : ℝ) * L :=
          mul_le_mul_of_nonneg_left hL1 hnpos.le
        have hp2 : 2 * (p : ℝ) ≤ (n : ℝ) * L * (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg p)
        linarith [show (n : ℝ) * L * (p + 1 : ℝ) = (n : ℝ) * L + (n : ℝ) * L * (p : ℝ) by ring]
      linarith
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      rw [sub_eq_add_neg, Real.exp_add]
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have hexp_neg2 : 2 * Real.exp (-2) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have hinv : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hexp2
        linarith
      have hpow : (2 : ℝ) ^ p * Real.exp (-(2 * (p : ℝ))) ≤ (1 / 2 : ℝ) ^ p := by
        rw [show -(2 * (p : ℝ)) = (p : ℝ) * (-2) by ring, Real.exp_nat_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hexp_neg2 p
      calc (2 : ℝ) ^ p * (4 * (Real.exp (-(n : ℝ) * (max M 0 + 1)) * Real.exp (-(2 * (p : ℝ)))))
          = 4 * Real.exp (-(n : ℝ) * (max M 0 + 1)) *
              ((2 : ℝ) ^ p * Real.exp (-(2 * (p : ℝ)))) := by ring
        _ ≤ 4 * Real.exp (-(n : ℝ) * (max M 0 + 1)) * (1 / 2 : ℝ) ^ p :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  have hunion_bound : P (⋃ p : ℕ, ⋃ k : Fin (2 ^ p), Bad p k) ≤
      ENNReal.ofReal (8 * Real.exp (-(n : ℝ) * (max M 0 + 1))) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hBad_p).trans ?_)
    have hsumm : Summable fun p : ℕ ↦
        4 * Real.exp (-(n : ℝ) * (max M 0 + 1)) * (1 / 2 : ℝ) ^ p :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  calc P (rescaledBrownianPath B hcont n ⁻¹' Kᶜ)
      ≤ P E0 + P (⋃ p : ℕ, ⋃ k : Fin (2 ^ p), Bad p k) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (8 * Real.exp (-(n : ℝ) * (max M 0 + 1))) := by
        rw [show P E0 = 0 from ae_iff.mp hB.eval_zero_ae_eq_zero, zero_add]; exact hunion_bound
    _ ≤ ENNReal.ofReal (Real.exp (-M' * (n : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 8 * Real.exp (-(n : ℝ) * (max M 0 + 1))
            = Real.exp (Real.log 8 - (n : ℝ) * (max M 0 + 1)) := by
              rw [Real.exp_sub, Real.exp_log (by norm_num), div_eq_mul_inv, ← Real.exp_neg,
                neg_mul]
          _ ≤ Real.exp (-M' * (n : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hlog8 : Real.log 8 ≤ (n : ℝ) / 2 := by
                have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
                have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              dsimp only [M']; nlinarith

/-- Exponential tightness of rescaled Brownian motion in $L^p([0, 1])$ (`1 ≤ p`) at speed
$n \to +\infty$ (Remark `\label{r.3}` of `wr1.tex`). -/
theorem isExponentiallyTight_rescaledBrownian_lp {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsExponentiallyTight atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (continuousToLp p ∘ rescaledBrownianPath B hcont n)) := by
  rw [isExponentiallyTight_iff_forall_real]
  intro M
  obtain ⟨K, hK_comp, hK_bound⟩ := isExponentiallyTight_iff_forall_real.mp
    (isExponentiallyTight_rescaledBrownian_continuous hB hmeas hcont) M
  refine ⟨continuousToLp p '' K, hK_comp.image (continuous_continuousToLp p), ?_⟩
  refine (limsup_le_limsup ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)).trans_lt hK_bound
  have hmeas_n := measurable_rescaledBrownianPath hmeas hcont n
  have hle :
      (P.map (continuousToLp p ∘ rescaledBrownianPath B hcont n)) (continuousToLp p '' K)ᶜ ≤
        (P.map (rescaledBrownianPath B hcont n)) Kᶜ := by
    rw [Measure.map_apply ((measurable_continuousToLp p).comp hmeas_n)
          (hK_comp.image (continuous_continuousToLp p)).isClosed.isOpen_compl.measurableSet,
        Measure.map_apply hmeas_n hK_comp.isClosed.isOpen_compl.measurableSet]
    exact measure_mono fun _ hω hωK ↦ hω ⟨_, hωK, rfl⟩
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle)
    (EReal.coe_nonneg.mpr (invSpeed _ n).2)

/-- Exponential tightness of rescaled Brownian motion in $L^1([0, 1])$ at speed $n \to +\infty$
(Remark `\label{r.3}` of `wr1.tex`). -/
theorem isExponentiallyTight_rescaledBrownian_lpOne {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) :
    IsExponentiallyTight atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (continuousToLpOne ∘ rescaledBrownianPath B hcont n)) :=
  isExponentiallyTight_rescaledBrownian_lp hB hmeas hcont 1

/-! ### Schilder's Sample-Path Large Deviation Principle -/

/-- **Schilder's theorem in $C([0, 1], \mathbb{R})$** (Proposition `\label{l.2}` of `wr1.tex`):
the rescaled Brownian trajectories $w_n(t) = n^{-1} B(n t)$ satisfy a full large deviation
principle in $(C([0, 1], \mathbb{R}), \|\cdot\|_\infty)$ at speed $n \to +\infty$ with good
Cameron–Martin rate function `cameronMartinRate`. -/
theorem hasLDP_rescaledBrownian_continuous {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (rescaledBrownianPath B hcont n)) cameronMartinRate := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let gridTime (m n : ℕ) (j : Fin (m + 2)) : ℝ≥0 :=
    ⟨(n : ℝ) * ((j.1 : ℝ) / (m + 1 : ℝ)), by positivity⟩
  let xi (m n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (m + 1)) :=
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
      (normalizedBrownianIncrements B (gridTime m n) ω)
  let Z (m n : ℕ) (ω : Ω) : C(unitInterval, ℝ) :=
    if n = 0 then 0 else piecewiseLinear m ((Real.sqrt (n : ℝ))⁻¹ • xi m n ω)
  rw [← expGoodApproxRate_piecewiseLinear_eq]
  refine hasLDP_of_isExpGoodApprox_of_isExponentiallyTight (Z := Z)
    (tendsto_invSpeed_zero tendsto_natCast_atTop_atTop)
    (eventually_invSpeed_pos tendsto_natCast_atTop_atTop)
    (measurable_rescaledBrownianPath hmeas hcont)
        (fun m n ↦ by
          have hequiv_m : Measurable (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm :=
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.measurable
          rcases eq_or_ne n 0 with rfl | hn0
          · have hZ0 : Z m 0 = fun _ ↦ 0 := by ext ω; simp [Z]
            rw [hZ0]; exact measurable_const
          · have hZn : Z m n =
                fun ω ↦ piecewiseLinear m ((Real.sqrt (n : ℝ))⁻¹ • xi m n ω) := by
              ext ω; simp [Z, hn0]
            rw [hZn]
            exact (piecewiseLinear m).continuous.measurable.comp
              ((hequiv_m.comp (measurable_normalizedBrownianIncrements fun _ ↦ hmeas _)).const_smul
                (Real.sqrt (n : ℝ))⁻¹))
    ?_ ?_ (isExponentiallyTight_rescaledBrownian_continuous hB hmeas hcont)
  · rw [isExpGoodApprox_iff_forall_lt]
    intro δ hδ z
    obtain ⟨M, hM⟩ := exists_nat_gt (18 * (|z| + 1) / δ ^ 2)
    refine (eventually_ge_atTop M).mono fun m hm ↦ ?_
    have hmeas_str : ∀ u : ℝ≥0, StronglyMeasurable (B u) := fun u ↦ (hmeas u).stronglyMeasurable
    have hmpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hbound : ∀ n : ℕ, 1 ≤ n →
        P {ω | δ < dist (rescaledBrownianPath B hcont n ω) (Z m n ω)} ≤
          ENNReal.ofReal
            (4 * (m + 1 : ℝ) * Real.exp (-(n : ℝ) * ((m + 1 : ℝ) * δ ^ 2 / 18))) := by
      intro n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      let E0 : Set Ω := {ω | B 0 ω ≠ 0}
      let Bad (j : Fin (m + 1)) : Set Ω :=
        {ω | (n : ℝ) * δ / 3 <
          incrementRunningMaxAbs B (gridTime m n j.castSucc) (gridTime m n j.succ) ω}
      have hsub : {ω | δ < dist (rescaledBrownianPath B hcont n ω) (Z m n ω)} ⊆
          E0 ∪ ⋃ j : Fin (m + 1), Bad j := by
        intro ω hω
        by_cases h0 : B 0 ω = 0
        · right
          have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
          have hZn_ω : Z m n ω = piecewiseLinear m ((Real.sqrt (n : ℝ))⁻¹ • xi m n ω) := by
            simp [Z, hn_ne]
          change δ < dist (rescaledBrownianPath B hcont n ω) (Z m n ω) at hω
          rw [hZn_ω, dist_eq_norm] at hω
          have hex_t : ∃ t : unitInterval,
              δ < ‖(rescaledBrownianPath B hcont n ω -
                piecewiseLinear m ((Real.sqrt (n : ℝ))⁻¹ • xi m n ω)) t‖ := by
            by_contra hle; push Not at hle
            exact not_le_of_gt hω ((ContinuousMap.norm_le _ hδ.le).mpr hle)
          obtain ⟨t, ht⟩ := hex_t
          let k0 : ℕ := cmFloorIdx (m + 1) t
          have hk0_lt : k0 < m + 1 := cmFloorIdx_lt (Nat.succ_pos m) t
          let kFin : Fin (m + 1) := ⟨k0, hk0_lt⟩
          have hmem := mem_Icc_cmFloorIdx (Nat.succ_pos m) t
          change (k0 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ t.1 ∧
            t.1 ≤ ((k0 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) at hmem
          push_cast at hmem
          simp only [Set.mem_iUnion]; refine ⟨kFin, ?_⟩
          dsimp only [Bad, Set.mem_ofPred_eq]
          have hZ_step := piecewiseLinear_step_formula m ((Real.sqrt (n : ℝ))⁻¹ • xi m n ω) t
          dsimp only at hZ_step
          have hzk_eq : ∀ k : Fin (m + 1),
              ((Real.sqrt (n : ℝ))⁻¹ • xi m n ω) k / Real.sqrt (m + 1 : ℝ) =
                rescaledBrownianPath B hcont n ω
                  (cmGridPt (m + 1) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
                rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k.1 k.2.le) := by
            intro k
            simp only [xi, PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul,
              rescaledBrownianPath_apply]
            rw [normalizedBrownianIncrements_apply]
            have hgs : (gridTime m n k.succ : ℝ) =
                (n : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) := by rfl
            have hgc : (gridTime m n k.castSucc : ℝ) =
                (n : ℝ) * ((k.1 : ℝ) / (m + 1 : ℝ)) := by rfl
            have hlen : (gridTime m n k.succ : ℝ) - (gridTime m n k.castSucc : ℝ) =
                (n : ℝ) / (m + 1 : ℝ) := by
              rw [hgs, hgc]; push_cast; field_simp; ring
            have hgp1 : (⟨(n : ℝ) * (cmGridPt (m + 1) (k.1 + 1) (Nat.succ_le_of_lt k.2)).1,
                mul_nonneg (Nat.cast_nonneg n) (cmGridPt _ _ _).2.1⟩ : ℝ≥0) =
                gridTime m n k.succ := by
              ext; simp [gridTime]
            have hgp0 : (⟨(n : ℝ) * (cmGridPt (m + 1) k.1 k.2.le).1,
                mul_nonneg (Nat.cast_nonneg n) (cmGridPt _ _ _).2.1⟩ : ℝ≥0) =
                gridTime m n k.castSucc := by
              ext; simp [gridTime]
            rw [hgp1, hgp0, hlen, Real.sqrt_div hnpos.le, ← mul_sub]
            field_simp [hnpos.ne', hmpos.ne', (Real.sqrt_pos.mpr hnpos).ne',
              (Real.sqrt_pos.mpr hmpos).ne']
            rw [Real.sq_sqrt hnpos.le]; ring
          have htele : (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < k0),
              ((Real.sqrt (n : ℝ))⁻¹ • xi m n ω) k / Real.sqrt (m + 1 : ℝ)) =
              rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le) := by
            simp_rw [hzk_eq]
            have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.1 < k0),
                (rescaledBrownianPath B hcont n ω
                  (cmGridPt (m + 1) (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
                  rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k.1 k.2.le)) =
                ∑ k ∈ Finset.range k0,
                  (rescaledBrownianPath B hcont n ω
                    (cmGridPt (m + 1) (min (k + 1) (m + 1)) (min_le_right _ _)) -
                    rescaledBrownianPath B hcont n ω
                      (cmGridPt (m + 1) (min k (m + 1)) (min_le_right _ _))) := by
              refine Finset.sum_nbij (fun k : Fin (m + 1) ↦ k.1)
                (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) hk0_lt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
                (fun k _ ↦ ?_)
              congr 1
              · congr 1; ext; simp only [cmGridPt_coe, min_eq_left (Nat.succ_le_of_lt k.2)]
              · congr 1; ext; simp only [cmGridPt_coe, min_eq_left k.2.le]
            rw [hbij, Finset.sum_range_sub (fun k ↦
              rescaledBrownianPath B hcont n ω
                (cmGridPt (m + 1) (min k (m + 1)) (min_le_right _ _)))]
            have h0' : cmGridPt (m + 1) (min 0 (m + 1)) (min_le_right _ _) = 0 := by
              ext; simp [cmGridPt_coe]
            have hk0' : cmGridPt (m + 1) (min k0 (m + 1)) (min_le_right _ _) =
                cmGridPt (m + 1) k0 hk0_lt.le := by ext; simp [min_eq_left hk0_lt.le]
            have hw0 : rescaledBrownianPath B hcont n ω 0 = 0 := by
              rw [rescaledBrownianPath_apply]
              have h0_eq : (⟨(n : ℝ) * (0 : unitInterval).1,
                  mul_nonneg (Nat.cast_nonneg n) (0 : unitInterval).2.1⟩ : ℝ≥0) = 0 := by
                ext; simp
              rw [(congrArg (fun u : ℝ≥0 ↦ B u ω) h0_eq).trans h0, mul_zero]
            rw [h0', hk0', hw0, sub_zero]
          let θ : ℝ := (m + 1 : ℝ) * (t.1 - (k0 : ℝ) / (m + 1 : ℝ))
          have hθ0 : 0 ≤ θ := mul_nonneg hmpos.le (sub_nonneg.mpr hmem.1)
          have hθ1 : θ ≤ 1 := by
            dsimp only [θ]; rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hmpos.ne']
            linarith [(le_div_iff₀ hmpos).mp hmem.2]
          rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hZ_step, htele,
            hzk_eq ⟨k0, hk0_lt⟩] at ht
          have ht_nn : 0 ≤ (n : ℝ) * t.1 := mul_nonneg hnpos.le t.2.1
          have hrun := le_incrementRunningMaxAbs_of_mem_Icc (W := B) (hcont ω)
            (s := gridTime m n kFin.castSucc) (t := gridTime m n kFin.succ)
            (u := ⟨(n : ℝ) * t.1, ht_nn⟩)
            ⟨mul_le_mul_of_nonneg_left hmem.1 hnpos.le,
              mul_le_mul_of_nonneg_left
                (by simp only [Fin.val_succ, kFin]; push_cast; exact hmem.2) hnpos.le⟩
          have hrun_end := le_incrementRunningMaxAbs_of_mem_Icc (W := B) (hcont ω)
            (s := gridTime m n kFin.castSucc) (t := gridTime m n kFin.succ)
            (u := gridTime m n kFin.succ)
            ⟨mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k0) hmpos.le)
              hnpos.le, le_rfl⟩
          have hd1 : |rescaledBrownianPath B hcont n ω t -
              rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le)| ≤
              (n : ℝ)⁻¹ * incrementRunningMaxAbs B
                (gridTime m n kFin.castSucc) (gridTime m n kFin.succ) ω := by
            have heq : rescaledBrownianPath B hcont n ω t -
                rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le) =
                (n : ℝ)⁻¹ * (B ⟨(n : ℝ) * t.1, ht_nn⟩ ω -
                  B (gridTime m n kFin.castSucc) ω) := by
              rw [rescaledBrownianPath_apply, rescaledBrownianPath_apply, mul_sub]
              congr 3; ext; simp [gridTime, kFin]
            rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
            exact mul_le_mul_of_nonneg_left hrun (inv_nonneg.mpr hnpos.le)
          have hd2 : |rescaledBrownianPath B hcont n ω
                (cmGridPt (m + 1) (k0 + 1) (Nat.succ_le_of_lt hk0_lt)) -
              rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le)| ≤
              (n : ℝ)⁻¹ * incrementRunningMaxAbs B
                (gridTime m n kFin.castSucc) (gridTime m n kFin.succ) ω := by
            have heq : rescaledBrownianPath B hcont n ω
                  (cmGridPt (m + 1) (k0 + 1) (Nat.succ_le_of_lt hk0_lt)) -
                rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le) =
                (n : ℝ)⁻¹ *
                  (B (gridTime m n kFin.succ) ω - B (gridTime m n kFin.castSucc) ω) := by
              rw [rescaledBrownianPath_apply, rescaledBrownianPath_apply, mul_sub]
              congr 2
              · congr 1; ext; simp [gridTime, kFin]
              · congr 1; ext; simp [gridTime, kFin]
            rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
            exact mul_le_mul_of_nonneg_left hrun_end (inv_nonneg.mpr hnpos.le)
          have htri : |rescaledBrownianPath B hcont n ω t -
              (rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le) +
                θ * (rescaledBrownianPath B hcont n ω
                  (cmGridPt (m + 1) (k0 + 1) (Nat.succ_le_of_lt hk0_lt)) -
                  rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le)))| ≤
              2 * ((n : ℝ)⁻¹ * incrementRunningMaxAbs B
                (gridTime m n kFin.castSucc) (gridTime m n kFin.succ) ω) := by
            rw [← sub_sub]
            have h1 := abs_sub_le
              (rescaledBrownianPath B hcont n ω t -
                rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le))
              0 (θ * (rescaledBrownianPath B hcont n ω
                (cmGridPt (m + 1) (k0 + 1) (Nat.succ_le_of_lt hk0_lt)) -
                rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le)))
            rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hθ0] at h1
            nlinarith [abs_nonneg (rescaledBrownianPath B hcont n ω
              (cmGridPt (m + 1) (k0 + 1) (Nat.succ_le_of_lt hk0_lt)) -
              rescaledBrownianPath B hcont n ω (cmGridPt (m + 1) k0 hk0_lt.le))]
          have hlt2 : δ < 2 * ((n : ℝ)⁻¹ * incrementRunningMaxAbs B
              (gridTime m n kFin.castSucc) (gridTime m n kFin.succ) ω) :=
            ht.trans_le htri
          rw [← mul_assoc, mul_comm 2 (n : ℝ)⁻¹, mul_assoc, inv_mul_eq_div,
            lt_div_iff₀ hnpos] at hlt2
          have hmax_nn := incrementRunningMaxAbs_nonneg (W := B)
            (s := gridTime m n kFin.castSucc) (t := gridTime m n kFin.succ) (ω := ω)
          rw [div_lt_iff₀ (by norm_num)]
          nlinarith
        · exact Or.inl h0
      calc P {ω | δ < dist (rescaledBrownianPath B hcont n ω) (Z m n ω)}
          ≤ P E0 + ∑ j : Fin (m + 1), P (Bad j) := by
            refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
            exact add_le_add le_rfl ((measure_iUnion_le _).trans (by rw [tsum_fintype]))
        _ ≤ ENNReal.ofReal
            (4 * (m + 1 : ℝ) * Real.exp (-(n : ℝ) * ((m + 1 : ℝ) * δ ^ 2 / 18))) := by
            rw [show P E0 = 0 from ae_iff.mp hB.eval_zero_ae_eq_zero, zero_add]
            refine (Finset.sum_le_sum
              (g := fun _ ↦
                ENNReal.ofReal (4 * Real.exp (-(n : ℝ) * ((m + 1 : ℝ) * δ ^ 2 / 18))))
              fun j _ ↦ ?_).trans ?_
            · have hst : gridTime m n j.castSucc < gridTime m n j.succ :=
                mul_lt_mul_of_pos_left
                  (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j.1) hmpos) hnpos
              have hlen : (gridTime m n j.succ : ℝ) - (gridTime m n j.castSucc : ℝ) =
                  (n : ℝ) / (m + 1 : ℝ) := by
                change (n : ℝ) * (((j.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) -
                  (n : ℝ) * ((j.1 : ℝ) / (m + 1 : ℝ)) = (n : ℝ) / (m + 1 : ℝ)
                push_cast; field_simp; ring
              have htail :=
                hB.measureReal_lt_incrementRunningMaxAbs_le hmeas_str hcont hst
                  (by positivity : 0 ≤ (n : ℝ) * δ / 3)
              rw [Measure.real] at htail
              replace htail :=
                (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mpr htail
              refine htail.trans (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
              rw [hlen]; field_simp [hnpos.ne', hmpos.ne']; ring_nf; exact le_rfl
            · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))
    have hlim : limsup (fun n : ℕ ↦
        ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (P {ω | δ < dist (rescaledBrownianPath B hcont n ω) (Z m n ω)})) atTop ≤
        ((1 - (m + 1 : ℝ) * δ ^ 2 / 18 : ℝ) : EReal) := by
      obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * (m + 1 : ℝ))
      refine limsup_mul_ennrealLog_le_of_eventually_le_exp
        (eventually_invSpeed_pos tendsto_natCast_atTop_atTop)
        ((eventually_ge_atTop (max 1 N0)).mono fun n hn ↦ ?_)
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [coe_invSpeed_of_nonneg hnpos.le, div_inv_eq_mul]
      refine (hbound n hn1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h4m : 4 * (m + 1 : ℝ) ≤ Real.exp (n : ℝ) := by
        have h1 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN0
        linarith [Real.add_one_le_exp (n : ℝ)]
      calc 4 * (m + 1 : ℝ) * Real.exp (-(n : ℝ) * ((m + 1 : ℝ) * δ ^ 2 / 18))
          ≤ Real.exp (n : ℝ) * Real.exp (-(n : ℝ) * ((m + 1 : ℝ) * δ ^ 2 / 18)) :=
            mul_le_mul_of_nonneg_right h4m (Real.exp_pos _).le
        _ = Real.exp ((1 - (m + 1 : ℝ) * δ ^ 2 / 18) * (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
    refine hlim.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    have hm_gt : 18 * (|z| + 1) / δ ^ 2 < (m + 1 : ℝ) := by
      have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [div_lt_iff₀ (sq_pos_of_pos hδ)] at hm_gt
    have hdiv_gt : |z| + 1 < (m + 1 : ℝ) * δ ^ 2 / 18 := by
      rw [lt_div_iff₀ (by norm_num)]; linarith
    linarith [neg_abs_le z]
  · intro m
    let μ := stdGaussianEuclidean (m + 1)
    have hequiv_m : Measurable (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).symm.continuous.measurable
    have h0_int : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ interior (mvIntegrableExpSet μ) := by
      have huniv : mvIntegrableExpSet μ = Set.univ := by
        ext θ
        simp only [Set.mem_univ, iff_true, mem_mvIntegrableExpSet_iff, μ, stdGaussianEuclidean]
        rw [integrable_map_measure (by fun_prop) hequiv_m.aemeasurable]
        refine (Integrable.fintype_prod fun k ↦ integrable_exp_mul_gaussianReal (θ k)).congr
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_def]; rw [← Real.exp_sum]; congr 1
        simp [PiLp.inner_apply, mul_comm]
      rw [huniv, interior_univ]; exact Set.mem_univ _
    have hLDP_base := (hasLDP_mvEmpiricalMean (μ := μ) h0_int).map
      (isGoodRateFunction_mvCramerRate h0_int) (piecewiseLinear m).continuous
    have hlaw_eq : ∀ k : ℕ, P.map (Z m (k + 1)) =
        ((Measure.pi fun _ : Fin (k + 1) ↦ μ).map (mvSampleMean k)).map
          (piecewiseLinear m) := by
      intro k
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hZ_eq : Z m (k + 1) = (piecewiseLinear m) ∘
          (fun ω ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ • xi m (k + 1) ω) := by
        ext ω; simp [Z]
      have hxi_meas :
          Measurable (fun ω ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ • xi m (k + 1) ω) :=
        (hequiv_m.comp (measurable_normalizedBrownianIncrements fun _ ↦ hmeas _)).const_smul
          (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹
      rw [hZ_eq, ← Measure.map_map (piecewiseLinear m).continuous.measurable hxi_meas]
      congr 1
      let hequiv := (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
      have hstrict : StrictMono (gridTime m (k + 1)) := fun i j hij ↦ by
        change ((k + 1 : ℕ) : ℝ) * ((i.1 : ℝ) / (m + 1 : ℝ)) <
          ((k + 1 : ℕ) : ℝ) * ((j.1 : ℝ) / (m + 1 : ℝ))
        exact mul_lt_mul_of_pos_left
          (div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)) hkpos
      have hlaw_xi := (hB.hasLaw_normalizedBrownianIncrements hstrict).map_eq
      let v : ℝ≥0 := ((k + 1 : ℝ≥0))⁻¹
      have hv_coe : (v : ℝ) = (((k + 1 : ℕ) : ℝ))⁻¹ := by simp [v]
      have hLHS : P.map (fun ω ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ • xi m (k + 1) ω) =
          (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 v).map hequiv := by
        have hcomp : (fun ω ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ • xi m (k + 1) ω) =
            hequiv ∘
              (fun x : Fin (m + 1) → ℝ ↦ fun i ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ * x i) ∘
              normalizedBrownianIncrements B (gridTime m (k + 1)) := by
          ext ω i; simp [xi, hequiv]
        have hmul_meas : Measurable
            (fun x : Fin (m + 1) → ℝ ↦ fun i ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ * x i) :=
          Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _
        rw [hcomp, ← Measure.map_map hequiv_m
          (hmul_meas.comp (measurable_normalizedBrownianIncrements fun _ ↦ hmeas _)),
          ← Measure.map_map hmul_meas
            (measurable_normalizedBrownianIncrements fun _ ↦ hmeas _), hlaw_xi]
        congr 1
        rw [Measure.pi_map_pi (f := fun _ x ↦ (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ * x)
          fun _ ↦ (measurable_id.const_mul _).aemeasurable]
        refine congrArg Measure.pi (funext fun _ ↦ ?_)
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1
        ext
        rw [hv_coe]
        simp only [Nat.cast_add, Nat.cast_one, inv_pow, NNReal.coe_mk, inv_inj]
        exact Real.sq_sqrt (by positivity)
      have hRHS : (Measure.pi fun _ : Fin (k + 1) ↦ μ).map (mvSampleMean k) =
          (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 v).map hequiv := by
        let ν₁ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
        have hsum_meas : ∀ r : ℕ,
            Measurable (fun y : Fin (r + 1) → Fin (m + 1) → ℝ ↦ ∑ j : Fin (r + 1), y j) :=
          fun r ↦ Measurable.of_eval fun i ↦ by
            have hfn : (fun y : Fin (r + 1) → Fin (m + 1) → ℝ ↦ (∑ j : Fin (r + 1), y j) i) =
                fun y ↦ ∑ j : Fin (r + 1), y j i := by
              ext y; simp
            rw [hfn]
            exact Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_pi_apply i).comp (measurable_pi_apply j)
        have hconv : ∀ a b : ℝ≥0,
            (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 a) ∗
              (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 b) =
              Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 (a + b) := by
          intro a b
          have hpair := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (m + 1))
            (fun _ ↦ gaussianReal 0 a) (fun _ ↦ gaussianReal 0 b)
          rw [Measure.conv, ← hpair.map_eq, Measure.map_map (by fun_prop) hpair.measurable]
          have hsum_fn : (fun z : Fin (m + 1) → ℝ × ℝ ↦
              (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (m + 1)) z).1 +
                (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (m + 1)) z).2) =
              fun z i ↦ (z i).1 + (z i).2 := by
            funext z i
            simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
          rw [Function.comp_def, hsum_fn,
            Measure.pi_map_pi (f := fun _ (z : ℝ × ℝ) ↦ z.1 + z.2)
              (fun _ ↦ (by fun_prop : Measurable fun z : ℝ × ℝ ↦ z.1 + z.2).aemeasurable)]
          refine congrArg Measure.pi (funext fun _ ↦ ?_)
          simpa [Measure.conv] using
            (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := a) (v₂ := b))
        have hsum_pi : ∀ r : ℕ,
            (Measure.pi fun _ : Fin (r + 1) ↦ ν₁).map (fun y ↦ ∑ j : Fin (r + 1), y j) =
              Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 (r + 1 : ℝ≥0) := by
          intro r
          induction r with
          | zero =>
            have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ ν₁) 0
            have hfn : (fun y : Fin 1 → Fin (m + 1) → ℝ ↦ ∑ j : Fin 1, y j) =
                fun y ↦ y 0 := by ext y i; simp
            simpa [hfn, ν₁] using hmp.map_eq
          | succ r ih =>
            have hsplit := measurePreserving_piFinSuccAbove
              (fun _ : Fin (r + 2) ↦ ν₁) 0
            rw [← hsplit.symm.map_eq,
              Measure.map_map (hsum_meas (r + 1)) hsplit.symm.measurable]
            have hfn : ((fun y : Fin (r + 2) → Fin (m + 1) → ℝ ↦ ∑ j : Fin (r + 2), y j) ∘
                (MeasurableEquiv.piFinSuccAbove
                  (fun _ : Fin (r + 2) ↦ Fin (m + 1) → ℝ) 0).symm) =
                (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ p.1 + p.2) ∘
                  Prod.map id (fun y : Fin (r + 1) → Fin (m + 1) → ℝ ↦
                    ∑ j : Fin (r + 1), y j) := by
              ext ⟨x₀, y⟩ i
              rw [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
                Fin.sum_univ_succ]
              simp
            have hadd_pi_meas :
                Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦ p.1 + p.2) :=
              Measurable.of_eval fun i ↦
                ((measurable_pi_apply i).comp measurable_fst).add
                  ((measurable_pi_apply i).comp measurable_snd)
            rw [hfn, ← Measure.map_map hadd_pi_meas
              (measurable_id.prodMap (hsum_meas r)),
              ← Measure.map_prod_map _ _ measurable_id (hsum_meas r), Measure.map_id, ih]
            change ν₁ ∗ (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 (r + 1 : ℝ≥0)) = _
            rw [hconv 1 (r + 1 : ℝ≥0)]
            refine congrArg Measure.pi (funext fun _ ↦ congrArg (gaussianReal 0) ?_)
            ext; push_cast; ring
        have hprod : (Measure.pi fun _ : Fin (k + 1) ↦ μ) =
            (Measure.pi fun _ : Fin (k + 1) ↦ ν₁).map (fun y i ↦ hequiv (y i)) := by
          dsimp only [μ, stdGaussianEuclidean, ν₁, hequiv]
          exact (Measure.pi_map_pi fun _ ↦ hequiv_m.aemeasurable).symm
        have hmap_hequiv_meas :
            Measurable (fun (y : Fin (k + 1) → Fin (m + 1) → ℝ) i ↦ hequiv (y i)) :=
          Measurable.of_eval fun i ↦ hequiv_m.comp (measurable_pi_apply i)
        rw [hprod, Measure.map_map (measurable_mvSampleMean k) hmap_hequiv_meas]
        have hcomp2 : mvSampleMean k ∘
            (fun (y : Fin (k + 1) → Fin (m + 1) → ℝ) i ↦ hequiv (y i)) =
            hequiv ∘ (fun z : Fin (m + 1) → ℝ ↦ fun i ↦ ((k + 1 : ℝ))⁻¹ * z i) ∘
              fun y : Fin (k + 1) → Fin (m + 1) → ℝ ↦ ∑ j : Fin (k + 1), y j := by
          ext y i; simp [mvSampleMean_def, hequiv]
        have hmul_k_meas :
            Measurable (fun z : Fin (m + 1) → ℝ ↦ fun i ↦ ((k + 1 : ℝ))⁻¹ * z i) :=
          Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _
        rw [hcomp2, ← Measure.map_map hequiv_m (hmul_k_meas.comp (hsum_meas k)),
          ← Measure.map_map hmul_k_meas (hsum_meas k), hsum_pi k]
        congr 1
        rw [Measure.pi_map_pi (f := fun _ x ↦ ((k + 1 : ℝ))⁻¹ * x)
          fun _ ↦ (measurable_id.const_mul _).aemeasurable]
        refine congrArg Measure.pi (funext fun _ ↦ ?_)
        rw [gaussianReal_map_const_mul, mul_zero]
        congr 1
        ext; simp [hv_coe, sq]; field_simp
      exact hLHS.trans hRHS.symm
    have hspeed_eq : ∀ k : ℕ, invSpeed (fun n : ℕ ↦ (n : ℝ)) (k + 1) = ((k + 1 : ℝ≥0))⁻¹ := by
      intro k; rw [invSpeed_def, Real.toNNReal_inv]; congr 1; ext; simp
    refine ⟨hLDP_base.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · have h1 := hLDP_base.lower_bound G hG
      rw [← liminf_nat_add (fun n ↦
        ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
          ENNReal.log ((P.map (Z m n)) G)) 1]
      simpa only [hspeed_eq, hlaw_eq] using h1
    · have h2 := hLDP_base.upper_bound F hF
      rw [← limsup_nat_add (fun n ↦
        ((invSpeed (fun n : ℕ ↦ (n : ℝ)) n : ℝ) : EReal) *
          ENNReal.log ((P.map (Z m n)) F)) 1]
      simpa only [hspeed_eq, hlaw_eq] using h2

/-- **Schilder's theorem in $L^p([0, 1])$** (`1 ≤ p`):
the rescaled Brownian trajectories $w_n(t) = n^{-1} B(n t)$ satisfy a full large deviation
principle in $L^p([0, 1])$ at speed $n \to +\infty$ with good contracted Cameron–Martin rate
function `cameronMartinRateLp p`. -/
theorem hasLDP_rescaledBrownian_lp {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (continuousToLp p ∘ rescaledBrownianPath B hcont n))
      (cameronMartinRateLp p) := by
  have hmap : (fun n ↦ P.map (continuousToLp p ∘ rescaledBrownianPath B hcont n)) =
      fun n ↦ (P.map (rescaledBrownianPath B hcont n)).map (continuousToLp p) := by
    ext n S hS
    rw [Measure.map_apply
          ((measurable_continuousToLp p).comp (measurable_rescaledBrownianPath hmeas hcont n)) hS,
        Measure.map_apply (measurable_continuousToLp p) hS,
        Measure.map_apply (measurable_rescaledBrownianPath hmeas hcont n)
          ((measurable_continuousToLp p) hS)]
    rfl
  rw [hmap]
  exact (hasLDP_rescaledBrownian_continuous hB hmeas hcont).map
    isGoodRateFunction_cameronMartinRate (continuous_continuousToLp p)

/-- **Schilder's theorem in $L^1([0, 1])$** (Proposition `\label{l.2}` and Lemma `\label{l.1}` of
`wr1.tex`):
the rescaled Brownian trajectories $w_n(t) = n^{-1} B(n t)$ satisfy a full large deviation
principle in $L^1([0, 1])$ at speed $n \to +\infty$ with good contracted Cameron–Martin rate
function `cameronMartinRateL1`. -/
theorem hasLDP_rescaledBrownian_lpOne {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (continuousToLpOne ∘ rescaledBrownianPath B hcont n))
      cameronMartinRateL1 :=
  hasLDP_rescaledBrownian_lp hB hmeas hcont 1

end Papers.arxiv_2512_06325
