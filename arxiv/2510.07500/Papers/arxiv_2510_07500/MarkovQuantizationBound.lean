module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.MarkovQuantization

import PaperLib.Probability.SteinMethod.WeightedPoisson
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Invariance

/-!
# Repaired Markov GJS Quantization Bound Under Bounded Lipschitz Transition Densities

Formalization of the sharp repaired $O(1 / k)$ Markov GJS quantization error bound for
`arXiv:2510.07500v1` (*Black-Box Detection of LLM-Generated Text Using Generalized
Jensen-Shannon Divergence*), under standard Lean axioms.

While `errata_prop_quant_error_counterexample` refutes the unconditional Proposition 3.1
(`prop:quant-error`) for general threshold interval quantizers, imposing uniform upper and lower
density bounds $0 < m_0 \le p(x, y), q(x, y) \le M$ and joint $L$-Lipschitz continuity on a
compact interval $[a, a + W]$ yields an explicit $O(1 / k)$ quantization error bound under the
uniform $k$-bin partition.

## Main declarations

* **Bounded Lipschitz GJS perspective** (`abs_gjsPerspective_sub_le_of_bounds`):
  uniform Lipschitz estimate on $[m_0, M]^2$ with explicit constant $\log(M / m_0) + 3$.
* **Assumption D.4 from Lipschitz densities** (`isTVLipschitzKernel_withDensity_of_lipschitz`):
  density $L$-Lipschitz continuity in the conditioning state implies `IsTVLipschitzKernel S L`.
* **Sharp repaired $O(1 / k)$ uniform-partition bound**
  (`uniform_partition_markov_gjs_quantization_bound_of_binSupport`,
  `uniform_partition_markov_gjs_quantization_bound`,
  `uniform_partition_markov_gjs_quantization_bound_of_invariant`):
  explicit constant $5 (\log(M / m_0) + 3) L W / k$ bounding both state aggregation and
  output-binning errors (including the $\rho_P$- vs. $\rho_Q$-averaging mismatch on each bin).
* **Non-vacuous witness** (`exists_uniform_partition_markov_gjs_witness`):
  explicit state-dependent Markov kernels $S_P \ne S_Q$ on $[0, 1]$ with distinct invariant
  densities $\rho_P \ne \rho_Q$ satisfying every hypothesis uniformly in $k$ and $\alpha > 0$.
-/

public section

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_07500

section BoundedGJSLipschitz

private lemma mul_log_one_div_le_one {t : ℝ} (ht0 : 0 < t) :
    t * Real.log (1 / t) ≤ 1 := by
  have hlog : Real.log (1 / t) ≤ 1 / t - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht0)
  have hmul : t * Real.log (1 / t) ≤ t * (1 / t - 1) := mul_le_mul_of_nonneg_left hlog ht0.le
  have hsimp : t * (1 / t - 1) = 1 - t := by field_simp [ht0.ne']
  linarith

/-- For `0 < w < 1`, `0 < m₀ ≤ M`, and `p, p', q, q' ∈ [m₀, M]`, the bivariate GJS perspective
`gjsPerspective w` is Lipschitz on `[m₀, M]²` with explicit constant `Real.log (M / m₀) + 3`
depending only on `(m₀, M)`. -/
theorem abs_gjsPerspective_sub_le_of_bounds {w m₀ M p p' q q' : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hm₀ : 0 < m₀) (hmM : m₀ ≤ M)
    (hp : p ∈ Set.Icc m₀ M) (hp' : p' ∈ Set.Icc m₀ M)
    (hq : q ∈ Set.Icc m₀ M) (hq' : q' ∈ Set.Icc m₀ M) :
    |gjsPerspective w p' q' - gjsPerspective w p q| ≤
      (Real.log (M / m₀) + 3) * (|p' - p| + |q' - q|) := by
  have hM : 0 < M := hm₀.trans_le hmM
  set u := M⁻¹ * p
  set u' := M⁻¹ * p'
  set v := M⁻¹ * q
  set v' := M⁻¹ * q'
  have hm0M_pos : 0 < m₀ / M := div_pos hm₀ hM
  have hscale : ∀ {x : ℝ}, x ∈ Set.Icc m₀ M → m₀ / M ≤ M⁻¹ * x ∧ M⁻¹ * x ≤ 1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hx.1 (inv_nonneg.mpr hM.le)
    · rw [inv_mul_le_one₀ hM]; exact hx.2
  have hu_b := hscale hp; have hu'_b := hscale hp'
  have hv_b := hscale hq; have hv'_b := hscale hq'
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hm0M_pos.le.trans hu_b.1, hu_b.2⟩
  have hu' : u' ∈ Set.Icc (0 : ℝ) 1 := ⟨hm0M_pos.le.trans hu'_b.1, hu'_b.2⟩
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hm0M_pos.le.trans hv_b.1, hv_b.2⟩
  have hv' : v' ∈ Set.Icc (0 : ℝ) 1 := ⟨hm0M_pos.le.trans hv'_b.1, hv'_b.2⟩
  have hmax_u_ge : m₀ / M ≤ max u u' := hu_b.1.trans (le_max_left u u')
  have hmax_v_ge : m₀ / M ≤ max v v' := hv_b.1.trans (le_max_left v v')
  have hlog_bd : ∀ {z : ℝ}, m₀ / M ≤ z →
      max 1 (Real.log (1 / z)) + 1 ≤ Real.log (M / m₀) + 2 := by
    intro z hz
    have hdiv : 1 / z ≤ M / m₀ := by
      have h1 := one_div_le_one_div_of_le hm0M_pos hz
      rwa [one_div_div] at h1
    have hlog_le := Real.log_le_log (one_div_pos.mpr (hm0M_pos.trans_le hz)) hdiv
    have hlog_nn : 0 ≤ Real.log (M / m₀) := Real.log_nonneg ((one_le_div hm₀).mpr hmM)
    have hmax : max 1 (Real.log (1 / z)) ≤ Real.log (M / m₀) + 1 :=
      max_le (by linarith) (by linarith)
    linarith
  have hw_log : max (w * Real.log (1 / w)) w ≤ 1 :=
    max_le (mul_log_one_div_le_one hw0) hw1.le
  have h1w_log : max ((1 - w) * Real.log (1 / (1 - w))) (1 - w) ≤ 1 :=
    max_le (mul_log_one_div_le_one (sub_pos.mpr hw1)) (by linarith)
  have hL := gjsPerspective_approx_lipschitz hw0 hw1 hu hu' hv hv'
    (hm0M_pos.trans_le hmax_u_ge) (hm0M_pos.trans_le hmax_v_ge)
  have hcoef1 : w * (max 1 (Real.log (1 / max u u')) + 1) + max (w * Real.log (1 / w)) w ≤
      Real.log (M / m₀) + 3 := by
    have hm1 := mul_le_mul hw1.le (hlog_bd hmax_u_ge) (by positivity) zero_le_one
    linarith
  have hcoef2 : (1 - w) * (max 1 (Real.log (1 / max v v')) + 1) +
      max ((1 - w) * Real.log (1 / (1 - w))) (1 - w) ≤ Real.log (M / m₀) + 3 := by
    have hm2 := mul_le_mul (by linarith : 1 - w ≤ 1)
      (hlog_bd hmax_v_ge) (by positivity) zero_le_one
    linarith
  have hscaled : |gjsPerspective w u' v' - gjsPerspective w u v| ≤
      (Real.log (M / m₀) + 3) * (|u - u'| + |v - v'|) := by
    have h1 := mul_le_mul_of_nonneg_right hcoef1 (abs_nonneg (u - u'))
    have h2 := mul_le_mul_of_nonneg_right hcoef2 (abs_nonneg (v - v'))
    linarith
  have h_inv_mul : ∀ t : ℝ, M * (M⁻¹ * t) = t := fun t ↦ by field_simp [hM.ne']
  have hmul : |gjsPerspective w p' q' - gjsPerspective w p q| =
      M * |gjsPerspective w u' v' - gjsPerspective w u v| := by
    conv_lhs => rw [← h_inv_mul p', ← h_inv_mul p, ← h_inv_mul q', ← h_inv_mul q]
    rw [gjsPerspective_mul_nonneg_left hM.le, gjsPerspective_mul_nonneg_left hM.le,
      ← mul_sub, abs_mul, abs_of_pos hM]
  have hMu : M * |u - u'| = |p' - p| := by
    rw [← abs_of_pos hM, ← abs_mul, mul_sub, h_inv_mul p, h_inv_mul p', abs_sub_comm]
  have hMv : M * |v - v'| = |q' - q| := by
    rw [← abs_of_pos hM, ← abs_mul, mul_sub, h_inv_mul q, h_inv_mul q', abs_sub_comm]
  calc |gjsPerspective w p' q' - gjsPerspective w p q|
      = M * |gjsPerspective w u' v' - gjsPerspective w u v| := hmul
    _ ≤ M * ((Real.log (M / m₀) + 3) * (|u - u'| + |v - v'|)) :=
        mul_le_mul_of_nonneg_left hscaled hM.le
    _ = (Real.log (M / m₀) + 3) * (M * |u - u'| + M * |v - v'|) := by ring
    _ = (Real.log (M / m₀) + 3) * (|p' - p| + |q' - q|) := by rw [hMu, hMv]

end BoundedGJSLipschitz

section TVLipschitzFromDensity

/-- Any Markov kernel `S x = lam.withDensity (fun y ↦ ENNReal.ofReal (p x y))` whose base
probability measure `lam` is concentrated on `[a, a + W]` and whose density `p` is `L`-Lipschitz
in `x` uniformly for `y ∈ [a, a + W]` satisfies Assumption D.4 (`IsTVLipschitzKernel S L`). -/
theorem isTVLipschitzKernel_withDensity_of_lipschitz {a W L : ℝ} {lam : Measure ℝ}
    [IsProbabilityMeasure lam] (hlam_supp : lam (Set.Icc a (a + W))ᶜ = 0)
    {p : ℝ → ℝ → ℝ} {S : Kernel ℝ ℝ} [IsMarkovKernel S]
    (hS : ∀ x, S x = lam.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hp_nn : ∀ x y, 0 ≤ p x y)
    (hp_lip : ∀ x x' y, y ∈ Set.Icc a (a + W) → |p x y - p x' y| ≤ L * |x - x'|) :
    IsTVLipschitzKernel S L := by
  have hK_ne : (Set.Icc a (a + W)).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Set.compl_empty, measure_univ] at hlam_supp
    exact one_ne_zero hlam_supp
  have hL_nn : 0 ≤ L := by
    obtain ⟨y₀, hy₀⟩ := hK_ne
    simpa using (abs_nonneg _).trans (hp_lip 1 0 y₀ hy₀)
  rw [isTVLipschitzKernel_iff]
  refine ⟨hL_nn, fun x x' ↦ ?_⟩
  rw [ProbabilityTheory.probTvDist_def, one_div_mul_eq_div]
  refine MeasureTheory.tvDist_div_two_le_of_forall_abs_measureReal_sub_le fun E hE ↦ ?_
  have h_one_side : ∀ u v : ℝ, (S u).real E - (S v).real E ≤ L * |u - v| := by
    intro u v
    have h_ae : ∀ᵐ y ∂(lam.restrict E), y ∈ Set.Icc a (a + W) :=
      ae_restrict_of_ae (ae_iff.mpr hlam_supp)
    have h_mono : (S u) E ≤ (S v) E + ENNReal.ofReal (L * |u - v|) * lam E := by
      rw [hS u, hS v, withDensity_apply _ hE, withDensity_apply _ hE, ← setLIntegral_const,
        ← lintegral_add_right _ measurable_const]
      refine lintegral_mono_ae ?_
      filter_upwards [h_ae] with y hy
      have hdiff : p u y ≤ p v y + L * |u - v| := by
        linarith [(abs_le.mp (hp_lip u v y hy)).2]
      calc ENNReal.ofReal (p u y)
          ≤ ENNReal.ofReal (p v y + L * |u - v|) := ENNReal.ofReal_le_ofReal hdiff
        _ = ENNReal.ofReal (p v y) + ENNReal.ofReal (L * |u - v|) :=
            ENNReal.ofReal_add (hp_nn v y) (mul_nonneg hL_nn (abs_nonneg _))
    have h_toReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩) h_mono
    rw [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hL_nn (abs_nonneg _))] at h_toReal
    have hmul_le : (L * |u - v|) * lam.real E ≤ L * |u - v| :=
      mul_le_of_le_one_right (mul_nonneg hL_nn (abs_nonneg _)) measureReal_le_one
    change (S u).real E ≤ (S v).real E + (L * |u - v|) * lam.real E at h_toReal
    linarith
  have h2 := h_one_side x' x
  rw [abs_sub_comm] at h2
  exact abs_le.mpr ⟨by linarith, h_one_side x x'⟩

end TVLipschitzFromDensity

section UniformPartitionBound

private lemma uniformPartition_intervalBin_bounds {k : ℕ} (hk : 0 < k) {a W y : ℝ}
    (hy_mem : y ∈ Set.Icc a (a + W)) (j : Fin k)
    (hmem : y ∈ intervalBin hk
      (fun r : Fin (k - 1) ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W) j) :
    a + ((j.1 : ℝ) / (k : ℝ)) * W ≤ y ∧
      y ≤ a + (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W := by
  classical
  let b : Fin (k - 1) → ℝ := fun r ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W
  have h_lb : (∀ (hj : 0 < j.1), ¬ y < b ⟨j.1 - 1, by omega⟩) →
      a + ((j.1 : ℝ) / (k : ℝ)) * W ≤ y := fun h ↦ by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · simpa [hj0] using hy_mem.1
    · have hnot := h hj_pos
      push Not at hnot; dsimp only [b] at hnot
      rwa [Nat.sub_add_cancel hj_pos] at hnot
  rw [mem_intervalBin_iff, intervalQuantizer_def] at hmem
  split_ifs at hmem with hs
  · let S := Finset.univ.filter fun r : Fin (k - 1) ↦ y < b r
    have hSne : S.Nonempty :=
      ⟨hs.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.choose_spec⟩⟩
    have hval : (S.min' hSne).1 = j.1 := congrArg Fin.val hmem
    have hmem_min := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hub : y ≤ a + (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W := by
      have : b (S.min' hSne) = a + (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W := by simp [b, hval]
      linarith
    refine ⟨h_lb fun hj_pos hlt ↦ ?_, hub⟩
    have hle := Finset.min'_le S ⟨j.1 - 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    change (S.min' hSne).1 ≤ j.1 - 1 at hle
    omega
  · have hj_eq : j.1 = k - 1 := (congrArg Fin.val hmem).symm
    have hub : a + (((j.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W = a + W := by
      rw [hj_eq, Nat.sub_add_cancel hk, div_self (Nat.cast_ne_zero.mpr hk.ne'), one_mul]
    exact ⟨h_lb fun hj_pos hlt ↦ hs ⟨⟨j.1 - 1, by omega⟩, hlt⟩, by rw [hub]; exact hy_mem.2⟩

private lemma uniformPartition_abs_sub_le {k : ℕ} (hk : 0 < k) {a W : ℝ} {i : Fin k} {x x' : ℝ}
    (hx : x ∈ intervalBin hk
        (fun r : Fin (k - 1) ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W) i ∩ Set.Icc a (a + W))
    (hx' : x' ∈ intervalBin hk
        (fun r : Fin (k - 1) ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W) i ∩ Set.Icc a (a + W)) :
    |x - x'| ≤ W / (k : ℝ) := by
  have hx_b := uniformPartition_intervalBin_bounds hk hx.2 i hx.1
  have hx'_b := uniformPartition_intervalBin_bounds hk hx'.2 i hx'.1
  have hdiff : (a + (((i.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W) -
      (a + ((i.1 : ℝ) / (k : ℝ)) * W) = W / (k : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    push_cast; field_simp [hk_ne]; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma measure_inter_eq_of_compl_eq_zero {μ : Measure ℝ} {K E : Set ℝ}
    (hK : μ Kᶜ = 0) :
    μ (E ∩ K) = μ E := by
  rw [← Set.sdiff_compl]
  exact measure_sdiff_null (measure_mono_null (fun _ hx ↦ hx) hK)

private lemma measureReal_inter_eq_of_compl_eq_zero {μ : Measure ℝ} {K E : Set ℝ}
    (hK : μ Kᶜ = 0) :
    μ.real (E ∩ K) = μ.real E := by
  simp [Measure.real, measure_inter_eq_of_compl_eq_zero hK]

private lemma setIntegral_inter_eq_of_compl_eq_zero {μ : Measure ℝ} {K E : Set ℝ}
    (hKm : MeasurableSet K) (hK : μ Kᶜ = 0) (f : ℝ → ℝ) :
    ∫ x in E ∩ K, f x ∂μ = ∫ x in E, f x ∂μ := by
  rw [Set.inter_comm, ← Measure.restrict_restrict hKm]
  have hKE : (μ.restrict E) Kᶜ = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hK.le) bot_le
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hKE)]

private lemma integral_eq_setIntegral_of_compl_eq_zero {μ : Measure ℝ} {K : Set ℝ}
    (hKm : MeasurableSet K) (hK : μ Kᶜ = 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂μ = ∫ x in K, f x ∂μ := by
  rw [← setIntegral_univ, ← setIntegral_inter_eq_of_compl_eq_zero hKm hK, Set.univ_inter]

private lemma integrable_of_bounded {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) {lo hi : ℝ} (hbd : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    Integrable f μ := by
  refine (integrable_const (max |lo| |hi|)).mono' hf.aestronglyMeasurable ?_
  filter_upwards with x
  have hx := hbd x
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le lo, le_max_left |lo| |hi|],
    by linarith [le_abs_self hi, le_max_right |lo| |hi|]⟩

private lemma integrable_gjsPerspective_of_bounded {w m₀ M : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hm₀ : 0 < m₀) {lam : Measure ℝ} [IsFiniteMeasure lam] {p q : ℝ → ℝ}
    (hp : Measurable p) (hq : Measurable q)
    (hp_bd : ∀ y, m₀ ≤ p y ∧ p y ≤ M) (hq_bd : ∀ y, m₀ ≤ q y ∧ q y ≤ M) :
    Integrable (fun y ↦ gjsPerspective w (p y) (q y)) lam := by
  have hm : Measurable (fun y ↦ gjsPerspective w (p y) (q y)) :=
    (measurable_gjsPerspective w).comp (hp.prodMk hq)
  set Cψ := (-(w * Real.log w) + -((1 - w) * Real.log (1 - w))) * max M 0
  have hw_c : 0 ≤ -(w * Real.log w) := by nlinarith [Real.log_neg hw0 hw1]
  have h1w_c : 0 ≤ -((1 - w) * Real.log (1 - w)) := by
    nlinarith [Real.log_neg (sub_pos.mpr hw1) (by linarith : 1 - w < 1)]
  refine integrable_of_bounded hm (lo := 0) (hi := Cψ) fun y ↦ ?_
  have hpy := hp_bd y; have hqy := hq_bd y
  refine ⟨gjsPerspective_nonneg hw0.le hw1.le (hm₀.le.trans hpy.1) (hm₀.le.trans hqy.1), ?_⟩
  have hlin := gjsPerspective_le_linear hw0 hw1 (hm₀.le.trans hpy.1) (hm₀.le.trans hqy.1)
  dsimp only [Cψ]
  nlinarith [mul_le_mul_of_nonneg_left (hpy.2.trans (le_max_left M 0)) hw_c,
    mul_le_mul_of_nonneg_left (hqy.2.trans (le_max_left M 0)) h1w_c]

private noncomputable def kernelDensityOn (a W m₀ : ℝ) (p : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x ∈ Set.Icc a (a + W) ∧ y ∈ Set.Icc a (a + W) then p x y else m₀

private lemma measurable_kernelDensityOn {a W m₀ : ℝ} {p : ℝ → ℝ → ℝ}
    (hp : Measurable (Function.uncurry p)) :
    Measurable (Function.uncurry (kernelDensityOn a W m₀ p)) := by
  let S : Set (ℝ × ℝ) := Set.Icc a (a + W) ×ˢ Set.Icc a (a + W)
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have heq : Function.uncurry (kernelDensityOn a W m₀ p) =
      fun z : ℝ × ℝ ↦ if z ∈ S then Function.uncurry p z else m₀ := by
    ext ⟨x, y⟩; simp only [uncurry_apply_pair, kernelDensityOn, S, Set.mem_prod]
  rw [heq]; exact Measurable.ite hS hp measurable_const

private lemma kernelDensityOn_bounds {a W m₀ M : ℝ} (hmM : m₀ ≤ M) {p : ℝ → ℝ → ℝ}
    (hp_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ p x y ∧ p x y ≤ M) (x y : ℝ) :
    m₀ ≤ kernelDensityOn a W m₀ p x y ∧ kernelDensityOn a W m₀ p x y ≤ M := by
  dsimp only [kernelDensityOn]
  split_ifs with h
  · exact hp_bd x y h.1 h.2
  · exact ⟨le_rfl, hmM⟩

private lemma kernelDensityOn_eq_of_mem {a W m₀ : ℝ} {p : ℝ → ℝ → ℝ}
    {x y : ℝ} (hx : x ∈ Set.Icc a (a + W)) (hy : y ∈ Set.Icc a (a + W)) :
    kernelDensityOn a W m₀ p x y = p x y :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h

private lemma withDensity_kernelDensityOn {a W m₀ : ℝ} {lam : Measure ℝ}
    (hlam : lam (Set.Icc a (a + W))ᶜ = 0) {p : ℝ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc a (a + W)) :
    lam.withDensity (fun y ↦ ENNReal.ofReal (kernelDensityOn a W m₀ p x y)) =
      lam.withDensity (fun y ↦ ENNReal.ofReal (p x y)) := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_iff.mpr hlam] with y hy
  rw [kernelDensityOn_eq_of_mem hx hy]

private noncomputable def binAvgDensity (μ : Measure ℝ) (E : Set ℝ)
    (f : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ x in E, f x y ∂μ) / μ.real E

private lemma measurable_binAvgDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : Set ℝ} {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (binAvgDensity μ E f) :=
  (StronglyMeasurable.integral_prod_left hf.stronglyMeasurable).measurable.div_const (μ.real E)

private lemma setAvg_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : Set ℝ} (hE : MeasurableSet E) (hμE : μ E ≠ 0)
    {f : ℝ → ℝ} (hf : IntegrableOn f E μ) {lo hi : ℝ}
    (hbd : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    (∫ x in E, f x ∂μ) / μ.real E ∈ Set.Icc lo hi := by
  have hμE_pos : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm ((measureReal_eq_zero_iff (h := measure_ne_top μ E)).not.mpr hμE))
  have h_lb : lo * μ.real E ≤ ∫ x in E, f x ∂μ := by
    simpa [setIntegral_const, mul_comm] using
      setIntegral_mono_on (integrable_const lo).integrableOn hf hE fun x _ ↦ (hbd x).1
  have h_ub : ∫ x in E, f x ∂μ ≤ hi * μ.real E := by
    simpa [setIntegral_const, mul_comm] using
      setIntegral_mono_on hf (integrable_const hi).integrableOn hE fun x _ ↦ (hbd x).2
  exact ⟨(le_div_iff₀ hμE_pos).mpr h_lb, (div_le_iff₀ hμE_pos).mpr h_ub⟩

private lemma binAvgDensity_bounds {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : Set ℝ} (hE : MeasurableSet E) (hμE : μ E ≠ 0) {m₀ M : ℝ}
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bd : ∀ x y, m₀ ≤ f x y ∧ f x y ≤ M) (y : ℝ) :
    m₀ ≤ binAvgDensity μ E f y ∧ binAvgDensity μ E f y ≤ M :=
  setAvg_mem_Icc hE hμE
    (integrable_of_bounded (hf_meas.comp (measurable_id.prodMk measurable_const))
      (fun x ↦ hf_bd x y)).integrableOn
    (fun x ↦ hf_bd x y)

private lemma abs_sub_setAvg_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : Set ℝ} (hE : MeasurableSet E) (hμE : μ E ≠ 0)
    {f : ℝ → ℝ} (hf : IntegrableOn f E μ) {c δ : ℝ}
    (hdiff : ∀ x ∈ E, |c - f x| ≤ δ) :
    |c - (∫ x in E, f x ∂μ) / μ.real E| ≤ δ := by
  have hμE_pos : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm ((measureReal_eq_zero_iff (h := measure_ne_top μ E)).not.mpr hμE))
  have h_eq : c - (∫ x in E, f x ∂μ) / μ.real E = (∫ x in E, (c - f x) ∂μ) / μ.real E := by
    rw [integral_sub (integrable_const c).integrableOn hf, setIntegral_const, smul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hμE_pos.ne']
  rw [h_eq, abs_div, abs_of_pos hμE_pos, div_le_iff₀ hμE_pos]
  have h_norm : |∫ x in E, (c - f x) ∂μ| ≤ ∫ x in E, |c - f x| ∂μ := by
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (fun x ↦ c - f x) (μ := μ.restrict E))
  have h_mono := setIntegral_mono_on ((integrable_const c).integrableOn.sub hf).abs
    (integrable_const δ).integrableOn hE hdiff
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h_mono
  exact h_norm.trans h_mono

private lemma binAvgKernelMeasure_eq_withDensity {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    {a W m₀ M : ℝ} (hm₀ : 0 < m₀) (hmM : m₀ ≤ M)
    {lam μ : Measure ℝ} [IsFiniteMeasure lam] [IsFiniteMeasure μ]
    (hlam : lam (Set.Icc a (a + W))ᶜ = 0) (hμ : μ (Set.Icc a (a + W))ᶜ = 0)
    {p : ℝ → ℝ → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ p x y ∧ p x y ≤ M)
    {κ : Kernel ℝ ℝ} (hκ : ∀ x, κ x = lam.withDensity fun y ↦ ENNReal.ofReal (p x y))
    {i : Fin k} (hμi : μ (intervalBin hk b i) ≠ 0) :
    let K := Set.Icc a (a + W)
    let pK := kernelDensityOn a W m₀ p
    binAvgKernelMeasure hk b μ κ i =
      lam.withDensity fun y ↦ ENNReal.ofReal (binAvgDensity μ (intervalBin hk b i ∩ K) pK y) := by
  intro K pK
  have hBi : MeasurableSet (intervalBin hk b i) := measurableSet_intervalBin hk b i
  have hBiK : MeasurableSet (intervalBin hk b i ∩ K) := hBi.inter measurableSet_Icc
  have hpK_meas : Measurable (Function.uncurry pK) := measurable_kernelDensityOn hp_meas
  have hpK_bd : ∀ x y, m₀ ≤ pK x y ∧ pK x y ≤ M := kernelDensityOn_bounds hmM hp_bd
  have hμ_real_BiK : μ.real (intervalBin hk b i ∩ K) = μ.real (intervalBin hk b i) :=
    measureReal_inter_eq_of_compl_eq_zero hμ
  have hμ_real_pos : 0 < μ.real (intervalBin hk b i) := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm ((measureReal_eq_zero_iff (h := measure_ne_top μ _)).not.mpr hμi))
  ext E hE
  rw [binAvgKernelMeasure_of_ne_zero hk b μ κ hμi, smul_apply, smul_eq_mul,
    Measure.bind_apply hE κ.aemeasurable, withDensity_apply _ hE]
  have h_restr : μ.restrict (intervalBin hk b i) = μ.restrict (intervalBin hk b i ∩ K) := by
    calc μ.restrict (intervalBin hk b i)
        = (μ.restrict K).restrict (intervalBin hk b i) := by
            rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)]
      _ = μ.restrict (intervalBin hk b i ∩ K) := Measure.restrict_restrict hBi
  have h_bind_eq : ∫⁻ x in intervalBin hk b i, (κ x) E ∂μ =
      ∫⁻ x in intervalBin hk b i ∩ K, (∫⁻ y in E, ENNReal.ofReal (pK x y) ∂lam) ∂μ := by
    rw [h_restr]
    refine setLIntegral_congr_fun hBiK fun x hx ↦ ?_
    rw [hκ x, ← withDensity_kernelDensityOn hlam hx.2, withDensity_apply _ hE]
  have h_swap : ∫⁻ x in intervalBin hk b i ∩ K,
        (∫⁻ y in E, ENNReal.ofReal (pK x y) ∂lam) ∂μ =
      ∫⁻ y in E, (∫⁻ x in intervalBin hk b i ∩ K, ENNReal.ofReal (pK x y) ∂μ) ∂lam :=
    lintegral_lintegral_swap hpK_meas.ennreal_ofReal.aemeasurable
  rw [h_bind_eq, h_swap, ← lintegral_const_mul _ hpK_meas.ennreal_ofReal.lintegral_prod_left]
  refine setLIntegral_congr_fun hE fun y _ ↦ ?_
  have hp_int : IntegrableOn (fun x ↦ pK x y) (intervalBin hk b i ∩ K) μ :=
    (integrable_of_bounded (hpK_meas.comp (measurable_id.prodMk measurable_const))
      (fun x ↦ hpK_bd x y)).integrableOn
  have h_nn : 0 ≤ᵐ[μ.restrict (intervalBin hk b i ∩ K)] (fun x ↦ pK x y) :=
    Filter.Eventually.of_forall fun x ↦ hm₀.le.trans (hpK_bd x y).1
  have h_inv_eq : (μ (intervalBin hk b i))⁻¹ =
      ENNReal.ofReal ((μ.real (intervalBin hk b i))⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hμ_real_pos, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int h_nn, h_inv_eq,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hμ_real_pos.le),
    binAvgDensity, hμ_real_BiK, div_eq_inv_mul]

private lemma binAvgDensity_measureReal_bin {k : ℕ} (hk : 0 < k) (b : Fin (k - 1) → ℝ)
    {a W m₀ M : ℝ} (hm₀ : 0 < m₀) (hmM : m₀ ≤ M)
    {lam μ : Measure ℝ} [IsFiniteMeasure lam] [IsFiniteMeasure μ]
    (hlam : lam (Set.Icc a (a + W))ᶜ = 0) (hμ : μ (Set.Icc a (a + W))ᶜ = 0)
    {p : ℝ → ℝ → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ p x y ∧ p x y ≤ M)
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = lam.withDensity fun y ↦ ENNReal.ofReal (p x y))
    {i : Fin k} (hμi : μ (intervalBin hk b i) ≠ 0) (j : Fin k) :
    quantizedTransitionMatrix hk b κ μ i j =
      ∫ y in intervalBin hk b j ∩ Set.Icc a (a + W),
        binAvgDensity μ (intervalBin hk b i ∩ Set.Icc a (a + W))
          (kernelDensityOn a W m₀ p) y ∂lam := by
  set K := Set.Icc a (a + W)
  set pK := kernelDensityOn a W m₀ p
  have hμi_real : μ.real (intervalBin hk b i) ≠ 0 :=
    (measureReal_eq_zero_iff (h := measure_ne_top μ _)).not.mpr hμi
  have hpK_meas : Measurable (Function.uncurry pK) := measurable_kernelDensityOn hp_meas
  have h_BiK_ne : μ (intervalBin hk b i ∩ K) ≠ 0 := by
    rwa [measure_inter_eq_of_compl_eq_zero hμ]
  have h_avg_bd := binAvgDensity_bounds
    ((measurableSet_intervalBin hk b i).inter measurableSet_Icc)
    h_BiK_ne hpK_meas (kernelDensityOn_bounds hmM hp_bd)
  have h_avg_int : Integrable (binAvgDensity μ (intervalBin hk b i ∩ K) pK) lam :=
    integrable_of_bounded (measurable_binAvgDensity hpK_meas) h_avg_bd
  have h_nn : 0 ≤ᵐ[lam.restrict (intervalBin hk b j)]
      binAvgDensity μ (intervalBin hk b i ∩ K) pK :=
    Filter.Eventually.of_forall fun y ↦ hm₀.le.trans (h_avg_bd y).1
  rw [quantizedTransitionMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hμi_real,
    quantizedEdgeMeasure_apply, quantizedStationaryWeight_apply,
    ← measureReal_binAvgKernelMeasure hk b μ κ hμi_real (measurableSet_intervalBin hk b j),
    binAvgKernelMeasure_eq_withDensity hk b hm₀ hmM hlam hμ hp_meas hp_bd hκ hμi,
    Measure.real, withDensity_apply _ (measurableSet_intervalBin hk b j),
    ← ofReal_integral_eq_lintegral_ofReal h_avg_int.integrableOn h_nn,
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hm₀.le.trans (h_avg_bd y).1),
    setIntegral_inter_eq_of_compl_eq_zero measurableSet_Icc hlam]

/-- **Sharp repaired uniform-partition Markov GJS quantization bound** (bin-support version):
under uniform density bounds `0 < m₀ ≤ p, q ≤ M` and joint `L`-Lipschitz continuity on
`[a, a + W]`, provided `ρ_P(B_i) ≠ 0` whenever `ρ_Q(B_i) ≠ 0`, the uniform `k`-bin threshold
quantizer achieves `O(1 / k)` Markov GJS discretization error with explicit constant
`5 * (log (M / m₀) + 3) * L * W`. -/
theorem uniform_partition_markov_gjs_quantization_bound_of_binSupport
    {k : ℕ} (hk : 0 < k) {α a W m₀ M L : ℝ}
    (hα : 0 < α) (_hW : 0 < W) (hm₀ : 0 < m₀) (hmM : m₀ ≤ M) (hL : 0 ≤ L)
    {lam ρ_P ρ_Q : Measure ℝ}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure ρ_P] [IsProbabilityMeasure ρ_Q]
    (hlam_supp : lam (Set.Icc a (a + W))ᶜ = 0)
    (hρP_supp : ρ_P (Set.Icc a (a + W))ᶜ = 0)
    (hρQ_supp : ρ_Q (Set.Icc a (a + W))ᶜ = 0)
    {p q : ℝ → ℝ → ℝ} {S_P S_Q : Kernel ℝ ℝ}
    [IsMarkovKernel S_P] [IsMarkovKernel S_Q]
    (hSP : ∀ x, S_P x = lam.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hSQ : ∀ x, S_Q x = lam.withDensity fun y ↦ ENNReal.ofReal (q x y))
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable (Function.uncurry q))
    (hp_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ p x y ∧ p x y ≤ M)
    (hq_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ q x y ∧ q x y ≤ M)
    (hp_lip : ∀ x x' y y', x ∈ Set.Icc a (a + W) → x' ∈ Set.Icc a (a + W) →
      y ∈ Set.Icc a (a + W) → y' ∈ Set.Icc a (a + W) →
      |p x y - p x' y'| ≤ L * (|x - x'| + |y - y'|))
    (hq_lip : ∀ x x' y y', x ∈ Set.Icc a (a + W) → x' ∈ Set.Icc a (a + W) →
      y ∈ Set.Icc a (a + W) → y' ∈ Set.Icc a (a + W) →
      |q x y - q x' y'| ≤ L * (|x - x'| + |y - y'|))
    (hPQ_bin : ∀ i : Fin k,
      ρ_Q (intervalBin hk (fun r ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W) i) ≠ 0 →
      ρ_P (intervalBin hk (fun r ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W) i) ≠ 0) :
    let b : Fin (k - 1) → ℝ := fun r ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W
    |kernelMarkovGJS S_P S_Q ρ_Q α -
      markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
        (quantizedTransitionMatrix hk b S_Q ρ_Q) α
        (quantizedStationaryWeight hk b ρ_Q)| ≤
      (5 * (Real.log (M / m₀) + 3) * L * W) / (k : ℝ) := by
  intro b
  set w := gjsWeight α
  have hw0 : 0 < w := gjsWeight_pos hα
  have hw1 : w < 1 := gjsWeight_lt_one hα.le
  set K : Set ℝ := Set.Icc a (a + W)
  have hK_meas : MeasurableSet K := measurableSet_Icc
  set pK := kernelDensityOn a W m₀ p
  set qK := kernelDensityOn a W m₀ q
  have hpK_meas : Measurable (Function.uncurry pK) := measurable_kernelDensityOn hp_meas
  have hqK_meas : Measurable (Function.uncurry qK) := measurable_kernelDensityOn hq_meas
  have hpK_bd : ∀ x y, m₀ ≤ pK x y ∧ pK x y ≤ M := kernelDensityOn_bounds hmM hp_bd
  have hqK_bd : ∀ x y, m₀ ≤ qK x y ∧ qK x y ≤ M := kernelDensityOn_bounds hmM hq_bd
  set L_gjs := Real.log (M / m₀) + 3
  have hLgjs_nn : 0 ≤ L_gjs := by
    linarith [Real.log_nonneg ((one_le_div hm₀).mpr hmM)]
  have h_sum_bin : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ∑ i : Fin k, μ.real (intervalBin hk b i) = 1 := fun μ _ ↦ by
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ pairwise_disjoint_intervalBin hk b hij)
      (fun i _ ↦ measurableSet_intervalBin hk b i)]
    simp [iUnion_intervalBin hk b]
  have h_sum_ρQ := h_sum_bin ρ_Q
  have h_sum_lam := h_sum_bin lam
  let ψ : ℝ → ℝ → ℝ := fun x y ↦ gjsPerspective w (pK x y) (qK x y)
  have hψ_meas : Measurable (Function.uncurry ψ) :=
    (measurable_gjsPerspective w).comp (hpK_meas.prodMk hqK_meas)
  let Cψ : ℝ := (-(w * Real.log w) + -((1 - w) * Real.log (1 - w))) * max M 0
  have hψ_bd : ∀ x y, 0 ≤ ψ x y ∧ ψ x y ≤ Cψ := fun x y ↦ by
    have hw_c : 0 ≤ -(w * Real.log w) := by nlinarith [Real.log_neg hw0 hw1]
    have h1w_c : 0 ≤ -((1 - w) * Real.log (1 - w)) := by
      nlinarith [Real.log_neg (sub_pos.mpr hw1) (by linarith : 1 - w < 1)]
    have hpx := hpK_bd x y; have hqx := hqK_bd x y
    refine ⟨gjsPerspective_nonneg hw0.le hw1.le (hm₀.le.trans hpx.1) (hm₀.le.trans hqx.1), ?_⟩
    have hlin := gjsPerspective_le_linear hw0 hw1 (hm₀.le.trans hpx.1) (hm₀.le.trans hqx.1)
    dsimp only [Cψ]
    nlinarith [mul_le_mul_of_nonneg_left (hpx.2.trans (le_max_left M 0)) hw_c,
      mul_le_mul_of_nonneg_left (hqx.2.trans (le_max_left M 0)) h1w_c]
  have hψ_x_meas : Measurable (fun x ↦ ∫ y, ψ x y ∂lam) :=
    (StronglyMeasurable.integral_prod_right hψ_meas.stronglyMeasurable).measurable
  have hψ_x_int : Integrable (fun x ↦ ∫ y, ψ x y ∂lam) ρ_Q :=
    integrable_of_bounded hψ_x_meas (lo := 0) (hi := Cψ) fun x ↦ by
      have hy_int := integrable_gjsPerspective_of_bounded (lam := lam) hw0 hw1 hm₀
        (hpK_meas.comp (measurable_const.prodMk measurable_id))
        (hqK_meas.comp (measurable_const.prodMk measurable_id)) (hpK_bd x) (hqK_bd x)
      have h := integral_mono hy_int (integrable_const Cψ) (fun y ↦ (hψ_bd x y).2)
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
      exact ⟨integral_nonneg fun y ↦ (hψ_bd x y).1, h⟩
  have hfDiv_eq_on_K : ∀ x ∈ K,
      (csiszarFDiv (fJS w) (S_P x) (S_Q x)).toReal = ∫ y, ψ x y ∂lam := fun x hx ↦ by
    have hSPx : S_P x = lam.withDensity fun y ↦ ENNReal.ofReal (pK x y) := by
      rw [hSP x, withDensity_kernelDensityOn hlam_supp hx]
    have hSQx : S_Q x = lam.withDensity fun y ↦ ENNReal.ofReal (qK x y) := by
      rw [hSQ x, withDensity_kernelDensityOn hlam_supp hx]
    exact toReal_csiszarFDiv_fJS_withDensity hw0 hw1
      (hpK_meas.comp (measurable_const.prodMk measurable_id))
      (hqK_meas.comp (measurable_const.prodMk measurable_id))
      (Filter.Eventually.of_forall fun y ↦ ⟨hm₀.le.trans (hpK_bd x y).1, (hpK_bd x y).2⟩)
      (Filter.Eventually.of_forall fun y ↦ ⟨hm₀.le.trans (hqK_bd x y).1, (hqK_bd x y).2⟩)
      hSPx hSQx
  have hkernel_int :
      Integrable (fun x ↦ (csiszarFDiv (fJS w) (S_P x) (S_Q x)).toReal) ρ_Q :=
    integrable_toReal_csiszarFDiv_fJS S_P S_Q ρ_Q hα
  have h_inter_eq : ∀ (i : Fin k) (hQi : ρ_Q (intervalBin hk b i) ≠ 0),
      let pBar := binAvgDensity ρ_Q (intervalBin hk b i ∩ K) pK
      let qBar := binAvgDensity ρ_Q (intervalBin hk b i ∩ K) qK
      (csiszarFDiv (fJS w) (binAvgKernelMeasure hk b ρ_Q S_P i)
        (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal =
        ∫ y, gjsPerspective w (pBar y) (qBar y) ∂lam := fun i hQi ↦ by
    have hBiK : MeasurableSet (intervalBin hk b i ∩ K) :=
      (measurableSet_intervalBin hk b i).inter hK_meas
    have hBiK_ne : ρ_Q (intervalBin hk b i ∩ K) ≠ 0 := by
      rwa [measure_inter_eq_of_compl_eq_zero hρQ_supp]
    have hpB := binAvgDensity_bounds hBiK hBiK_ne hpK_meas hpK_bd
    have hqB := binAvgDensity_bounds hBiK hBiK_ne hqK_meas hqK_bd
    have := isProbabilityMeasure_binAvgKernelMeasure hk b ρ_Q S_P hQi
    have := isProbabilityMeasure_binAvgKernelMeasure hk b ρ_Q S_Q hQi
    exact toReal_csiszarFDiv_fJS_withDensity hw0 hw1 (measurable_binAvgDensity hpK_meas)
      (measurable_binAvgDensity hqK_meas)
      (Filter.Eventually.of_forall fun y ↦ ⟨hm₀.le.trans (hpB y).1, (hpB y).2⟩)
      (Filter.Eventually.of_forall fun y ↦ ⟨hm₀.le.trans (hqB y).1, (hqB y).2⟩)
      (binAvgKernelMeasure_eq_withDensity hk b hm₀ hmM hlam_supp hρQ_supp hp_meas hp_bd hSP hQi)
      (binAvgKernelMeasure_eq_withDensity hk b hm₀ hmM hlam_supp hρQ_supp hq_meas hq_bd hSQ
        hQi)
  -- Step 1: Bound `|kernelMarkovGJS - intermediateMarkovGJS|`
  have hTerm1 : |kernelMarkovGJS S_P S_Q ρ_Q α -
      intermediateMarkovGJS hk b S_P S_Q ρ_Q α| ≤ (2 * L_gjs * L * W) / (k : ℝ) := by
    rw [kernelMarkovGJS_def, intermediateMarkovGJS_def, ← setIntegral_univ,
      ← iUnion_intervalBin hk b,
      integral_iUnion_fintype (fun i ↦ measurableSet_intervalBin hk b i)
        (pairwise_disjoint_intervalBin hk b) (fun _ ↦ hkernel_int.integrableOn),
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_row : ∀ i : Fin k,
        |(∫ x in intervalBin hk b i, (csiszarFDiv (fJS w) (S_P x) (S_Q x)).toReal ∂ρ_Q) -
          quantizedStationaryWeight hk b ρ_Q i *
            (csiszarFDiv (fJS w) (binAvgKernelMeasure hk b ρ_Q S_P i)
              (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal| ≤
          ρ_Q.real (intervalBin hk b i) * ((2 * L_gjs * L * W) / (k : ℝ)) := fun i ↦ by
      have hBi : MeasurableSet (intervalBin hk b i) := measurableSet_intervalBin hk b i
      have hBiK : MeasurableSet (intervalBin hk b i ∩ K) := hBi.inter hK_meas
      by_cases hQi : ρ_Q (intervalBin hk b i) = 0
      · have hQi_real : ρ_Q.real (intervalBin hk b i) = 0 := by simp [Measure.real, hQi]
        rw [Measure.restrict_eq_zero.mpr hQi, integral_zero_measure,
          quantizedStationaryWeight_apply, hQi_real, zero_mul, sub_self, abs_zero, zero_mul]
      · have hBiK_ne : ρ_Q (intervalBin hk b i ∩ K) ≠ 0 := by
          rwa [measure_inter_eq_of_compl_eq_zero hρQ_supp]
        let pBar := binAvgDensity ρ_Q (intervalBin hk b i ∩ K) pK
        let qBar := binAvgDensity ρ_Q (intervalBin hk b i ∩ K) qK
        have hpBar_meas : Measurable pBar := measurable_binAvgDensity hpK_meas
        have hqBar_meas : Measurable qBar := measurable_binAvgDensity hqK_meas
        have hpBar_bd := binAvgDensity_bounds hBiK hBiK_ne hpK_meas hpK_bd
        have hqBar_bd := binAvgDensity_bounds hBiK hBiK_ne hqK_meas hqK_bd
        have h_inter_val := h_inter_eq i hQi
        have h_lhs_eq :
            ∫ x in intervalBin hk b i, (csiszarFDiv (fJS w) (S_P x) (S_Q x)).toReal ∂ρ_Q =
            ∫ x in intervalBin hk b i ∩ K, (∫ y in K, ψ x y ∂lam) ∂ρ_Q := by
          rw [← setIntegral_inter_eq_of_compl_eq_zero hK_meas hρQ_supp]
          refine setIntegral_congr_fun hBiK fun x hx ↦ ?_
          rw [hfDiv_eq_on_K x hx.2, integral_eq_setIntegral_of_compl_eq_zero hK_meas hlam_supp]
        have h_rhs_eq : quantizedStationaryWeight hk b ρ_Q i *
            (csiszarFDiv (fJS w) (binAvgKernelMeasure hk b ρ_Q S_P i)
              (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal =
            ∫ x in intervalBin hk b i ∩ K,
              (∫ y in K, gjsPerspective w (pBar y) (qBar y) ∂lam) ∂ρ_Q := by
          rw [quantizedStationaryWeight_apply, h_inter_val, setIntegral_const, smul_eq_mul,
            measureReal_inter_eq_of_compl_eq_zero hρQ_supp,
            integral_eq_setIntegral_of_compl_eq_zero hK_meas hlam_supp]
        have h_f_int_x : IntegrableOn (fun x ↦ ∫ y in K, ψ x y ∂lam)
            (intervalBin hk b i ∩ K) ρ_Q := by
          have heq : (fun x ↦ ∫ y in K, ψ x y ∂lam) = fun x ↦ ∫ y, ψ x y ∂lam := by
            ext x; exact (integral_eq_setIntegral_of_compl_eq_zero hK_meas hlam_supp _).symm
          rw [heq]; exact hψ_x_int.integrableOn
        have h_pointwise : ∀ x ∈ intervalBin hk b i ∩ K,
            |(∫ y in K, ψ x y ∂lam) - (∫ y in K, gjsPerspective w (pBar y) (qBar y) ∂lam)| ≤
              (2 * L_gjs * L * W) / (k : ℝ) := fun x hx ↦ by
          have h_y1_int : IntegrableOn (fun y ↦ ψ x y) K lam :=
            (integrable_gjsPerspective_of_bounded (lam := lam) hw0 hw1 hm₀
              (hpK_meas.comp (measurable_const.prodMk measurable_id))
              (hqK_meas.comp (measurable_const.prodMk measurable_id))
              (hpK_bd x) (hqK_bd x)).integrableOn
          have h_y2_int : IntegrableOn (fun y ↦ gjsPerspective w (pBar y) (qBar y)) K lam :=
            (integrable_gjsPerspective_of_bounded (lam := lam) hw0 hw1 hm₀
              hpBar_meas hqBar_meas hpBar_bd hqBar_bd).integrableOn
          rw [← integral_sub h_y1_int h_y2_int]
          have h_norm := norm_integral_le_integral_norm
            (fun y ↦ ψ x y - gjsPerspective w (pBar y) (qBar y)) (μ := lam.restrict K)
          simp only [Real.norm_eq_abs] at h_norm
          have h_y_pt : ∀ y ∈ K, |ψ x y - gjsPerspective w (pBar y) (qBar y)| ≤
              (2 * L_gjs * L * W) / (k : ℝ) := fun y hy ↦ by
            have h_x_diff : ∀ {f : ℝ → ℝ → ℝ}, Measurable (Function.uncurry f) →
                (∀ u v, u ∈ K → v ∈ K → m₀ ≤ f u v ∧ f u v ≤ M) →
                (∀ u u' v v', u ∈ K → u' ∈ K → v ∈ K → v' ∈ K →
                  |f u v - f u' v'| ≤ L * (|u - u'| + |v - v'|)) →
                |kernelDensityOn a W m₀ f x y -
                  binAvgDensity ρ_Q (intervalBin hk b i ∩ K)
                    (kernelDensityOn a W m₀ f) y| ≤ L * W / (k : ℝ) := by
              intro f hf_m hf_b hf_l
              have hfK_m : Measurable (Function.uncurry (kernelDensityOn a W m₀ f)) :=
                measurable_kernelDensityOn hf_m
              have hfK_b := kernelDensityOn_bounds hmM hf_b
              have hf_int : IntegrableOn (fun x' ↦ kernelDensityOn a W m₀ f x' y)
                  (intervalBin hk b i ∩ K) ρ_Q :=
                (integrable_of_bounded (hfK_m.comp (measurable_id.prodMk measurable_const))
                  (fun x' ↦ hfK_b x' y)).integrableOn
              have h_avg : binAvgDensity ρ_Q (intervalBin hk b i ∩ K)
                  (kernelDensityOn a W m₀ f) y =
                  (∫ x' in intervalBin hk b i ∩ K, kernelDensityOn a W m₀ f x' y ∂ρ_Q) /
                    ρ_Q.real (intervalBin hk b i ∩ K) := by
                simp [binAvgDensity, measureReal_inter_eq_of_compl_eq_zero hρQ_supp]
              rw [h_avg]
              refine abs_sub_setAvg_le hBiK hBiK_ne hf_int fun x' hx' ↦ ?_
              rw [kernelDensityOn_eq_of_mem hx.2 hy, kernelDensityOn_eq_of_mem hx'.2 hy]
              have hlip := hf_l x x' y y hx.2 hx'.2 hy hy
              rw [sub_self, abs_zero, add_zero] at hlip
              calc |f x y - f x' y| ≤ L * |x - x'| := hlip
                _ ≤ L * (W / (k : ℝ)) :=
                    mul_le_mul_of_nonneg_left (uniformPartition_abs_sub_le hk hx hx') hL
                _ = L * W / (k : ℝ) := by ring
            have hp_diff := h_x_diff hp_meas hp_bd hp_lip
            have hq_diff := h_x_diff hq_meas hq_bd hq_lip
            have hg := abs_gjsPerspective_sub_le_of_bounds hw0 hw1 hm₀ hmM
              (hpBar_bd y) (hpK_bd x y) (hqBar_bd y) (hqK_bd x y)
            calc |ψ x y - gjsPerspective w (pBar y) (qBar y)|
                ≤ L_gjs * (|pK x y - pBar y| + |qK x y - qBar y|) := hg
              _ ≤ L_gjs * (L * W / (k : ℝ) + L * W / (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left (add_le_add hp_diff hq_diff) hLgjs_nn
              _ = (2 * L_gjs * L * W) / (k : ℝ) := by ring
          have h_mono := setIntegral_mono_on (h_y1_int.sub h_y2_int).abs
            (integrable_const ((2 * L_gjs * L * W) / (k : ℝ))).integrableOn hK_meas h_y_pt
          have hlamK : lam.real K = 1 := by
            have h1 := measureReal_inter_eq_of_compl_eq_zero (E := Set.univ) hlam_supp
            simpa [Set.univ_inter] using h1.trans probReal_univ
          rw [setIntegral_const, smul_eq_mul, hlamK, one_mul] at h_mono
          exact h_norm.trans h_mono
        rw [h_lhs_eq, h_rhs_eq, ← integral_sub h_f_int_x (integrable_const _).integrableOn]
        have h_norm := norm_integral_le_integral_norm
          (fun x ↦ (∫ y in K, ψ x y ∂lam) - (∫ y in K, gjsPerspective w (pBar y) (qBar y) ∂lam))
          (μ := ρ_Q.restrict (intervalBin hk b i ∩ K))
        simp only [Real.norm_eq_abs] at h_norm
        have h_mono := setIntegral_mono_on
          (h_f_int_x.sub (integrable_const _).integrableOn).abs
          (integrable_const ((2 * L_gjs * L * W) / (k : ℝ))).integrableOn hBiK h_pointwise
        rw [setIntegral_const, smul_eq_mul, measureReal_inter_eq_of_compl_eq_zero hρQ_supp]
          at h_mono
        exact h_norm.trans h_mono
    calc ∑ i : Fin k,
          |(∫ x in intervalBin hk b i, (csiszarFDiv (fJS w) (S_P x) (S_Q x)).toReal ∂ρ_Q) -
            quantizedStationaryWeight hk b ρ_Q i *
              (csiszarFDiv (fJS w) (binAvgKernelMeasure hk b ρ_Q S_P i)
                (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal|
        ≤ ∑ i : Fin k, ρ_Q.real (intervalBin hk b i) * ((2 * L_gjs * L * W) / (k : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ h_row i
      _ = (∑ i : Fin k, ρ_Q.real (intervalBin hk b i)) * ((2 * L_gjs * L * W) / (k : ℝ)) := by
          rw [← Finset.sum_mul]
      _ = (2 * L_gjs * L * W) / (k : ℝ) := by rw [h_sum_ρQ, one_mul]
  -- Step 2: Bound `|intermediateMarkovGJS - markovGJS|`
  have hTerm2 : |intermediateMarkovGJS hk b S_P S_Q ρ_Q α -
      markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
        (quantizedTransitionMatrix hk b S_Q ρ_Q) α
        (quantizedStationaryWeight hk b ρ_Q)| ≤ (3 * L_gjs * L * W) / (k : ℝ) := by
    refine (intermediateMarkovGJS_sub_markovGJS_le hk b S_P S_Q ρ_P ρ_Q α).trans ?_
    have h_row : ∀ i : Fin k,
        quantizedStationaryWeight hk b ρ_Q i *
          |(csiszarFDiv (fJS w) (binAvgKernelMeasure hk b ρ_Q S_P i)
              (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal -
            gjsDiv (fun j ↦ quantizedTransitionMatrix hk b S_P ρ_P i j)
              (fun j ↦ quantizedTransitionMatrix hk b S_Q ρ_Q i j) α| ≤
          ρ_Q.real (intervalBin hk b i) * ((3 * L_gjs * L * W) / (k : ℝ)) := fun i ↦ by
      have hBi : MeasurableSet (intervalBin hk b i) := measurableSet_intervalBin hk b i
      have hBiK : MeasurableSet (intervalBin hk b i ∩ K) := hBi.inter hK_meas
      by_cases hQi : ρ_Q (intervalBin hk b i) = 0
      · have hQi_real : ρ_Q.real (intervalBin hk b i) = 0 := by simp [Measure.real, hQi]
        rw [quantizedStationaryWeight_apply, hQi_real, zero_mul, zero_mul]
      · have hPi : ρ_P (intervalBin hk b i) ≠ 0 := hPQ_bin i hQi
        have hQi_BiK : ρ_Q (intervalBin hk b i ∩ K) ≠ 0 := by
          rwa [measure_inter_eq_of_compl_eq_zero hρQ_supp]
        have hPi_BiK : ρ_P (intervalBin hk b i ∩ K) ≠ 0 := by
          rwa [measure_inter_eq_of_compl_eq_zero hρP_supp]
        let pBarQ := binAvgDensity ρ_Q (intervalBin hk b i ∩ K) pK
        let qBarQ := binAvgDensity ρ_Q (intervalBin hk b i ∩ K) qK
        let pBarP := binAvgDensity ρ_P (intervalBin hk b i ∩ K) pK
        have hpBarQ_meas : Measurable pBarQ := measurable_binAvgDensity hpK_meas
        have hqBarQ_meas : Measurable qBarQ := measurable_binAvgDensity hqK_meas
        have hpBarP_meas : Measurable pBarP := measurable_binAvgDensity hpK_meas
        have hpBarQ_bd := binAvgDensity_bounds hBiK hQi_BiK hpK_meas hpK_bd
        have hqBarQ_bd := binAvgDensity_bounds hBiK hQi_BiK hqK_meas hqK_bd
        have hpBarP_bd := binAvgDensity_bounds hBiK hPi_BiK hpK_meas hpK_bd
        have h_inter_val : (csiszarFDiv (fJS w) (binAvgKernelMeasure hk b ρ_Q S_P i)
            (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal =
            ∑ j : Fin k, ∫ y in intervalBin hk b j ∩ K,
              gjsPerspective w (pBarQ y) (qBarQ y) ∂lam := by
          rw [h_inter_eq i hQi, ← setIntegral_univ, ← iUnion_intervalBin hk b,
            integral_iUnion_fintype (fun j ↦ measurableSet_intervalBin hk b j)
              (pairwise_disjoint_intervalBin hk b)]
          · exact Finset.sum_congr rfl fun j _ ↦
              (setIntegral_inter_eq_of_compl_eq_zero hK_meas hlam_supp _).symm
          · exact fun j ↦ (integrable_gjsPerspective_of_bounded hw0 hw1 hm₀
              hpBarQ_meas hqBarQ_meas hpBarQ_bd hqBarQ_bd).integrableOn
        rw [h_inter_val, gjsDiv_eq_sum_gjsPerspective, ← Finset.sum_sub_distrib,
          quantizedStationaryWeight_apply]
        dsimp only [w]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          measureReal_nonneg
        have h_col : ∀ j : Fin k,
            |(∫ y in intervalBin hk b j ∩ K, gjsPerspective w (pBarQ y) (qBarQ y) ∂lam) -
              gjsPerspective w (quantizedTransitionMatrix hk b S_P ρ_P i j)
                (quantizedTransitionMatrix hk b S_Q ρ_Q i j)| ≤
              lam.real (intervalBin hk b j) * ((3 * L_gjs * L * W) / (k : ℝ)) := fun j ↦ by
          have hBj : MeasurableSet (intervalBin hk b j) := measurableSet_intervalBin hk b j
          have hBjK : MeasurableSet (intervalBin hk b j ∩ K) := hBj.inter hK_meas
          have hMP_eq := binAvgDensity_measureReal_bin hk b hm₀ hmM hlam_supp hρP_supp hp_meas
            hp_bd hSP hPi j
          have hMQ_eq := binAvgDensity_measureReal_bin hk b hm₀ hmM hlam_supp hρQ_supp hq_meas
            hq_bd hSQ hQi j
          by_cases hlamj : lam (intervalBin hk b j) = 0
          · have hlamj_real : lam.real (intervalBin hk b j) = 0 := by simp [Measure.real, hlamj]
            have hBjK_null : lam (intervalBin hk b j ∩ Set.Icc a (a + W)) = 0 := by
              rwa [measure_inter_eq_of_compl_eq_zero hlam_supp]
            have hBjK_null' : lam (intervalBin hk b j ∩ K) = 0 := hBjK_null
            rw [hMP_eq, hMQ_eq]
            simp_rw [Measure.restrict_eq_zero.mpr hBjK_null',
              Measure.restrict_eq_zero.mpr hBjK_null, integral_zero_measure]
            rw [gjsPerspective_self, sub_self, abs_zero, hlamj_real, zero_mul]
          · have hBjK_ne : lam (intervalBin hk b j ∩ K) ≠ 0 := by
              rwa [measure_inter_eq_of_compl_eq_zero hlam_supp]
            have hlamj_pos : 0 < lam.real (intervalBin hk b j) :=
              lt_of_le_of_ne measureReal_nonneg
                (Ne.symm ((measureReal_eq_zero_iff (h := measure_ne_top lam _)).not.mpr hlamj))
            have hlamjK_eq := measureReal_inter_eq_of_compl_eq_zero (E := intervalBin hk b j)
              hlam_supp
            have h_pBarP_int : IntegrableOn pBarP (intervalBin hk b j ∩ K) lam :=
              (integrable_of_bounded hpBarP_meas hpBarP_bd).integrableOn
            have h_qBarQ_int : IntegrableOn qBarQ (intervalBin hk b j ∩ K) lam :=
              (integrable_of_bounded hqBarQ_meas hqBarQ_bd).integrableOn
            set pHatP :=
              quantizedTransitionMatrix hk b S_P ρ_P i j / lam.real (intervalBin hk b j)
            set qHatQ :=
              quantizedTransitionMatrix hk b S_Q ρ_Q i j / lam.real (intervalBin hk b j)
            have hpHatP_bd : pHatP ∈ Set.Icc m₀ M := by
              rw [show pHatP = (∫ y in intervalBin hk b j ∩ K, pBarP y ∂lam) /
                  lam.real (intervalBin hk b j ∩ K) by
                dsimp only [pHatP]; rw [hMP_eq, hlamjK_eq]]
              exact setAvg_mem_Icc hBjK hBjK_ne h_pBarP_int hpBarP_bd
            have hqHatQ_bd : qHatQ ∈ Set.Icc m₀ M := by
              rw [show qHatQ = (∫ y in intervalBin hk b j ∩ K, qBarQ y ∂lam) /
                  lam.real (intervalBin hk b j ∩ K) by
                dsimp only [qHatQ]; rw [hMQ_eq, hlamjK_eq]]
              exact setAvg_mem_Icc hBjK hBjK_ne h_qBarQ_int hqBarQ_bd
            have h_gjs_eq : gjsPerspective w (quantizedTransitionMatrix hk b S_P ρ_P i j)
                (quantizedTransitionMatrix hk b S_Q ρ_Q i j) =
                ∫ y in intervalBin hk b j ∩ K, gjsPerspective w pHatP qHatQ ∂lam := by
              have h1 : quantizedTransitionMatrix hk b S_P ρ_P i j =
                  lam.real (intervalBin hk b j) * pHatP := by
                dsimp [pHatP]; field_simp [hlamj_pos.ne']
              have h2 : quantizedTransitionMatrix hk b S_Q ρ_Q i j =
                  lam.real (intervalBin hk b j) * qHatQ := by
                dsimp [qHatQ]; field_simp [hlamj_pos.ne']
              rw [h1, h2, gjsPerspective_mul_nonneg_left hlamj_pos.le, ← hlamjK_eq,
                setIntegral_const, smul_eq_mul]
            have h_gjs_int := (integrable_gjsPerspective_of_bounded (lam := lam) hw0 hw1 hm₀
              hpBarQ_meas hqBarQ_meas hpBarQ_bd hqBarQ_bd).integrableOn
              (s := intervalBin hk b j ∩ K)
            rw [h_gjs_eq, ← integral_sub h_gjs_int (integrable_const _).integrableOn]
            have h_norm := norm_integral_le_integral_norm
              (fun y ↦ gjsPerspective w (pBarQ y) (qBarQ y) - gjsPerspective w pHatP qHatQ)
              (μ := lam.restrict (intervalBin hk b j ∩ K))
            simp only [Real.norm_eq_abs] at h_norm
            have h_y_pt : ∀ y ∈ intervalBin hk b j ∩ K,
                |gjsPerspective w (pBarQ y) (qBarQ y) - gjsPerspective w pHatP qHatQ| ≤
                  (3 * L_gjs * L * W) / (k : ℝ) := fun y hy ↦ by
              have hp_diff : |pBarQ y - pHatP| ≤ 2 * L * W / (k : ℝ) := by
                rw [show pHatP = (∫ y' in intervalBin hk b j ∩ K, pBarP y' ∂lam) /
                    lam.real (intervalBin hk b j ∩ K) by
                  dsimp only [pHatP]; rw [hMP_eq, hlamjK_eq]]
                refine abs_sub_setAvg_le hBjK hBjK_ne h_pBarP_int fun y' hy' ↦ ?_
                have h_q_int : IntegrableOn (fun x ↦ pK x y) (intervalBin hk b i ∩ K) ρ_Q :=
                  (integrable_of_bounded (hpK_meas.comp (measurable_id.prodMk measurable_const))
                    (fun x ↦ hpK_bd x y)).integrableOn
                have h_eq1 : pBarQ y = (∫ x in intervalBin hk b i ∩ K, pK x y ∂ρ_Q) /
                    ρ_Q.real (intervalBin hk b i ∩ K) := by
                  simp [pBarQ, binAvgDensity, measureReal_inter_eq_of_compl_eq_zero hρQ_supp]
                rw [h_eq1, abs_sub_comm]
                refine abs_sub_setAvg_le hBiK hQi_BiK h_q_int fun x hx ↦ ?_
                have h_p_int : IntegrableOn (fun x' ↦ pK x' y') (intervalBin hk b i ∩ K) ρ_P :=
                  (integrable_of_bounded (hpK_meas.comp (measurable_id.prodMk measurable_const))
                    (fun x' ↦ hpK_bd x' y')).integrableOn
                have h_eq2 : pBarP y' = (∫ x' in intervalBin hk b i ∩ K, pK x' y' ∂ρ_P) /
                    ρ_P.real (intervalBin hk b i ∩ K) := by
                  simp [pBarP, binAvgDensity, measureReal_inter_eq_of_compl_eq_zero hρP_supp]
                rw [h_eq2, abs_sub_comm]
                refine abs_sub_setAvg_le hBiK hPi_BiK h_p_int fun x' hx' ↦ ?_
                dsimp only [pK]
                rw [kernelDensityOn_eq_of_mem hx.2 hy.2, kernelDensityOn_eq_of_mem hx'.2 hy'.2]
                calc |p x y - p x' y'|
                    ≤ L * (|x - x'| + |y - y'|) := hp_lip x x' y y' hx.2 hx'.2 hy.2 hy'.2
                  _ ≤ L * (W / (k : ℝ) + W / (k : ℝ)) :=
                      mul_le_mul_of_nonneg_left
                        (add_le_add (uniformPartition_abs_sub_le hk hx hx')
                          (uniformPartition_abs_sub_le hk hy hy')) hL
                  _ = 2 * L * W / (k : ℝ) := by ring
              have hq_diff : |qBarQ y - qHatQ| ≤ L * W / (k : ℝ) := by
                rw [show qHatQ = (∫ y' in intervalBin hk b j ∩ K, qBarQ y' ∂lam) /
                    lam.real (intervalBin hk b j ∩ K) by
                  dsimp only [qHatQ]; rw [hMQ_eq, hlamjK_eq]]
                refine abs_sub_setAvg_le hBjK hBjK_ne h_qBarQ_int fun y' hy' ↦ ?_
                have h_q1 : IntegrableOn (fun x ↦ qK x y) (intervalBin hk b i ∩ K) ρ_Q :=
                  (integrable_of_bounded (hqK_meas.comp (measurable_id.prodMk measurable_const))
                    (fun x ↦ hqK_bd x y)).integrableOn
                have h_q2 : IntegrableOn (fun x ↦ qK x y') (intervalBin hk b i ∩ K) ρ_Q :=
                  (integrable_of_bounded (hqK_meas.comp (measurable_id.prodMk measurable_const))
                    (fun x ↦ hqK_bd x y')).integrableOn
                have h_avg_sub : qBarQ y - qBarQ y' =
                    (∫ x in intervalBin hk b i ∩ K, (qK x y - qK x y') ∂ρ_Q) /
                      ρ_Q.real (intervalBin hk b i ∩ K) := by
                  simp only [qBarQ, binAvgDensity, measureReal_inter_eq_of_compl_eq_zero hρQ_supp,
                    ← sub_div, ← integral_sub h_q1 h_q2]
                have h_pos_Q : 0 < ρ_Q.real (intervalBin hk b i ∩ K) :=
                  lt_of_le_of_ne measureReal_nonneg
                    (Ne.symm ((measureReal_eq_zero_iff (h := measure_ne_top ρ_Q _)).not.mpr
                      hQi_BiK))
                rw [h_avg_sub, abs_div, abs_of_pos h_pos_Q, div_le_iff₀ h_pos_Q]
                have hn_Q := norm_integral_le_integral_norm (fun x ↦ qK x y - qK x y')
                  (μ := ρ_Q.restrict (intervalBin hk b i ∩ K))
                simp only [Real.norm_eq_abs] at hn_Q
                have h_mono := setIntegral_mono_on (h_q1.sub h_q2).abs
                  (integrable_const (L * W / (k : ℝ))).integrableOn hBiK fun x hx ↦ by
                  dsimp only [Pi.sub_apply, qK]
                  rw [kernelDensityOn_eq_of_mem hx.2 hy.2, kernelDensityOn_eq_of_mem hx.2 hy'.2]
                  have hlip := hq_lip x x y y' hx.2 hx.2 hy.2 hy'.2
                  rw [sub_self, abs_zero, zero_add] at hlip
                  calc |q x y - q x y'| ≤ L * |y - y'| := hlip
                    _ ≤ L * (W / (k : ℝ)) :=
                        mul_le_mul_of_nonneg_left (uniformPartition_abs_sub_le hk hy hy') hL
                    _ = L * W / (k : ℝ) := by ring
                rw [setIntegral_const, smul_eq_mul, mul_comm] at h_mono
                exact hn_Q.trans h_mono
              have hg := abs_gjsPerspective_sub_le_of_bounds hw0 hw1 hm₀ hmM
                hpHatP_bd (hpBarQ_bd y) hqHatQ_bd (hqBarQ_bd y)
              calc |gjsPerspective w (pBarQ y) (qBarQ y) - gjsPerspective w pHatP qHatQ|
                  ≤ L_gjs * (|pBarQ y - pHatP| + |qBarQ y - qHatQ|) := hg
                _ ≤ L_gjs * (2 * L * W / (k : ℝ) + L * W / (k : ℝ)) :=
                    mul_le_mul_of_nonneg_left (add_le_add hp_diff hq_diff) hLgjs_nn
                _ = (3 * L_gjs * L * W) / (k : ℝ) := by ring
            have h_mono := setIntegral_mono_on
              (h_gjs_int.sub (integrable_const (gjsPerspective w pHatP qHatQ)).integrableOn).abs
              (integrable_const ((3 * L_gjs * L * W) / (k : ℝ))).integrableOn hBjK h_y_pt
            rw [setIntegral_const, smul_eq_mul, hlamjK_eq] at h_mono
            exact h_norm.trans h_mono
        calc ∑ j : Fin k,
              |(∫ y in intervalBin hk b j ∩ K, gjsPerspective w (pBarQ y) (qBarQ y) ∂lam) -
                gjsPerspective w (quantizedTransitionMatrix hk b S_P ρ_P i j)
                  (quantizedTransitionMatrix hk b S_Q ρ_Q i j)|
            ≤ ∑ j : Fin k, lam.real (intervalBin hk b j) * ((3 * L_gjs * L * W) / (k : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ h_col j
          _ = (∑ j : Fin k, lam.real (intervalBin hk b j)) * ((3 * L_gjs * L * W) / (k : ℝ)) :=
              by rw [← Finset.sum_mul]
          _ = (3 * L_gjs * L * W) / (k : ℝ) := by rw [h_sum_lam, one_mul]
    calc ∑ i : Fin k, quantizedStationaryWeight hk b ρ_Q i *
          |(csiszarFDiv (fJS w) (binAvgKernelMeasure hk b ρ_Q S_P i)
              (binAvgKernelMeasure hk b ρ_Q S_Q i)).toReal -
            gjsDiv (fun j ↦ quantizedTransitionMatrix hk b S_P ρ_P i j)
              (fun j ↦ quantizedTransitionMatrix hk b S_Q ρ_Q i j) α|
        ≤ ∑ i : Fin k, ρ_Q.real (intervalBin hk b i) * ((3 * L_gjs * L * W) / (k : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ h_row i
      _ = (∑ i : Fin k, ρ_Q.real (intervalBin hk b i)) * ((3 * L_gjs * L * W) / (k : ℝ)) := by
          rw [← Finset.sum_mul]
      _ = (3 * L_gjs * L * W) / (k : ℝ) := by rw [h_sum_ρQ, one_mul]
  have htri := kernelMarkovGJS_triangle_le hk b S_P S_Q ρ_P ρ_Q α
  calc |kernelMarkovGJS S_P S_Q ρ_Q α -
        markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
          (quantizedTransitionMatrix hk b S_Q ρ_Q) α
          (quantizedStationaryWeight hk b ρ_Q)|
      ≤ (2 * L_gjs * L * W) / (k : ℝ) + (3 * L_gjs * L * W) / (k : ℝ) := by linarith
    _ = (5 * (Real.log (M / m₀) + 3) * L * W) / (k : ℝ) := by dsimp [L_gjs]; ring

/-- **Sharp repaired uniform-partition Markov GJS quantization bound** (under `ρ_Q ≪ ρ_P`):
under uniform density bounds `0 < m₀ ≤ p, q ≤ M` and joint `L`-Lipschitz continuity on
`[a, a + W]`, with `ρ_Q ≪ ρ_P`, the uniform `k`-bin threshold quantizer achieves `O(1 / k)`
Markov GJS discretization error with explicit constant `5 * (log (M / m₀) + 3) * L * W`. -/
theorem uniform_partition_markov_gjs_quantization_bound
    {k : ℕ} (hk : 0 < k) {α a W m₀ M L : ℝ}
    (hα : 0 < α) (hW : 0 < W) (hm₀ : 0 < m₀) (hmM : m₀ ≤ M) (hL : 0 ≤ L)
    {lam ρ_P ρ_Q : Measure ℝ}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure ρ_P] [IsProbabilityMeasure ρ_Q]
    (hlam_supp : lam (Set.Icc a (a + W))ᶜ = 0)
    (hρP_supp : ρ_P (Set.Icc a (a + W))ᶜ = 0)
    (hρQ_supp : ρ_Q (Set.Icc a (a + W))ᶜ = 0)
    (hPQ : ρ_Q ≪ ρ_P)
    {p q : ℝ → ℝ → ℝ} {S_P S_Q : Kernel ℝ ℝ}
    [IsMarkovKernel S_P] [IsMarkovKernel S_Q]
    (hSP : ∀ x, S_P x = lam.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hSQ : ∀ x, S_Q x = lam.withDensity fun y ↦ ENNReal.ofReal (q x y))
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable (Function.uncurry q))
    (hp_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ p x y ∧ p x y ≤ M)
    (hq_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ q x y ∧ q x y ≤ M)
    (hp_lip : ∀ x x' y y', x ∈ Set.Icc a (a + W) → x' ∈ Set.Icc a (a + W) →
      y ∈ Set.Icc a (a + W) → y' ∈ Set.Icc a (a + W) →
      |p x y - p x' y'| ≤ L * (|x - x'| + |y - y'|))
    (hq_lip : ∀ x x' y y', x ∈ Set.Icc a (a + W) → x' ∈ Set.Icc a (a + W) →
      y ∈ Set.Icc a (a + W) → y' ∈ Set.Icc a (a + W) →
      |q x y - q x' y'| ≤ L * (|x - x'| + |y - y'|)) :
    let b : Fin (k - 1) → ℝ := fun r ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W
    |kernelMarkovGJS S_P S_Q ρ_Q α -
      markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
        (quantizedTransitionMatrix hk b S_Q ρ_Q) α
        (quantizedStationaryWeight hk b ρ_Q)| ≤
      (5 * (Real.log (M / m₀) + 3) * L * W) / (k : ℝ) :=
  uniform_partition_markov_gjs_quantization_bound_of_binSupport hk hα hW hm₀ hmM hL
    hlam_supp hρP_supp hρQ_supp hSP hSQ hp_meas hq_meas hp_bd hq_bd hp_lip hq_lip
    fun _ hQi hPi ↦ hQi (hPQ hPi)

private lemma compl_eq_zero_of_invariant_withDensity {a W : ℝ} {lam ρ : Measure ℝ}
    (hlam : lam (Set.Icc a (a + W))ᶜ = 0) {κ : Kernel ℝ ℝ} {p : ℝ → ℝ → ℝ}
    (hκ : ∀ x, κ x = lam.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hinv : κ.Invariant ρ) :
    ρ (Set.Icc a (a + W))ᶜ = 0 := by
  have h1 : (⇑κ ∘ₘ ρ) (Set.Icc a (a + W))ᶜ = ρ (Set.Icc a (a + W))ᶜ := by rw [hinv.def]
  rw [← h1, Measure.bind_apply measurableSet_Icc.compl κ.aemeasurable]
  have hzero : ∀ x, (κ x) (Set.Icc a (a + W))ᶜ = 0 := fun x ↦ by
    rw [hκ x]; exact withDensity_absolutelyContinuous lam _ hlam
  simp [hzero]

/-- **Sharp repaired uniform-partition Markov GJS quantization bound** (stationary invariant
form): when `ρ_P` and `ρ_Q` are invariant probability measures of `S_P` and `S_Q`, support
concentration on `[a, a + W]` and `ρ_Q ≪ ρ_P` hold automatically from `lam ([a, a + W])ᶜ = 0`
and `m₀ > 0`, yielding the `O(1 / k)` discretization bound directly. -/
theorem uniform_partition_markov_gjs_quantization_bound_of_invariant
    {k : ℕ} (hk : 0 < k) {α a W m₀ M L : ℝ}
    (hα : 0 < α) (hW : 0 < W) (hm₀ : 0 < m₀) (hmM : m₀ ≤ M) (hL : 0 ≤ L)
    {lam ρ_P ρ_Q : Measure ℝ}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure ρ_P] [IsProbabilityMeasure ρ_Q]
    (hlam_supp : lam (Set.Icc a (a + W))ᶜ = 0)
    {p q : ℝ → ℝ → ℝ} {S_P S_Q : Kernel ℝ ℝ}
    [IsMarkovKernel S_P] [IsMarkovKernel S_Q]
    (hinvP : S_P.Invariant ρ_P) (hinvQ : S_Q.Invariant ρ_Q)
    (hSP : ∀ x, S_P x = lam.withDensity fun y ↦ ENNReal.ofReal (p x y))
    (hSQ : ∀ x, S_Q x = lam.withDensity fun y ↦ ENNReal.ofReal (q x y))
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable (Function.uncurry q))
    (hp_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ p x y ∧ p x y ≤ M)
    (hq_bd : ∀ x y, x ∈ Set.Icc a (a + W) → y ∈ Set.Icc a (a + W) →
      m₀ ≤ q x y ∧ q x y ≤ M)
    (hp_lip : ∀ x x' y y', x ∈ Set.Icc a (a + W) → x' ∈ Set.Icc a (a + W) →
      y ∈ Set.Icc a (a + W) → y' ∈ Set.Icc a (a + W) →
      |p x y - p x' y'| ≤ L * (|x - x'| + |y - y'|))
    (hq_lip : ∀ x x' y y', x ∈ Set.Icc a (a + W) → x' ∈ Set.Icc a (a + W) →
      y ∈ Set.Icc a (a + W) → y' ∈ Set.Icc a (a + W) →
      |q x y - q x' y'| ≤ L * (|x - x'| + |y - y'|)) :
    let b : Fin (k - 1) → ℝ := fun r ↦ a + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * W
    |kernelMarkovGJS S_P S_Q ρ_Q α -
      markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
        (quantizedTransitionMatrix hk b S_Q ρ_Q) α
        (quantizedStationaryWeight hk b ρ_Q)| ≤
      (5 * (Real.log (M / m₀) + 3) * L * W) / (k : ℝ) := by
  have hρP_supp := compl_eq_zero_of_invariant_withDensity hlam_supp hSP hinvP
  have hρQ_supp := compl_eq_zero_of_invariant_withDensity hlam_supp hSQ hinvQ
  have hPQ : ρ_Q ≪ ρ_P := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hPE ↦ ?_
    have hlam_EK : lam (E ∩ Set.Icc a (a + W)) = 0 := by
      have hbind : (⇑S_P ∘ₘ ρ_P) E = 0 := by rw [hinvP.def, hPE]
      rw [Measure.bind_apply hE S_P.aemeasurable] at hbind
      have h_lb : ENNReal.ofReal m₀ * lam (E ∩ Set.Icc a (a + W)) ≤
          ∫⁻ x, (S_P x) E ∂ρ_P := by
        have h_const_lb : ∀ x ∈ Set.Icc a (a + W),
            ENNReal.ofReal m₀ * lam (E ∩ Set.Icc a (a + W)) ≤ (S_P x) E := fun x hx ↦ by
          rw [hSP x, withDensity_apply _ hE, ← setLIntegral_const]
          exact (setLIntegral_mono' (hE.inter measurableSet_Icc) fun y hy ↦
            ENNReal.ofReal_le_ofReal (hp_bd x y hx hy.2).1).trans
            (lintegral_mono_set Set.inter_subset_left)
        calc ENNReal.ofReal m₀ * lam (E ∩ Set.Icc a (a + W))
            = (ENNReal.ofReal m₀ * lam (E ∩ Set.Icc a (a + W))) *
                ρ_P (Set.Icc a (a + W)) := by
                have hP_K : ρ_P (Set.Icc a (a + W)) = 1 := by
                  simpa using measure_inter_eq_of_compl_eq_zero (E := Set.univ) hρP_supp
                rw [hP_K, mul_one]
          _ = ∫⁻ _ in Set.Icc a (a + W),
                ENNReal.ofReal m₀ * lam (E ∩ Set.Icc a (a + W)) ∂ρ_P := by rw [setLIntegral_const]
          _ ≤ ∫⁻ x in Set.Icc a (a + W), (S_P x) E ∂ρ_P :=
                setLIntegral_mono' measurableSet_Icc h_const_lb
          _ ≤ ∫⁻ x in Set.univ, (S_P x) E ∂ρ_P := lintegral_mono_set (Set.subset_univ _)
          _ = ∫⁻ x, (S_P x) E ∂ρ_P := by rw [Measure.restrict_univ]
      have h_zero : ENNReal.ofReal m₀ * lam (E ∩ Set.Icc a (a + W)) = 0 :=
        le_antisymm (h_lb.trans hbind.le) bot_le
      exact (mul_eq_zero.mp h_zero).resolve_left (ENNReal.ofReal_pos.mpr hm₀).ne'
    have hlam_E : lam E = 0 := by rwa [← measure_inter_eq_of_compl_eq_zero hlam_supp]
    have hbindQ : ρ_Q E = (⇑S_Q ∘ₘ ρ_Q) E := by rw [hinvQ.def]
    rw [hbindQ, Measure.bind_apply hE S_Q.aemeasurable]
    have hzeroQ : ∀ x, (S_Q x) E = 0 := fun x ↦ by
      rw [hSQ x]; exact withDensity_absolutelyContinuous lam _ hlam_E
    simp [hzeroQ]
  exact uniform_partition_markov_gjs_quantization_bound hk hα hW hm₀ hmM hL
    hlam_supp hρP_supp hρQ_supp hPQ hSP hSQ hp_meas hq_meas hp_bd hq_bd hp_lip hq_lip

end UniformPartitionBound

section Witness

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clamp01_bounds (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  dsimp [clamp01]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  dsimp [clamp01]; rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_clamp01_sub_le (x x' : ℝ) : |clamp01 x - clamp01 x'| ≤ |x - x'| := by
  have h1 : |max 0 (min 1 x) - max 0 (min 1 x')| ≤ |min 1 x - min 1 x'| := by
    simpa only [max_comm (0 : ℝ)] using abs_max_sub_max_le_abs (min 1 x) (min 1 x') 0
  have h2 : |min 1 x - min 1 x'| ≤ |x - x'| := by
    rcases le_total x 1 with hx | hx <;> rcases le_total x' 1 with hx' | hx' <;>
      simp only [min_eq_right, min_eq_left, hx, hx']
    · exact le_rfl
    · exact abs_le.mpr ⟨by linarith [neg_le_abs (x - x')], by linarith [abs_nonneg (x - x')]⟩
    · exact abs_le.mpr ⟨by linarith [abs_nonneg (x - x')], by linarith [le_abs_self (x - x')]⟩
    · simp
  exact h1.trans h2

private lemma measurable_clamp01 : Measurable clamp01 :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

private noncomputable def witBaseLam : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_witBaseLam : IsProbabilityMeasure witBaseLam :=
  ⟨by rw [witBaseLam, Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

private lemma witBaseLam_compl : witBaseLam (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [witBaseLam, Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self,
    measure_empty]

private lemma intervalIntegral_poly_zero_one (a b c : ℝ) :
    ∫ x in (0 : ℝ)..1, (a + b * x + c * x ^ 2) = a + b / 2 + c / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ a * t + b * (t ^ 2 / 2) + c * (t ^ 3 / 3))
        (a + b * x + c * x ^ 2) x := fun x _ ↦ by
    have h1 := (hasDerivAt_id x).const_mul a
    have h2 := ((hasDerivAt_pow 2 x).div_const 2).const_mul b
    have h3 := ((hasDerivAt_pow 3 x).div_const 3).const_mul c
    have hsum := (h1.fun_add h2).fun_add h3
    convert hsum using 1
    · ext t; dsimp
    · simp
  have hcont : Continuous (fun x : ℝ ↦ a + b * x + c * x ^ 2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [h]; ring

private noncomputable def witLinearDensity (s x y : ℝ) : ℝ :=
  1 + s * clamp01 x * (clamp01 y - 1 / 2)

private noncomputable def witLinearInvDensity (c y : ℝ) : ℝ :=
  1 + c * (clamp01 y - 1 / 2)

private lemma witLinearDensity_bounds {s : ℝ} (hs : |s| ≤ 1 / 2) (x y : ℝ) :
    (3 / 4 : ℝ) ≤ witLinearDensity s x y ∧ witLinearDensity s x y ≤ 5 / 4 := by
  have hx := clamp01_bounds x; have hy := clamp01_bounds y
  have hy_abs : |clamp01 y - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := abs_le.mp <| show |s * clamp01 x * (clamp01 y - 1 / 2)| ≤ 1 / 4 by
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul (mul_le_mul hs hx.2 hx.1 (by norm_num)) hy_abs (abs_nonneg _)
      (by norm_num)).trans_eq (by norm_num)
  dsimp only [witLinearDensity]; exact ⟨by linarith, by linarith⟩

private lemma witLinearInvDensity_bounds {c : ℝ} (hc : |c| ≤ 1 / 2) (y : ℝ) :
    (3 / 4 : ℝ) ≤ witLinearInvDensity c y ∧ witLinearInvDensity c y ≤ 5 / 4 := by
  have hy := clamp01_bounds y
  have hy_abs : |clamp01 y - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := abs_le.mp <| show |c * (clamp01 y - 1 / 2)| ≤ 1 / 4 by
    rw [abs_mul]
    exact (mul_le_mul hc hy_abs (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  dsimp only [witLinearInvDensity]; exact ⟨by linarith, by linarith⟩

private lemma measurable_witLinearDensity (s : ℝ) :
    Measurable (Function.uncurry (witLinearDensity s)) := by
  have h : Function.uncurry (witLinearDensity s) =
      fun z : ℝ × ℝ ↦ 1 + s * clamp01 z.1 * (clamp01 z.2 - 1 / 2) := rfl
  rw [h]
  exact measurable_const.add ((measurable_const.mul (measurable_clamp01.comp measurable_fst)).mul
    ((measurable_clamp01.comp measurable_snd).sub measurable_const))

private lemma measurable_witLinearInvDensity (c : ℝ) :
    Measurable (witLinearInvDensity c) :=
  measurable_const.add (measurable_const.mul (measurable_clamp01.sub measurable_const))

private lemma witBaseLam_integral_invDensity (c : ℝ) :
    ∫ y, witLinearInvDensity c y ∂witBaseLam = 1 := by
  have heq : witLinearInvDensity c =ᵐ[witBaseLam] fun y ↦ (1 - c / 2) + c * y + 0 * y ^ 2 := by
    filter_upwards [ae_iff.mpr witBaseLam_compl] with y hy
    dsimp only [witLinearInvDensity]
    rw [clamp01_eq_of_mem hy]; ring
  rw [integral_congr_ae heq, witBaseLam, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_poly_zero_one]
  ring

private noncomputable def witLinearKernel (s : ℝ) : Kernel ℝ ℝ :=
  have := isProbabilityMeasure_witBaseLam
  (Kernel.const ℝ witBaseLam).withDensity fun x y ↦ ENNReal.ofReal (witLinearDensity s x y)

private lemma witLinearKernel_apply (s x : ℝ) :
    witLinearKernel s x =
      witBaseLam.withDensity fun y ↦ ENNReal.ofReal (witLinearDensity s x y) := by
  have := isProbabilityMeasure_witBaseLam
  rw [witLinearKernel, Kernel.withDensity_apply _ (measurable_witLinearDensity s).ennreal_ofReal,
    Kernel.const_apply]

private lemma isMarkovKernel_witLinearKernel {s : ℝ} (hs : |s| ≤ 1 / 2) :
    IsMarkovKernel (witLinearKernel s) := by
  have := isProbabilityMeasure_witBaseLam
  refine IsMarkovKernel.mk fun x ↦ ⟨?_⟩
  rw [witLinearKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable (witLinearDensity s x) :=
    (measurable_witLinearDensity s).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (witLinearDensity s x) witBaseLam :=
    integrable_of_bounded (μ := witBaseLam) hm (fun y ↦ witLinearDensity_bounds hs x y)
  have hnn : 0 ≤ᵐ[witBaseLam] witLinearDensity s x :=
    Filter.Eventually.of_forall fun y ↦ by
      change (0 : ℝ) ≤ witLinearDensity s x y
      linarith [(witLinearDensity_bounds hs x y).1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have heq : witLinearDensity s x = witLinearInvDensity (s * clamp01 x) := rfl
  rw [heq, witBaseLam_integral_invDensity, ENNReal.ofReal_one]

private noncomputable def witLinearMeasure (c : ℝ) : Measure ℝ :=
  witBaseLam.withDensity fun y ↦ ENNReal.ofReal (witLinearInvDensity c y)

private lemma isProbabilityMeasure_witLinearMeasure {c : ℝ} (hc : |c| ≤ 1 / 2) :
    IsProbabilityMeasure (witLinearMeasure c) := by
  have := isProbabilityMeasure_witBaseLam
  refine ⟨?_⟩
  rw [witLinearMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (witLinearInvDensity c) witBaseLam :=
    integrable_of_bounded (μ := witBaseLam) (measurable_witLinearInvDensity c)
      (witLinearInvDensity_bounds hc)
  have hnn : 0 ≤ᵐ[witBaseLam] witLinearInvDensity c :=
    Filter.Eventually.of_forall fun y ↦ by
      change (0 : ℝ) ≤ witLinearInvDensity c y
      linarith [(witLinearInvDensity_bounds hc y).1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, witBaseLam_integral_invDensity,
    ENNReal.ofReal_one]

private lemma witLinearKernel_invariant {s c : ℝ} (hs : |s| ≤ 1 / 2) (hc : |c| ≤ 1 / 2)
    (h_fp : c = s * (1 / 2 + c / 12)) :
    (witLinearKernel s).Invariant (witLinearMeasure c) := by
  have := isProbabilityMeasure_witBaseLam
  have := isProbabilityMeasure_witLinearMeasure hc
  have := isMarkovKernel_witLinearKernel hs
  rw [Kernel.Invariant]
  ext E hE
  rw [Measure.bind_apply hE (witLinearKernel s).aemeasurable, witLinearMeasure,
    lintegral_withDensity_eq_lintegral_mul witBaseLam
      (measurable_witLinearInvDensity c).ennreal_ofReal ((witLinearKernel s).measurable_coe hE),
    withDensity_apply _ hE]
  have h_eq : ∀ x, (witLinearKernel s x) E =
      ∫⁻ y in E, ENNReal.ofReal (witLinearDensity s x y) ∂witBaseLam := fun x ↦ by
    rw [witLinearKernel_apply, withDensity_apply _ hE]
  simp_rw [Pi.mul_apply, h_eq]
  have h_mul : ∫⁻ x, ENNReal.ofReal (witLinearInvDensity c x) *
      (∫⁻ y in E, ENNReal.ofReal (witLinearDensity s x y) ∂witBaseLam) ∂witBaseLam =
      ∫⁻ x, (∫⁻ y in E, ENNReal.ofReal (witLinearInvDensity c x * witLinearDensity s x y)
        ∂witBaseLam) ∂witBaseLam := by
    refine lintegral_congr fun x ↦ ?_
    have hm : Measurable fun y ↦ ENNReal.ofReal (witLinearDensity s x y) :=
      ((measurable_witLinearDensity s).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    refine setLIntegral_congr_fun hE fun y _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by linarith [(witLinearInvDensity_bounds hc x).1])]
  have h_swap :
      ∫⁻ x, (∫⁻ y in E, ENNReal.ofReal (witLinearInvDensity c x * witLinearDensity s x y)
        ∂witBaseLam) ∂witBaseLam =
      ∫⁻ y in E, (∫⁻ x, ENNReal.ofReal (witLinearInvDensity c x * witLinearDensity s x y)
        ∂witBaseLam) ∂witBaseLam :=
    lintegral_lintegral_swap (((measurable_witLinearInvDensity c).comp measurable_fst).mul
      (measurable_witLinearDensity s)).ennreal_ofReal.aemeasurable
  rw [h_mul, h_swap]
  refine setLIntegral_congr_fun hE fun y _ ↦ ?_
  have hm_x : Measurable fun x ↦ witLinearInvDensity c x * witLinearDensity s x y :=
    (measurable_witLinearInvDensity c).mul
      ((measurable_witLinearDensity s).comp (measurable_id.prodMk measurable_const))
  have hint_x : Integrable (fun x ↦ witLinearInvDensity c x * witLinearDensity s x y)
      witBaseLam :=
    integrable_of_bounded hm_x (lo := 0) (hi := 25 / 16) fun x ↦ by
      have h1 := witLinearInvDensity_bounds hc x
      have h2 := witLinearDensity_bounds hs x y
      exact ⟨by nlinarith, by nlinarith⟩
  have hnn_x : 0 ≤ᵐ[witBaseLam] fun x ↦ witLinearInvDensity c x * witLinearDensity s x y :=
    Filter.Eventually.of_forall fun x ↦ mul_nonneg
      (by linarith [(witLinearInvDensity_bounds hc x).1])
      (by linarith [(witLinearDensity_bounds hs x y).1])
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
  have hae : (fun x ↦ witLinearInvDensity c x * witLinearDensity s x y) =ᵐ[witBaseLam]
      fun x ↦ (1 - c / 2) + (c + (s - c * s / 2) * (clamp01 y - 1 / 2)) * x +
        (c * s * (clamp01 y - 1 / 2)) * x ^ 2 := by
    filter_upwards [ae_iff.mpr witBaseLam_compl] with x hx
    dsimp only [witLinearInvDensity, witLinearDensity]
    rw [clamp01_eq_of_mem hx]; ring
  have h_int_val : ∫ x, witLinearInvDensity c x * witLinearDensity s x y ∂witBaseLam =
      witLinearInvDensity c y := by
    rw [integral_congr_ae hae, witBaseLam, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_poly_zero_one]
    dsimp only [witLinearInvDensity]
    linear_combination -(clamp01 y - 1 / 2) * h_fp
  rw [h_int_val]

private lemma witLinearDensity_lip {s : ℝ} (hs : |s| ≤ 1 / 2) (x x' y y' : ℝ) :
    |witLinearDensity s x y - witLinearDensity s x' y'| ≤
      (1 / 2 : ℝ) * (|x - x'| + |y - y'|) := by
  dsimp only [witLinearDensity]
  have h_id : (1 + s * clamp01 x * (clamp01 y - 1 / 2)) -
      (1 + s * clamp01 x' * (clamp01 y' - 1 / 2)) =
      s * ((clamp01 x - clamp01 x') * (clamp01 y - 1 / 2) +
        clamp01 x' * (clamp01 y - clamp01 y')) := by ring
  rw [h_id, abs_mul]
  have hy := clamp01_bounds y; have hx' := clamp01_bounds x'
  have hy_abs : |clamp01 y - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx'_abs : |clamp01 x'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |(clamp01 x - clamp01 x') * (clamp01 y - 1 / 2)| ≤ |x - x'| := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_clamp01_sub_le x x') hy_abs (abs_nonneg _) (abs_nonneg _)
  have h2 : |clamp01 x' * (clamp01 y - clamp01 y')| ≤ |y - y'| := by
    rw [abs_mul]
    simpa using mul_le_mul hx'_abs (abs_clamp01_sub_le y y') (abs_nonneg _) zero_le_one
  exact (mul_le_mul hs ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
    (by norm_num))

private lemma wit_half_one_measureReal_invDensity (c : ℝ) (hc : |c| ≤ 1 / 2) :
    (witLinearMeasure c).real (Set.Icc (1 / 2 : ℝ) 1) = 1 / 2 + c / 8 := by
  have := isProbabilityMeasure_witBaseLam
  have hint : Integrable (witLinearInvDensity c) witBaseLam :=
    integrable_of_bounded (μ := witBaseLam) (measurable_witLinearInvDensity c)
      (witLinearInvDensity_bounds hc)
  have hnn : 0 ≤ᵐ[witBaseLam.restrict (Set.Icc (1 / 2 : ℝ) 1)] witLinearInvDensity c :=
    Filter.Eventually.of_forall fun y ↦ by
      change (0 : ℝ) ≤ witLinearInvDensity c y
      linarith [(witLinearInvDensity_bounds hc y).1]
  have h_nn_int : 0 ≤ ∫ y in Set.Icc (1 / 2 : ℝ) 1, witLinearInvDensity c y ∂witBaseLam :=
    integral_nonneg fun y ↦ by
      change (0 : ℝ) ≤ witLinearInvDensity c y
      linarith [(witLinearInvDensity_bounds hc y).1]
  have h_sub : Set.Icc (1 / 2 : ℝ) 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 / 2 : ℝ) 1 :=
    Set.inter_eq_left.mpr fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  rw [witLinearMeasure, Measure.real, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn hnn, ENNReal.toReal_ofReal h_nn_int,
    witBaseLam, Measure.restrict_restrict measurableSet_Icc, h_sub]
  have heq : Set.EqOn (witLinearInvDensity c)
      (fun y ↦ (1 - c / 2) + c * y + 0 * y ^ 2) (Set.Icc (1 / 2 : ℝ) 1) := fun y hy ↦ by
    dsimp only [witLinearInvDensity]
    rw [clamp01_eq_of_mem ⟨by linarith [hy.1], hy.2⟩]; ring
  rw [setIntegral_congr_fun measurableSet_Icc heq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hderiv : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 - c / 2) * t + c * (t ^ 2 / 2))
        ((1 - c / 2) + c * y + 0 * y ^ 2) y := fun y _ ↦ by
    have hsum := ((hasDerivAt_id y).const_mul (1 - c / 2)).fun_add
      (((hasDerivAt_pow 2 y).div_const 2).const_mul c)
    convert hsum using 1
    · ext t; dsimp
    · simp
  have hcont : Continuous (fun y : ℝ ↦ (1 - c / 2) + c * y + 0 * y ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  ring

private lemma wit_half_one_measureReal_kernel {s : ℝ} (hs : |s| ≤ 1 / 2) (x : ℝ) :
    (witLinearKernel s x).real (Set.Icc (1 / 2 : ℝ) 1) = 1 / 2 + s * clamp01 x / 8 := by
  have hsc : |s * clamp01 x| ≤ 1 / 2 := by
    have hx := clamp01_bounds x
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg s) hx.2).trans hs
  rw [show witLinearKernel s x = witLinearMeasure (s * clamp01 x) by
      rw [witLinearKernel_apply, witLinearMeasure]; rfl,
    wit_half_one_measureReal_invDensity _ hsc]

private lemma witLinearMeasure_ac {c₁ c₂ : ℝ} (hc₂ : |c₂| ≤ 1 / 2) :
    witLinearMeasure c₁ ≪ witLinearMeasure c₂ :=
  (withDensity_absolutelyContinuous witBaseLam _).trans <|
    withDensity_absolutelyContinuous'
      (measurable_witLinearInvDensity _).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun y ↦
        (ENNReal.ofReal_pos.mpr (by linarith [(witLinearInvDensity_bounds hc₂ y).1])).ne')

private lemma witLinearKernel_zero_ne_one {s : ℝ} (hs : |s| ≤ 1 / 2) (hs0 : s ≠ 0) :
    witLinearKernel s 0 ≠ witLinearKernel s 1 := fun h ↦ by
  have h1 : (witLinearKernel s 0).real (Set.Icc (1 / 2 : ℝ) 1) =
      (witLinearKernel s 1).real (Set.Icc (1 / 2 : ℝ) 1) := by rw [h]
  rw [wit_half_one_measureReal_kernel hs, wit_half_one_measureReal_kernel hs,
    clamp01_eq_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1),
    clamp01_eq_of_mem (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)] at h1
  apply hs0; linarith

private lemma isTVLipschitzKernel_witLinear {s : ℝ} (hs : |s| ≤ 1 / 2) :
    IsTVLipschitzKernel (witLinearKernel s) (1 / 2) := by
  have := isProbabilityMeasure_witBaseLam
  have := isMarkovKernel_witLinearKernel hs
  exact isTVLipschitzKernel_withDensity_of_lipschitz (a := 0) (W := 1)
    (by simpa using witBaseLam_compl) (witLinearKernel_apply _)
    (fun x y ↦ by linarith [(witLinearDensity_bounds hs x y).1])
    (fun x x' y _ ↦ by
      have h := witLinearDensity_lip hs x x' y y
      rwa [sub_self, abs_zero, add_zero] at h)

/-- Non-vacuous intended-domain witness on `[0, 1]` with `lam = volume.restrict (Set.Icc 0 1)`,
strictly positive bounded Lipschitz transition densities `p, q`, state-dependent Markov kernels
`S_P ≠ S_Q`, distinct invariant stationary measures `ρ_P ≠ ρ_Q` satisfying `ρ_Q ≪ ρ_P` and
`ρ_P ≪ ρ_Q`, and a uniform `C / k` GJS quantization error bound across all `k ≥ 1` and `α > 0`.
-/
theorem exists_uniform_partition_markov_gjs_witness :
    ∃ (m₀ M L C : ℝ) (ρ_P ρ_Q : Measure ℝ) (p q : ℝ → ℝ → ℝ) (S_P S_Q : Kernel ℝ ℝ),
      let lam : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      IsProbabilityMeasure lam ∧ IsProbabilityMeasure ρ_P ∧ IsProbabilityMeasure ρ_Q ∧
      lam (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ρ_P (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ρ_Q (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ρ_Q ≪ ρ_P ∧ ρ_P ≪ ρ_Q ∧
      IsMarkovKernel S_P ∧ IsMarkovKernel S_Q ∧
      (∀ x, S_P x = lam.withDensity fun y ↦ ENNReal.ofReal (p x y)) ∧
      (∀ x, S_Q x = lam.withDensity fun y ↦ ENNReal.ofReal (q x y)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry q) ∧
      0 < m₀ ∧ m₀ ≤ M ∧ 0 ≤ L ∧ 0 < C ∧
      (∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        m₀ ≤ p x y ∧ p x y ≤ M) ∧
      (∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        m₀ ≤ q x y ∧ q x y ≤ M) ∧
      (∀ x x' y y', x ∈ Set.Icc (0 : ℝ) 1 → x' ∈ Set.Icc (0 : ℝ) 1 →
        y ∈ Set.Icc (0 : ℝ) 1 → y' ∈ Set.Icc (0 : ℝ) 1 →
        |p x y - p x' y'| ≤ L * (|x - x'| + |y - y'|)) ∧
      (∀ x x' y y', x ∈ Set.Icc (0 : ℝ) 1 → x' ∈ Set.Icc (0 : ℝ) 1 →
        y ∈ Set.Icc (0 : ℝ) 1 → y' ∈ Set.Icc (0 : ℝ) 1 →
        |q x y - q x' y'| ≤ L * (|x - x'| + |y - y'|)) ∧
      S_P.Invariant ρ_P ∧ S_Q.Invariant ρ_Q ∧
      S_P ≠ S_Q ∧ ρ_P ≠ ρ_Q ∧
      S_P 0 ≠ S_P 1 ∧ S_Q 0 ≠ S_Q 1 ∧
      IsTVLipschitzKernel S_P L ∧ IsTVLipschitzKernel S_Q L ∧
      (∀ (k : ℕ) (hk : 0 < k) (α : ℝ), 0 < α →
        let b : Fin (k - 1) → ℝ := fun r ↦ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))
        |kernelMarkovGJS S_P S_Q ρ_Q α -
          markovGJS (quantizedTransitionMatrix hk b S_P ρ_P)
            (quantizedTransitionMatrix hk b S_Q ρ_Q) α
            (quantizedStationaryWeight hk b ρ_Q)| ≤ C / (k : ℝ)) := by
  have hsP : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have hsQ : |(-(1 / 2 : ℝ))| ≤ 1 / 2 := by norm_num
  have hcP : |(6 / 23 : ℝ)| ≤ 1 / 2 := by norm_num
  have hcQ : |(-(6 / 25 : ℝ))| ≤ 1 / 2 := by norm_num
  have := isProbabilityMeasure_witBaseLam
  have := isProbabilityMeasure_witLinearMeasure hcP
  have := isProbabilityMeasure_witLinearMeasure hcQ
  have := isMarkovKernel_witLinearKernel hsP
  have := isMarkovKernel_witLinearKernel hsQ
  set C_wit : ℝ := 5 * (Real.log ((5 / 4 : ℝ) / (3 / 4 : ℝ)) + 3) * (1 / 2 : ℝ) * 1
  have hC_pos : 0 < C_wit := by
    have hlog : 0 ≤ Real.log ((5 / 4 : ℝ) / (3 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
    dsimp [C_wit]; linarith
  have hρP_compl : witLinearMeasure (6 / 23) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous witBaseLam _ witBaseLam_compl
  have hρQ_compl : witLinearMeasure (-(6 / 25)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous witBaseLam _ witBaseLam_compl
  have hPQ : witLinearMeasure (-(6 / 25)) ≪ witLinearMeasure (6 / 23) := witLinearMeasure_ac hcP
  have hSP_ne_SQ : witLinearKernel (1 / 2) ≠ witLinearKernel (-(1 / 2)) := fun h ↦ by
    have h1 : (witLinearKernel (1 / 2) 1).real (Set.Icc (1 / 2 : ℝ) 1) =
        (witLinearKernel (-(1 / 2)) 1).real (Set.Icc (1 / 2 : ℝ) 1) := by rw [h]
    rw [wit_half_one_measureReal_kernel hsP, wit_half_one_measureReal_kernel hsQ,
      clamp01_eq_of_mem (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)] at h1
    linarith
  have hρP_ne_ρQ : witLinearMeasure (6 / 23) ≠ witLinearMeasure (-(6 / 25)) := fun h ↦ by
    have h1 : (witLinearMeasure (6 / 23)).real (Set.Icc (1 / 2 : ℝ) 1) =
        (witLinearMeasure (-(6 / 25))).real (Set.Icc (1 / 2 : ℝ) 1) := by rw [h]
    rw [wit_half_one_measureReal_invDensity _ hcP,
      wit_half_one_measureReal_invDensity _ hcQ] at h1
    linarith
  refine ⟨3 / 4, 5 / 4, 1 / 2, C_wit, witLinearMeasure (6 / 23), witLinearMeasure (-(6 / 25)),
    witLinearDensity (1 / 2), witLinearDensity (-(1 / 2)),
    witLinearKernel (1 / 2), witLinearKernel (-(1 / 2)),
    isProbabilityMeasure_witBaseLam, inferInstance, inferInstance, witBaseLam_compl,
    hρP_compl, hρQ_compl, hPQ, witLinearMeasure_ac hcQ, inferInstance, inferInstance,
    witLinearKernel_apply _, witLinearKernel_apply _,
    measurable_witLinearDensity _, measurable_witLinearDensity _,
    by norm_num, by norm_num, by norm_num, hC_pos,
    fun x y _ _ ↦ witLinearDensity_bounds hsP x y,
    fun x y _ _ ↦ witLinearDensity_bounds hsQ x y,
    fun x x' y y' _ _ _ _ ↦ witLinearDensity_lip hsP x x' y y',
    fun x x' y y' _ _ _ _ ↦ witLinearDensity_lip hsQ x x' y y',
    witLinearKernel_invariant hsP hcP (by norm_num),
    witLinearKernel_invariant hsQ hcQ (by norm_num),
    hSP_ne_SQ, hρP_ne_ρQ,
    witLinearKernel_zero_ne_one hsP (by norm_num),
    witLinearKernel_zero_ne_one hsQ (by norm_num),
    isTVLipschitzKernel_witLinear hsP, isTVLipschitzKernel_witLinear hsQ, ?_⟩
  intro k hk α hα b
  have h_bound := uniform_partition_markov_gjs_quantization_bound
    (a := (0 : ℝ)) (W := (1 : ℝ)) hk hα zero_lt_one (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by simpa using witBaseLam_compl) (by simpa using hρP_compl) (by simpa using hρQ_compl)
    hPQ (witLinearKernel_apply _) (witLinearKernel_apply _)
    (measurable_witLinearDensity _) (measurable_witLinearDensity _)
    (fun x y _ _ ↦ witLinearDensity_bounds hsP x y)
    (fun x y _ _ ↦ witLinearDensity_bounds hsQ x y)
    (fun x x' y y' _ _ _ _ ↦ witLinearDensity_lip hsP x x' y y')
    (fun x x' y y' _ _ _ _ ↦ witLinearDensity_lip hsQ x x' y y')
  have hb_eq : (fun r : Fin (k - 1) ↦ 0 + (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) * 1) = b :=
    funext fun r ↦ by dsimp [b]; ring
  rw [hb_eq] at h_bound
  simpa [C_wit] using h_bound

end Witness

end Papers.arxiv_2510_07500
