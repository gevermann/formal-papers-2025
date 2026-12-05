module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Asymptotics of the maximum
   likelihood estimator of the location parameter of Pearson Type VII distribution",
   arXiv:2511.03535, https://arxiv.org/abs/2511.03535v2, DOI:
   https://doi.org/10.1007/s13171-026-00438-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2511_03535.Defs

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.StrongLaw

/-!
# Score Concentration, Local Monotonicity, Asymptotics, and Normalized-Score CLT

Formalizes uniform exponential concentration and almost-sure uniform convergence of the empirical
score and its derivative on compact intervals, local negativity of the expected score derivative
around the origin together with the canonical radius `rM2` and slope margin `cM2`, Taylor and
variance asymptotics for the expected score and score variance near zero, and the central limit
theorem and Slutsky limit for the rescaled empirical score.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. General Sub-Gaussian Uniform Concentration and Borel-Cantelli Helpers -/

section UniformConcentration

private lemma continuous_scoreKernel_x (t : ℝ) : Continuous (fun x ↦ scoreKernel x t) := by
  simp_rw [scoreKernel_apply]
  exact (continuous_id.sub continuous_const).div (by fun_prop) fun x ↦ by positivity

private lemma continuous_scoreKernelDeriv_x (t : ℝ) :
    Continuous (fun x ↦ scoreKernelDeriv x t) := by
  simp_rw [scoreKernelDeriv_apply]
  exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
    (by fun_prop) fun x ↦ by positivity

private lemma measurable_empAvg {Ω : Type*} [MeasurableSpace Ω]
    {K : ℝ → ℝ → ℝ} (hK_meas : ∀ t, Measurable (fun x ↦ K x t))
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) (t : ℝ) :
    Measurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) t) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hK_meas t).comp (hX i))

private lemma abs_empAvg_sub_le {Ω : Type*} {K : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK_lip : ∀ x t s, |K x t - K x s| ≤ L * |t - s|)
    (X : ℕ → Ω → ℝ) (n : ℕ) (t s : ℝ) (ω : Ω) :
    |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) t -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) s| ≤ L * |t - s| := by
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, inv_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
      sub_self, abs_zero]
    positivity
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn0)]
  calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, (K (X i ω) t - K (X i ω) s)|
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |K (X i ω) t - K (X i ω) s| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn0.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, L * |t - s| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hK_lip (X i ω) t s)
          (inv_nonneg.mpr hn0.le)
    _ = L * |t - s| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn0.ne', one_mul]

private lemma abs_expectedAvg_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K : ℝ → ℝ → ℝ} {M L : ℝ}
    (hK_meas : ∀ t, Measurable (fun x ↦ K x t))
    (hK_bdd : ∀ x t, |K x t| ≤ M)
    (hK_lip : ∀ x t s, |K x t - K x s| ≤ L * |t - s|) (t s : ℝ) :
    |(∫ x, K x t ∂μ) - (∫ x, K x s ∂μ)| ≤ L * |t - s| := by
  have hint : ∀ u, Integrable (fun x ↦ K x u) μ := fun u ↦
    Integrable.of_bound (hK_meas u).aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hK_bdd x u)
  rw [← integral_sub (hint t) (hint s)]
  have hbd := norm_integral_le_of_norm_le_const (μ := μ) (C := L * |t - s|)
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hK_lip x t s)
  rw [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hbd
  exact hbd

private lemma empAvg_pointwise_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ}
    {K : ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hK_meas : ∀ t, Measurable (fun x ↦ K x t))
    (hK_bdd : ∀ x t, |K x t| ≤ M)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) s - ∫ x, K x s ∂μ|} ≤
      2 * Real.exp (-(δ ^ 2 / (2 * M ^ 2)) * (n : ℝ)) := by
  let g : ℝ := ∫ x, K x s ∂μ
  let Z : ℕ → Ω → ℝ := fun i ω ↦ K (X i ω) s
  let Y : ℕ → Ω → ℝ := fun i ω ↦ Z i ω - g
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (hK_meas s).comp (hX i)
  have hZ_int : ∀ i, P[Z i] = g := fun i ↦ by
    have hmap := integral_map (μ := P) (hX i).aemeasurable (hK_meas s).aestronglyMeasurable
    rw [hlaw i] at hmap
    exact hmap.symm
  let cM : ℝ≥0 := ⟨M ^ 2, sq_nonneg M⟩
  have hY_subG : ∀ i, HasSubgaussianMGF (Y i) cM P := fun i ↦ by
    have h1 := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := Z i) (a := -M) (b := M)
      (hZ_meas i).aemeasurable
      (Eventually.of_forall fun ω ↦ abs_le.mp (hK_bdd (X i ω) s))
    have hc : (‖M - -M‖₊ / 2) ^ 2 = cM := by
      apply NNReal.eq
      change (((‖M - -M‖₊ : ℝ) / 2) ^ 2) = M ^ 2
      rw [coe_nnNorm, Real.norm_eq_abs, show M - -M = 2 * M by ring, abs_of_pos (by linarith)]
      ring
    rw [hc, hZ_int i] at h1
    exact h1
  have hY_ind : iIndepFun Y P :=
    hInd.comp (fun _ x ↦ K x s - g) (fun _ ↦ (hK_meas s).sub_const g)
  have hnegY_ind : iIndepFun (fun i ω ↦ -Y i ω) P :=
    hY_ind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hsum_eq : ∀ ω, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) s - g =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω := fun ω ↦ by
    simp only [Y, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
  have hsub : {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) s - g|} ⊆
      {ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
      {ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, (-Y i ω)} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    rw [hsum_eq ω, abs_mul, abs_of_pos (inv_pos.mpr hn0)] at hω
    have hmul : (n : ℝ) * δ ≤ |∑ i ∈ Finset.range n, Y i ω| := by
      have h1 := mul_le_mul_of_nonneg_left hω hn0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at h1
    rcases le_abs.mp hmul with hpos | hneg
    · exact Or.inl hpos
    · right; simpa only [Finset.sum_neg_distrib] using hneg
  have hexp : -((n : ℝ) * δ) ^ 2 / (2 * (n : ℝ) * (cM : ℝ)) =
      -(δ ^ 2 / (2 * M ^ 2)) * (n : ℝ) := by
    change -((n : ℝ) * δ) ^ 2 / (2 * (n : ℝ) * M ^ 2) = -(δ ^ 2 / (2 * M ^ 2)) * (n : ℝ)
    have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
    field_simp [hn0.ne', hM2]
  have hpos_bd : P.real {ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-(δ ^ 2 / (2 * M ^ 2)) * (n : ℝ)) := by
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n) hY_ind
      (fun i _ ↦ hY_subG i) (mul_nonneg hn0.le hδ)
    rwa [hexp] at h
  have hneg_bd : P.real {ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, (-Y i ω)} ≤
      Real.exp (-(δ ^ 2 / (2 * M ^ 2)) * (n : ℝ)) := by
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n) hnegY_ind
      (fun i _ ↦ (hY_subG i).neg) (mul_nonneg hn0.le hδ)
    rwa [hexp] at h
  calc P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) s - g|}
      ≤ P.real ({ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
          {ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, (-Y i ω)}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, Y i ω} +
          P.real {ω | (n : ℝ) * δ ≤ ∑ i ∈ Finset.range n, (-Y i ω)} := measureReal_union_le _ _
    _ ≤ Real.exp (-(δ ^ 2 / (2 * M ^ 2)) * (n : ℝ)) +
          Real.exp (-(δ ^ 2 / (2 * M ^ 2)) * (n : ℝ)) := add_le_add hpos_bd hneg_bd
    _ = 2 * Real.exp (-(δ ^ 2 / (2 * M ^ 2)) * (n : ℝ)) := by ring

private lemma empAvg_uniform_exp_tail {K : ℝ → ℝ → ℝ} {M L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hK_meas : ∀ t, Measurable (fun x ↦ K x t))
    (hK_bdd : ∀ x t, |K x t| ≤ M)
    (hK_lip : ∀ x t s, |K x t - K x s| ≤ L * |t - s|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {μ : Measure ℝ} [IsProbabilityMeasure μ]
      {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = μ) → ∀ n : ℕ, 1 ≤ n →
      P.real {ω | ∃ t ∈ Icc (-1 : ℝ) 1,
          ε < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) t - ∫ x, K x t ∂μ|} ≤
        c * Real.exp (-(ε ^ 2 / (8 * M ^ 2)) * (n : ℝ)) := by
  let N : ℕ := Nat.floor (4 * L / ε) + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hN_gt : 4 * L / ε < (N : ℝ) := by
    simp only [N, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (4 * L / ε)
  have hgrid : 2 * L / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 4 * L < (N : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hN_gt; linarith
    linarith
  let grid : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨2 * (grid.card : ℝ), ?_, ?_⟩
  · have h0 : (0 : ℤ) ∈ grid := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard : 0 < (grid.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
    positivity
  · intro Ω _ P _ μ _ X hX hInd hlaw n hn
    let E : ℤ → Set Ω := fun k ↦
      {ω | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) ((k : ℝ) / N) -
          ∫ x, K x ((k : ℝ) / N) ∂μ|}
    have hsub : {ω | ∃ t ∈ Icc (-1 : ℝ) 1,
        ε < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) t - ∫ x, K x t ∂μ|} ⊆
        ⋃ k ∈ grid, E k := by
      intro ω ⟨t, ⟨ht_lo, ht_hi⟩, ht_gt⟩
      let k : ℤ := ⌊t * (N : ℝ)⌋
      have hk_lo : -(N : ℤ) ≤ k := by
        rw [Int.le_floor]; push_cast; nlinarith
      have hk_hi : k ≤ (N : ℤ) := by
        have h1 : (k : ℝ) ≤ t * (N : ℝ) := Int.floor_le _
        have h2 : (k : ℝ) ≤ (N : ℝ) := by nlinarith
        exact_mod_cast h2
      have hk_mem : k ∈ grid := Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩
      have hdist : |t - (k : ℝ) / N| ≤ 1 / (N : ℝ) := by
        have h1 : (k : ℝ) ≤ t * (N : ℝ) := Int.floor_le _
        have h2 : t * (N : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have hk_div : (k : ℝ) / (N : ℝ) ≤ t := (div_le_iff₀ hN_pos).mpr h1
        have hinv_pos : 0 ≤ 1 / (N : ℝ) := by positivity
        rw [abs_le]
        constructor
        · linarith
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith
      have hlip_emp := abs_empAvg_sub_le hL.le hK_lip X n t ((k : ℝ) / N) ω
      have hlip_exp := abs_expectedAvg_sub_le (μ := μ) hK_meas hK_bdd hK_lip t ((k : ℝ) / N)
      have htri : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) t - ∫ x, K x t ∂μ| ≤
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) ((k : ℝ) / N) -
            ∫ x, K x ((k : ℝ) / N) ∂μ| + 2 * L * |t - (k : ℝ) / N| := by
        set a := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) t
        set a' := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) ((k : ℝ) / N)
        set b := ∫ x, K x t ∂μ
        set b' := ∫ x, K x ((k : ℝ) / N) ∂μ
        have h1 : a - b = (a - a') + (a' - b') + (b' - b) := by ring
        calc |a - b|
            ≤ |(a - a') + (a' - b')| + |b' - b| := by rw [h1]; exact abs_add_le _ _
          _ ≤ |a - a'| + |a' - b'| + |b - b'| := by
              rw [abs_sub_comm b' b]; linarith [abs_add_le (a - a') (a' - b')]
          _ ≤ |a' - b'| + 2 * L * |t - (k : ℝ) / N| := by linarith
      have h2L : 2 * L * |t - (k : ℝ) / N| ≤ 2 * L / (N : ℝ) :=
        calc 2 * L * |t - (k : ℝ) / N|
            ≤ 2 * L * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist (by positivity)
          _ = 2 * L / (N : ℝ) := by ring
      exact mem_biUnion hk_mem (show ε / 2 ≤ _ by linarith)
    have htail : ∀ k ∈ grid, P.real (E k) ≤ 2 * Real.exp (-(ε ^ 2 / (8 * M ^ 2)) * (n : ℝ)) := by
      intro k _
      have h := empAvg_pointwise_exp_tail hM hK_meas hK_bdd hX hInd hlaw ((k : ℝ) / N)
        (by linarith : (0 : ℝ) ≤ ε / 2) hn
      have hexp : -((ε / 2) ^ 2 / (2 * M ^ 2)) * (n : ℝ) = -(ε ^ 2 / (8 * M ^ 2)) * (n : ℝ) := by
        ring
      rwa [hexp] at h
    calc P.real {ω | ∃ t ∈ Icc (-1 : ℝ) 1,
            ε < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, K (X i ω) t - ∫ x, K x t ∂μ|}
        ≤ P.real (⋃ k ∈ grid, E k) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ k ∈ grid, P.real (E k) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ grid, 2 * Real.exp (-(ε ^ 2 / (8 * M ^ 2)) * (n : ℝ)) :=
          Finset.sum_le_sum htail
      _ = 2 * (grid.card : ℝ) * Real.exp (-(ε ^ 2 / (8 * M ^ 2)) * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma uniform_eventually_le_ae_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → ℝ → Ω → ℝ} {g : ℝ → ℝ}
    (htail : ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∃ α > 0, ∀ n : ℕ, 1 ≤ n →
      P.real {ω | ∃ t ∈ Icc (-1 : ℝ) 1, ε < |f n t ω - g t|} ≤ c * Real.exp (-α * (n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (-1 : ℝ) 1, |f n t ω - g t| ≤ ε := by
  have hk_ae : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ∀ᶠ n in atTop, ∀ t ∈ Icc (-1 : ℝ) 1, |f n t ω - g t| ≤ ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hε : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨c, hc, α, hα, hbd⟩ := htail ((k : ℝ) + 1)⁻¹ hε
    let E : ℕ → Set Ω := fun n ↦ {ω | ∃ t ∈ Icc (-1 : ℝ) 1, ((k : ℝ) + 1)⁻¹ < |f n t ω - g t|}
    have hsum_geom : Summable (fun n : ℕ ↦ c * Real.exp (-α * (n : ℝ))) := by
      have h1 : Summable (fun n : ℕ ↦ (Real.exp (-α)) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
      convert h1.mul_left c with n
      rw [← Real.exp_nat_mul]; ring_nf
    have hsum : Summable (fun n ↦ P.real (E n)) := by
      rw [← summable_nat_add_iff 1]
      exact Summable.of_nonneg_of_le (fun n ↦ measureReal_nonneg)
        (fun n ↦ hbd (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
        ((summable_nat_add_iff 1).mpr hsum_geom)
    have hbc : P (limsup E atTop) = 0 :=
      ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum
    have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hbc
    filter_upwards [hae] with ω hω
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion] at hω
    push Not at hω
    obtain ⟨N, hN⟩ := hω
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    by_contra hlt
    exact hN n hn ⟨t, ht, not_le.mp hlt⟩
  filter_upwards [ae_all_iff.mpr hk_ae] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn t ht
  exact (hn t ht).trans (by simpa only [one_div] using hk.le)

private lemma tendsto_sSup_abs_sub_of_uniform_eventually_le {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {s : Set ℝ} (hs_ne : s.Nonempty)
    (h_unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ s, |f n t - g t| ≤ ε) :
    Tendsto (fun n ↦ sSup ((fun t ↦ |f n t - g t|) '' s)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_unif (ε / 2) (by linarith))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : sSup ((fun t ↦ |f n t - g t|) '' s) ≤ ε / 2 := by
    refine csSup_le (hs_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hN n hn t ht
  have hge : 0 ≤ sSup ((fun t ↦ |f n t - g t|) '' s) := by
    obtain ⟨t₀, ht₀⟩ := hs_ne
    have hbdd : BddAbove ((fun t ↦ |f n t - g t|) '' s) :=
      ⟨ε / 2, by rintro _ ⟨t, ht, rfl⟩; exact hN n hn t ht⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨t₀, ht₀, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hge]
  linarith

end UniformConcentration

/-! ### 2. Uniform Concentration for the Empirical Score -/

section ScoreAzuma

/-- Uniform exponential tail bound for `max_{t ∈ [-1, 1]} |D_n(t) - G_m(t)|` with a constant
depending only on `ε` (independent of `m` and `n`). -/
theorem empScore_uniform_exp_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {m : ℝ}, 1 / 2 < m → ∀ {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) → ∀ n : ℕ, 1 ≤ n →
      P.real {ω | ∃ t ∈ Icc (-1 : ℝ) 1, ε < |empScore X n t ω - expectedScore m t|} ≤
        c * Real.exp (-(ε ^ 2 / 2) * (n : ℝ)) := by
  obtain ⟨c, hc, hbd⟩ := empAvg_uniform_exp_tail (K := scoreKernel) (M := 1 / 2) (L := 1)
    (by norm_num) (by norm_num)
    (fun t ↦ (continuous_scoreKernel_x t).measurable)
    abs_scoreKernel_le
    (fun x t s ↦ by simpa only [one_mul] using abs_scoreKernel_sub_le x t s) hε
  refine ⟨c, hc, fun {Ω} _ {P} _ {m} hm {X} hX hInd hlaw n hn ↦ ?_⟩
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have h := hbd (μ := pearsonVIIMeasure m 0 1) hX hInd hlaw n hn
  have hexp : -(ε ^ 2 / (8 * (1 / 2 : ℝ) ^ 2)) * (n : ℝ) = -(ε ^ 2 / 2) * (n : ℝ) := by ring
  simpa only [empScore_apply, expectedScore_apply, hexp] using h

/-- Almost-sure uniform convergence of `D_n` to `G_m` on `[-1, 1]` in `ε`-`N` form. -/
theorem empScore_uniform_eventually_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-1 : ℝ) 1, |empScore X n t ω - expectedScore m t| ≤ ε :=
  uniform_eventually_le_ae_of_exp_tail fun ε hε ↦ by
    obtain ⟨c, hc, hbd⟩ := empScore_uniform_exp_tail hε
    exact ⟨c, hc, ε ^ 2 / 2, by positivity, fun n hn ↦ hbd hm hX hInd hlaw n hn⟩

/-- Almost-sure uniform convergence `sup_{t ∈ [-1, 1]} |D_n(t) - G_m(t)| → 0`. -/
theorem empScore_uniform_tendsto_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ sSup ((fun t ↦ |empScore X n t ω - expectedScore m t|) '' Icc (-1 : ℝ) 1))
      atTop (𝓝 0) := by
  filter_upwards [empScore_uniform_eventually_le_ae hm hX hInd hlaw] with ω hω
  exact tendsto_sSup_abs_sub_of_uniform_eventually_le ⟨0, by norm_num, by norm_num⟩ hω

end ScoreAzuma

/-! ### 3. Local Negativity of the Expected Score Derivative (`rM2` and `cM2`) -/

section LocalMonotonicity

/-- Existence of a radius `r ∈ (0, 1)` on which `G_m'(t) < 0` for all `t ∈ [-r, r]`. -/
theorem exists_decreasing_origin {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (-r) r, expectedScoreDeriv m t < 0 := by
  have h0 : expectedScoreDeriv m 0 < 0 := by
    rw [expectedScoreDeriv_zero hm]
    have hnum : 0 < 2 * m - 1 := by linarith
    have hden : 0 < 2 * (m + 1) := by linarith
    exact neg_lt_zero.mpr (div_pos hnum hden)
  have hnhds : {t : ℝ | expectedScoreDeriv m t < 0} ∈ 𝓝 (0 : ℝ) :=
    ((continuous_expectedScoreDeriv hm).tendsto 0).eventually (Iio_mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min (δ / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ⟨ht_lo, ht_hi⟩ ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  have hle : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
  constructor <;> linarith

/-- Canonical radius `r_{m,2} ∈ (0, 1)` such that `G_m'(t) < 0` on `[-r_{m,2}, r_{m,2}]`. -/
def rM2 (m : ℝ) : ℝ :=
  if h : 1 / 2 < m then (exists_decreasing_origin h).choose else 1 / 2

theorem rM2_pos {m : ℝ} (hm : 1 / 2 < m) : 0 < rM2 m := by
  simp only [rM2, hm, ↓reduceDIte]
  exact (exists_decreasing_origin hm).choose_spec.1.1

theorem rM2_lt_one {m : ℝ} (hm : 1 / 2 < m) : rM2 m < 1 := by
  simp only [rM2, hm, ↓reduceDIte]
  exact (exists_decreasing_origin hm).choose_spec.1.2

theorem expectedScoreDeriv_neg_on_rM2 {m : ℝ} (hm : 1 / 2 < m) {t : ℝ}
    (ht : t ∈ Icc (-rM2 m) (rM2 m)) : expectedScoreDeriv m t < 0 := by
  simp only [rM2, hm, ↓reduceDIte] at ht ⊢
  exact (exists_decreasing_origin hm).choose_spec.2 t ht

/-- Half-minimum slope margin `c_{m,2} = (1 / 2) * inf_{t ∈ [-r_{m,2}, r_{m,2}]} (-G_m'(t))`. -/
def cM2 (m : ℝ) : ℝ :=
  (1 / 2) * sInf ((fun t ↦ -expectedScoreDeriv m t) '' Icc (-rM2 m) (rM2 m))

theorem cM2_def :
    cM2 = fun m ↦ (1 / 2) * sInf ((fun t ↦ -expectedScoreDeriv m t) '' Icc (-rM2 m) (rM2 m)) := by
  rfl

theorem cM2_apply (m : ℝ) :
    cM2 m = (1 / 2) * sInf ((fun t ↦ -expectedScoreDeriv m t) '' Icc (-rM2 m) (rM2 m)) := by rfl

theorem cM2_pos {m : ℝ} (hm : 1 / 2 < m) : 0 < cM2 m := by
  rw [cM2_apply]
  have hr : 0 < rM2 m := rM2_pos hm
  have hne : (Icc (-rM2 m) (rM2 m)).Nonempty := ⟨0, by linarith, by linarith⟩
  have hcont : Continuous (fun t ↦ -expectedScoreDeriv m t) :=
    (continuous_expectedScoreDeriv hm).neg
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < -expectedScoreDeriv m t₀ := neg_pos.mpr (expectedScoreDeriv_neg_on_rM2 hm ht₀)
  have hle : -expectedScoreDeriv m t₀ ≤
      sInf ((fun t ↦ -expectedScoreDeriv m t) '' Icc (-rM2 m) (rM2 m)) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hmin ht
  linarith

theorem expectedScoreDeriv_le_neg_two_cM2 {m : ℝ} (hm : 1 / 2 < m) {t : ℝ}
    (ht : t ∈ Icc (-rM2 m) (rM2 m)) : expectedScoreDeriv m t ≤ -(2 * cM2 m) := by
  rw [cM2_apply]
  have hbdd : BddBelow ((fun s ↦ -expectedScoreDeriv m s) '' Icc (-rM2 m) (rM2 m)) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact neg_nonneg.mpr (expectedScoreDeriv_neg_on_rM2 hm hs).le⟩
  have hle : sInf ((fun s ↦ -expectedScoreDeriv m s) '' Icc (-rM2 m) (rM2 m)) ≤
      -expectedScoreDeriv m t := csInf_le hbdd ⟨t, ht, rfl⟩
  linarith

end LocalMonotonicity

/-! ### 4. Uniform Concentration for the Empirical Score Derivative -/

section ScoreDerivAzuma

/-- Uniform exponential tail bound for `max_{t ∈ [-1, 1]} |D_n'(t) - G_m'(t)|` with a constant
depending only on `ε` (independent of `m` and `n`). -/
theorem empScoreDeriv_uniform_exp_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {m : ℝ}, 1 / 2 < m → ∀ {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) → ∀ n : ℕ, 1 ≤ n →
      P.real {ω | ∃ t ∈ Icc (-1 : ℝ) 1,
          ε < |empScoreDeriv X n t ω - expectedScoreDeriv m t|} ≤
        c * Real.exp (-(ε ^ 2 / 12) * (n : ℝ)) := by
  obtain ⟨c, hc, hbd⟩ := empAvg_uniform_exp_tail (K := scoreKernelDeriv) (M := 1) (L := 3)
    (by norm_num) (by norm_num)
    (fun t ↦ (continuous_scoreKernelDeriv_x t).measurable)
    abs_scoreKernelDeriv_le abs_scoreKernelDeriv_sub_le hε
  refine ⟨c, hc, fun {Ω} _ {P} _ {m} hm {X} hX hInd hlaw n hn ↦ ?_⟩
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have h := hbd (μ := pearsonVIIMeasure m 0 1) hX hInd hlaw n hn
  simp only [empScoreDeriv_apply, expectedScoreDeriv_apply] at h ⊢
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le)
  have h1 : ε ^ 2 / 12 ≤ ε ^ 2 / (8 * (1 : ℝ) ^ 2) := by nlinarith [sq_nonneg ε]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Almost-sure uniform convergence of `D_n'` to `G_m'` on `[-1, 1]` in `ε`-`N` form. -/
theorem empScoreDeriv_uniform_eventually_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-1 : ℝ) 1, |empScoreDeriv X n t ω - expectedScoreDeriv m t| ≤ ε :=
  uniform_eventually_le_ae_of_exp_tail fun ε hε ↦ by
    obtain ⟨c, hc, hbd⟩ := empScoreDeriv_uniform_exp_tail hε
    exact ⟨c, hc, ε ^ 2 / 12, by positivity, fun n hn ↦ hbd hm hX hInd hlaw n hn⟩

/-- Almost-sure uniform convergence `sup_{t ∈ [-1, 1]} |D_n'(t) - G_m'(t)| → 0`. -/
theorem empScoreDeriv_uniform_tendsto_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ sSup ((fun t ↦ |empScoreDeriv X n t ω - expectedScoreDeriv m t|) ''
        Icc (-1 : ℝ) 1))
      atTop (𝓝 0) := by
  filter_upwards [empScoreDeriv_uniform_eventually_le_ae hm hX hInd hlaw] with ω hω
  exact tendsto_sSup_abs_sub_of_uniform_eventually_le ⟨0, by norm_num, by norm_num⟩ hω

/-- Almost-sure uniform convergence `sup_{t ∈ [-r_{m,2}, r_{m,2}]} |D_n'(t) - G_m'(t)| → 0`. -/
theorem empScoreDeriv_uniform_tendsto_zero_rM2_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ sSup ((fun t ↦ |empScoreDeriv X n t ω - expectedScoreDeriv m t|) ''
        Icc (-rM2 m) (rM2 m)))
      atTop (𝓝 0) := by
  have hr_pos : 0 < rM2 m := rM2_pos hm
  have hr_lt : rM2 m < 1 := rM2_lt_one hm
  have hsub : Icc (-rM2 m) (rM2 m) ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (by linarith) hr_lt.le
  filter_upwards [empScoreDeriv_uniform_eventually_le_ae hm hX hInd hlaw] with ω hω
  refine tendsto_sSup_abs_sub_of_uniform_eventually_le ⟨0, by linarith, by linarith⟩ fun ε hε ↦ ?_
  filter_upwards [hω ε hε] with n hn t ht using hn t (hsub ht)

end ScoreDerivAzuma

/-! ### 5. Taylor and Variance Asymptotics Near Zero -/

section ScoreAsymptotics

/-- Positivity of `H_m(0) = (2m - 1) / (4m(m + 1))` for `m > 1 / 2`. -/
theorem scoreVariance_zero_pos {m : ℝ} (hm : 1 / 2 < m) : 0 < scoreVariance m 0 := by
  rw [scoreVariance_zero hm]
  have h1 : 0 < 2 * m - 1 := by linarith
  have h2 : 0 < 4 * m * (m + 1) := by positivity
  exact div_pos h1 h2

/-- Positivity of `asympVar m = (m + 1) / (m(2m - 1))` for `m > 1 / 2`. -/
theorem asympVar_pos {m : ℝ} (hm : 1 / 2 < m) : 0 < asympVar m := by
  rw [asympVar_apply]
  have h1 : 0 < m + 1 := by linarith
  have h2 : 0 < m * (2 * m - 1) := mul_pos (by linarith) (by linarith)
  exact div_pos h1 h2

/-- Explicit quadratic remainder bound for `G_m(ε)` around `0`. -/
theorem expectedScore_sub_linear_bound {m : ℝ} (hm : 1 / 2 < m) (ε : ℝ) :
    |expectedScore m ε - (-(2 * m - 1) / (2 * (m + 1)) * ε)| ≤ 3 * ε ^ 2 := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have hint_ker : ∀ t, Integrable (fun x ↦ scoreKernel x t) (pearsonVIIMeasure m 0 1) := fun t ↦
    Integrable.of_bound (continuous_scoreKernel_x t).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le x t)
  have hint_der : Integrable (fun x ↦ scoreKernelDeriv x 0) (pearsonVIIMeasure m 0 1) :=
    Integrable.of_bound (continuous_scoreKernelDeriv_x 0).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernelDeriv_le x 0)
  have hlin : -(2 * m - 1) / (2 * (m + 1)) * ε =
      expectedScore m 0 + ε * expectedScoreDeriv m 0 := by
    rw [expectedScore_zero hm, expectedScoreDeriv_zero hm]; ring
  have hint_diff : Integrable (fun x ↦ scoreKernel x ε - scoreKernel x 0)
      (pearsonVIIMeasure m 0 1) := (hint_ker ε).sub (hint_ker 0)
  rw [hlin, sub_add_eq_sub_sub, expectedScore_apply, expectedScore_apply,
    expectedScoreDeriv_apply, ← integral_const_mul, ← integral_sub (hint_ker ε) (hint_ker 0),
    ← integral_sub hint_diff (hint_der.const_mul ε)]
  have hbd := norm_integral_le_of_norm_le_const (μ := pearsonVIIMeasure m 0 1)
    (C := 3 * ε ^ 2) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact scoreKernel_taylor_bound x ε)
  rw [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hbd
  exact hbd

/-- Asymptotic expansion `G_m(ε) = -(2m - 1) / (2(m + 1)) * ε + O(ε^2)` as `ε → 0⁺`. -/
theorem expectedScore_asymptotic_zero {m : ℝ} (hm : 1 / 2 < m) :
    (fun ε ↦ expectedScore m ε - (-(2 * m - 1) / (2 * (m + 1)) * ε)) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ 2) :=
  Asymptotics.isBigO_of_le' (c := 3) _ fun ε ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    exact expectedScore_sub_linear_bound hm ε

/-- Global linear deviation bound `|H_m(ε) - (2m - 1) / (4m(m + 1))| ≤ (3 / 2) |ε|`. -/
theorem abs_scoreVariance_sub_le {m : ℝ} (hm : 1 / 2 < m) (ε : ℝ) :
    |scoreVariance m ε - (2 * m - 1) / (4 * m * (m + 1))| ≤ (3 / 2) * |ε| := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  have hint_sq : ∀ t, Integrable (fun x ↦ scoreKernel x t ^ 2) (pearsonVIIMeasure m 0 1) := fun t ↦
    Integrable.of_bound ((continuous_scoreKernel_x t).pow 2).aestronglyMeasurable (1 / 4)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := abs_scoreKernel_le x t
        nlinarith [sq_abs (scoreKernel x t), abs_nonneg (scoreKernel x t)])
  have hsq_diff : |(∫ x, scoreKernel x ε ^ 2 ∂pearsonVIIMeasure m 0 1) -
      (∫ x, scoreKernel x 0 ^ 2 ∂pearsonVIIMeasure m 0 1)| ≤ |ε| := by
    rw [← integral_sub (hint_sq ε) (hint_sq 0)]
    have hbd := norm_integral_le_of_norm_le_const (μ := pearsonVIIMeasure m 0 1)
      (f := fun x ↦ scoreKernel x ε ^ 2 - scoreKernel x 0 ^ 2) (C := |ε|)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, show scoreKernel x ε ^ 2 - scoreKernel x 0 ^ 2 =
          (scoreKernel x ε - scoreKernel x 0) * (scoreKernel x ε + scoreKernel x 0) by ring,
          abs_mul]
        have h1 : |scoreKernel x ε - scoreKernel x 0| ≤ |ε| := by
          simpa only [sub_zero] using abs_scoreKernel_sub_le x ε 0
        have h2 : |scoreKernel x ε + scoreKernel x 0| ≤ 1 := by
          calc |scoreKernel x ε + scoreKernel x 0|
              ≤ |scoreKernel x ε| + |scoreKernel x 0| := abs_add_le _ _
            _ ≤ 1 / 2 + 1 / 2 := add_le_add (abs_scoreKernel_le x ε) (abs_scoreKernel_le x 0)
            _ = 1 := by norm_num
        calc |scoreKernel x ε - scoreKernel x 0| * |scoreKernel x ε + scoreKernel x 0|
            ≤ |ε| * 1 := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
          _ = |ε| := mul_one _)
    rw [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hbd
    exact hbd
  have hG_bdd : |expectedScore m ε| ≤ 1 / 2 := by
    rw [expectedScore_apply]
    have hbd := norm_integral_le_of_norm_le_const (μ := pearsonVIIMeasure m 0 1) (C := 1 / 2)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le x ε)
    rw [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hbd
    exact hbd
  have hG_lip : |expectedScore m ε| ≤ |ε| := by
    have h := abs_expectedAvg_sub_le (μ := pearsonVIIMeasure m 0 1) (K := scoreKernel)
      (M := 1 / 2) (L := 1)
      (fun t ↦ (continuous_scoreKernel_x t).measurable) abs_scoreKernel_le
      (fun x t s ↦ by simpa only [one_mul] using abs_scoreKernel_sub_le x t s) ε 0
    rw [← expectedScore_apply, ← expectedScore_apply, expectedScore_zero hm, sub_zero,
      sub_zero, one_mul] at h
    exact h
  have hG_sq : |expectedScore m ε ^ 2| ≤ (1 / 2) * |ε| := by
    rw [abs_pow, sq]
    exact mul_le_mul hG_bdd hG_lip (abs_nonneg _) (by norm_num)
  rw [← scoreVariance_zero hm, scoreVariance_apply, scoreVariance_apply,
    expectedScore_zero hm, zero_pow two_ne_zero, sub_zero]
  have heq : (∫ x, scoreKernel x ε ^ 2 ∂pearsonVIIMeasure m 0 1) - expectedScore m ε ^ 2 -
      (∫ x, scoreKernel x 0 ^ 2 ∂pearsonVIIMeasure m 0 1) =
      ((∫ x, scoreKernel x ε ^ 2 ∂pearsonVIIMeasure m 0 1) -
        (∫ x, scoreKernel x 0 ^ 2 ∂pearsonVIIMeasure m 0 1)) - expectedScore m ε ^ 2 := by ring
  rw [heq]
  calc |((∫ x, scoreKernel x ε ^ 2 ∂pearsonVIIMeasure m 0 1) -
          (∫ x, scoreKernel x 0 ^ 2 ∂pearsonVIIMeasure m 0 1)) - expectedScore m ε ^ 2|
      ≤ |(∫ x, scoreKernel x ε ^ 2 ∂pearsonVIIMeasure m 0 1) -
          (∫ x, scoreKernel x 0 ^ 2 ∂pearsonVIIMeasure m 0 1)| + |expectedScore m ε ^ 2| :=
        abs_sub _ _
    _ ≤ |ε| + (1 / 2) * |ε| := add_le_add hsq_diff hG_sq
    _ = (3 / 2) * |ε| := by ring

/-- Explicit linear bound on `|H_m(ε) - (2m - 1) / (4m(m + 1))|` for `ε ∈ (0, 1)`. -/
theorem scoreVariance_sub_const_bound {m : ℝ} (hm : 1 / 2 < m) :
    ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) 1,
      |scoreVariance m ε - (2 * m - 1) / (4 * m * (m + 1))| ≤ C * ε :=
  ⟨3 / 2, by norm_num, fun ε hε ↦ by
    simpa only [abs_of_pos hε.1] using abs_scoreVariance_sub_le hm ε⟩

/-- Asymptotic expansion `H_m(ε) = (2m - 1) / (4m(m + 1)) + O(ε)` as `ε → 0⁺`. -/
theorem scoreVariance_asymptotic_zero {m : ℝ} (hm : 1 / 2 < m) :
    (fun ε ↦ scoreVariance m ε - (2 * m - 1) / (4 * m * (m + 1))) =O[𝓝[>] (0 : ℝ)] id :=
  Asymptotics.isBigO_of_le' (c := 3 / 2) _ fun ε ↦ by
    simpa only [Real.norm_eq_abs, id_eq] using abs_scoreVariance_sub_le hm ε

/-- Right-limit `G_m(ε) → 0` as `ε → 0⁺`. -/
theorem tendsto_expectedScore_zero {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto (expectedScore m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlin : Tendsto (fun ε : ℝ ↦ -(2 * m - 1) / (2 * (m + 1)) * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hid.const_mul (-(2 * m - 1) / (2 * (m + 1)))
  have hrem : Tendsto (fun ε : ℝ ↦ expectedScore m ε - (-(2 * m - 1) / (2 * (m + 1)) * ε))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun ε ↦ ?_)
      (by simpa only [zero_pow two_ne_zero, mul_zero] using (hid.pow 2).const_mul (3 : ℝ))
    rw [Real.norm_eq_abs]
    exact expectedScore_sub_linear_bound hm ε
  simpa only [sub_add_cancel, add_zero] using hrem.add hlin

/-- Right-limit `H_m(ε) → H_m(0)` as `ε → 0⁺`. -/
theorem tendsto_scoreVariance_zero {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto (scoreVariance m) (𝓝[>] (0 : ℝ)) (𝓝 (scoreVariance m 0)) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hrem : Tendsto (fun ε : ℝ ↦ scoreVariance m ε - scoreVariance m 0) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun ε ↦ ?_)
      (by simpa only [abs_zero, mul_zero] using hid.abs.const_mul (3 / 2 : ℝ))
    rw [Real.norm_eq_abs, scoreVariance_zero hm]
    exact abs_scoreVariance_sub_le hm ε
  simpa only [sub_add_cancel, zero_add] using hrem.add_const (scoreVariance m 0)

/-- Fisher-information ratio asymptotic as `ε → 0⁺`:
`(G_m(ε)^2 / H_m(ε)) * (1 + G_m(ε) / (2 H_m(ε))) / ε^2 → I_m`. -/
theorem score_ratio_asymptotic_zero {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto (fun ε ↦ (expectedScore m ε ^ 2 / scoreVariance m ε) *
        (1 + expectedScore m ε / (2 * scoreVariance m ε)) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (fisherInfo m)) := by
  let a : ℝ := -(2 * m - 1) / (2 * (m + 1))
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hG_div : Tendsto (fun ε : ℝ ↦ expectedScore m ε / ε) (𝓝[>] 0) (𝓝 a) := by
    have hrem : Tendsto (fun ε : ℝ ↦ expectedScore m ε / ε - a) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ε : ℝ ↦ 3 * ε) ?_
        (by simpa only [mul_zero] using hid.const_mul (3 : ℝ))
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.norm_eq_abs, show expectedScore m ε / ε - a =
        (expectedScore m ε - a * ε) / ε by field_simp [hε.ne'],
        abs_div, abs_of_pos hε, div_le_iff₀ hε]
      calc |expectedScore m ε - a * ε|
          ≤ 3 * ε ^ 2 := expectedScore_sub_linear_bound hm ε
        _ = 3 * ε * ε := by ring
    simpa only [sub_add_cancel, zero_add] using hrem.add_const a
  have hH_pos : 0 < scoreVariance m 0 := scoreVariance_zero_pos hm
  have hH := tendsto_scoreVariance_zero hm
  have hG := tendsto_expectedScore_zero hm
  have hterm1 : Tendsto (fun ε : ℝ ↦ (expectedScore m ε / ε) ^ 2 / scoreVariance m ε)
      (𝓝[>] 0) (𝓝 (a ^ 2 / scoreVariance m 0)) :=
    (hG_div.pow 2).div hH hH_pos.ne'
  have hterm2 : Tendsto (fun ε : ℝ ↦ 1 + expectedScore m ε / (2 * scoreVariance m ε))
      (𝓝[>] 0) (𝓝 (1 + 0 / (2 * scoreVariance m 0))) :=
    tendsto_const_nhds.add (hG.div (hH.const_mul 2) (by positivity))
  have hprod := hterm1.mul hterm2
  have hlim : a ^ 2 / scoreVariance m 0 * (1 + 0 / (2 * scoreVariance m 0)) = fisherInfo m := by
    simp only [a, scoreVariance_zero hm, fisherInfo_apply, zero_div, add_zero, mul_one]
    have hm0 : m ≠ 0 := by linarith
    have hm1 : m + 1 ≠ 0 := by linarith
    have h2m : 2 * m - 1 ≠ 0 := by linarith
    field_simp [hm0, hm1, h2m]; ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  field_simp [hε.ne']

/-- Local quadratic lower bound `(I_m / 4) * ε^2 ≤ (G_m(ε)^2 / H_m(ε)) * (1 + G_m(ε) / (2 H_m(ε)))`
on a right neighborhood `(0, ε₀)`. -/
theorem exists_score_ratio_ge {m : ℝ} (hm : 1 / 2 < m) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (fisherInfo m / 4) * ε ^ 2 ≤
        (expectedScore m ε ^ 2 / scoreVariance m ε) *
          (1 + expectedScore m ε / (2 * scoreVariance m ε)) := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      fisherInfo m / 4 <
        (expectedScore m ε ^ 2 / scoreVariance m ε) *
          (1 + expectedScore m ε / (2 * scoreVariance m ε)) / ε ^ 2 :=
    (score_ratio_asymptotic_zero hm).eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₀, hε₀, hball⟩ := hev
  refine ⟨ε₀, hε₀, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  have hlt := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt) hε_pos
  exact ((lt_div_iff₀ (sq_pos_of_pos hε_pos)).mp hlt).le

end ScoreAsymptotics

/-! ### 6. Central Limit Theorem and Slutsky Limit for the Rescaled Empirical Score -/

section ScoreCLT

/-- Central limit theorem for `√n D_n(0)`: converges in distribution to `N(0, H_m(0))`. -/
theorem empScore_zero_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * empScore X n 0 ω) atTop
      (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (scoreVariance m 0) (scoreVariance_zero_pos hm).le)) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  let v : ℝ≥0 := NNReal.mk (scoreVariance m 0) (scoreVariance_zero_pos hm).le
  let Z : ℕ → Ω → ℝ := fun i ω ↦ scoreKernel (X i ω) 0
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    (continuous_scoreKernel_x 0).measurable.comp (hX i)
  have hZ_memLp : MemLp (Z 0) 2 P :=
    MemLp.of_bound (hZ_meas 0).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le _ _)
  have hZ_ind : iIndepFun Z P :=
    hInd.comp (fun _ x ↦ scoreKernel x 0) (fun _ ↦ (continuous_scoreKernel_x 0).measurable)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp (continuous_scoreKernel_x 0).measurable
  have hZ_mean : P[Z 0] = 0 := by
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      (continuous_scoreKernel_x 0).aestronglyMeasurable
    rw [hlaw 0, ← expectedScore_apply, expectedScore_zero hm] at hmap
    exact hmap.symm
  have hZ_var : Var[Z 0; P] = scoreVariance m 0 := by
    rw [variance_eq_sub hZ_memLp, hZ_mean, zero_pow two_ne_zero, sub_zero]
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      ((continuous_scoreKernel_x 0).pow 2).aestronglyMeasurable
    rw [hlaw 0] at hmap
    rw [scoreVariance_apply, expectedScore_zero hm, zero_pow two_ne_zero, sub_zero]
    simpa [Z, Pi.pow_apply] using hmap.symm
  have hvar_nn : Var[Z 0; P].toNNReal = v := by
    apply NNReal.eq
    change (Var[Z 0; P].toNNReal : ℝ) = scoreVariance m 0
    rw [Real.coe_toNNReal _ (by rw [hZ_var]; exact (scoreVariance_zero_pos hm).le), hZ_var]
  have hlaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[Z 0; P].toNNReal) (gaussianReal 0 v) := by
    rw [hvar_nn]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := Z) (Y := (id : ℝ → ℝ)) hlaw_id hZ_memLp hZ_ind hZ_ident
  refine hclt.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [Z, hZ_mean, mul_zero, sub_zero, empScore_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ :=
      calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹
          = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by rw [hsq_sq]
        _ = (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hsq_pos.ne']
    rw [← mul_assoc, hsq]

private lemma measurable_empScore {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) (t : ℝ) : Measurable (empScore X n t) := by
  rw [empScore_def]
  exact measurable_empAvg (fun s ↦ (continuous_scoreKernel_x s).measurable) hX n t

/-- Central limit theorem with Slutsky shift for `√n D_n(y / √n)`:
converges in distribution to `N(-(2m - 1) / (2(m + 1)) * y, H_m(0))`. -/
theorem empScore_scaled_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (y : ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * empScore X n (y / Real.sqrt (n : ℝ)) ω) atTop
      (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal (-(2 * m - 1) / (2 * (m + 1)) * y)
        (NNReal.mk (scoreVariance m 0) (scoreVariance_zero_pos hm).le)) := by
  let v : ℝ≥0 := NNReal.mk (scoreVariance m 0) (scoreVariance_zero_pos hm).le
  let c : ℝ := -(2 * m - 1) / (2 * (m + 1)) * y
  let A : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (n : ℝ) * empScore X n 0 ω
  let B : ℕ → Ω → ℝ := fun n ω ↦
    Real.sqrt (n : ℝ) * empScore X n (y / Real.sqrt (n : ℝ)) ω - A n ω
  let W : ℕ → Ω → ℝ := fun i ω ↦ scoreKernelDeriv (X i ω) 0
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦
    (continuous_scoreKernelDeriv_x 0).measurable.comp (hX i)
  have hW_int : Integrable (W 0) P :=
    Integrable.of_bound (hW_meas 0).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernelDeriv_le _ _)
  have hW_iind : iIndepFun W P :=
    hInd.comp (fun _ x ↦ scoreKernelDeriv x 0)
      (fun _ ↦ (continuous_scoreKernelDeriv_x 0).measurable)
  have hW_ind : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) W) := fun _ _ hij ↦ hW_iind.indepFun hij
  have hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp (continuous_scoreKernelDeriv_x 0).measurable
  have hW_mean : P[W 0] = -((2 * m - 1) / (2 * (m + 1))) := by
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      (continuous_scoreKernelDeriv_x 0).aestronglyMeasurable
    rw [hlaw 0, ← expectedScoreDeriv_apply, expectedScoreDeriv_zero hm] at hmap
    exact hmap.symm
  have hSLLN := ProbabilityTheory.strong_law_ae_real W hW_int hW_ind hW_ident
  have hB_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B n ω) atTop (𝓝 c) := by
    filter_upwards [hSLLN] with ω hω
    have hterm1 : Tendsto (fun n : ℕ ↦ y * empScoreDeriv X n 0 ω) atTop (𝓝 c) := by
      have h1 := hω.const_mul y
      have hc_eq : y * P[W 0] = c := by rw [hW_mean]; simp only [c]; ring
      rw [hc_eq] at h1
      refine h1.congr fun n ↦ ?_
      simp only [W, empScoreDeriv_apply, div_eq_inv_mul]
    let R : ℕ → ℝ := fun n ↦
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (scoreKernel (X i ω) (y / Real.sqrt (n : ℝ)) - scoreKernel (X i ω) 0 -
          (y / Real.sqrt (n : ℝ)) * scoreKernelDeriv (X i ω) 0)
    have hterm2 : Tendsto R atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ 3 * y ^ 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
        simpa only [mul_zero] using h0.const_mul (3 * y ^ 2)
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ 3 * y ^ 2 * (Real.sqrt (n : ℝ))⁻¹) ?_ hinv
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
      rw [Real.norm_eq_abs]
      simp only [R, abs_mul, abs_of_pos (inv_pos.mpr hsq_pos)]
      calc (Real.sqrt (n : ℝ))⁻¹ * |∑ i ∈ Finset.range n,
              (scoreKernel (X i ω) (y / Real.sqrt (n : ℝ)) - scoreKernel (X i ω) 0 -
                (y / Real.sqrt (n : ℝ)) * scoreKernelDeriv (X i ω) 0)|
          ≤ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
              |scoreKernel (X i ω) (y / Real.sqrt (n : ℝ)) - scoreKernel (X i ω) 0 -
                (y / Real.sqrt (n : ℝ)) * scoreKernelDeriv (X i ω) 0| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hsq_pos.le)
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ∑ _i ∈ Finset.range n, 3 * (y / Real.sqrt (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦
                scoreKernel_taylor_bound (X i ω) (y / Real.sqrt (n : ℝ)))
              (inv_nonneg.mpr hsq_pos.le)
        _ = 3 * y ^ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, Real.sq_sqrt hn0.le]
            field_simp [hn0.ne', hsq_pos.ne']
    have hsum : Tendsto (fun n ↦ y * empScoreDeriv X n 0 ω + R n) atTop (𝓝 c) := by
      simpa only [add_zero] using hterm1.add hterm2
    refine hsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    have hsq_mul : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ :=
      calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹
          = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by rw [hsq_sq]
        _ = (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hsq_pos.ne']
    have h1 : (Real.sqrt (n : ℝ))⁻¹ * (y / Real.sqrt (n : ℝ)) = y * (n : ℝ)⁻¹ :=
      calc (Real.sqrt (n : ℝ))⁻¹ * (y / Real.sqrt (n : ℝ))
          = y * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by ring
        _ = y * (n : ℝ)⁻¹ := by rw [hsq_sq]
    simp only [B, A, R, empScore_apply, empScoreDeriv_apply]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_sub, mul_sub, ← mul_assoc (Real.sqrt (n : ℝ))⁻¹, h1,
      ← mul_assoc (Real.sqrt (n : ℝ)), ← mul_assoc (Real.sqrt (n : ℝ)), hsq_mul]
    ring
  have hB_meas : ∀ n, Measurable (B n) := fun n ↦
    (measurable_const.mul (measurable_empScore hX n (y / Real.sqrt (n : ℝ)))).sub
    (measurable_const.mul (measurable_empScore hX n 0))
  have hB_inMeas : TendstoInMeasure P B atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hB_meas n).aestronglyMeasurable) hB_ae
  have hslutsky := (empScore_zero_clt hm hX hInd hlaw).add_of_tendstoInMeasure_const
    hB_inMeas (fun n ↦ (hB_meas n).aemeasurable)
  have hmap_eq : (gaussianReal 0 v).map (fun x : ℝ ↦ id x + c) = (gaussianReal c v).map id := by
    simp only [id_eq, Measure.map_id, gaussianReal_map_add_const, zero_add]
  refine ⟨fun n ↦ ?_, aemeasurable_id, ?_⟩
  · exact (measurable_const.mul
      (measurable_empScore hX n (y / Real.sqrt (n : ℝ)))).aemeasurable
  · have htend := hslutsky.tendsto
    have hfun : ∀ n, A n + B n =
        fun ω ↦ Real.sqrt (n : ℝ) * empScore X n (y / Real.sqrt (n : ℝ)) ω :=
      fun n ↦ funext fun ω ↦ by simp only [Pi.add_apply, B, add_sub_cancel]
    have hlim_eq : (⟨(gaussianReal 0 v).map (fun x : ℝ ↦ id x + c), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(gaussianReal c v).map id, inferInstance⟩ :=
      Subtype.ext hmap_eq
    rw [hlim_eq] at htend
    refine htend.congr fun n ↦ Subtype.ext ?_
    change Measure.map (A n + B n) P =
      Measure.map (fun ω ↦ Real.sqrt (n : ℝ) * empScore X n (y / Real.sqrt (n : ℝ)) ω) P
    rw [hfun n]

/-- Convergence of the negative-score probability `P(D_n(y / √n) < 0)` to the `N(0, asympVar m)`
cumulative distribution function evaluated at `y`. -/
theorem tendsto_prob_empScore_scaled_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (y : ℝ) :
    Tendsto (fun n ↦ P.real {ω | empScore X n (y / Real.sqrt (n : ℝ)) ω < 0}) atTop
      (𝓝 ((gaussianReal 0 (NNReal.mk (asympVar m) (asympVar_pos hm).le)).real (Iic y))) := by
  let v : ℝ≥0 := NNReal.mk (scoreVariance m 0) (scoreVariance_zero_pos hm).le
  let a : ℝ := (2 * m - 1) / (2 * (m + 1))
  have ha_pos : 0 < a := div_pos (by linarith) (by linarith)
  have hv_ne : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    exact (scoreVariance_zero_pos hm).ne' hv0
  let μ_lim : Measure ℝ := gaussianReal (-(2 * m - 1) / (2 * (m + 1)) * y) v
  have : NullSingletonClass μ_lim := nullSingletonClass_gaussianReal hv_ne
  have hfront : ((⟨μ_lim.map id, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ)
      (frontier (Iio (0 : ℝ))) = 0 := by
    simp only [Measure.map_id, frontier_Iio, measure_singleton]
  have htend_enn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (empScore_scaled_clt hm hX hInd hlaw y).tendsto hfront
  have htend_real : Tendsto (fun (n : ℕ) ↦ P.real {ω | Real.sqrt (n : ℝ) *
      empScore X n (y / Real.sqrt (n : ℝ)) ω < 0}) atTop (𝓝 (μ_lim.real (Iio 0))) := by
    have hne : ((⟨μ_lim.map id, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (Iio 0) ≠ ⊤ :=
      by simpa only [Measure.map_id] using measure_ne_top μ_lim (Iio 0)
    have h1 := (ENNReal.tendsto_toReal hne).comp htend_enn
    refine (h1.congr fun n ↦ ?_).trans_eq ?_
    · simp only [Function.comp_apply, ProbabilityMeasure.coe_mk, Measure.real_def]
      have hmeas_mul : Measurable (fun ω ↦
          Real.sqrt (n : ℝ) * empScore X n (y / Real.sqrt (n : ℝ)) ω) :=
        measurable_const.mul (measurable_empScore hX n (y / Real.sqrt (n : ℝ)))
      rw [Measure.map_apply hmeas_mul measurableSet_Iio]
      rfl
    · congr 1
      simp only [Measure.map_id, Measure.real_def]
  have htend_emp : Tendsto (fun n ↦ P.real {ω | empScore X n (y / Real.sqrt (n : ℝ)) ω < 0}) atTop
      (𝓝 (μ_lim.real (Iio 0))) := by
    refine htend_real.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    congr 1; ext ω
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith
  have hcdf : μ_lim.real (Iio 0) =
      (gaussianReal 0 (NNReal.mk (asympVar m) (asympVar_pos hm).le)).real (Iic y) := by
    let w : ℝ≥0 := NNReal.mk (asympVar m) (asympVar_pos hm).le
    have hw_ne : w ≠ 0 := by
      intro h
      have hw0 : (w : ℝ) = 0 := congrArg NNReal.toReal h
      exact (asympVar_pos hm).ne' hw0
    have : NullSingletonClass (gaussianReal 0 w) := nullSingletonClass_gaussianReal hw_ne
    have hvar_eq : v / NNReal.mk (a ^ 2) (sq_nonneg a) = w := by
      apply NNReal.eq
      change scoreVariance m 0 / a ^ 2 = asympVar m
      simp only [a, scoreVariance_zero hm, asympVar_apply]
      have hm0 : m ≠ 0 := by linarith
      have hm1 : m + 1 ≠ 0 := by linarith
      have h2m : 2 * m - 1 ≠ 0 := by linarith
      field_simp [hm0, hm1, h2m]; ring
    have hmap : μ_lim.map (fun x : ℝ ↦ (x + a * y) / a) = gaussianReal 0 w := by
      have hcomp : (fun x : ℝ ↦ (x + a * y) / a) =
          (fun z : ℝ ↦ z / a) ∘ (fun x : ℝ ↦ x + a * y) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ z / a)
        (by fun_prop : Measurable fun x : ℝ ↦ x + a * y)]
      have hmean : -(2 * m - 1) / (2 * (m + 1)) * y + a * y = 0 := by simp only [a]; ring
      rw [gaussianReal_map_add_const, hmean, gaussianReal_map_div_const, zero_div, hvar_eq]
    have hpre : (fun x : ℝ ↦ (x + a * y) / a) ⁻¹' Iio y = Iio 0 := by
      ext x
      simp only [mem_preimage, mem_Iio, div_lt_iff₀ ha_pos]
      constructor <;> intro h <;> linarith
    have hmeas_Iio : μ_lim (Iio 0) = (gaussianReal 0 w) (Iio y) := by
      rw [← hmap, Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ (x + a * y) / a)
        measurableSet_Iio, hpre]
    have hIic : (gaussianReal 0 w) (Iic y) = (gaussianReal 0 w) (Iio y) := by
      rw [← Iio_union_right, measure_union (disjoint_singleton_right.mpr self_notMem_Iio)
        (measurableSet_singleton y), measure_singleton, add_zero]
    rw [Measure.real_def, Measure.real_def, hmeas_Iio, hIic]
  rwa [hcdf] at htend_emp

end ScoreCLT

end Papers.arxiv_2511_03535

end
