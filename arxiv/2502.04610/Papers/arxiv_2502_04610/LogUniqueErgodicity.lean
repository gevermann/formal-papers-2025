module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kwietniak, Jian Li, Habibeh
   Pourmand, "A note on logarithmic mean equicontinuity", arXiv:2502.04610,
   https://arxiv.org/abs/2502.04610, DOI: https://doi.org/10.1007/s10884-025-10457-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04610.LogEmpiricalLimitSets

import Mathlib.MeasureTheory.Measure.Prokhorov
import PaperLib.Dynamics.Birkhoff.BochnerErgodic

/-!
# Harmonic Ergodicity and Unique Ergodicity

Formalization of Section 2 (ergodic characterizations via harmonic averages and logarithmic
generic points, and seven-way unique ergodicity via logarithmic and Weyl logarithmic convergence)
of Dominik Kwietniak, Jian Li, and Habibeh Pourmand, *A note on logarithmic mean equicontinuity*
(`arXiv:2502.04610v2`), under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2502_04610`:

* `ergodic_harmonicBirkhoffAverage_tfae`,
  `ergodic_iff_forall_tendsto_integral_abs_harmonicBirkhoffAverage`,
  `mem_ergodicProbMeasures_harmonicBirkhoffAverage_tfae`: $\mu$-a.e. and $L^1(\mu)$ harmonic
  Birkhoff characterizations of ergodicity.
* `ergodic_iff_ae_logEmpiricalLimitSet_eq_singleton`: logarithmic-genericity characterization of
  ergodicity.
* `isUniquelyErgodic_logEmpiricalLimitSet_tfae`, `isUniquelyErgodic_harmonic_weyl_tfae`,
  `tendstoUniformly_harmonicBirkhoffAverage_integral`,
  `tendstoUniformly_weylHarmonicBirkhoffAverage_integral`: three-way and seven-way
  characterizations of unique ergodicity via logarithmic and Weyl logarithmic convergence.

## Source correspondence

* `Log-mean-equi20250825.tex`, Section 2 (`lines 394–517`):
  * `\label{prop:ergodic-log-mean}`: `ergodic_harmonicBirkhoffAverage_tfae`,
    `ergodic_iff_forall_tendsto_integral_abs_harmonicBirkhoffAverage`,
    `mem_ergodicProbMeasures_harmonicBirkhoffAverage_tfae`.
  * `\label{prop:ergodic-vlog}`: `ergodic_iff_ae_logEmpiricalLimitSet_eq_singleton`.
  * `\label{prop:uniqlue-ergodic-vlogt}`: `isUniquelyErgodic_logEmpiricalLimitSet_tfae`.
  * `\label{thm:unique-erg-log-mean}`: `isUniquelyErgodic_harmonic_weyl_tfae`,
    `tendstoUniformly_harmonicBirkhoffAverage_integral`,
    `tendstoUniformly_weylHarmonicBirkhoffAverage_integral`, and limit-identification lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2502_04610

open Dynamics Filter Function Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 5. Ergodicity via Harmonic Birkhoff Averages and Generic Points -/

section ErgodicLogMean

private lemma integrable_harmonicBirkhoffAverage {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : MeasureTheory.Measure X} (hμ : MeasureTheory.MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : MeasureTheory.Integrable g μ) (n : ℕ) :
    MeasureTheory.Integrable (fun x ↦ harmonicBirkhoffAverage T g n x) μ := by
  have heq : (fun x ↦ harmonicBirkhoffAverage T g n x) =
      (fun x ↦ (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * g (T^[k] x)) :=
    funext fun x ↦ harmonicBirkhoffAverage_eq_sum T g n x
  rw [heq]; exact (MeasureTheory.integrable_finsetSum _ fun k _ ↦
    ((hμ.iterate k).integrable_comp_of_integrable hg).const_mul _).const_mul _

private lemma l1_norm_harmonicBirkhoffAverage_le {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : MeasureTheory.Measure X} (hμ : MeasureTheory.MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : MeasureTheory.Integrable g μ) (n : ℕ) :
    ∫ x, |harmonicBirkhoffAverage T g n x| ∂μ ≤ ∫ x, |g x| ∂μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [harmonicBirkhoffAverage_zero, abs_zero, MeasureTheory.integral_zero]
    exact MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  · have h_abs_le : ∀ x, |harmonicBirkhoffAverage T g n x| ≤
        (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * |g (T^[k] x)| := fun x ↦ by
      rw [harmonicBirkhoffAverage_eq_sum, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (harmonic_cast_nonneg n))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (harmonic_cast_nonneg n))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hg_abs_k : ∀ k : ℕ,
        MeasureTheory.Integrable (fun x ↦ ((k + 1 : ℝ))⁻¹ * |g (T^[k] x)|) μ :=
      fun k ↦ ((hμ.iterate k).integrable_comp_of_integrable hg.abs).const_mul _
    calc ∫ x, |harmonicBirkhoffAverage T g n x| ∂μ
        ≤ ∫ x, (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * |g (T^[k] x)| ∂μ :=
          MeasureTheory.integral_mono (integrable_harmonicBirkhoffAverage hμ hg n).abs
            ((MeasureTheory.integrable_finsetSum _ fun k _ ↦ hg_abs_k k).const_mul _) h_abs_le
      _ = (harmonic n : ℝ)⁻¹ *
            ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * ∫ x, |g (T^[k] x)| ∂μ := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun k _ ↦ hg_abs_k k]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_const_mul _ _
      _ = (harmonic n : ℝ)⁻¹ *
            ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * ∫ x, |g x| ∂μ := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
          have hmp := hμ.iterate k
          exact (MeasureTheory.integral_map hmp.aemeasurable
            (hmp.map_eq.symm ▸ hg.abs.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq])
      _ = ∫ x, |g x| ∂μ := by
          rw [← Finset.sum_mul, ← mul_assoc, ← harmonic_cast_eq_sum_range,
            inv_mul_cancel₀ (harmonic_cast_ne_zero hn), one_mul]

private lemma integral_abs_harmonicBirkhoffAverage_sub_le {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : MeasureTheory.MeasurePreserving T μ μ)
    {f g : X → ℝ} (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ)
    (n : ℕ) :
    ∫ x, |harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ| ∂μ ≤
      2 * ∫ x, |f x - g x| ∂μ + ∫ x, |harmonicBirkhoffAverage T g n x - ∫ y, g y ∂μ| ∂μ := by
  let cf : ℝ := ∫ y, f y ∂μ; let cg : ℝ := ∫ y, g y ∂μ
  have h_fg : MeasureTheory.Integrable (fun x ↦ |harmonicBirkhoffAverage T (f - g) n x|) μ :=
    (integrable_harmonicBirkhoffAverage hμ (hf.sub hg) n).abs
  have h_g : MeasureTheory.Integrable (fun x ↦ |harmonicBirkhoffAverage T g n x - cg|) μ :=
    ((integrable_harmonicBirkhoffAverage hμ hg n).sub (MeasureTheory.integrable_const cg)).abs
  have h_f : MeasureTheory.Integrable (fun x ↦ |harmonicBirkhoffAverage T f n x - cf|) μ :=
    ((integrable_harmonicBirkhoffAverage hμ hf n).sub (MeasureTheory.integrable_const cf)).abs
  have h12 := MeasureTheory.Integrable.add h_fg h_g
  have hpt : ∀ x : X, |harmonicBirkhoffAverage T f n x - cf| ≤
      (|harmonicBirkhoffAverage T (f - g) n x| +
        |harmonicBirkhoffAverage T g n x - cg|) + |cf - cg| := fun x ↦ by
    have hsub : harmonicBirkhoffAverage T f n x - cf =
        (harmonicBirkhoffAverage T (f - g) n x +
          (harmonicBirkhoffAverage T g n x - cg)) - (cf - cg) := by
      rw [harmonicBirkhoffAverage_sub]; ring
    rw [hsub]
    linarith [abs_sub (harmonicBirkhoffAverage T (f - g) n x +
      (harmonicBirkhoffAverage T g n x - cg)) (cf - cg),
      abs_add_le (harmonicBirkhoffAverage T (f - g) n x) (harmonicBirkhoffAverage T g n x - cg)]
  have hcon : ∫ x, |harmonicBirkhoffAverage T (f - g) n x| ∂μ ≤ ∫ x, |f x - g x| ∂μ :=
    l1_norm_harmonicBirkhoffAverage_le hμ (hf.sub hg) n
  have hint_diff : |cf - cg| ≤ ∫ x, |f x - g x| ∂μ := by
    dsimp only [cf, cg]; rw [← MeasureTheory.integral_sub hf hg]
    exact MeasureTheory.abs_integral_le_integral_abs
  have hmono := MeasureTheory.integral_mono h_f
    (MeasureTheory.Integrable.add h12 (MeasureTheory.integrable_const |cf - cg|)) hpt
  have hadd1 := MeasureTheory.integral_add h12 (MeasureTheory.integrable_const |cf - cg|)
  have hadd2 := MeasureTheory.integral_add h_fg h_g
  have hconst : ∫ _ : X, |cf - cg| ∂μ = |cf - cg| := by simp
  dsimp only [Pi.add_apply] at hmono hadd1 hadd2; linarith

private lemma tendsto_integral_abs_harmonicBirkhoffAverage_sub_of_bounded {X : Type*}
    [MeasurableSpace X] {T : X → X} {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : MeasureTheory.MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : MeasureTheory.Integrable g μ) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    (h_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ harmonicBirkhoffAverage T g n x) atTop (𝓝 (∫ y, g y ∂μ))) :
    Tendsto (fun n ↦ ∫ x, |harmonicBirkhoffAverage T g n x - ∫ y, g y ∂μ| ∂μ) atTop (𝓝 0) := by
  let cg : ℝ := ∫ y, g y ∂μ
  have hmeas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable
      (fun x ↦ |harmonicBirkhoffAverage T g n x - cg|) μ := fun n ↦
    ((integrable_harmonicBirkhoffAverage hμ hg n).sub
      (MeasureTheory.integrable_const cg)).abs.aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖|harmonicBirkhoffAverage T g n x - cg|‖ ≤ 2 * M :=
    fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_harmonicBirkhoffAverage_le T hM n x
      have h2 : |cg| ≤ M := MeasureTheory.abs_integral_le_integral_abs.trans
        ((MeasureTheory.integral_mono hg.abs (MeasureTheory.integrable_const M) hM).trans_eq
          (by simp))
      exact (abs_sub _ _).trans (by linarith)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ |harmonicBirkhoffAverage T g n x - cg|) atTop (𝓝 0) := by
    filter_upwards [h_ae] with x (hx : Tendsto _ atTop (𝓝 cg))
    simpa only [sub_self, abs_zero] using
      (hx.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ cg) atTop (𝓝 cg))).abs
  simpa only [MeasureTheory.integral_zero] using
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M) hmeas
      (MeasureTheory.integrable_const _) hbound hlim

private lemma tendsto_integral_abs_harmonicBirkhoffAverage_sub_of_approx {X : Type*}
    [MeasurableSpace X] {T : X → X} {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : MeasureTheory.MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : MeasureTheory.Integrable f μ)
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ g : X → ℝ, MeasureTheory.Integrable g μ ∧
      (∫ x, |f x - g x| ∂μ ≤ δ) ∧
      Tendsto (fun n ↦ ∫ x, |harmonicBirkhoffAverage T g n x - ∫ y, g y ∂μ| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨g, hg_int, hg_l1, hg_conv⟩ := happrox (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_conv (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgn_lt : ∫ x, |harmonicBirkhoffAverage T g n x - ∫ y, g y ∂μ| ∂μ < ε / 3 := by
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)] using hN n hn
  simpa only [Real.dist_eq, sub_zero,
    abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)] using
    (integral_abs_harmonicBirkhoffAverage_sub_le hμ hf hg_int n).trans_lt (by linarith)

private lemma tendsto_integral_abs_harmonicBirkhoffAverage_sub_of_ae_tendsto {X : Type*}
    [MeasurableSpace X] {T : X → X} {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : MeasureTheory.MeasurePreserving T μ μ)
    (h_ae_all : ∀ g : X → ℝ, MeasureTheory.Integrable g μ →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ harmonicBirkhoffAverage T g n x) atTop (𝓝 (∫ y, g y ∂μ)))
    {f : X → ℝ} (hf : MeasureTheory.Integrable f μ) :
    Tendsto (fun n ↦ ∫ x, |harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  refine tendsto_integral_abs_harmonicBirkhoffAverage_sub_of_approx hμ hf fun δ hδ ↦ ?_
  let g_seq : ℕ → X → ℝ := fun K x ↦ max (-(K : ℝ)) (min (K : ℝ) (f x))
  have hg_int : ∀ K : ℕ, MeasureTheory.Integrable (g_seq K) μ := fun K ↦
    (MeasureTheory.integrable_const (-(K : ℝ))).sup
      ((MeasureTheory.integrable_const (K : ℝ)).inf hf)
  have hg_bound : ∀ (K : ℕ) (x : X), |g_seq K x| ≤ (K : ℝ) := fun K x ↦ by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg_sub_bound : ∀ (K : ℕ) (x : X), ‖|f x - g_seq K x|‖ ≤ |f x| := fun K x ↦ by
    rw [Real.norm_eq_abs, abs_abs]; have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rcases le_or_gt (f x) (K : ℝ) with hle | hgt
    · rcases le_or_gt (-(K : ℝ)) (f x) with hge | hlt
      · have heq : g_seq K x = f x := by dsimp only [g_seq]; rw [min_eq_right hle, max_eq_right hge]
        rw [heq, sub_self, abs_zero]; exact abs_nonneg _
      · have heq : g_seq K x = -(K : ℝ) := by
          dsimp only [g_seq]; rw [min_eq_right hle, max_eq_left hlt.le]
        rw [heq, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have heq : g_seq K x = (K : ℝ) := by
        dsimp only [g_seq]; rw [min_eq_left hgt.le, max_eq_right (by linarith)]
      rw [heq, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hg_tend_pt : ∀ x : X, Tendsto (fun K : ℕ ↦ |f x - g_seq K x|) atTop (𝓝 0) := fun x ↦ by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt |f x|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₀, fun K hK ↦ ?_⟩)
    have hle := hK₀.le.trans (Nat.cast_le.mpr hK)
    have heq : g_seq K x = f x := by
      dsimp only [g_seq]; rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
    change 0 = |f x - g_seq K x|; rw [heq, sub_self, abs_zero]
  have hg_l1_tend : Tendsto (fun K : ℕ ↦ ∫ x, |f x - g_seq K x| ∂μ) atTop (𝓝 0) := by
    simpa only [MeasureTheory.integral_zero] using
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := fun K x ↦ |f x - g_seq K x|) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ |f x|)
        (fun K ↦ (MeasureTheory.Integrable.sub hf (hg_int K)).abs.aestronglyMeasurable) hf.abs
        (fun K ↦ Eventually.of_forall (hg_sub_bound K)) (Eventually.of_forall hg_tend_pt)
  obtain ⟨K, hK_lt⟩ := (hg_l1_tend.eventually (gt_mem_nhds hδ)).exists
  exact ⟨g_seq K, hg_int K, hK_lt.le,
    tendsto_integral_abs_harmonicBirkhoffAverage_sub_of_bounded hμ (hg_int K)
      (hg_bound K) (h_ae_all (g_seq K) (hg_int K))⟩

private lemma ergodic_of_tendsto_integral_abs_harmonicBirkhoffAverage {X : Type*}
    [MeasurableSpace X] {T : X → X} {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : MeasureTheory.MeasurePreserving T μ μ)
    (h_l1 : ∀ f : X → ℝ, MeasureTheory.Integrable f μ →
      Tendsto (fun n ↦ ∫ x, |harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0)) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hμ fun B hB hpre ↦ ?_
  let f : X → ℝ := B.indicator 1
  have hf_int : MeasureTheory.Integrable f μ :=
    (MeasureTheory.integrable_const (1 : ℝ)).indicator hB
  have hf_comp : f ∘ T = f := by
    ext x; have hmem : T x ∈ B ↔ x ∈ B := by change x ∈ T ⁻¹' B ↔ x ∈ B; rw [hpre]
    by_cases hx : x ∈ B <;> simp [f, hx, mt hmem.mp, hmem.mpr]
  have hconst_l1 : Tendsto (fun _ : ℕ ↦ ∫ x, |f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
    refine (h_l1 f hf_int).congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change |harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ| = |f x - ∫ y, f y ∂μ|
    rw [harmonicBirkhoffAverage_of_comp_eq hf_comp hn1 x]
  have hzero : ∫ x, |f x - ∫ y, f y ∂μ| ∂μ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_l1
  let p : ℝ := μ.real B
  have hp_eq : ∫ y, f y ∂μ = p := by simp [f, p, MeasureTheory.integral_indicator_one hB]
  have hp0 : 0 ≤ p := MeasureTheory.measureReal_nonneg; have hp1 : p ≤ 1 := by simp [p]
  have hsplit : ∫ x, |f x - p| ∂μ = 2 * p * (1 - p) := by
    have hint_sub : MeasureTheory.Integrable (fun x ↦ |f x - p|) μ :=
      MeasureTheory.Integrable.abs (hf_int.sub (MeasureTheory.integrable_const p))
    rw [← MeasureTheory.integral_add_compl hB hint_sub,
      MeasureTheory.setIntegral_congr_fun hB (show Set.EqOn (fun x ↦ |f x - p|)
        (fun _ ↦ 1 - p) B from fun x hx ↦ by simp [f, hx, abs_of_nonneg (sub_nonneg.mpr hp1)]),
      MeasureTheory.setIntegral_congr_fun hB.compl (show Set.EqOn (fun x ↦ |f x - p|)
        (fun _ ↦ p) Bᶜ from fun x hx ↦ by
        have hx' : x ∉ B := hx; simp [f, hx', abs_of_nonneg hp0]),
      MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul,
      show μ.real Bᶜ = 1 - p by rw [MeasureTheory.measureReal_compl hB]; simp [p]]
    change p * (1 - p) + (1 - p) * p = 2 * p * (1 - p); ring
  rw [hp_eq, hsplit] at hzero; rw [eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp (by linarith : 2 * p * (1 - p) = 0) with hp_z | h1p_z
  · exact Or.inl (MeasureTheory.ae_eq_empty.mpr
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top μ B)).mp (by linarith)))
  · exact Or.inr (MeasureTheory.ae_eq_univ.mpr
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top μ Bᶜ)).mp
        (by rw [MeasureTheory.measureReal_compl hB]; simp; linarith)))

private lemma tendsto_eLpNorm_one_iff_tendsto_integral_abs {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    (hμ : MeasureTheory.MeasurePreserving T μ μ) {f : X → ℝ} (hf : MeasureTheory.Integrable f μ) :
    Tendsto (fun n ↦
        MeasureTheory.eLpNorm (fun x ↦ harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ) 1 μ)
        atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ∫ x, |harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  let cf : ℝ := ∫ y, f y ∂μ
  have heq : ∀ n : ℕ,
      MeasureTheory.eLpNorm (fun x ↦ harmonicBirkhoffAverage T f n x - cf) 1 μ =
        ENNReal.ofReal (∫ x, |harmonicBirkhoffAverage T f n x - cf| ∂μ) := fun n ↦ by
    have hint : MeasureTheory.Integrable (fun x ↦ harmonicBirkhoffAverage T f n x - cf) μ :=
      (integrable_harmonicBirkhoffAverage hμ hf n).sub (MeasureTheory.integrable_const cf)
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hint]; simp only [Real.norm_eq_abs]
  simp_rw [show ∫ y, f y ∂μ = cf from rfl, heq]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h⟩
  have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hto
  exact hto.congr fun n ↦ ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)

/-- Equivalence between ergodicity of a `T`-invariant probability measure `μ`, $\mu$-a.e.
convergence of `harmonicBirkhoffAverage T f n x` to `∫ f ∂μ`, and $L^1(\mu)$ convergence of
`harmonicBirkhoffAverage T f n` to `∫ f ∂μ` for all `f ∈ L¹(μ)`. -/
theorem ergodic_harmonicBirkhoffAverage_tfae {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : MeasureTheory.MeasurePreserving T μ μ) :
    List.TFAE
      [Ergodic T μ,
        ∀ f : X → ℝ, MeasureTheory.Integrable f μ →
          ∀ᵐ x ∂μ, Tendsto (fun n ↦ harmonicBirkhoffAverage T f n x) atTop (𝓝 (∫ y, f y ∂μ)),
        ∀ f : X → ℝ, MeasureTheory.Integrable f μ →
          Tendsto (fun n ↦
            MeasureTheory.eLpNorm (fun x ↦ harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ) 1 μ)
            atTop (𝓝 0)] := by
  tfae_have 1 → 2 := fun herg _ hf ↦ (herg.ae_tendsto_bochner_birkhoffAverage_integral hf).mono
    fun _ hx ↦ tendsto_harmonicBirkhoffAverage_of_tendsto_birkhoffAverage hx
  tfae_have 2 → 3 := fun h_ae f hf ↦ (tendsto_eLpNorm_one_iff_tendsto_integral_abs hμ hf).mpr
    (tendsto_integral_abs_harmonicBirkhoffAverage_sub_of_ae_tendsto hμ h_ae hf)
  tfae_have 3 → 1 := fun h_l1 ↦ ergodic_of_tendsto_integral_abs_harmonicBirkhoffAverage hμ
    fun f hf ↦ (tendsto_eLpNorm_one_iff_tendsto_integral_abs hμ hf).mp (h_l1 f hf)
  tfae_finish

/-- $L^1$-integral norm convergence form of `ergodic_harmonicBirkhoffAverage_tfae`. -/
theorem ergodic_iff_forall_tendsto_integral_abs_harmonicBirkhoffAverage {X : Type*}
    [MeasurableSpace X] {T : X → X} {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : MeasureTheory.MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ∀ f : X → ℝ, MeasureTheory.Integrable f μ →
        Tendsto (fun n ↦ ∫ x, |harmonicBirkhoffAverage T f n x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) :=
  ((ergodic_harmonicBirkhoffAverage_tfae hμ).out 1 3).trans
    (forall₂_congr fun _ hf ↦ tendsto_eLpNorm_one_iff_tendsto_integral_abs hμ hf)

/-- Probability-measure specialization of `ergodic_harmonicBirkhoffAverage_tfae` for
`μ ∈ invariantProbMeasures T`. -/
theorem mem_ergodicProbMeasures_harmonicBirkhoffAverage_tfae {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : MeasureTheory.ProbabilityMeasure X} (hμ : μ ∈ invariantProbMeasures T) :
    List.TFAE
      [μ ∈ ergodicProbMeasures T,
        ∀ f : X → ℝ, MeasureTheory.Integrable f (μ : MeasureTheory.Measure X) →
          ∀ᵐ x ∂(μ : MeasureTheory.Measure X),
            Tendsto (fun n ↦ harmonicBirkhoffAverage T f n x) atTop
              (𝓝 (∫ y, f y ∂(μ : MeasureTheory.Measure X))),
        ∀ f : X → ℝ, MeasureTheory.Integrable f (μ : MeasureTheory.Measure X) →
          Tendsto (fun n ↦
            MeasureTheory.eLpNorm
              (fun x ↦ harmonicBirkhoffAverage T f n x - ∫ y, f y ∂(μ : MeasureTheory.Measure X))
              1 (μ : MeasureTheory.Measure X))
            atTop (𝓝 0)] :=
  ergodic_harmonicBirkhoffAverage_tfae (mem_invariantProbMeasures_iff.mp hμ)

end ErgodicLogMean

/-! ### 6. Ergodicity via `V_T^{\log}(x) = {μ}` and Unique Ergodicity Characterizations -/

section ErgodicAndUniqueErgodicLog

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Characterization of ergodicity via logarithmic generic points: for
`μ ∈ invariantProbMeasures T`, `μ ∈ ergodicProbMeasures T` if and only if
`logEmpiricalLimitSet T x = {μ}` for `μ`-a.e. `x`. -/
theorem ergodic_iff_ae_logEmpiricalLimitSet_eq_singleton {T : X → X}
    {μ : MeasureTheory.ProbabilityMeasure X} (hμ : μ ∈ invariantProbMeasures T) :
    μ ∈ ergodicProbMeasures T ↔
      ∀ᵐ x ∂(μ : MeasureTheory.Measure X), logEmpiricalLimitSet T x = {μ} := by
  have hmp := mem_invariantProbMeasures_iff.mp hμ
  constructor
  · intro herg
    filter_upwards [ae_empiricalLimitSet_eq_singleton_of_mem_ergodicProbMeasures herg] with x hx
    exact logEmpiricalLimitSet_eq_singleton_of_empiricalLimitSet_eq_singleton T x hx
  · intro hae
    rw [mem_ergodicProbMeasures_iff,
      ergodic_iff_forall_tendsto_integral_abs_harmonicBirkhoffAverage hmp]
    refine fun f hf ↦ tendsto_integral_abs_harmonicBirkhoffAverage_sub_of_approx hmp hf
      fun δ hδ ↦ ?_
    obtain ⟨g, hg_sub, hg_int⟩ := hf.exists_boundedContinuous_integral_sub_le hδ
    refine ⟨g, hg_int, by simpa only [Real.norm_eq_abs] using hg_sub, ?_⟩
    refine tendsto_integral_abs_harmonicBirkhoffAverage_sub_of_bounded hmp hg_int
      (fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x) ?_
    filter_upwards [hae] with x hx
    have hlim_prob := isLogGenericPoint_iff_tendsto.mp (isLogGenericPoint_iff.mpr hx)
    exact ((MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim_prob)
      g).congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ integral_logEmpiricalProbMeasure T x hn1 g⟩)

/-- Three-way characterization of unique ergodicity via singleton logarithmic empirical limit sets
$V_T^{\log}(x)$ and $\widetilde{V}_T^{\log}(x)$ for continuous `T`:
1. `T` is uniquely ergodic;
2. `∃ μ ∈ invariantProbMeasures T, ∀ x, logEmpiricalLimitSet T x = {μ}`;
3. `∃ μ ∈ invariantProbMeasures T, ∀ x, weylLogEmpiricalLimitSet T x = {μ}`. -/
theorem isUniquelyErgodic_logEmpiricalLimitSet_tfae {T : X → X} (hT : Continuous T) :
    List.TFAE
      [MeasureTheory.IsUniquelyErgodic T,
        ∃ μ ∈ invariantProbMeasures T, ∀ x : X, logEmpiricalLimitSet T x = {μ},
        ∃ μ ∈ invariantProbMeasures T, ∀ x : X, weylLogEmpiricalLimitSet T x = {μ}] := by
  tfae_have 1 → 3 := fun hue ↦ by
    obtain ⟨μ, hμ⟩ := isUniquelyErgodic_iff_exists_invariantProbMeasures_eq_singleton.mp hue
    refine ⟨μ, hμ.symm ▸ Set.mem_singleton μ, fun x ↦ ?_⟩
    have hsub := hμ ▸ weylLogEmpiricalLimitSet_subset_invariantProbMeasures hT x
    obtain ⟨ν, hν⟩ := weylLogEmpiricalLimitSet_nonempty T x
    exact Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hsub hν) ▸ hν))
  tfae_have 3 → 2 := by
    rintro ⟨μ, hμ, hweyl⟩
    refine ⟨μ, hμ, fun x ↦ ?_⟩
    have hsub := hweyl x ▸ logEmpiricalLimitSet_subset_weylLogEmpiricalLimitSet T x
    obtain ⟨ν, hν⟩ := logEmpiricalLimitSet_nonempty T x
    exact Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hsub hν) ▸ hν))
  tfae_have 2 → 1 := by
    rintro ⟨μ, -, hlog⟩
    have : Nonempty X := μ.nonempty; obtain ⟨ν₀, hν₀⟩ := ergodicProbMeasures_nonempty hT
    rw [isUniquelyErgodic_iff_exists_ergodicProbMeasures_eq_singleton hT]
    have hall : ∀ ν ∈ ergodicProbMeasures T, ν = μ := fun ν hν ↦ by
      obtain ⟨x, hx⟩ := ((ergodic_iff_ae_logEmpiricalLimitSet_eq_singleton
        (ergodicProbMeasures_subset_invariantProbMeasures T hν)).mp hν).exists
      exact Set.singleton_eq_singleton_iff.mp (hx.symm.trans (hlog x))
    exact ⟨μ, Set.ext fun ν ↦ ⟨fun hν ↦ Set.mem_singleton_iff.mpr (hall ν hν),
      fun hν ↦ Set.mem_singleton_iff.mp hν ▸ hall ν₀ hν₀ ▸ hν₀⟩⟩
  tfae_finish

/-- Uniform harmonic Birkhoff convergence for uniquely ergodic continuous maps on `X`. -/
theorem tendstoUniformly_harmonicBirkhoffAverage_integral {T : X → X} (hT : Continuous T)
    (hue : MeasureTheory.IsUniquelyErgodic T) (f : C(X, ℝ)) :
    TendstoUniformly (fun n x ↦ harmonicBirkhoffAverage T f n x)
      (fun _ ↦ ∫ y, f y ∂hue.uniqueErgodicMeasure) atTop := by
  let μ : MeasureTheory.ProbabilityMeasure X :=
    ⟨hue.uniqueErgodicMeasure, hue.isProbabilityMeasure_uniqueErgodicMeasure⟩
  by_contra hnot; rw [Metric.tendstoUniformly_iff] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ p : ℕ × X, N ≤ p.1 ∧
      ε ≤ dist (∫ y, f y ∂(μ : MeasureTheory.Measure X))
        (harmonicBirkhoffAverage T f p.1 p.2) := fun N ↦
    let ⟨n, hnN, x, hx⟩ := Filter.frequently_atTop.mp hfreq N; ⟨(n, x), hnN, hx⟩
  choose step hstep_le hstep_dist using hex
  let pseq : ℕ → ℕ × X := fun i ↦ Nat.rec (step 1) (fun _ prev ↦ step (prev.1 + 1)) i
  have hseq_mono : StrictMono (fun i ↦ (pseq i).1) := strictMono_nat_of_lt_succ fun i ↦
    Nat.lt_of_succ_le (hstep_le ((pseq i).1 + 1))
  have hseq_pos : ∀ i : ℕ, 1 ≤ (pseq i).1 := fun i ↦
    le_trans (hstep_le 1) (hseq_mono.monotone (Nat.zero_le i))
  have hseq_dist : ∀ i : ℕ,
      ε ≤ |∫ y, f y ∂(μ : MeasureTheory.Measure X) -
        ∫ y, f y ∂(logEmpiricalProbMeasure T (pseq i).2 (pseq i).1 : MeasureTheory.Measure X)| := by
    intro i; rw [integral_logEmpiricalProbMeasure T (pseq i).2 (hseq_pos i) f]
    have hd : ε ≤ dist (∫ y, f y ∂(μ : MeasureTheory.Measure X))
        (harmonicBirkhoffAverage T f (pseq i).1 (pseq i).2) := by
      cases i with | zero => exact hstep_dist 1 | succ j => exact hstep_dist ((pseq j).1 + 1)
    rwa [Real.dist_eq] at hd
  obtain ⟨ν, φ, hφ_mono, hφ_lim⟩ :=
    CompactSpace.tendsto_subseq (fun i ↦ logEmpiricalProbMeasure T (pseq i).2 (pseq i).1)
  have hν_eq : ν = μ := MeasureTheory.ProbabilityMeasure.toMeasure_injective
    (hue.eq_uniqueErgodicMeasure (mem_invariantProbMeasures_iff.mp
      (mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure hT
        (hseq_mono.comp hφ_mono) hφ_lim)) ν.prop)
  have hlim_int : Tendsto (fun i ↦ ∫ y, f y ∂(logEmpiricalProbMeasure T (pseq (φ i)).2
      (pseq (φ i)).1 : MeasureTheory.Measure X))
      atTop (𝓝 (∫ y, f y ∂(μ : MeasureTheory.Measure X))) := by
    rw [← hν_eq]
    exact (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim)
      (BoundedContinuousFunction.mkOfCompact f)
  obtain ⟨i, hi⟩ := (hlim_int.eventually (Metric.ball_mem_nhds _ hε)).exists
  change dist _ _ < ε at hi; rw [Real.dist_eq, abs_sub_comm] at hi
  exact (not_le_of_gt hi) (hseq_dist (φ i))

/-- Uniform Weyl harmonic Birkhoff convergence for uniquely ergodic continuous maps on `X`. -/
theorem tendstoUniformly_weylHarmonicBirkhoffAverage_integral {T : X → X} (hT : Continuous T)
    (hue : MeasureTheory.IsUniquelyErgodic T) (f : C(X, ℝ)) :
    TendstoUniformly (fun (p : ℕ × ℕ) x ↦ weylHarmonicBirkhoffAverage T f p.1 p.2 x)
      (fun _ ↦ ∫ y, f y ∂hue.uniqueErgodicMeasure) weylFilter :=
  tendstoUniformly_weylHarmonicBirkhoffAverage_of_harmonicBirkhoffAverage T f
    (tendstoUniformly_harmonicBirkhoffAverage_integral hT hue f)

/-- Limit identification for pointwise harmonic Birkhoff convergence under unique ergodicity. -/
theorem eq_integral_uniqueErgodicMeasure_of_tendsto_harmonicBirkhoffAverage {T : X → X}
    (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) {f : C(X, ℝ)} {c : ℝ}
    (hc : ∀ x : X, Tendsto (fun n ↦ harmonicBirkhoffAverage T f n x) atTop (𝓝 c)) :
    c = ∫ y, f y ∂hue.uniqueErgodicMeasure :=
  let ⟨x₀⟩ := hue.nonempty
  tendsto_nhds_unique (hc x₀)
    ((tendstoUniformly_harmonicBirkhoffAverage_integral hT hue f).tendsto_at x₀)

/-- Limit identification for uniform harmonic Birkhoff convergence under unique ergodicity. -/
theorem eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_harmonicBirkhoffAverage {T : X → X}
    (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) {f : C(X, ℝ)} {c : ℝ}
    (hc : TendstoUniformly (fun n x ↦ harmonicBirkhoffAverage T f n x) (fun _ ↦ c) atTop) :
    c = ∫ y, f y ∂hue.uniqueErgodicMeasure :=
  eq_integral_uniqueErgodicMeasure_of_tendsto_harmonicBirkhoffAverage hT hue fun x ↦ hc.tendsto_at x

/-- Limit identification for pointwise Weyl harmonic Birkhoff convergence under unique ergodicity.
-/
theorem eq_integral_uniqueErgodicMeasure_of_tendsto_weylHarmonicBirkhoffAverage {T : X → X}
    (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) {f : C(X, ℝ)} {c : ℝ}
    (hc : ∀ x : X,
      Tendsto (fun p : ℕ × ℕ ↦ weylHarmonicBirkhoffAverage T f p.1 p.2 x) weylFilter (𝓝 c)) :
    c = ∫ y, f y ∂hue.uniqueErgodicMeasure :=
  eq_integral_uniqueErgodicMeasure_of_tendsto_harmonicBirkhoffAverage hT hue fun x ↦ by
    simpa only [Function.comp_def, weylHarmonicBirkhoffAverage_zero_left] using
      (hc x).comp tendsto_zero_left_weylFilter

/-- Limit identification for uniform Weyl harmonic Birkhoff convergence under unique ergodicity. -/
theorem eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_weylHarmonicBirkhoffAverage
    {T : X → X} (hT : Continuous T) (hue : MeasureTheory.IsUniquelyErgodic T) {f : C(X, ℝ)}
    {c : ℝ}
    (hc : TendstoUniformly (fun (p : ℕ × ℕ) x ↦ weylHarmonicBirkhoffAverage T f p.1 p.2 x)
      (fun _ ↦ c) weylFilter) :
    c = ∫ y, f y ∂hue.uniqueErgodicMeasure :=
  eq_integral_uniqueErgodicMeasure_of_tendsto_weylHarmonicBirkhoffAverage hT hue fun x ↦
    hc.tendsto_at x

/-- **Seven-way characterization of unique ergodicity via harmonic and Weyl harmonic averages**:
for a continuous self-map `T : X → X` on a nonempty compact metric Borel space `X`, the following
seven assertions are equivalent:
1. `T` is uniquely ergodic;
2. `∃ μ ∈ invariantProbMeasures T, ∀ f x, weylHarmonicBirkhoffAverage T f p.1 p.2 x → ∫ f ∂μ`;
3. `∃ μ ∈ invariantProbMeasures T, ∀ f x, harmonicBirkhoffAverage T f n x → ∫ f ∂μ`;
4. `∀ f : C(X, ℝ)`, `harmonicBirkhoffAverage T f n` converges pointwise to a constant;
5. `∀ f : C(X, ℝ)`, `weylHarmonicBirkhoffAverage T f p.1 p.2` converges pointwise along
   `weylFilter` to a constant;
6. `∀ f : C(X, ℝ)`, `harmonicBirkhoffAverage T f n` converges uniformly to a constant;
7. `∀ f : C(X, ℝ)`, `weylHarmonicBirkhoffAverage T f p.1 p.2` converges uniformly along
   `weylFilter` to a constant. -/
theorem isUniquelyErgodic_harmonic_weyl_tfae [Nonempty X] {T : X → X} (hT : Continuous T) :
    List.TFAE
      [MeasureTheory.IsUniquelyErgodic T,
        ∃ μ ∈ invariantProbMeasures T, ∀ (f : C(X, ℝ)) (x : X),
          Tendsto (fun p : ℕ × ℕ ↦ weylHarmonicBirkhoffAverage T f p.1 p.2 x) weylFilter
            (𝓝 (∫ y, f y ∂(μ : MeasureTheory.Measure X))),
        ∃ μ ∈ invariantProbMeasures T, ∀ (f : C(X, ℝ)) (x : X),
          Tendsto (fun n ↦ harmonicBirkhoffAverage T f n x) atTop
            (𝓝 (∫ y, f y ∂(μ : MeasureTheory.Measure X))),
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          ∀ x : X, Tendsto (fun n ↦ harmonicBirkhoffAverage T f n x) atTop (𝓝 c),
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          ∀ x : X, Tendsto (fun p : ℕ × ℕ ↦ weylHarmonicBirkhoffAverage T f p.1 p.2 x)
            weylFilter (𝓝 c),
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          TendstoUniformly (fun n x ↦ harmonicBirkhoffAverage T f n x) (fun _ ↦ c) atTop,
        ∀ f : C(X, ℝ), ∃ c : ℝ,
          TendstoUniformly (fun (p : ℕ × ℕ) x ↦ weylHarmonicBirkhoffAverage T f p.1 p.2 x)
            (fun _ ↦ c) weylFilter] := by
  tfae_have 1 → 2 := fun hue ↦ ⟨⟨_, hue.isProbabilityMeasure_uniqueErgodicMeasure⟩,
    hue.measurePreserving_uniqueErgodicMeasure,
    fun f x ↦ (tendstoUniformly_weylHarmonicBirkhoffAverage_integral hT hue f).tendsto_at x⟩
  tfae_have 2 → 3 := fun ⟨μ, hμ, hconv⟩ ↦ ⟨μ, hμ, fun f x ↦ by
    simpa only [Function.comp_def, weylHarmonicBirkhoffAverage_zero_left] using
      (hconv f x).comp tendsto_zero_left_weylFilter⟩
  tfae_have 3 → 4 := fun ⟨μ, _, hconv⟩ f ↦ ⟨∫ y, f y ∂(μ : MeasureTheory.Measure X), hconv f⟩
  tfae_have 2 → 5 := fun ⟨μ, _, hconv⟩ f ↦ ⟨∫ y, f y ∂(μ : MeasureTheory.Measure X), hconv f⟩
  tfae_have 5 → 4 := fun h f ↦ let ⟨c, hc⟩ := h f; ⟨c, fun x ↦ by
    simpa only [Function.comp_def, weylHarmonicBirkhoffAverage_zero_left] using
      (hc x).comp tendsto_zero_left_weylFilter⟩
  tfae_have 4 → 1 := fun h ↦ by
    choose c hc using h; obtain ⟨μ₀, hμ₀⟩ := invariantProbMeasures_nonempty hT
    have hall : ∀ (μ : MeasureTheory.ProbabilityMeasure X), μ ∈ invariantProbMeasures T →
        ∀ f : C(X, ℝ), ∫ x, f x ∂(μ : MeasureTheory.Measure X) = c f := fun μ hμ_in f ↦ by
      have hmp := mem_invariantProbMeasures_iff.mp hμ_in
      have hbound : ∀ n : ℕ, ∀ᵐ x ∂(μ : MeasureTheory.Measure X),
          ‖harmonicBirkhoffAverage T f n x‖ ≤ ‖f‖ := fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_harmonicBirkhoffAverage_le T
          (fun y ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y) n x
      have hint_conv := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (continuous_harmonicBirkhoffAverage hT f.continuous n).aestronglyMeasurable)
        (MeasureTheory.integrable_const ‖f‖) hbound (Eventually.of_forall (hc f))
      have hf_int :=
        (BoundedContinuousFunction.mkOfCompact f).integrable (μ : MeasureTheory.Measure X)
      have hfk_int : ∀ k : ℕ, MeasureTheory.Integrable (fun x ↦ ((k + 1 : ℝ))⁻¹ * f (T^[k] x))
          (μ : MeasureTheory.Measure X) := fun k ↦
        ((hmp.iterate k).integrable_comp_of_integrable hf_int).const_mul _
      have hint_const : ∀ n : ℕ, 1 ≤ n →
          ∫ x, harmonicBirkhoffAverage T f n x ∂(μ : MeasureTheory.Measure X) =
            ∫ x, f x ∂(μ : MeasureTheory.Measure X) := fun n hn1 ↦ by
        have heq : (fun x ↦ harmonicBirkhoffAverage T f n x) =
            (fun x ↦ (harmonic n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((k + 1 : ℝ))⁻¹ * f (T^[k] x)) :=
          funext fun x ↦ harmonicBirkhoffAverage_eq_sum T f n x
        rw [heq, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum (Finset.range n) fun k _ ↦ hfk_int k]
        have hiter : ∀ k : ℕ,
            ∫ x, ((k + 1 : ℝ))⁻¹ * f (T^[k] x) ∂(μ : MeasureTheory.Measure X) =
              ((k + 1 : ℝ))⁻¹ * ∫ x, f x ∂(μ : MeasureTheory.Measure X) := fun k ↦ by
          rw [MeasureTheory.integral_const_mul]; congr 1
          have hmpk := hmp.iterate k
          exact (MeasureTheory.integral_map hmpk.aemeasurable
            (hmpk.map_eq.symm ▸ f.continuous.aestronglyMeasurable)).symm.trans (by rw [hmpk.map_eq])
        simp_rw [hiter, ← Finset.sum_mul, ← harmonic_cast_eq_sum_range, ← mul_assoc,
          inv_mul_cancel₀ (harmonic_cast_ne_zero hn1), one_mul]
      rw [show ∫ _, c f ∂(μ : MeasureTheory.Measure X) = c f by simp] at hint_conv
      exact tendsto_nhds_unique
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ (hint_const n hn1).symm⟩))
        hint_conv
    rw [isUniquelyErgodic_iff_exists_invariantProbMeasures_eq_singleton]
    exact ⟨μ₀, Set.ext fun ν ↦ ⟨fun hν ↦ Set.mem_singleton_iff.mpr
      (MeasureTheory.ProbabilityMeasure.toMeasure_injective
        (MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦
          (hall ν hν g.toContinuousMap).trans (hall μ₀ hμ₀ g.toContinuousMap).symm)),
      fun hν ↦ Set.mem_singleton_iff.mp hν ▸ hμ₀⟩⟩
  tfae_have 1 → 6 := fun hue f ↦ ⟨_, tendstoUniformly_harmonicBirkhoffAverage_integral hT hue f⟩
  tfae_have 6 → 7 := fun h f ↦ let ⟨c, hc⟩ := h f;
    ⟨c, tendstoUniformly_weylHarmonicBirkhoffAverage_of_harmonicBirkhoffAverage T f hc⟩
  tfae_have 7 → 5 := fun h f ↦ let ⟨c, hc⟩ := h f; ⟨c, fun x ↦ hc.tendsto_at x⟩
  tfae_finish

end ErgodicAndUniqueErgodicLog

end Papers.arxiv_2502_04610

end
