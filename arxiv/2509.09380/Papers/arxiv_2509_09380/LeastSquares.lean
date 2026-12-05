module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Giuliani, Michele Lombardi, "Robust
   Non-Linear Correlations via Polynomial Regression", arXiv:2509.09380 (v1),
   https://arxiv.org/abs/2509.09380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09380.Defs

/-!
# Sample HGR Properties, Least-Squares Equivalences, and Global Attainment

This module formalizes the foundational properties of empirical Hirschfeld–Gebelein–Rényi (HGR)
maximal correlation, the least-squares characterization of sample Pearson correlation, the
single-level least-squares equivalence for `sampleHgrKb`, and global attainment from
`arXiv:2509.09380v1`:

1. **Fundamental Properties of Sample HGR**: `abs_empiricalCorrelation_le_sampleHgr`,
   `sampleHgr_eq_zero_iff_indepFun`, `sampleHgr_eq_one_of_eq`, `sampleHgr_eq_one_iff`.
2. **Pearson's Correlation as Standardized Least Squares**: `samplePearson_lstsq_objective_eq`,
   `samplePearson_lstsq_grad_zero_iff`, `samplePearson_le_lstsq_objective`,
   `samplePearson_eq_argmin_lstsq`, `sampleHgr_eq_sSup_bilevel_argmin`.
3. **Single-Level Least-Squares Equivalence & Global Attainment**:
   `standardized_mse_eq_one_sub_corr_sq`, `corr_sq_gt_iff_standardized_mse_lt`,
   `sampleHgrKb_sq_eq_sSup_corr_sq`, `centeredPoly_lstsq_eq_one_sub_corr_sq`,
   `unconstrained_lstsq_scale_invariant`, `constrained_lstsq_eq_one_sub_sampleHgrKb_sq`,
   `exists_sampleHgrKb_attained`, `exists_constrained_lstsq_minimizer`,
   `sampleHgrKb_eq_corr_of_constrained_minimizer`.

## Source correspondence

* `\label{eq:hgr}`,
  `\label{eq:hgr_constrained}` in `arxiv.tex` (`arXiv:2509.09380v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_09380

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped MeasureTheory ProbabilityTheory ENNReal

/-! ### 1. Fundamental Properties of Sample HGR -/

section SampleHgrProperties

private lemma measurable_range_indicator {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) :
    Measurable ((Set.range x).indicator f) := by
  intro U hU; have hfin : (Set.range x).Finite := Set.finite_range x
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : ((Set.range x).indicator f) ⁻¹' U = (Set.range x ∩ f ⁻¹' U) ∪ (Set.range x)ᶜ := by
      ext y; by_cases hy : y ∈ Set.range x <;> simp [hy, h0]
    rw [hpre]; exact (hfin.inter_of_left _).measurableSet.union hfin.measurableSet.compl
  · have hpre : ((Set.range x).indicator f) ⁻¹' U = Set.range x ∩ f ⁻¹' U := by
      ext y; by_cases hy : y ∈ Set.range x <;> simp [hy, h0]
    rw [hpre]; exact (hfin.inter_of_left _).measurableSet

private lemma empiricalCorrelation_zero_left {n : ℕ} (y : Fin n → ℝ) :
    empiricalCorrelation 0 y = 0 := by
  have hs : sampleStdDev (0 : Fin n → ℝ) = 0 := by
    rw [sampleStdDev_def, show (0 : Fin n → ℝ) = fun _ ↦ 0 from rfl,
      sampleVariance_const, Real.sqrt_zero]
  rw [empiricalCorrelation_def, hs, zero_mul, div_zero]

private lemma sampleVariance_pos_of_empiricalCorrelation_pos {n : ℕ} {x y : Fin n → ℝ}
    (h : 0 < empiricalCorrelation x y) : 0 < sampleVariance x ∧ 0 < sampleVariance y := by
  refine ⟨(sampleVariance_nonneg x).lt_of_ne' fun h0 ↦ ?_,
    (sampleVariance_nonneg y).lt_of_ne' fun h0 ↦ ?_⟩
  · have hs : sampleStdDev x = 0 := by rw [sampleStdDev_def, h0, Real.sqrt_zero]
    rw [empiricalCorrelation_def, hs, zero_mul, div_zero] at h; exact lt_irrefl 0 h
  · have hs : sampleStdDev y = 0 := by rw [sampleStdDev_def, h0, Real.sqrt_zero]
    rw [empiricalCorrelation_def, hs, mul_zero, div_zero] at h; exact lt_irrefl 0 h

private lemma continuous_empiricalNormSq (n : ℕ) :
    Continuous (empiricalNormSq : (Fin n → ℝ) → ℝ) := by
  have heq : (empiricalNormSq : (Fin n → ℝ) → ℝ) = fun u ↦ (n : ℝ)⁻¹ * ∑ i, u i ^ 2 := by
    ext u; exact empiricalNormSq_def u
  rw [heq]; fun_prop

private lemma exists_unit_sphere_prod_subseq {n : ℕ} [NeZero n]
    (Va Vb : Submodule ℝ (Fin n → ℝ)) {u v : ℕ → Fin n → ℝ}
    (hu : ∀ m, u m ∈ (Va : Set (Fin n → ℝ)) ∩ { x | empiricalNormSq x = 1 })
    (hv : ∀ m, v m ∈ (Vb : Set (Fin n → ℝ)) ∩ { x | empiricalNormSq x = 1 }) :
    ∃ u_star ∈ (Va : Set (Fin n → ℝ)) ∩ { x | empiricalNormSq x = 1 },
      ∃ v_star ∈ (Vb : Set (Fin n → ℝ)) ∩ { x | empiricalNormSq x = 1 },
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun m ↦ (u (φ m), v (φ m))) atTop (𝓝 (u_star, v_star)) := by
  have hcomp : ∀ V : Submodule ℝ (Fin n → ℝ),
      IsCompact ((V : Set (Fin n → ℝ)) ∩ { x : Fin n → ℝ | empiricalNormSq x = 1 }) := fun V ↦ by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨V.isClosed_of_finiteDimensional.inter
      (isClosed_eq (continuous_empiricalNormSq n) continuous_const),
      isBounded_iff_forall_norm_le.mpr ⟨√(n : ℝ), ?_⟩⟩
    rintro x ⟨_, hx⟩; change empiricalNormSq x = 1 at hx
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsum : ∑ i : Fin n, x i ^ 2 = n := by
      rw [empiricalNormSq_def] at hx
      have hmul := congrArg ((n : ℝ) * ·) hx
      rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, mul_one] at hmul
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans_eq hsum)
  obtain ⟨⟨u_star, v_star⟩, ⟨hu_star, hv_star⟩, φ, hφ_mono, hφ_lim⟩ :=
    ((hcomp Va).prod (hcomp Vb)).tendsto_subseq (fun m ↦ Set.mk_mem_prod (hu m) (hv m))
  exact ⟨u_star, hu_star, v_star, hv_star, φ, hφ_mono, hφ_lim⟩

private noncomputable def zeroMeanCompSubmodule {n : ℕ} (x : Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := { u | sampleMean u = 0 ∧ ∃ f : ℝ → ℝ, u = f ∘ x }
  zero_mem' := ⟨by simp [sampleMean_apply], fun _ ↦ 0, rfl⟩
  add_mem' := by
    rintro u v ⟨hu, f, rfl⟩ ⟨hv, g, rfl⟩; refine ⟨?_, f + g, rfl⟩
    simp only [sampleMean_apply, Pi.add_apply, Finset.sum_add_distrib, add_div] at hu hv ⊢
    rw [hu, hv, add_zero]
  smul_mem' := by
    rintro c u ⟨hu, f, rfl⟩; refine ⟨?_, fun t ↦ c * f t, rfl⟩
    rw [show c • (f ∘ x) = fun i ↦ c * (f ∘ x) i from rfl, sampleMean_const_mul, hu, mul_zero]

private lemma empiricalNormSq_sub_eq_of_unit_var {n : ℕ} {u v : Fin n → ℝ}
    (hu_m : sampleMean u = 0) (hv_m : sampleMean v = 0)
    (hu_v : sampleVariance u = 1) (hv_v : sampleVariance v = 1) :
    empiricalNormSq (u - v) = 2 - 2 * empiricalCorrelation u v := by
  have hsum : ∑ i : Fin n, (u i - v i) ^ 2 =
      ∑ i : Fin n, u i ^ 2 - 2 * ∑ i : Fin n, u i * v i + ∑ i : Fin n, v i ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
  have hcov : (n : ℝ)⁻¹ * ∑ i, u i * v i = empiricalCorrelation u v := by
    rw [empiricalCorrelation_def, sampleStdDev_def, sampleStdDev_def, hu_v, hv_v,
      Real.sqrt_one, mul_one, div_one, sampleCovariance_def, hu_m, hv_m, Fintype.card_fin]
    simp [div_eq_inv_mul]
  calc empiricalNormSq (u - v)
      = empiricalNormSq u - 2 * ((n : ℝ)⁻¹ * ∑ i, u i * v i) + empiricalNormSq v := by
          simp only [empiricalNormSq_def, Pi.sub_apply]; rw [hsum]; ring
    _ = 2 - 2 * empiricalCorrelation u v := by
          rw [(empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hu_m).trans hu_v,
            (empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hv_m).trans hv_v, hcov]; ring

/-- The absolute value of the empirical Pearson correlation is bounded above by the sample HGR
maximal correlation. -/
theorem abs_empiricalCorrelation_le_sampleHgr {n : ℕ} (a b : Fin n → ℝ) :
    |ProbabilityTheory.empiricalCorrelation a b| ≤ sampleHgr a b := by
  rw [← pearsonCorr_empiricalMeasure_eq_empiricalCorrelation, sampleHgr_def]
  exact abs_pearsonCorr_le_hgrCorr (memLp_empiricalMeasure a) (memLp_empiricalMeasure b)

/-- On a nonempty finite sample, the sample HGR maximal correlation vanishes if and only if the
sample vectors are independent under `empiricalMeasure n`. -/
theorem sampleHgr_eq_zero_iff_indepFun {n : ℕ} [NeZero n] (a b : Fin n → ℝ) :
    sampleHgr a b = 0 ↔ a ⟂ᵢ[empiricalMeasure n] b := by
  rw [sampleHgr_def]
  exact hgrCorr_eq_zero_iff_indepFun (measurable_of_finite a) (measurable_of_finite b)

/-- If two real transformations `f ∘ a` and `g ∘ b` agree at every sample index and `f ∘ a` has
strictly positive sample variance, then `sampleHgr a b = 1`. -/
theorem sampleHgr_eq_one_of_eq {n : ℕ} {a b : Fin n → ℝ} {f g : ℝ → ℝ}
    (hV : 0 < ProbabilityTheory.sampleVariance (f ∘ a)) (heq : ∀ i, f (a i) = g (b i)) :
    sampleHgr a b = 1 := by
  set f' : ℝ → ℝ := (Set.range a).indicator f
  set g' : ℝ → ℝ := (Set.range b).indicator g
  have hf'_comp : f' ∘ a = f ∘ a := by ext i; exact Set.indicator_of_mem (Set.mem_range_self i) f
  have hae : f' ∘ a =ᵐ[empiricalMeasure n] g' ∘ b := .of_forall fun i ↦ by
    dsimp only [Function.comp_apply, f', g']
    rw [Set.indicator_of_mem (Set.mem_range_self i) f,
      Set.indicator_of_mem (Set.mem_range_self i) g]
    exact heq i
  rw [sampleHgr_def]
  exact hgrCorr_eq_one_of_ae_eq (measurable_range_indicator a f)
    (measurable_range_indicator b g) (memLp_empiricalMeasure (f' ∘ a))
    (by rwa [hf'_comp, variance_empiricalMeasure_eq_sampleVariance]) hae

/-- Sample HGR maximal correlation equals `1` if and only if there exist two transformations
`f, g : ℝ → ℝ` with `0 < ProbabilityTheory.sampleVariance (f ∘ a)` that agree at every sample
index `i`. -/
theorem sampleHgr_eq_one_iff {n : ℕ} (a b : Fin n → ℝ) :
    sampleHgr a b = 1 ↔
      ∃ f g : ℝ → ℝ, 0 < ProbabilityTheory.sampleVariance (f ∘ a) ∧ ∀ i, f (a i) = g (b i) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨f, g, hV, heq⟩ ↦ sampleHgr_eq_one_of_eq hV heq⟩
  by_cases hn : n = 0
  · subst hn
    have h0 : sampleHgr a b = 0 := by
      rw [sampleHgr_def, empiricalMeasure_def, Set.univ_eq_empty_iff.mpr inferInstance]
      simp [hgrCorr_zero_measure]
    linarith
  · have : NeZero n := ⟨hn⟩
    set S_hgr : Set ℝ := { r : ℝ | ∃ (f g : ℝ → ℝ), Measurable f ∧ Measurable g ∧
      MemLp (f ∘ a) 2 (empiricalMeasure n) ∧ MemLp (g ∘ b) 2 (empiricalMeasure n) ∧
      r = pearsonCorr (f ∘ a) (g ∘ b) (empiricalMeasure n) }
    have hS_ne : S_hgr.Nonempty := ⟨0, ⟨0, 0, measurable_const, measurable_const,
      memLp_empiricalMeasure _, memLp_empiricalMeasure _,
      by rw [pearsonCorr_empiricalMeasure_eq_empiricalCorrelation]
         exact (empiricalCorrelation_zero_left _).symm⟩⟩
    have hseq : ∀ m : ℕ, ∃ u ∈ (zeroMeanCompSubmodule a : Set (Fin n → ℝ)) ∩
        { u | empiricalNormSq u = 1 },
        ∃ v ∈ (zeroMeanCompSubmodule b : Set (Fin n → ℝ)) ∩ { v | empiricalNormSq v = 1 },
        empiricalNormSq (u - v) ≤ 2 / ((m : ℝ) + 2) := by
      intro m; have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlt : 1 - 1 / ((m : ℝ) + 2) < sSup S_hgr := by
        rw [← hgrCorr_def, ← sampleHgr_def, h1]; linarith [one_div_pos.mpr hm_pos]
      obtain ⟨_, ⟨f, g, _, _, _, _, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      rw [pearsonCorr_empiricalMeasure_eq_empiricalCorrelation] at hr_gt
      have hbound_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        rw [sub_pos, div_lt_one hm_pos]; linarith [Nat.cast_nonneg (α := ℝ) m]
      obtain ⟨hVa, hVb⟩ :=
        sampleVariance_pos_of_empiricalCorrelation_pos (lt_trans hbound_pos hr_gt)
      refine ⟨standardizeByStd (f ∘ a), ⟨⟨sampleMean_standardizeByStd _,
          fun t ↦ (f t - sampleMean (f ∘ a)) / sampleStdDev (f ∘ a),
          by ext i; simp [standardizeByStd_apply, centerVec_apply]⟩,
          empiricalNormSq_standardizeByStd hVa⟩,
        standardizeByStd (g ∘ b), ⟨⟨sampleMean_standardizeByStd _,
          fun t ↦ (g t - sampleMean (g ∘ b)) / sampleStdDev (g ∘ b),
          by ext i; simp [standardizeByStd_apply, centerVec_apply]⟩,
          empiricalNormSq_standardizeByStd hVb⟩, ?_⟩
      rw [empiricalNormSq_sub_eq_of_unit_var (sampleMean_standardizeByStd _)
        (sampleMean_standardizeByStd _) (sampleVariance_standardizeByStd hVa)
        (sampleVariance_standardizeByStd hVb), empiricalCorrelation_standardizeByStd hVa hVb,
        div_eq_mul_inv]
      rw [div_eq_mul_inv] at hr_gt; linarith
    choose u hu v hv huv using hseq
    obtain ⟨u_star, ⟨⟨hu_mean, f, hf⟩, hu_norm⟩, v_star, ⟨⟨_, g, hg⟩, _⟩, φ, hφ_mono, hφ_lim⟩ :=
      exists_unit_sphere_prod_subseq (zeroMeanCompSubmodule a) (zeroMeanCompSubmodule b) hu hv
    have hlim_norm : Tendsto (fun m ↦ empiricalNormSq (u (φ m) - v (φ m))) atTop
        (𝓝 (empiricalNormSq (u_star - v_star))) :=
      (continuous_empiricalNormSq n).continuousAt.tendsto.comp
        ((continuous_fst.sub continuous_snd).continuousAt.tendsto.comp hφ_lim)
    have hlim_zero : Tendsto (fun m ↦ empiricalNormSq (u (φ m) - v (φ m))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (fun m ↦ empiricalNormSq_nonneg _) (fun m ↦ by
          have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          have hφle : (m : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le m)
          exact (huv (φ m)).trans (div_le_div_of_nonneg_left zero_le_two hm2 (by linarith)))
    have hnorm0 : empiricalNormSq (u_star - v_star) = 0 := tendsto_nhds_unique hlim_norm hlim_zero
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    rw [empiricalNormSq_def, mul_eq_zero, inv_eq_zero, or_iff_right hn_pos.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hnorm0
    have huv_eq : u_star = v_star := by
      ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hnorm0 i (Finset.mem_univ i)))
    have hVa_star : 0 < sampleVariance (f ∘ a) := by
      rw [← hf, ← empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hu_mean, hu_norm]
      exact zero_lt_one
    exact ⟨f, g, hVa_star, fun i ↦ congrFun (hf.symm.trans (huv_eq.trans hg)) i⟩

end SampleHgrProperties

/-! ### 2. Pearson's Correlation as Standardized Least Squares -/

section PearsonLeastSquares

private lemma inv_sum_mul_standardizeByStd_eq_empiricalCorrelation {n : ℕ}
    {a b : Fin n → ℝ} (ha : 0 < sampleVariance a) (hb : 0 < sampleVariance b) :
    (n : ℝ)⁻¹ * ∑ i, standardizeByStd a i * standardizeByStd b i = empiricalCorrelation a b := by
  have hsa : 0 < sampleStdDev a := (sampleStdDev_pos_iff_sampleVariance_pos a).mpr ha
  have hsb : 0 < sampleStdDev b := (sampleStdDev_pos_iff_sampleVariance_pos b).mpr hb
  have hsum : ∑ i : Fin n, standardizeByStd a i * standardizeByStd b i =
      (∑ i : Fin n, centerVec a i * centerVec b i) / (sampleStdDev a * sampleStdDev b) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [standardizeByStd_apply]; field_simp [hsa.ne', hsb.ne']
  rw [hsum, empiricalCorrelation_def, sampleCovariance_eq_sum_centerVec, Fintype.card_fin]; ring

/-- Orthogonal decomposition of the standardized univariate least-squares objective around the
empirical Pearson correlation coefficient. -/
theorem samplePearson_lstsq_objective_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha : 0 < ProbabilityTheory.sampleVariance a)
    (hb : 0 < ProbabilityTheory.sampleVariance b) (r : ℝ) :
    empiricalNormSq (r • standardizeByStd a - standardizeByStd b) =
      (r - ProbabilityTheory.empiricalCorrelation a b) ^ 2 +
        (1 - ProbabilityTheory.empiricalCorrelation a b ^ 2) := by
  have hne : Nonempty (Fin n) := nonempty_of_sampleVariance_pos ha
  have : NeZero n := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  have hint := integral_standardized_sub_sq (memLp_empiricalMeasure a) (memLp_empiricalMeasure b)
    (by rwa [variance_empiricalMeasure_eq_sampleVariance])
    (by rwa [variance_empiricalMeasure_eq_sampleVariance]) r
  rw [integral_empiricalMeasure, pearsonCorr_empiricalMeasure_eq_empiricalCorrelation] at hint
  rw [empiricalNormSq_def]; convert hint using 3 with i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, standardizeByStd_apply,
    centerVec_apply, integral_empiricalMeasure_eq_sampleMean,
    variance_empiricalMeasure_eq_sampleVariance, sampleStdDev_def]

/-- First-order optimality condition for the standardized least-squares problem: the gradient
with respect to the slope `r` vanishes if and only if
`r = ProbabilityTheory.empiricalCorrelation a b`. -/
theorem samplePearson_lstsq_grad_zero_iff {n : ℕ} {a b : Fin n → ℝ}
    (ha : 0 < ProbabilityTheory.sampleVariance a)
    (hb : 0 < ProbabilityTheory.sampleVariance b) (r : ℝ) :
    (n : ℝ)⁻¹ * ∑ i, (r * standardizeByStd a i - standardizeByStd b i) *
      standardizeByStd a i = 0 ↔ r = ProbabilityTheory.empiricalCorrelation a b := by
  have hgrad : (n : ℝ)⁻¹ * ∑ i, (r * standardizeByStd a i - standardizeByStd b i) *
      standardizeByStd a i = r * empiricalNormSq (standardizeByStd a) -
        (n : ℝ)⁻¹ * ∑ i, standardizeByStd a i * standardizeByStd b i := by
    simp only [empiricalNormSq_def, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, r * standardizeByStd a i * standardizeByStd a i =
        r * ∑ i : Fin n, standardizeByStd a i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ i : Fin n, standardizeByStd b i * standardizeByStd a i =
        ∑ i : Fin n, standardizeByStd a i * standardizeByStd b i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2]; ring
  rw [hgrad, empiricalNormSq_standardizeByStd ha,
    inv_sum_mul_standardizeByStd_eq_empiricalCorrelation ha hb, mul_one, sub_eq_zero]

/-- For every slope `r : ℝ`, the standardized squared residual is bounded below by
`1 - ProbabilityTheory.empiricalCorrelation a b ^ 2`. -/
theorem samplePearson_le_lstsq_objective {n : ℕ} {a b : Fin n → ℝ}
    (ha : 0 < ProbabilityTheory.sampleVariance a)
    (hb : 0 < ProbabilityTheory.sampleVariance b) (r : ℝ) :
    1 - ProbabilityTheory.empiricalCorrelation a b ^ 2 ≤
      empiricalNormSq (r • standardizeByStd a - standardizeByStd b) := by
  rw [samplePearson_lstsq_objective_eq ha hb r]
  linarith [sq_nonneg (r - empiricalCorrelation a b)]

/-- Any global minimizer `r` of the standardized least-squares objective equals
`ProbabilityTheory.empiricalCorrelation a b`. -/
theorem samplePearson_eq_argmin_lstsq {n : ℕ} {a b : Fin n → ℝ}
    (ha : 0 < ProbabilityTheory.sampleVariance a)
    (hb : 0 < ProbabilityTheory.sampleVariance b) {r : ℝ}
    (hmin : ∀ s : ℝ, empiricalNormSq (r • standardizeByStd a - standardizeByStd b) ≤
      empiricalNormSq (s • standardizeByStd a - standardizeByStd b)) :
    r = ProbabilityTheory.empiricalCorrelation a b := by
  have hle := hmin (empiricalCorrelation a b)
  rw [samplePearson_lstsq_objective_eq ha hb r,
    samplePearson_lstsq_objective_eq ha hb (empiricalCorrelation a b)] at hle
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Bi-level least-squares characterization of sample HGR maximal correlation. -/
theorem sampleHgr_eq_sSup_bilevel_argmin {n : ℕ} (a b : Fin n → ℝ) :
    sampleHgr a b = sSup ({0} ∪ { r : ℝ | ∃ (f g : ℝ → ℝ),
      0 < ProbabilityTheory.sampleVariance (f ∘ a) ∧
      0 < ProbabilityTheory.sampleVariance (g ∘ b) ∧
      ∀ s : ℝ, empiricalNormSq (r • standardizeByStd (f ∘ a) - standardizeByStd (g ∘ b)) ≤
        empiricalNormSq (s • standardizeByStd (f ∘ a) - standardizeByStd (g ∘ b)) }) := by
  set S_bi : Set ℝ := {0} ∪ { r : ℝ | ∃ (f g : ℝ → ℝ),
    0 < sampleVariance (f ∘ a) ∧ 0 < sampleVariance (g ∘ b) ∧
    ∀ s : ℝ, empiricalNormSq (r • standardizeByStd (f ∘ a) - standardizeByStd (g ∘ b)) ≤
      empiricalNormSq (s • standardizeByStd (f ∘ a) - standardizeByStd (g ∘ b)) }
  have hS_bdd : BddAbove S_bi := ⟨1, by
    rintro r (rfl | ⟨f, g, hf, hg, hmin⟩)
    · exact zero_le_one
    · rw [samplePearson_eq_argmin_lstsq hf hg hmin]
      exact (abs_le.mp (abs_empiricalCorrelation_le_one _ _)).2⟩
  refine le_antisymm ?_ (csSup_le ⟨0, Or.inl rfl⟩ ?_)
  · rw [sampleHgr_def, hgrCorr_def]
    refine csSup_le ⟨0, ⟨0, 0, measurable_const, measurable_const, memLp_empiricalMeasure _,
      memLp_empiricalMeasure _, (by rw [pearsonCorr_empiricalMeasure_eq_empiricalCorrelation]
                                    exact (empiricalCorrelation_zero_left _).symm)⟩⟩ ?_
    rintro r ⟨f, g, _, _, _, _, rfl⟩
    rw [pearsonCorr_empiricalMeasure_eq_empiricalCorrelation]
    rcases eq_or_lt_of_le (sampleVariance_nonneg (f ∘ a)) with hfa0 | hfa_pos
    · have hs : sampleStdDev (f ∘ a) = 0 := by rw [sampleStdDev_def, ← hfa0, Real.sqrt_zero]
      rw [empiricalCorrelation_def, hs, zero_mul, div_zero]; exact le_csSup hS_bdd (Or.inl rfl)
    · rcases eq_or_lt_of_le (sampleVariance_nonneg (g ∘ b)) with hgb0 | hgb_pos
      · have hs : sampleStdDev (g ∘ b) = 0 := by rw [sampleStdDev_def, ← hgb0, Real.sqrt_zero]
        rw [empiricalCorrelation_def, hs, mul_zero, div_zero]; exact le_csSup hS_bdd (Or.inl rfl)
      · refine le_csSup hS_bdd (Or.inr ⟨f, g, hfa_pos, hgb_pos, fun s ↦ ?_⟩)
        rw [samplePearson_lstsq_objective_eq hfa_pos hgb_pos,
          samplePearson_lstsq_objective_eq hfa_pos hgb_pos s]
        linarith [sq_nonneg (s - empiricalCorrelation (f ∘ a) (g ∘ b))]
  · rintro r (rfl | ⟨f, g, hf, hg, hmin⟩)
    · exact sampleHgr_nonneg a b
    · rw [samplePearson_eq_argmin_lstsq hf hg hmin,
        ← pearsonCorr_empiricalMeasure_eq_empiricalCorrelation, sampleHgr_def]
      have h1 := pearsonCorr_le_hgrCorr (memLp_empiricalMeasure ((Set.range a).indicator f ∘ a))
        (memLp_empiricalMeasure ((Set.range b).indicator g ∘ b))
      have h2 := hgrCorr_comp_le (A := a) (B := b) (μ := empiricalMeasure n)
        (measurable_range_indicator a f) (measurable_range_indicator b g)
      have hf' : (Set.range a).indicator f ∘ a = f ∘ a := by
        ext i; exact Set.indicator_of_mem (Set.mem_range_self i) f
      have hg' : (Set.range b).indicator g ∘ b = g ∘ b := by
        ext i; exact Set.indicator_of_mem (Set.mem_range_self i) g
      rw [hf', hg'] at h1 h2; exact h1.trans h2

end PearsonLeastSquares

/-! ### 3. Single-Level Least-Squares Equivalence & Global Attainment -/

section SingleLevelHgrKb

private lemma standardizeByStd_eq_inv_sampleStdDev_smul_of_sampleMean_eq_zero {n : ℕ}
    {x : Fin n → ℝ} (hm : sampleMean x = 0) : standardizeByStd x = (sampleStdDev x)⁻¹ • x := by
  ext i; simp only [standardizeByStd_apply, centerVec_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_inv_mul]; rw [hm, sub_zero, mul_comm]

private lemma eq_zero_of_sampleMean_eq_zero_of_sampleVariance_eq_zero {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hm : sampleMean x = 0) (hv : sampleVariance x = 0) : x = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hm, empiricalNormSq_def,
    mul_eq_zero, inv_eq_zero, or_iff_right hn,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)] at hv
  ext i; exact sq_eq_zero_iff.mp (hv i (Finset.mem_univ i))

private lemma empiricalNormSq_sub_of_unit_var_right {n : ℕ} {u w : Fin n → ℝ}
    (hu_m : sampleMean u = 0) (hw_m : sampleMean w = 0)
    (hu_v : 0 < sampleVariance u) (hw_v : sampleVariance w = 1) :
    empiricalNormSq (u - w) =
      (sampleStdDev u - empiricalCorrelation u w) ^ 2 + (1 - empiricalCorrelation u w ^ 2) := by
  have hsu_pos : 0 < sampleStdDev u := (sampleStdDev_pos_iff_sampleVariance_pos u).mpr hu_v
  have hu_std : u = sampleStdDev u • standardizeByStd u := by
    rw [standardizeByStd_eq_inv_sampleStdDev_smul_of_sampleMean_eq_zero hu_m,
      smul_smul, mul_inv_cancel₀ hsu_pos.ne', one_smul]
  have hw_std : w = standardizeByStd w := by
    rw [standardizeByStd_eq_inv_sampleStdDev_smul_of_sampleMean_eq_zero hw_m,
      sampleStdDev_def, hw_v, Real.sqrt_one, inv_one, one_smul]
  conv_lhs => rw [hu_std, hw_std]
  exact samplePearson_lstsq_objective_eq hu_v (by linarith) (sampleStdDev u)

private lemma lagrangianObj_zero_left {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) {β : Fin k → ℝ}
    (hβ : sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1) :
    lagrangianObj a b h k 0 β = 1 := by
  rw [lagrangianObj_def, mulVec_zero, zero_sub, empiricalNormSq_neg,
    empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero
      (sampleMean_centeredPoly_mulVec b k β), hβ]

private lemma le_lagrangianObj_of_unit_var {n : ℕ} [NeZero n] (a b : Fin n → ℝ)
    (h k : ℕ) (α : Fin h → ℝ) (β : Fin k → ℝ)
    (hβ : sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1) :
    1 - sampleHgrKb a b h k ^ 2 ≤ lagrangianObj a b h k α β := by
  set u := centeredPolyFeatureMatrix a h *ᵥ α
  set w := centeredPolyFeatureMatrix b k *ᵥ β
  have hu_mean : sampleMean u = 0 := sampleMean_centeredPoly_mulVec a h α
  have hw_mean : sampleMean w = 0 := sampleMean_centeredPoly_mulVec b k β
  rw [lagrangianObj_def]; change 1 - sampleHgrKb a b h k ^ 2 ≤ empiricalNormSq (u - w)
  rcases eq_or_lt_of_le (sampleVariance_nonneg u) with hu0 | hu_pos
  · rw [eq_zero_of_sampleMean_eq_zero_of_sampleVariance_eq_zero hu_mean hu0.symm, zero_sub,
      empiricalNormSq_neg, empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hw_mean, hβ]
    linarith [sq_nonneg (sampleHgrKb a b h k)]
  · set r := empiricalCorrelation (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β)
    have hsq_le : r ^ 2 ≤ sampleHgrKb a b h k ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg r) (abs_empiricalCorrelation_poly_le_sampleHgrKb a b α β) 2
    rw [empiricalNormSq_sub_of_unit_var_right hu_mean hw_mean hu_pos hβ,
      empiricalCorrelation_centeredPoly_eq]
    linarith [sq_nonneg (sampleStdDev u - r)]

/-- For zero-mean, unit-variance vectors `f_a` and `g_b`, the normalized squared residual at the
optimal slope `r = ProbabilityTheory.empiricalCorrelation f_a g_b` equals
`1 - ProbabilityTheory.empiricalCorrelation f_a g_b ^ 2`. -/
theorem standardized_mse_eq_one_sub_corr_sq {n : ℕ} {f_a g_b : Fin n → ℝ}
    (hfa_mean : ProbabilityTheory.sampleMean f_a = 0)
    (hgb_mean : ProbabilityTheory.sampleMean g_b = 0)
    (hfa_var : ProbabilityTheory.sampleVariance f_a = 1)
    (hgb_var : ProbabilityTheory.sampleVariance g_b = 1) :
    empiricalNormSq (ProbabilityTheory.empiricalCorrelation f_a g_b • f_a - g_b) =
      1 - ProbabilityTheory.empiricalCorrelation f_a g_b ^ 2 := by
  have hcov : (n : ℝ)⁻¹ * ∑ i, f_a i * g_b i = empiricalCorrelation f_a g_b := by
    rw [empiricalCorrelation_def, sampleStdDev_def, sampleStdDev_def, hfa_var, hgb_var,
      Real.sqrt_one, mul_one, div_one, sampleCovariance_def, hfa_mean, hgb_mean, Fintype.card_fin]
    simp [div_eq_inv_mul]
  have hsum : ∑ i : Fin n, (empiricalCorrelation f_a g_b * f_a i - g_b i) ^ 2 =
      empiricalCorrelation f_a g_b ^ 2 * ∑ i, f_a i ^ 2 -
        2 * empiricalCorrelation f_a g_b * ∑ i, f_a i * g_b i + ∑ i, g_b i ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
  have hexp : empiricalNormSq (empiricalCorrelation f_a g_b • f_a - g_b) =
      empiricalCorrelation f_a g_b ^ 2 * empiricalNormSq f_a -
        2 * empiricalCorrelation f_a g_b * ((n : ℝ)⁻¹ * ∑ i, f_a i * g_b i) +
        empiricalNormSq g_b := by
    simp only [empiricalNormSq_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hsum]; ring
  rw [hexp, empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hfa_mean,
    empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hgb_mean, hcov, hfa_var, hgb_var]
  ring

/-- Between two pairs of zero-mean, unit-variance vectors, squared empirical Pearson correlation is
strictly larger if and only if the optimal standardized squared residual is strictly smaller. -/
theorem corr_sq_gt_iff_standardized_mse_lt {n : ℕ} {f_a g_b p_a q_b : Fin n → ℝ}
    (hfa_mean : ProbabilityTheory.sampleMean f_a = 0)
    (hgb_mean : ProbabilityTheory.sampleMean g_b = 0)
    (hfa_var : ProbabilityTheory.sampleVariance f_a = 1)
    (hgb_var : ProbabilityTheory.sampleVariance g_b = 1)
    (hpa_mean : ProbabilityTheory.sampleMean p_a = 0)
    (hqb_mean : ProbabilityTheory.sampleMean q_b = 0)
    (hpa_var : ProbabilityTheory.sampleVariance p_a = 1)
    (hqb_var : ProbabilityTheory.sampleVariance q_b = 1) :
    ProbabilityTheory.empiricalCorrelation p_a q_b ^ 2 <
      ProbabilityTheory.empiricalCorrelation f_a g_b ^ 2 ↔
      empiricalNormSq (ProbabilityTheory.empiricalCorrelation f_a g_b • f_a - g_b) <
        empiricalNormSq (ProbabilityTheory.empiricalCorrelation p_a q_b • p_a - q_b) := by
  rw [standardized_mse_eq_one_sub_corr_sq hfa_mean hgb_mean hfa_var hgb_var,
    standardized_mse_eq_one_sub_corr_sq hpa_mean hqb_mean hpa_var hqb_var]
  constructor <;> intro h <;> linarith

/-- The square of `sampleHgrKb a b h k` equals the supremum of squared empirical Pearson
correlations over all polynomial weight vectors `(α, β)`. -/
theorem sampleHgrKb_sq_eq_sSup_corr_sq {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    sampleHgrKb a b h k ^ 2 = sSup { s : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
      s = ProbabilityTheory.empiricalCorrelation
        (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) ^ 2 } := by
  set S : Set ℝ := { s : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
    s = empiricalCorrelation (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) ^ 2 }
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, 0, by simp [empiricalCorrelation_zero_left]⟩
  have hS_bdd : BddAbove S := ⟨1, by
    rintro s ⟨α, β, rfl⟩; rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_empiricalCorrelation_le_one _ _)⟩
  refine le_antisymm ?_ (csSup_le ⟨0, h0_mem⟩ ?_)
  · have hH_le : sampleHgrKb a b h k ≤ √(sSup S) := by
      rw [sampleHgrKb_def]
      refine csSup_le ⟨0, ⟨0, 0, by simp [empiricalCorrelation_zero_left]⟩⟩ ?_
      rintro r ⟨α, β, rfl⟩
      rcases le_or_gt (empiricalCorrelation
          (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β)) 0 with hr0 | hr_pos
      · exact hr0.trans (Real.sqrt_nonneg _)
      · exact Real.le_sqrt_of_sq_le (le_csSup hS_bdd ⟨α, β, rfl⟩)
    calc sampleHgrKb a b h k ^ 2 ≤ √(sSup S) ^ 2 :=
          pow_le_pow_left₀ (sampleHgrKb_nonneg a b h k) hH_le 2
      _ = sSup S := Real.sq_sqrt (le_csSup hS_bdd h0_mem)
  · rintro s ⟨α, β, rfl⟩; rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_empiricalCorrelation_poly_le_sampleHgrKb a b α β) 2

/-- For polynomial weights `(α, β)` yielding positive-variance projections, rescaling `α` to
`αTilde = (r / ProbabilityTheory.sampleStdDev (polyFeatureMatrix a h *ᵥ α)) • α` and normalizing
`centeredPolyFeatureMatrix b k *ᵥ β` by its standard deviation yields normalized squared residual
`1 - r ^ 2`. -/
theorem centeredPoly_lstsq_eq_one_sub_corr_sq {n : ℕ} (a b : Fin n → ℝ)
    {h k : ℕ} (α : Fin h → ℝ) (β : Fin k → ℝ)
    (ha : 0 < ProbabilityTheory.sampleVariance (polyFeatureMatrix a h *ᵥ α))
    (hb : 0 < ProbabilityTheory.sampleVariance (polyFeatureMatrix b k *ᵥ β)) :
    let r := ProbabilityTheory.empiricalCorrelation
      (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β);
    let αTilde := (r / ProbabilityTheory.sampleStdDev (polyFeatureMatrix a h *ᵥ α)) • α;
    empiricalNormSq
      (centeredPolyFeatureMatrix a h *ᵥ αTilde -
        (ProbabilityTheory.sampleStdDev (centeredPolyFeatureMatrix b k *ᵥ β))⁻¹ •
          (centeredPolyFeatureMatrix b k *ᵥ β)) =
      1 - r ^ 2 := by
  dsimp only
  set u₀ := polyFeatureMatrix a h *ᵥ α; set u := centeredPolyFeatureMatrix a h *ᵥ α
  set v := centeredPolyFeatureMatrix b k *ᵥ β
  set r := empiricalCorrelation u₀ (polyFeatureMatrix b k *ᵥ β)
  have hu_var : 0 < sampleVariance u := by rwa [sampleVariance_centeredPoly_mulVec]
  have hv_var : 0 < sampleVariance v := by rwa [sampleVariance_centeredPoly_mulVec]
  have hsu_eq : sampleStdDev u = sampleStdDev u₀ := by
    rw [sampleStdDev_def, sampleStdDev_def, sampleVariance_centeredPoly_mulVec]
  have hr_eq : empiricalCorrelation (standardizeByStd u) (standardizeByStd v) = r := by
    rw [empiricalCorrelation_standardizeByStd hu_var hv_var]
    exact empiricalCorrelation_centeredPoly_eq ..
  have hleft : centeredPolyFeatureMatrix a h *ᵥ ((r / sampleStdDev u₀) • α) =
      empiricalCorrelation (standardizeByStd u) (standardizeByStd v) • standardizeByStd u := by
    rw [mulVec_smul, hr_eq, ← hsu_eq,
      standardizeByStd_eq_inv_sampleStdDev_smul_of_sampleMean_eq_zero
        (sampleMean_centeredPoly_mulVec a h α), smul_smul, div_eq_mul_inv]
  have hright : (sampleStdDev v)⁻¹ • v = standardizeByStd v :=
    (standardizeByStd_eq_inv_sampleStdDev_smul_of_sampleMean_eq_zero
      (sampleMean_centeredPoly_mulVec b k β)).symm
  rw [hleft, hright, ← hr_eq]
  exact standardized_mse_eq_one_sub_corr_sq (sampleMean_standardizeByStd u)
    (sampleMean_standardizeByStd v) (sampleVariance_standardizeByStd hu_var)
    (sampleVariance_standardizeByStd hv_var)

private lemma rescaled_witness_unit_and_obj {n : ℕ} (a b : Fin n → ℝ) {h k : ℕ}
    (α : Fin h → ℝ) (β : Fin k → ℝ)
    (ha : 0 < sampleVariance (polyFeatureMatrix a h *ᵥ α))
    (hb : 0 < sampleVariance (polyFeatureMatrix b k *ᵥ β)) :
    let r := empiricalCorrelation (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β)
    let α' := (r / sampleStdDev (polyFeatureMatrix a h *ᵥ α)) • α
    let β' := (sampleStdDev (centeredPolyFeatureMatrix b k *ᵥ β))⁻¹ • β
    sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β') = 1 ∧
      lagrangianObj a b h k α' β' = 1 - r ^ 2 := by
  dsimp only; set v := centeredPolyFeatureMatrix b k *ᵥ β
  have hv_pos : 0 < sampleVariance v := by rwa [sampleVariance_centeredPoly_mulVec]
  refine ⟨?_, ?_⟩
  · rw [mulVec_smul, show (sampleStdDev v)⁻¹ • v = fun i ↦ (sampleStdDev v)⁻¹ * v i from rfl,
      sampleVariance_const_mul, inv_pow, sampleStdDev_sq, inv_mul_cancel₀ hv_pos.ne']
  · rw [lagrangianObj_def, mulVec_smul (centeredPolyFeatureMatrix b k)]
    exact centeredPoly_lstsq_eq_one_sub_corr_sq a b α β ha hb

/-- Positive scalar rescaling of `β` leaves the standard-deviation-normalized least-squares
objective invariant. -/
theorem unconstrained_lstsq_scale_invariant {n : ℕ} (a b : Fin n → ℝ)
    {h k : ℕ} (α : Fin h → ℝ) (β : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
    empiricalNormSq
      (centeredPolyFeatureMatrix a h *ᵥ α -
        (ProbabilityTheory.sampleStdDev (centeredPolyFeatureMatrix b k *ᵥ (c • β)))⁻¹ •
          (centeredPolyFeatureMatrix b k *ᵥ (c • β))) =
      empiricalNormSq
        (centeredPolyFeatureMatrix a h *ᵥ α -
          (ProbabilityTheory.sampleStdDev (centeredPolyFeatureMatrix b k *ᵥ β))⁻¹ •
            (centeredPolyFeatureMatrix b k *ᵥ β)) := by
  have hsmul : centeredPolyFeatureMatrix b k *ᵥ (c • β) =
      c • (centeredPolyFeatureMatrix b k *ᵥ β) := mulVec_smul _ c β
  have hstd : sampleStdDev (c • (centeredPolyFeatureMatrix b k *ᵥ β)) =
      c * sampleStdDev (centeredPolyFeatureMatrix b k *ᵥ β) := by
    rw [show c • (centeredPolyFeatureMatrix b k *ᵥ β) =
      fun i ↦ c * (centeredPolyFeatureMatrix b k *ᵥ β) i from rfl,
      sampleStdDev_const_mul, abs_of_pos hc]
  rw [hsmul, hstd, mul_inv, mul_comm c⁻¹ _, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The infimum of the constrained polynomial least-squares objective `lagrangianObj a b h k α β`
subject to `ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1` equals
`1 - sampleHgrKb a b h k ^ 2`. -/
theorem constrained_lstsq_eq_one_sub_sampleHgrKb_sq {n : ℕ} (a b : Fin n → ℝ)
    (h k : ℕ)
    (hfeas : ∃ β : Fin k → ℝ,
      ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1) :
    sInf { v : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
      ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1 ∧
        v = lagrangianObj a b h k α β } =
      1 - sampleHgrKb a b h k ^ 2 := by
  obtain ⟨β₀, hβ₀⟩ := hfeas
  have hne : Nonempty (Fin n) := nonempty_of_sampleVariance_pos
    (by linarith : 0 < sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β₀))
  have : NeZero n := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  set S : Set ℝ := { v : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
    sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1 ∧ v = lagrangianObj a b h k α β }
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro v ⟨α, β, _, rfl⟩; exact lagrangianObj_nonneg a b h k α β⟩
  refine le_antisymm ?_ (le_csInf ⟨lagrangianObj a b h k 0 β₀, 0, β₀, hβ₀, rfl⟩
    fun v ⟨α, β, hβ, hv⟩ ↦ hv ▸ le_lagrangianObj_of_unit_var a b h k α β hβ)
  set H := sampleHgrKb a b h k
  rcases eq_or_lt_of_le (sampleHgrKb_nonneg a b h k) with hH0 | hH_pos
  · have hle1 : sInf S ≤ 1 :=
      csInf_le hS_bdd ⟨0, β₀, hβ₀, (lagrangianObj_zero_left a b h k hβ₀).symm⟩
    have hH2 : H ^ 2 = 0 := by dsimp only [H]; rw [← hH0]; ring
    linarith
  · by_contra hlt; push Not at hlt
    set δ := sInf S - (1 - H ^ 2); have hδ : 0 < δ := sub_pos.mpr hlt
    set ε := min (H / 2) (δ / (2 * H))
    have hε_pos : 0 < ε := lt_min (half_pos hH_pos) (div_pos hδ (mul_pos two_pos hH_pos))
    have hH_sub_pos : 0 < H - ε := by linarith [min_le_left (H / 2) (δ / (2 * H))]
    have hcand_ne : { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
        r = empiricalCorrelation
          (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) }.Nonempty :=
      ⟨0, 0, 0, by simp [empiricalCorrelation_zero_left]⟩
    have hlt_sup : H - ε < sSup { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
        r = empiricalCorrelation (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) } := by
      rw [← sampleHgrKb_def]; linarith
    obtain ⟨_, ⟨α, β, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hcand_ne hlt_sup
    set r := empiricalCorrelation (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β)
    obtain ⟨hu₀_pos, hv₀_pos⟩ :=
      sampleVariance_pos_of_empiricalCorrelation_pos (lt_trans hH_sub_pos hr_gt)
    obtain ⟨hβ'_feas, hobj'⟩ := rescaled_witness_unit_and_obj a b α β hu₀_pos hv₀_pos
    have hinf_le : sInf S ≤ 1 - r ^ 2 := csInf_le hS_bdd ⟨_, _, hβ'_feas, hobj'.symm⟩
    have h2Hε : 2 * H * ε ≤ δ := by
      have h := (le_div_iff₀' (mul_pos two_pos hH_pos)).mp (min_le_right (H / 2) (δ / (2 * H)))
      linarith
    have hsq_lt : (H - ε) ^ 2 < r ^ 2 := by nlinarith
    have hε_sq : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith

/-- The polynomial-kernel HGR approximation `sampleHgrKb a b h k` is always attained by some pair
of coefficient vectors `(α, β)`. -/
theorem exists_sampleHgrKb_attained {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ) :
    ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
      sampleHgrKb a b h k = ProbabilityTheory.empiricalCorrelation
        (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) := by
  set H := sampleHgrKb a b h k
  rcases eq_or_lt_of_le (sampleHgrKb_nonneg a b h k) with hH0 | hH_pos
  · exact ⟨0, 0, by rw [mulVec_zero]; exact hH0.symm.trans (empiricalCorrelation_zero_left _).symm⟩
  · have hn : n ≠ 0 := by
      rintro rfl
      have h0 : H = 0 := by
        dsimp only [H]
        rw [sampleHgrKb_def, show { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
            r = empiricalCorrelation
              (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) } = {0}
            by ext; simp, csSup_singleton]
      linarith
    have : NeZero n := ⟨hn⟩
    set Ta := Matrix.mulVecLin (centeredPolyFeatureMatrix a h)
    set Tb := Matrix.mulVecLin (centeredPolyFeatureMatrix b k)
    have hcand_ne : { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
        r = empiricalCorrelation
          (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) }.Nonempty :=
      ⟨0, 0, 0, by simp [empiricalCorrelation_zero_left]⟩
    have hseq : ∀ m : ℕ, ∃ u ∈ (LinearMap.range Ta : Set (Fin n → ℝ)) ∩
        { u | empiricalNormSq u = 1 },
        ∃ v ∈ (LinearMap.range Tb : Set (Fin n → ℝ)) ∩ { v | empiricalNormSq v = 1 },
        H * (1 - 1 / ((m : ℝ) + 2)) ≤ empiricalCorrelation u v := by
      intro m; have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hfactor_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        rw [sub_pos, div_lt_one hm_pos]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hlt : H * (1 - 1 / ((m : ℝ) + 2)) < sSup { r : ℝ | ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
          r = empiricalCorrelation (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) } := by
        rw [← sampleHgrKb_def]
        exact mul_lt_of_lt_one_right hH_pos (by linarith [one_div_pos.mpr hm_pos])
      obtain ⟨_, ⟨α, β, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hcand_ne hlt
      obtain ⟨hVa, hVb⟩ :=
        sampleVariance_pos_of_empiricalCorrelation_pos (lt_trans (mul_pos hH_pos hfactor_pos) hr_gt)
      set ua := centeredPolyFeatureMatrix a h *ᵥ α; set vb := centeredPolyFeatureMatrix b k *ᵥ β
      have hua_var : 0 < sampleVariance ua := by rwa [sampleVariance_centeredPoly_mulVec]
      have hvb_var : 0 < sampleVariance vb := by rwa [sampleVariance_centeredPoly_mulVec]
      refine ⟨standardizeByStd ua, ⟨⟨(sampleStdDev ua)⁻¹ • α, ?_⟩,
          empiricalNormSq_standardizeByStd hua_var⟩,
        standardizeByStd vb, ⟨⟨(sampleStdDev vb)⁻¹ • β, ?_⟩,
          empiricalNormSq_standardizeByStd hvb_var⟩, ?_⟩
      · dsimp only [Ta]; rw [Matrix.mulVecLin_apply, mulVec_smul,
          ← standardizeByStd_eq_inv_sampleStdDev_smul_of_sampleMean_eq_zero
            (sampleMean_centeredPoly_mulVec a h α)]
      · dsimp only [Tb]; rw [Matrix.mulVecLin_apply, mulVec_smul,
          ← standardizeByStd_eq_inv_sampleStdDev_smul_of_sampleMean_eq_zero
            (sampleMean_centeredPoly_mulVec b k β)]
      · rw [empiricalCorrelation_standardizeByStd hua_var hvb_var,
          empiricalCorrelation_centeredPoly_eq]; exact hr_gt.le
    choose u hu v hv huv using hseq
    obtain ⟨u_star, ⟨⟨α_star, hα_star⟩, hu_norm⟩, v_star, ⟨⟨β_star, hβ_star⟩, hv_norm⟩,
      φ, hφ_mono, hφ_lim⟩ :=
      exists_unit_sphere_prod_subseq (LinearMap.range Ta) (LinearMap.range Tb) hu hv
    have hunit_corr : ∀ {x y : Fin n → ℝ},
        x ∈ (LinearMap.range Ta : Set (Fin n → ℝ)) ∩ { x | empiricalNormSq x = 1 } →
        y ∈ (LinearMap.range Tb : Set (Fin n → ℝ)) ∩ { y | empiricalNormSq y = 1 } →
        empiricalCorrelation x y = (n : ℝ)⁻¹ * ∑ i, x i * y i := by
      rintro x y ⟨⟨α', rfl⟩, hx_norm⟩ ⟨⟨β', rfl⟩, hy_norm⟩
      have hx_m : sampleMean (Ta α') = 0 := sampleMean_centeredPoly_mulVec a h α'
      have hy_m : sampleMean (Tb β') = 0 := sampleMean_centeredPoly_mulVec b k β'
      rw [empiricalCorrelation_def, sampleStdDev_def, sampleStdDev_def,
        ← empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hx_m, hx_norm,
        ← empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hy_m, hy_norm,
        Real.sqrt_one, mul_one, div_one, sampleCovariance_def, hx_m, hy_m, Fintype.card_fin]
      simp [div_eq_inv_mul]
    have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (n : ℝ)⁻¹ * ∑ i, p.1 i * p.2 i) := by fun_prop
    have hlim_corr : Tendsto (fun m ↦ empiricalCorrelation (u (φ m)) (v (φ m)))
        atTop (𝓝 (empiricalCorrelation u_star v_star)) := by
      have h1 : (fun m ↦ empiricalCorrelation (u (φ m)) (v (φ m))) =
          fun m ↦ (n : ℝ)⁻¹ * ∑ i, u (φ m) i * v (φ m) i := by
        ext m; exact hunit_corr (hu (φ m)) (hv (φ m))
      rw [h1, hunit_corr ⟨⟨α_star, hα_star⟩, hu_norm⟩ ⟨⟨β_star, hβ_star⟩, hv_norm⟩]
      exact hcont.continuousAt.tendsto.comp hφ_lim
    have hlim_H : Tendsto (fun m : ℕ ↦ H * (1 - 1 / ((φ m : ℝ) + 2))) atTop (𝓝 H) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hmul : Tendsto (fun m : ℕ ↦ H * (1 - 1 / ((φ m : ℝ) + 2))) atTop
          (𝓝 (H * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv)
      rwa [sub_zero, mul_one] at hmul
    have hge : H ≤ empiricalCorrelation u_star v_star :=
      le_of_tendsto_of_tendsto hlim_H hlim_corr (Eventually.of_forall fun m ↦ huv (φ m))
    refine ⟨α_star, β_star, le_antisymm ?_ (empiricalCorrelation_poly_le_sampleHgrKb a b _ _)⟩
    calc H ≤ empiricalCorrelation u_star v_star := hge
      _ = empiricalCorrelation
            (polyFeatureMatrix a h *ᵥ α_star) (polyFeatureMatrix b k *ᵥ β_star) := by
            rw [← hα_star, ← hβ_star]; exact empiricalCorrelation_centeredPoly_eq a b h k _ _

/-- Whenever the unit-variance constraint is feasible, the constrained polynomial least-squares
problem attains its global minimum. -/
theorem exists_constrained_lstsq_minimizer {n : ℕ} (a b : Fin n → ℝ) (h k : ℕ)
    (hfeas : ∃ β : Fin k → ℝ,
      ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1) :
    ∃ (α : Fin h → ℝ) (β : Fin k → ℝ),
      ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1 ∧
      ∀ (α' : Fin h → ℝ) (β' : Fin k → ℝ),
        ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β') = 1 →
        lagrangianObj a b h k α β ≤ lagrangianObj a b h k α' β' := by
  obtain ⟨β_feas, hβ_feas⟩ := hfeas
  have hne : Nonempty (Fin n) := nonempty_of_sampleVariance_pos
    (by linarith : 0 < sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β_feas))
  have : NeZero n := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  set H := sampleHgrKb a b h k
  rcases eq_or_lt_of_le (sampleHgrKb_nonneg a b h k) with hH0 | hH_pos
  · refine ⟨0, β_feas, hβ_feas, fun α' β' hβ' ↦ ?_⟩
    have hH2 : H ^ 2 = 0 := by dsimp only [H]; rw [← hH0]; ring
    linarith [lagrangianObj_zero_left a b h k hβ_feas,
      le_lagrangianObj_of_unit_var a b h k α' β' hβ']
  · obtain ⟨α₀, β₀, hH_eq⟩ := exists_sampleHgrKb_attained a b h k
    obtain ⟨hu₀_pos, hv₀_pos⟩ :=
      sampleVariance_pos_of_empiricalCorrelation_pos (hH_eq ▸ hH_pos)
    obtain ⟨hβ_unit, hobj⟩ := rescaled_witness_unit_and_obj a b α₀ β₀ hu₀_pos hv₀_pos
    rw [← hH_eq] at hobj
    exact ⟨_, _, hβ_unit, fun α' β' hβ' ↦ hobj ▸ le_lagrangianObj_of_unit_var a b h k α' β' hβ'⟩

/-- At any global minimizer `(α, β)` of the constrained polynomial least-squares problem,
`sampleHgrKb a b h k` equals `ProbabilityTheory.empiricalCorrelation (polyFeatureMatrix a h *ᵥ α)
(polyFeatureMatrix b k *ᵥ β)`. -/
theorem sampleHgrKb_eq_corr_of_constrained_minimizer {n : ℕ} {a b : Fin n → ℝ} {h k : ℕ}
    {α : Fin h → ℝ} {β : Fin k → ℝ}
    (hβ : ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β) = 1)
    (hmin : ∀ (α' : Fin h → ℝ) (β' : Fin k → ℝ),
      ProbabilityTheory.sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β') = 1 →
      lagrangianObj a b h k α β ≤ lagrangianObj a b h k α' β') :
    sampleHgrKb a b h k = ProbabilityTheory.empiricalCorrelation
      (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β) := by
  have hne : Nonempty (Fin n) := nonempty_of_sampleVariance_pos
    (by linarith : 0 < sampleVariance (centeredPolyFeatureMatrix b k *ᵥ β))
  have : NeZero n := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  set H := sampleHgrKb a b h k
  set r := empiricalCorrelation (polyFeatureMatrix a h *ᵥ α) (polyFeatureMatrix b k *ᵥ β)
  rcases eq_or_lt_of_le (sampleHgrKb_nonneg a b h k) with hH0 | hH_pos
  · have habs := abs_empiricalCorrelation_poly_le_sampleHgrKb a b α β
    exact hH0.symm.trans (abs_eq_zero.mp (le_antisymm (habs.trans hH0.symm.le) (abs_nonneg _))).symm
  · obtain ⟨α₀, β₀, hH_eq⟩ := exists_sampleHgrKb_attained a b h k
    obtain ⟨hu₀_pos, hv₀_pos⟩ :=
      sampleVariance_pos_of_empiricalCorrelation_pos (hH_eq ▸ hH_pos)
    obtain ⟨hβ_opt, hobj_opt⟩ := rescaled_witness_unit_and_obj a b α₀ β₀ hu₀_pos hv₀_pos
    rw [← hH_eq] at hobj_opt
    have hobj_val : lagrangianObj a b h k α β = 1 - H ^ 2 :=
      le_antisymm ((hmin _ _ hβ_opt).trans_eq hobj_opt)
        (le_lagrangianObj_of_unit_var a b h k α β hβ)
    set u := centeredPolyFeatureMatrix a h *ᵥ α; set w := centeredPolyFeatureMatrix b k *ᵥ β
    have hu_mean : sampleMean u = 0 := sampleMean_centeredPoly_mulVec a h α
    have hw_mean : sampleMean w = 0 := sampleMean_centeredPoly_mulVec b k β
    have hu_pos : 0 < sampleVariance u := by
      refine (sampleVariance_nonneg u).lt_of_ne' fun h0 ↦ ?_
      have hobj1 : lagrangianObj a b h k α β = 1 := by
        rw [lagrangianObj_def]; change empiricalNormSq (u - w) = 1
        rw [eq_zero_of_sampleMean_eq_zero_of_sampleVariance_eq_zero hu_mean h0, zero_sub,
          empiricalNormSq_neg, empiricalNormSq_eq_sampleVariance_of_sampleMean_eq_zero hw_mean, hβ]
      have hH2 : H ^ 2 = 0 := by linarith
      nlinarith
    have hdecomp : lagrangianObj a b h k α β = (sampleStdDev u - r) ^ 2 + (1 - r ^ 2) := by
      rw [lagrangianObj_def]; change empiricalNormSq (u - w) = _
      rw [empiricalNormSq_sub_of_unit_var_right hu_mean hw_mean hu_pos hβ,
        empiricalCorrelation_centeredPoly_eq]
    have hr_sq_le : r ^ 2 ≤ H ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg r) (abs_empiricalCorrelation_poly_le_sampleHgrKb a b α β) 2
    have hdiff_sq : (sampleStdDev u - r) ^ 2 ≤ 0 := by linarith [sq_nonneg (sampleStdDev u - r)]
    have hr_pos : 0 < r := by
      have heq := (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _)))).symm
      rw [heq]; exact (sampleStdDev_pos_iff_sampleVariance_pos u).mpr hu_pos
    have hH_sq_eq : H ^ 2 = r ^ 2 := by linarith [sq_nonneg (sampleStdDev u - r)]
    nlinarith

end SingleLevelHgrKb

end Papers.arxiv_2509_09380

end
