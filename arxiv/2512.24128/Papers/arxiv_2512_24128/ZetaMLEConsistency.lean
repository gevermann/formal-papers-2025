module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.ZetaScoreAndKernels

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Deterministic Quadratic Taylor Bound and Triangular-Array MLE Consistency (`arXiv:2512.24128v1`)

Formalizes the deterministic second-order Taylor remainder estimate for the Stein kernel
`s ↦ h_s(x, t)` on `[0, 1]`, the resulting `L^2_w([0, 1])` norm bound between the empirical Stein
process `Z_n(·; \widehat{s}_n)` and the linearized helping process `\widetilde{Z}_n(·; s_n)`,
weak consistency `\widehat{s}_n - s_n \to 0` in probability along convergent triangular arrays
`s_n \to s_0 > 1`, and the uniform Chebyshev tail bound for the normalized score sum from
Section 2.1 of Bruno Ebner and Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution
with unknown parameter* (`arXiv:2512.24128v1`), under standard Lean axioms.

## Main declarations

* **Deterministic quadratic Taylor & `L^2_w` bounds**:
  `Papers.arxiv_2512_24128.abs_steinKernel_sub_taylor_le`,
  `Papers.arxiv_2512_24128.norm_toLp_le_of_bound`,
  `Papers.arxiv_2512_24128.norm_empiricalSteinLp_sub_tildeSteinLp_le`.
* **Triangular-array MLE consistency & score tail bound**:
  `Papers.arxiv_2512_24128.tendsto_prob_zetaMLE`,
  `Papers.arxiv_2512_24128.tendsto_prob_sum_zetaScore_sq_bound`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### 1. Deterministic Quadratic Taylor Bounds in `L^2_w([0, 1])` -/

section TaylorBounds

private lemma abs_sub_le_abs_sub_of_mem_segment {x y u : ℝ} (hu : u ∈ segment ℝ x y) :
    |u - x| ≤ |y - x| := by
  have hu_mem : u ∈ uIcc x y := by rwa [segment_eq_uIcc] at hu
  rw [abs_le]
  rcases le_total x y with hle | hle
  · rw [uIcc_of_le hle] at hu_mem
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
  · rw [uIcc_of_ge hle] at hu_mem
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩

/-- Pointwise quadratic Taylor bound on `s ↦ steinKernel s x t` for `t ∈ [0, 1]`. -/
theorem abs_steinKernel_sub_taylor_le (s₀ s₁ : ℝ) (x : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |steinKernel s₁ x t - steinKernel s₀ x t - steinKernelDeriv s₀ x t * (s₁ - s₀)| ≤
      (Real.log 2 ^ 2 * 2 ^ max (max s₀ s₁) 0) * (s₁ - s₀) ^ 2 := by
  let M : ℝ := Real.log 2 ^ 2 * 2 ^ max (max s₀ s₁) 0
  have hg_diff : ∀ u ∈ segment ℝ s₀ s₁,
      |steinKernelDeriv u x t - steinKernelDeriv s₀ x t| ≤ M * |u - s₀| := fun u hu ↦ by
    have hderiv : ∀ v ∈ segment ℝ s₀ u,
        HasDerivWithinAt (fun w ↦ steinKernelDeriv w x t) (steinKernelSecondDeriv v x t)
          (segment ℝ s₀ u) v :=
      fun v _ ↦ (hasDerivAt_steinKernelDeriv v x t).hasDerivWithinAt
    have hbound : ∀ v ∈ segment ℝ s₀ u, ‖steinKernelSecondDeriv v x t‖ ≤ M := fun v hv ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_steinKernelSecondDeriv_le v x ht).trans ?_
      have hv_max : v ≤ max s₀ s₁ := by
        have hmem : v ∈ uIcc s₀ u := by rwa [segment_eq_uIcc] at hv
        have hu_mem : u ∈ uIcc s₀ s₁ := by rwa [segment_eq_uIcc] at hu
        exact hmem.2.trans (sup_le (le_max_left _ _) hu_mem.2)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one_le_two (max_le_max_right 0 hv_max)) (sq_nonneg _)
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_segment s₀ u) (left_mem_segment ℝ s₀ u) (right_mem_segment ℝ s₀ u)
    simpa only [Real.norm_eq_abs] using hle
  let φ : ℝ → ℝ := fun u ↦
    steinKernel u x t - steinKernel s₀ x t - steinKernelDeriv s₀ x t * (u - s₀)
  have hφ_deriv : ∀ u ∈ segment ℝ s₀ s₁,
      HasDerivWithinAt φ (steinKernelDeriv u x t - steinKernelDeriv s₀ x t)
        (segment ℝ s₀ s₁) u := fun u _ ↦ by
    have h1 := hasDerivAt_steinKernel u x t
    have h2 : HasDerivAt (fun w ↦ steinKernelDeriv s₀ x t * (w - s₀))
        (steinKernelDeriv s₀ x t) u := by
      simpa using ((hasDerivAt_id u).sub_const s₀).const_mul (steinKernelDeriv s₀ x t)
    exact ((h1.sub_const _).sub h2).hasDerivWithinAt
  have hφ_bound : ∀ u ∈ segment ℝ s₀ s₁,
      ‖steinKernelDeriv u x t - steinKernelDeriv s₀ x t‖ ≤ M * |s₁ - s₀| := fun u hu ↦ by
    rw [Real.norm_eq_abs]
    exact (hg_diff u hu).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_abs_sub_of_mem_segment hu) (by positivity))
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
    (convex_segment s₀ s₁) (left_mem_segment ℝ s₀ s₁) (right_mem_segment ℝ s₀ s₁)
  have hφ0 : φ s₀ = 0 := by simp [φ]
  rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hres
  calc |φ s₁|
      ≤ (M * |s₁ - s₀|) * |s₁ - s₀| := hres
    _ = (Real.log 2 ^ 2 * 2 ^ max (max s₀ s₁) 0) * (s₁ - s₀) ^ 2 := by
        dsimp only [M]; rw [mul_assoc, ← sq, sq_abs]

/-- Weighted `L^2_w([0, 1])` norm bound from a uniform pointwise bound on `[0, 1]`. -/
theorem norm_toLp_le_of_bound {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {f : ℝ → ℝ}
    (hf : MemLp f 2 (unitIntervalWeightMeasure w)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ C) :
    ‖hf.toLp f‖ ≤ √((unitIntervalWeightMeasure w).real Set.univ) * C := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  rw [Lp.norm_toLp f hf, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hle : ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂unitIntervalWeightMeasure w ≤
      ENNReal.ofReal (C ^ 2) * unitIntervalWeightMeasure w Set.univ := by
    calc ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂unitIntervalWeightMeasure w
        ≤ ∫⁻ _t, ENNReal.ofReal (C ^ 2) ∂unitIntervalWeightMeasure w := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (sq_le_sq'
            (by linarith [abs_nonneg (f t), hbound t ht]) (hbound t ht))
      _ = ENNReal.ofReal (C ^ 2) * unitIntervalWeightMeasure w Set.univ := lintegral_const _
  calc ((∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂unitIntervalWeightMeasure w) ^ (2 : ℝ)⁻¹).toReal
      ≤ ((ENNReal.ofReal (C ^ 2) * unitIntervalWeightMeasure w Set.univ) ^ (2 : ℝ)⁻¹).toReal :=
        ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).ne
          (ENNReal.rpow_le_rpow hle (by positivity))
    _ = √((unitIntervalWeightMeasure w).real Set.univ) * C := by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg C),
          ← Measure.real, Real.mul_rpow (sq_nonneg C) measureReal_nonneg,
          ← one_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hC, mul_comm]

/-- Deterministic `L^2_w` norm bound for `empiricalSteinLp - tildeSteinLp`. -/
theorem norm_empiricalSteinLp_sub_tildeSteinLp_le {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) (n : ℕ) (s₀ s_hat : ℝ)
    (X : Fin n → ℕ) :
    ‖empiricalSteinLp w hw_int n s_hat X - tildeSteinLp w hw_int n s₀ s_hat X‖ ≤
      √((unitIntervalWeightMeasure w).real Set.univ) *
        (Real.log 2 ^ 2 * 2 ^ max (max s₀ s_hat) 0) * √(n : ℝ) * (s_hat - s₀) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalSteinLp_def, tildeSteinLp_def]
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have hsum_diff :
      empiricalSteinLp w hw_int n s_hat X - tildeSteinLp w hw_int n s₀ s_hat X =
        (√(n : ℝ))⁻¹ • ∑ j : Fin n,
          (steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
            (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j)) := by
    rw [empiricalSteinLp_def, tildeSteinLp_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by abel
  rw [hsum_diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have htri : ‖∑ j : Fin n, (steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
        (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j))‖ ≤
      ∑ j : Fin n, ‖steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
        (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j)‖ := norm_sum_le _ _
  have hterm (j : Fin n) :
      ‖steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
          (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j)‖ ≤
        √((unitIntervalWeightMeasure w).real Set.univ) *
          ((Real.log 2 ^ 2 * 2 ^ max (max s₀ s_hat) 0) * (s_hat - s₀) ^ 2) := by
    let f : ℝ → ℝ := fun t ↦
      steinKernel s_hat (X j) t - steinKernel s₀ (X j) t -
        steinKernelDeriv s₀ (X j) t * (s_hat - s₀)
    have hf_mem : MemLp f 2 (unitIntervalWeightMeasure w) :=
      ((memLp_steinKernel w hw_int s_hat (X j)).sub (memLp_steinKernel w hw_int s₀ (X j))).sub
        ((memLp_steinKernelDeriv w hw_int s₀ (X j)).mul_const (s_hat - s₀))
    have hlp_eq : steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
          (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j) = hf_mem.toLp f := by
      refine Lp.ext ?_
      filter_upwards [
        Lp.coeFn_sub (steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j))
          ((s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j)),
        Lp.coeFn_sub (steinKernelLp w hw_int s_hat (X j)) (steinKernelLp w hw_int s₀ (X j)),
        Lp.coeFn_smul (s_hat - s₀) (steinKernelDerivLp w hw_int s₀ (X j)),
        coeFn_steinKernelLp w hw_int s_hat (X j), coeFn_steinKernelLp w hw_int s₀ (X j),
        coeFn_steinKernelDerivLp w hw_int s₀ (X j), hf_mem.coeFn_toLp] with
        t ht1 ht2 ht3 ht4 ht5 ht6 ht7
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ⊢
      rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]; dsimp [f]; ring
    rw [hlp_eq]
    exact norm_toLp_le_of_bound hw_int hf_mem (by positivity) fun t ht ↦
      abs_steinKernel_sub_taylor_le s₀ s_hat (X j) ht
  have hsum_le :
      ∑ j : Fin n, ‖steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
          (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j)‖ ≤
        (n : ℝ) * (√((unitIntervalWeightMeasure w).real Set.univ) *
          ((Real.log 2 ^ 2 * 2 ^ max (max s₀ s_hat) 0) * (s_hat - s₀) ^ 2)) := by
    calc _ ≤ ∑ _j : Fin n, √((unitIntervalWeightMeasure w).real Set.univ) *
          ((Real.log 2 ^ 2 * 2 ^ max (max s₀ s_hat) 0) * (s_hat - s₀) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq_n : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
    have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hstep :
      (√(n : ℝ))⁻¹ * ‖∑ j : Fin n,
          (steinKernelLp w hw_int s_hat (X j) - steinKernelLp w hw_int s₀ (X j) -
            (s_hat - s₀) • steinKernelDerivLp w hw_int s₀ (X j))‖ ≤
        (√(n : ℝ))⁻¹ * ((n : ℝ) * (√((unitIntervalWeightMeasure w).real Set.univ) *
          ((Real.log 2 ^ 2 * 2 ^ max (max s₀ s_hat) 0) * (s_hat - s₀) ^ 2))) :=
    mul_le_mul_of_nonneg_left (htri.trans hsum_le) (inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ)))
  refine hstep.trans_eq ?_
  calc (√(n : ℝ))⁻¹ * ((n : ℝ) * (√((unitIntervalWeightMeasure w).real Set.univ) *
        ((Real.log 2 ^ 2 * 2 ^ max (max s₀ s_hat) 0) * (s_hat - s₀) ^ 2)))
      = ((√(n : ℝ))⁻¹ * (n : ℝ)) * (√((unitIntervalWeightMeasure w).real Set.univ) *
          ((Real.log 2 ^ 2 * 2 ^ max (max s₀ s_hat) 0) * (s_hat - s₀) ^ 2)) := by ring
    _ = √((unitIntervalWeightMeasure w).real Set.univ) *
          (Real.log 2 ^ 2 * 2 ^ max (max s₀ s_hat) 0) * √(n : ℝ) * (s_hat - s₀) ^ 2 := by
        rw [hsq_n]; ring

end TaylorBounds

/-! ### 2. Triangular-Array Consistency of `zetaMLE` and Score Tail Bound -/

section MLEConsistency

private lemma memLp_comp_zipf {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Z : Ω₀ → ℕ} {r : ℝ} (hZ : HasLaw Z (zipfMeasure r) P₀)
    {f : ℕ → ℝ} (hf : MemLp f 2 (zipfMeasure r)) :
    MemLp (fun ω ↦ f (Z ω)) 2 P₀ :=
  (memLp_map_measure_iff Measurable.of_discrete.aestronglyMeasurable hZ.aemeasurable).mp
    (hZ.map_eq.symm ▸ hf)

private lemma integral_comp_zipf {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Z : Ω₀ → ℕ} {r : ℝ} (hZ : HasLaw Z (zipfMeasure r) P₀) (f : ℕ → ℝ) :
    ∫ ω, f (Z ω) ∂P₀ = ∫ x, f x ∂zipfMeasure r := by
  rw [← hZ.map_eq, integral_map hZ.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

private lemma variance_comp_zipf {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {Z : Ω₀ → ℕ} {r : ℝ} (hZ : HasLaw Z (zipfMeasure r) P₀) (f : ℕ → ℝ) :
    variance (fun ω ↦ f (Z ω)) P₀ = variance f (zipfMeasure r) := by
  rw [← hZ.map_eq, variance_map Measurable.of_discrete.aemeasurable hZ.aemeasurable]; rfl

private lemma tendsto_prob_sampleMean_log {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤
        |(n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) -
          negLogDerivZeta (s n)|}) atTop (𝓝 0) := by
  have hI_lim : Tendsto (fun n ↦ zetaFisherInfo (s n)) atTop
      (𝓝 (zetaFisherInfo s₀)) :=
    (contDiffOn_zetaFisherInfo.continuousOn.continuousAt (Ioi_mem_nhds hs₀)).tendsto.comp
      hs_lim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hI_lim.eventually
    (gt_mem_nhds (lt_add_one (zetaFisherInfo s₀))))
  let B : ℝ := max (zetaFisherInfo s₀ + 1) 1
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ ↦ ENNReal.ofReal (B / ((n : ℝ) * δ ^ 2))) atTop (𝓝 0) by
      simpa only [ENNReal.ofReal_zero, mul_zero, div_eq_mul_inv, Pi.inv_apply] using
        ENNReal.tendsto_ofReal
          ((tendsto_natCast_atTop_atTop.atTop_mul_const
            (sq_pos_of_pos hδ)).inv_tendsto_atTop.const_mul B))
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hn)
  have hN₀_le : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hI_le : zetaFisherInfo (s n) ≤ B := (hN₀ n hN₀_le).le.trans (le_max_left _ _)
  let Y : ℕ → Ω n → ℝ := fun j ω ↦ (n : ℝ)⁻¹ * Real.log (X n j ω : ℝ)
  have hY_lp (j : ℕ) (hj : j ∈ Finset.range n) : MemLp (Y j) 2 (P n) :=
    (memLp_comp_zipf (hX_law n j (Finset.mem_range.mp hj))
      (memLp_log_zipfMeasure (hs_gt n))).const_mul _
  have hY_indep : Set.Pairwise ↑(Finset.range n) fun i j ↦ Y i ⟂ᵢ[P n] Y j := fun i hi j hj hij ↦
    ((hindep n).indepFun (show (⟨i, hi⟩ : Finset.range n) ≠ ⟨j, hj⟩ from
      fun h ↦ hij (congrArg Subtype.val h))).comp
      (Measurable.of_discrete (f := fun x : ℕ ↦ (n : ℝ)⁻¹ * Real.log (x : ℝ)))
      (Measurable.of_discrete (f := fun x : ℕ ↦ (n : ℝ)⁻¹ * Real.log (x : ℝ)))
  have hsum_mem : MemLp (∑ j ∈ Finset.range n, Y j) 2 (P n) := memLp_finsetSum' _ hY_lp
  have hvar : variance (∑ j ∈ Finset.range n, Y j) (P n) ≤ B / (n : ℝ) := by
    rw [IndepFun.variance_sum hY_lp hY_indep]
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
        variance (Y j) (P n) = ((n : ℝ)⁻¹) ^ 2 * zetaFisherInfo (s n) := by
      have _ := isProbabilityMeasure_zipfMeasure (hs_gt n)
      rw [show Y j = fun ω ↦ (n : ℝ)⁻¹ * Real.log (X n j ω : ℝ) from rfl, variance_const_mul,
        variance_comp_zipf (hX_law n j (Finset.mem_range.mp hj)) (fun x : ℕ ↦ Real.log (x : ℝ))]
      rw [← variance_add_const Measurable.of_discrete.aestronglyMeasurable
        (-negLogDerivZeta (s n))]
      have hsc : (fun x : ℕ ↦ Real.log (x : ℝ) + -negLogDerivZeta (s n)) =
          fun x : ℕ ↦ -zetaScore (s n) x := by ext x; simp [zetaScore_def]; ring
      rw [hsc, variance_fun_neg, variance_zetaScore_zipfMeasure (hs_gt n)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn_r : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
    calc (n : ℝ) * (((n : ℝ)⁻¹) ^ 2 * zetaFisherInfo (s n))
        = zetaFisherInfo (s n) / (n : ℝ) := by field_simp [hn_r]
      _ ≤ B / (n : ℝ) := div_le_div_of_nonneg_right hI_le (Nat.cast_nonneg n)
  have hmean : (P n)[∑ j ∈ Finset.range n, Y j] = negLogDerivZeta (s n) := by
    have hY_int (j : ℕ) (hj : j ∈ Finset.range n) : Integrable (Y j) (P n) :=
      (hY_lp j hj).integrable one_le_two
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ hY_int]
    have ht (j : ℕ) (hj : j ∈ Finset.range n) :
        ∫ ω, Y j ω ∂P n = (n : ℝ)⁻¹ * negLogDerivZeta (s n) := by
      dsimp only [Y]
      rw [integral_const_mul,
        integral_comp_zipf (hX_law n j (Finset.mem_range.mp hj)) (fun x : ℕ ↦ Real.log (x : ℝ)),
        integral_log_zipfMeasure (hs_gt n)]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hn_pos).ne', one_mul]
  have hcheb := meas_ge_le_variance_div_sq hsum_mem hδ
  have hset : {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) -
        negLogDerivZeta (s n)|} =
      {ω | δ ≤ |(∑ j ∈ Finset.range n, Y j) ω - (P n)[∑ j ∈ Finset.range n, Y j]|} := by
    ext ω; rw [hmean]
    simp only [Set.mem_ofPred_eq, Finset.sum_apply, Y, ← Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
  rw [hset]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (div_le_div_of_nonneg_right hvar (sq_nonneg δ)).trans_eq (by ring)

/-- Consistency of `zetaMLE` along any triangular array `s n → s₀ > 1`. -/
theorem tendsto_prob_zetaMLE {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤ |zetaMLE n (fun j ↦ X n j.1 ω) - s n|})
      atTop (𝓝 0) := by
  let y₀ := negLogDerivZeta s₀
  have hy₀ : 0 < y₀ := negLogDerivZeta_pos hs₀
  let a := y₀ / 2
  let b := 2 * y₀
  have ha : 0 < a := half_pos hy₀
  have hinv_cont : ContinuousOn invNegLogDerivZeta (Set.Icc a b) :=
    continuousOn_invNegLogDerivZeta.mono fun _ h ↦ lt_of_lt_of_le ha h.1
  have hy_lim : Tendsto (fun n ↦ negLogDerivZeta (s n)) atTop (𝓝 y₀) :=
    (contDiffOn_negLogDerivZeta.continuousOn.continuousAt
      (Ioi_mem_nhds hs₀)).tendsto.comp hs_lim
  have hlog_lim := tendsto_prob_sampleMean_log hs_gt hs_lim hs₀ hindep hX_law
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hinv_cont) ε hε
  let δ' := min δ (y₀ / 4)
  have hδ' : 0 < δ' := lt_min hδ_pos (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlog_lim δ' hδ')
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hy_lim.eventually (Metric.ball_mem_nhds y₀ (by positivity : 0 < y₀ / 4))] with
    n hyn
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hyn_mem : negLogDerivZeta (s n) ∈ Set.Icc a b := by
    rw [Real.dist_eq, abs_lt] at hyn
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hL_mem : (n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) ∈ Set.Icc a b := by
    rw [abs_lt] at hlt
    rw [Real.dist_eq, abs_lt] at hyn
    have h1 := min_le_right δ (y₀ / 4)
    exact ⟨by dsimp [a, δ'] at *; linarith, by dsimp [b, δ'] at *; linarith⟩
  have hdist : dist ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ))
      (negLogDerivZeta (s n)) < δ := by
    rw [Real.dist_eq]
    exact hlt.trans_le (min_le_left _ _)
  have hm := hδ _ hL_mem _ hyn_mem hdist
  rw [Real.dist_eq, ← zetaMLE_def, invNegLogDerivZeta_negLogDerivZeta (hs_gt n)] at hm
  exact lt_irrefl ε (lt_of_le_of_lt hω hm)

/-- Uniform Chebyshev tail bound for the normalized score sum `n⁻¹/² ∑ u(X_{n,j}; s_n)` along
a convergent triangular array `s n → s₀ > 1`. -/
theorem tendsto_prob_sum_zetaScore_sq_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∃ B > 0, ∀ᶠ n in atTop, ∀ ε > 0,
      (P n).real {ω | ε ≤ |(√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} ≤
        B / ε ^ 2 := by
  have hI_lim : Tendsto (fun n ↦ zetaFisherInfo (s n)) atTop
      (𝓝 (zetaFisherInfo s₀)) :=
    (contDiffOn_zetaFisherInfo.continuousOn.continuousAt (Ioi_mem_nhds hs₀)).tendsto.comp
      hs_lim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hI_lim.eventually
    (gt_mem_nhds (lt_add_one (zetaFisherInfo s₀))))
  let B : ℝ := max (zetaFisherInfo s₀ + 1) 1
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn ε hε
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hn)
  have hI_le : zetaFisherInfo (s n) ≤ B :=
    (hN₀ n ((le_max_left N₀ 1).trans hn)).le.trans (le_max_left _ _)
  let Y : ℕ → Ω n → ℝ := fun j ω ↦ (√(n : ℝ))⁻¹ * zetaScore (s n) (X n j ω)
  have hY_lp (j : ℕ) (hj : j ∈ Finset.range n) : MemLp (Y j) 2 (P n) :=
    (memLp_comp_zipf (hX_law n j (Finset.mem_range.mp hj))
      (memLp_zetaScore_zipfMeasure (hs_gt n))).const_mul _
  have hY_indep : Set.Pairwise ↑(Finset.range n) fun i j ↦ Y i ⟂ᵢ[P n] Y j := fun i hi j hj hij ↦
    ((hindep n).indepFun (show (⟨i, hi⟩ : Finset.range n) ≠ ⟨j, hj⟩ from
      fun h ↦ hij (congrArg Subtype.val h))).comp
      (Measurable.of_discrete (f := fun x : ℕ ↦ (√(n : ℝ))⁻¹ * zetaScore (s n) x))
      (Measurable.of_discrete (f := fun x : ℕ ↦ (√(n : ℝ))⁻¹ * zetaScore (s n) x))
  have hsum_mem : MemLp (∑ j ∈ Finset.range n, Y j) 2 (P n) := memLp_finsetSum' _ hY_lp
  have hmean : (P n)[∑ j ∈ Finset.range n, Y j] = 0 := by
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun j hj ↦ (hY_lp j hj).integrable one_le_two]
    exact Finset.sum_eq_zero fun j hj ↦ by
      dsimp only [Y]
      rw [integral_const_mul,
        integral_comp_zipf (hX_law n j (Finset.mem_range.mp hj)) (zetaScore (s n)),
        integral_zetaScore_zipfMeasure (hs_gt n), mul_zero]
  have hvar : variance (∑ j ∈ Finset.range n, Y j) (P n) ≤ B := by
    rw [IndepFun.variance_sum hY_lp hY_indep]
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
        variance (Y j) (P n) = ((√(n : ℝ))⁻¹) ^ 2 * zetaFisherInfo (s n) := by
      dsimp only [Y]
      rw [variance_const_mul,
        variance_comp_zipf (hX_law n j (Finset.mem_range.mp hj)) (zetaScore (s n)),
        variance_zetaScore_zipfMeasure (hs_gt n)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hn_pos).ne', one_mul]
    exact hI_le
  have hcheb := meas_ge_le_variance_div_sq hsum_mem hε
  have hset : {ω | ε ≤ |(√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} =
      {ω | ε ≤ |(∑ j ∈ Finset.range n, Y j) ω - (P n)[∑ j ∈ Finset.range n, Y j]|} := by
    ext ω; rw [hmean]
    simp only [Set.mem_ofPred_eq, sub_zero, Finset.sum_apply, Y, ← Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range]
  rw [← hset, ← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top] at hcheb
  rw [← Measure.real,
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg ε))] at hcheb
  exact hcheb.trans (div_le_div_of_nonneg_right hvar (sq_nonneg ε))

end MLEConsistency

end Papers.arxiv_2512_24128
