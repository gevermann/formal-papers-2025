module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07911.Defs

import PaperLib.Analysis.ODE.HyperbolicLinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Linear Drift Decay, Pathwise Convolution ODE, and Reflection Invariance

This module formalizes Subsections 4.1 and 4.2 of `arXiv:2502.07911v1` under standard Lean axioms
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, establishing semigroup and
exponential decay bounds for `linearDriftFlow`, sample-path continuity and variation-of-constants
integral equations for `pathwiseStochasticConv`, and equality in law with the reflected forward
convolution `pathwiseForwardConv` under stationary increments.

## Main declarations

- **Linear drift flow**: `linearDriftFlow_add_time`, `continuous_linearDriftFlow`,
  `linearDriftFlow_opNorm_exp_decay`, `linearDriftFlow_exp_decay`.
- **Pathwise stochastic convolution**: `continuous_pathwiseStochasticConv`,
  `pathwiseStochasticConv_integral_eq`.
- **Time reflection (Subsection 4.2)**: `pathwiseForwardConv`, `pathwiseForwardConv_def`,
  `pathwiseForwardConv_zero`, `reflectedDriver`, `reflectedDriver_def`, `reflectedDriver_zero`,
  `pathwiseStochasticConv_eq_forwardConv_reflected`,
  `pathwiseStochasticConv_law_of_stationary_increments`.

## Source correspondence and errata

In `foup_arxiv.tex` (`arXiv:2502.07911v1`), lines 640–685:
- Subsection 4.1 (line 649): pathwise integration by parts for
  $\int_0^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s$ carries a $-$ sign before the drift integral
  `-\int_0^t \Lambda e^{-\Lambda(t-s)} D_s\,\mathrm{d}s`, matching the linear integral equation
  `pathwiseStochasticConv_integral_eq` and reflected forward convolution
  `pathwiseForwardConv`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Shared Analytical and Riemann-Approximation Helpers -/

section SharedHelpers

variable {m : ℕ}

lemma tendsto_const_mul_exp_neg_atTop (C : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, mul_zero] using
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul
      C

lemma tendsto_riemannSum_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (t / (N : ℝ)) • g ((k : ℝ) * t / (N : ℝ)))
      atTop (𝓝 (∫ u in (0 : ℝ)..t, g u)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hg.continuousOn)
    (ε / (2 * (t + 1))) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (t / δ)
  filter_upwards [eventually_ge_atTop (max M 1)] with N hN
  have hN_pos : 0 < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hN))
  have hmesh : t / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]; have := (div_lt_iff₀ hδ_pos).mp hM
    nlinarith [show (M : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr ((le_max_left M 1).trans hN)]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * t / (N : ℝ)
  have hdiff (k : ℕ) : a (k + 1) - a k = t / (N : ℝ) := by dsimp only [a]; push_cast; ring
  have hint_sum : ∫ u in (0 : ℝ)..t, g u = ∑ k ∈ Finset.range N, ∫ u in a k..a (k + 1), g u := by
    rw [show (0 : ℝ) = a 0 by simp [a], show t = a N by dsimp only [a]; field_simp [hN_pos.ne']]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg.intervalIntegrable _ _)).symm
  rw [dist_eq_norm, hint_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  have hbound : ∀ k ∈ Finset.range N,
      ‖(t / (N : ℝ)) • g (a k) - ∫ u in a k..a (k + 1), g u‖ ≤
        (ε / (2 * (t + 1))) * (t / (N : ℝ)) := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hle : a k ≤ a (k + 1) := by dsimp only [a]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ k)
    rw [show (t / (N : ℝ)) • g (a k) = ∫ _ in a k..a (k + 1), g (a k) by
        rw [intervalIntegral.integral_const, hdiff k],
      ← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (t + 1)))
      fun u hu ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hle), hdiff k])
    rw [uIoc_of_le hle] at hu
    have hak : a k ∈ Icc 0 t := ⟨by dsimp only [a]; positivity, by
      dsimp only [a]; rw [div_le_iff₀ hN_pos]
      nlinarith [show (k : ℝ) ≤ N from Nat.cast_le.mpr hk_lt.le]⟩
    have ha1 : a (k + 1) ≤ t := by
      dsimp only [a]; rw [div_le_iff₀ hN_pos]
      nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ N from Nat.cast_le.mpr hk_lt]
    have hdist : dist (a k) u < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le), neg_sub]; linarith [hu.2, hdiff k]
    exact (dist_eq_norm (g (a k)) (g u) ▸
      hδ (a k) hak u ⟨hak.1.trans hu.1.le, hu.2.trans ha1⟩ hdist).le
  calc ∑ k ∈ Finset.range N, ‖(t / (N : ℝ)) • g (a k) - ∫ u in a k..a (k + 1), g u‖
      ≤ ∑ _ ∈ Finset.range N, (ε / (2 * (t + 1))) * (t / (N : ℝ)) := Finset.sum_le_sum hbound
    _ = (ε / (2 * (t + 1))) * t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']
    _ < ε := by
        have ht1 : t / (2 * (t + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith [show (ε / (2 * (t + 1))) * t = ε * (t / (2 * (t + 1))) by ring]

lemma norm_cexp_inner_mul_I_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z x y : E) :
    ‖Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I) - Complex.exp ((⟪y, z⟫ : ℂ) * Complex.I)‖ ≤
      ‖z‖ * ‖x - y‖ := by
  let θ : ℝ := ⟪x - y, z⟫
  have hfact : Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I) - Complex.exp ((⟪y, z⟫ : ℂ) * Complex.I) =
      Complex.exp ((⟪y, z⟫ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2
    simp only [θ, inner_sub_left, Complex.ofReal_sub]; ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq : ‖(↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I - 1 : ℂ)‖ ^ 2 ≤ θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.one_im, mul_zero, sub_zero, mul_one,
      zero_add, add_zero]
    have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
    have hcs1 := Real.sin_sq_add_cos_sq (θ / 2); have hcs2 := Real.sin_sq_add_cos_sq θ
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    nlinarith
  have hle : ‖(↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I - 1 : ℂ)‖ ≤ |θ| := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using Real.sqrt_le_sqrt hsq
  exact hle.trans ((abs_real_inner_le_norm (x - y) z).trans_eq (mul_comm _ _))

lemma aemeasurable_finset_sum_euc {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (s : Finset ι) (f : ι → Ω → EuclideanSpace ℝ (Fin m))
    (hf : ∀ k ∈ s, AEMeasurable (f k) P) : AEMeasurable (fun ω ↦ ∑ k ∈ s, f k ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | insert k s hk ih =>
    rw [show (fun ω ↦ ∑ j ∈ insert k s, f j ω) =
      (fun ω ↦ f k ω) + fun ω ↦ ∑ j ∈ s, f j ω from funext fun ω ↦ Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma continuous_finset_sum_euc {X ι : Type*} [TopologicalSpace X] {m : ℕ}
    (s : Finset ι) (f : ι → X → EuclideanSpace ℝ (Fin m)) (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert k s hk ih =>
    rw [show (fun x ↦ ∑ j ∈ insert k s, f j x) =
      (fun x ↦ f k x) + fun x ↦ ∑ j ∈ s, f j x from funext fun x ↦ Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma map_eq_of_tendsto_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {F G : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {F₀ G₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hF_meas : ∀ n, AEMeasurable (F n) P) (hG_meas : ∀ n, AEMeasurable (G n) P)
    (hF_lim : ∀ ω, Tendsto (fun n ↦ F n ω) atTop (𝓝 (F₀ ω)))
    (hG_lim : ∀ ω, Tendsto (fun n ↦ G n ω) atTop (𝓝 (G₀ ω)))
    (hlaw : ∀ n, P.map (F n) = P.map (G n)) : P.map F₀ = P.map G₀ := by
  have hF₀ := aemeasurable_of_tendsto_metrizable_ae atTop hF_meas (Eventually.of_forall hF_lim)
  have hG₀ := aemeasurable_of_tendsto_metrizable_ae atTop hG_meas (Eventually.of_forall hG_lim)
  have : IsProbabilityMeasure (P.map F₀) := (Measure.isProbabilityMeasure_map_iff hF₀).mpr ‹_›
  have : IsProbabilityMeasure (P.map G₀) := (Measure.isProbabilityMeasure_map_iff hG₀).mpr ‹_›
  apply Measure.ext_of_charFun; ext z
  have hcf (H : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (H₀ : Ω → EuclideanSpace ℝ (Fin m))
      (hHm : ∀ n, AEMeasurable (H n) P) (hH₀ : AEMeasurable H₀ P)
      (hHl : ∀ ω, Tendsto (fun n ↦ H n ω) atTop (𝓝 (H₀ ω))) :
      Tendsto (fun n ↦ charFun (P.map (H n)) z) atTop (𝓝 (charFun (P.map H₀) z)) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)).measurable.comp_aemeasurable
        (hHm n)).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun ω ↦ (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)).continuousAt.tendsto.comp (hHl ω))
    rw [charFun_apply, integral_map hH₀ (by fun_prop)]
    exact hlim.congr' (Eventually.of_forall fun n ↦ by
      dsimp only; rw [charFun_apply, integral_map (hHm n) (by fun_prop)]; rfl)
  have h1 := hcf F F₀ hF_meas hF₀ hF_lim; simp_rw [hlaw] at h1
  exact tendsto_nhds_unique h1 (hcf G G₀ hG_meas hG₀ hG_lim)

end SharedHelpers

/-! ### 2. Linear Drift Decay, Pathwise Convolution ODE, and Reflection (Subsections 4.1–4.2) -/

section ConvolutionAndReflection

variable {m : ℕ}

/-- Semigroup property $e^{-\Lambda (t_1 + t_2)} x = e^{-\Lambda t_1} (e^{-\Lambda t_2} x)$. -/
theorem linearDriftFlow_add_time (Λ : Matrix (Fin m) (Fin m) ℝ) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    linearDriftFlow Λ (t₁ + t₂) x = linearDriftFlow Λ t₁ (linearDriftFlow Λ t₂ x) := by
  rw [linearDriftFlow_def, linearDriftFlow_def, linearDriftFlow_def, neg_add]
  exact ContinuousLinearMap.exp_add_smul_apply _ (-t₁) (-t₂) x

/-- Joint continuity of $(t, x) \mapsto e^{-\Lambda t} x$. -/
theorem continuous_linearDriftFlow (Λ : Matrix (Fin m) (Fin m) ℝ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ linearDriftFlow Λ p.1 p.2 := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp (-t • A) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const' (-A) t).continuousAt).congr
      fun t ↦ by rw [smul_neg, ← neg_smul]
  simpa only [linearDriftFlow_def, Function.comp_def] using
    (hexp.comp continuous_fst).clm_apply continuous_snd

lemma continuous_linearDriftFlow_const (Λ : Matrix (Fin m) (Fin m) ℝ) (u : ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ linearDriftFlow Λ u x :=
  (continuous_linearDriftFlow Λ).comp (continuous_const.prodMk continuous_id)

/-- Exponential operator-norm decay of $e^{-\Lambda t}$ for Hurwitz-stable $-\Lambda$. -/
theorem linearDriftFlow_opNorm_exp_decay {Λ : Matrix (Fin m) (Fin m) ℝ}
    (hΛ : (-Λ).IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (-t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ)‖ ≤
        K * Real.exp (-α * t) := by
  obtain ⟨K, α, hK, hα, hdec⟩ :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff (-Λ)).mpr hΛ).exists_exp_decay
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  have hneg : t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (-Λ) =
      -t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ := by rw [map_neg, smul_neg, ← neg_smul]
  simpa only [hneg] using hdec t ht

/-- Exponential decay $\|e^{-\Lambda t} x\| \le K e^{-\alpha t} \|x\|$ for Hurwitz-stable
$-\Lambda$ (`foup_arxiv.tex`, Subsection 4.1). -/
theorem linearDriftFlow_exp_decay {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : (-Λ).IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin m),
      ‖linearDriftFlow Λ t x‖ ≤ K * Real.exp (-α * t) * ‖x‖ := by
  obtain ⟨K, α, hK, hα, hdec⟩ := linearDriftFlow_opNorm_exp_decay hΛ
  exact ⟨K, α, hK, hα, fun t ht x ↦ by
    rw [linearDriftFlow_def]
    exact (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_mul_of_nonneg_right (hdec t ht) (norm_nonneg x))⟩

lemma hasDerivAt_linearDriftFlow_const (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    HasDerivAt (fun u ↦ linearDriftFlow Λ u x)
      (-(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ) (linearDriftFlow Λ s x)) s := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  have h1 := (hasDerivAt_exp_smul_const' (-A) s).clm_apply (hasDerivAt_const s x)
  have heq : (fun u : ℝ ↦ NormedSpace.exp (u • (-A)) x) = fun u ↦ linearDriftFlow Λ u x :=
    funext fun u ↦ by rw [linearDriftFlow_def, smul_neg, ← neg_smul]
  have hderiv : ((-A) * NormedSpace.exp (s • (-A))) x = -A (linearDriftFlow Λ s x) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply,
      linearDriftFlow_def, smul_neg, ← neg_smul]
  simpa only [heq, hderiv, map_zero, add_zero] using h1

private lemma pathwiseStochasticConv_eq_sub_clm_primitive {Ω : Type*}
    (Λ : Matrix (Fin m) (Fin m) ℝ) (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) {ω : Ω}
    (hD : Continuous (fun s ↦ D s ω)) (s : ℝ) :
    let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
    let F : ℝ → EuclideanSpace ℝ (Fin m) :=
      fun u ↦ ∫ r in (0 : ℝ)..u, linearDriftFlow Λ (-r) (D r ω)
    pathwiseStochasticConv Λ D s ω =
      D s ω - linearDriftFlow Λ s (D 0 ω) - A (linearDriftFlow Λ s (F s)) := by
  intro A F
  have hF_int : IntervalIntegrable (fun r ↦ linearDriftFlow Λ (-r) (D r ω)) volume 0 s :=
    ((continuous_linearDriftFlow Λ).comp (continuous_neg.prodMk hD)).intervalIntegrable 0 s
  have hY : linearDriftFlow Λ s (F s) = ∫ r in (0 : ℝ)..s, linearDriftFlow Λ (s - r) (D r ω) := by
    rw [linearDriftFlow_def, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hF_int]
    exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [← linearDriftFlow_def, ← linearDriftFlow_add_time, sub_eq_add_neg]
  have hY_int : IntervalIntegrable (fun r ↦ linearDriftFlow Λ (s - r) (D r ω)) volume 0 s :=
    ((continuous_linearDriftFlow Λ).comp
      ((continuous_const.sub continuous_id).prodMk hD)).intervalIntegrable 0 s
  rw [pathwiseStochasticConv_def, hY, A.intervalIntegral_comp_comm hY_int]

/-- Continuity of $t \mapsto S_t(\omega)$ whenever the driving path $s \mapsto D_s(\omega)$ is
continuous. -/
theorem continuous_pathwiseStochasticConv {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) {ω : Ω} (hD : Continuous (fun s ↦ D s ω)) :
    Continuous (fun t ↦ pathwiseStochasticConv Λ D t ω) := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  let F : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ ∫ r in (0 : ℝ)..u, linearDriftFlow Λ (-r) (D r ω)
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive
    (fun a b ↦ ((continuous_linearDriftFlow Λ).comp
      (continuous_neg.prodMk hD)).intervalIntegrable a b) 0
  rw [show (fun t ↦ pathwiseStochasticConv Λ D t ω) =
      fun t ↦ D t ω - linearDriftFlow Λ t (D 0 ω) - A (linearDriftFlow Λ t (F t)) from
    funext fun t ↦ pathwiseStochasticConv_eq_sub_clm_primitive Λ D hD t]
  exact (hD.sub ((continuous_linearDriftFlow Λ).comp
    (continuous_id.prodMk continuous_const))).sub
    (A.continuous.comp ((continuous_linearDriftFlow Λ).comp (continuous_id.prodMk hF_cont)))

/-- Pathwise variation-of-constants integral equation
$S_t = D_t - D_0 - \int_0^t \Lambda S_s\,\mathrm{d}s$ (`foup_arxiv.tex`, Subsection 4.1,
lines 642–650) for any continuous driving path $s \mapsto D_s(\omega)$. -/
theorem pathwiseStochasticConv_integral_eq {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) {ω : Ω} (hD : Continuous (fun s ↦ D s ω)) (t : ℝ) :
    pathwiseStochasticConv Λ D t ω = D t ω - D 0 ω -
      ∫ s in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
        (pathwiseStochasticConv Λ D s ω) := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  let g : ℝ → EuclideanSpace ℝ (Fin m) := fun r ↦ linearDriftFlow Λ (-r) (D r ω)
  let F : ℝ → EuclideanSpace ℝ (Fin m) := fun u ↦ ∫ r in (0 : ℝ)..u, g r
  let Y : ℝ → EuclideanSpace ℝ (Fin m) := fun u ↦ linearDriftFlow Λ u (F u)
  let Z : ℝ → EuclideanSpace ℝ (Fin m) := fun u ↦ A (Y u) + linearDriftFlow Λ u (D 0 ω)
  have hcont_g : Continuous g := (continuous_linearDriftFlow Λ).comp (continuous_neg.prodMk hD)
  have hY_deriv (s : ℝ) : HasDerivAt Y (-A (Y s) + D s ω) s := by
    have hF_deriv := intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 s)
      (hcont_g.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_g.continuousAt
    have hE_deriv : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A))
        ((-A) * NormedSpace.exp (-s • A)) s := by
      have h := hasDerivAt_exp_smul_const' (-A) s
      rwa [show (fun u : ℝ ↦ NormedSpace.exp (u • (-A))) =
          fun u ↦ NormedSpace.exp (-u • A) from funext fun u ↦ by rw [smul_neg, ← neg_smul],
        show s • (-A) = -s • A by rw [smul_neg, ← neg_smul]] at h
    have hclm := hE_deriv.clm_apply hF_deriv
    rw [show (fun y : ℝ ↦ (NormedSpace.exp (-y • A)) (F y)) = Y from
      funext fun u ↦ by simp [Y, linearDriftFlow_def, A]] at hclm
    refine hclm.congr_deriv ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply,
      ← linearDriftFlow_def, ← linearDriftFlow_def]
    change -A (linearDriftFlow Λ s (F s)) + linearDriftFlow Λ s (g s) = -A (Y s) + D s ω
    rw [← linearDriftFlow_add_time, add_neg_cancel, linearDriftFlow_zero_time]
  have hZ_deriv (s : ℝ) (_ : s ∈ uIcc 0 t) :
      HasDerivAt Z (A (pathwiseStochasticConv Λ D s ω)) s := by
    refine ((A.hasFDerivAt.comp_hasDerivAt s (hY_deriv s)).add
      (hasDerivAt_linearDriftFlow_const Λ (D 0 ω) s)).congr_deriv ?_
    rw [pathwiseStochasticConv_eq_sub_clm_primitive Λ D hD s]; simp only [map_add, map_sub, map_neg]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hZ_deriv
    ((A.continuous.comp (continuous_pathwiseStochasticConv Λ D hD)).intervalIntegrable 0 t)
  have hZ0 : Z 0 = D 0 ω := by simp [Z, Y, F]
  rw [hftc, hZ0, show Z t = A (Y t) + linearDriftFlow Λ t (D 0 ω) from rfl,
    pathwiseStochasticConv_eq_sub_clm_primitive Λ D hD t]
  abel

/-- Pathwise forward stochastic convolution $\int_0^t e^{-\Lambda u}\,\mathrm{d}D_u
= e^{-\Lambda t} D_t - D_0 + \int_0^t \Lambda e^{-\Lambda u} D_u\,\mathrm{d}u$ obtained by
integration by parts (`foup_arxiv.tex`, Subsection 4.2, lines 668–670). -/
def pathwiseForwardConv {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  linearDriftFlow Λ t (D t ω) - D 0 ω +
    ∫ u in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ (linearDriftFlow Λ u (D u ω))

theorem pathwiseForwardConv_def {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) :
    pathwiseForwardConv Λ D t ω = linearDriftFlow Λ t (D t ω) - D 0 ω +
      ∫ u in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
        (linearDriftFlow Λ u (D u ω)) := by rfl

@[simp, grind =]
theorem pathwiseForwardConv_zero {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    pathwiseForwardConv Λ D 0 ω = 0 := by simp [pathwiseForwardConv]

/-- Time-reflected increment process $\widetilde{D}_u(\omega) = D_t(\omega) - D_{t - u}(\omega)$
(`foup_arxiv.tex`, Subsection 4.2, lines 665–666). -/
def reflectedDriver {Ω : Type*} (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t u : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) := D t ω - D (t - u) ω

theorem reflectedDriver_def {Ω : Type*} (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t u : ℝ)
    (ω : Ω) : reflectedDriver D t u ω = D t ω - D (t - u) ω := by rfl

@[simp, grind =]
theorem reflectedDriver_zero {Ω : Type*} (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) :
    reflectedDriver D t 0 ω = 0 := by simp [reflectedDriver]

/-- Pathwise reflection identity: whenever $s \mapsto D_s(\omega)$ is continuous and
$D_0(\omega) = 0$, `pathwiseStochasticConv Λ D t ω` equals
`pathwiseForwardConv Λ (reflectedDriver D t) t ω`. -/
theorem pathwiseStochasticConv_eq_forwardConv_reflected {Ω : Type*}
    (Λ : Matrix (Fin m) (Fin m) ℝ) (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) {ω : Ω}
    (hD : Continuous (fun s ↦ D s ω)) (hD0 : D 0 ω = 0) (t : ℝ) :
    pathwiseStochasticConv Λ D t ω = pathwiseForwardConv Λ (reflectedDriver D t) t ω := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  have hcont_const : Continuous (fun u ↦ A (linearDriftFlow Λ u (D t ω))) :=
    A.continuous.comp ((continuous_linearDriftFlow Λ).comp (continuous_id.prodMk continuous_const))
  have hint_const : ∫ u in (0 : ℝ)..t, A (linearDriftFlow Λ u (D t ω)) =
      D t ω - linearDriftFlow Λ t (D t ω) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
        (hasDerivAt_linearDriftFlow_const Λ (D t ω) u).neg.congr_deriv (by simp [A]))
      (hcont_const.intervalIntegrable 0 t)]
    simp only [Pi.neg_apply, linearDriftFlow_zero_time]; abel
  have hcont_sub : Continuous (fun u ↦ A (linearDriftFlow Λ u (D (t - u) ω))) :=
    A.continuous.comp ((continuous_linearDriftFlow Λ).comp
      (continuous_id.prodMk (hD.comp (continuous_const.sub continuous_id))))
  have hcomp_eq : (∫ s in (0 : ℝ)..t, A (linearDriftFlow Λ (t - s) (D s ω))) =
      ∫ u in (0 : ℝ)..t, A (linearDriftFlow Λ u (D (t - u) ω)) := by
    simpa only [sub_self, sub_sub_cancel, sub_zero] using intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := t) (fun u ↦ A (linearDriftFlow Λ u (D (t - u) ω))) t
  have hsplit : (∫ u in (0 : ℝ)..t, A (linearDriftFlow Λ u (reflectedDriver D t u ω))) =
      (∫ u in (0 : ℝ)..t, A (linearDriftFlow Λ u (D t ω))) -
        ∫ u in (0 : ℝ)..t, A (linearDriftFlow Λ u (D (t - u) ω)) := by
    rw [show (fun u ↦ A (linearDriftFlow Λ u (reflectedDriver D t u ω))) =
        fun u ↦ A (linearDriftFlow Λ u (D t ω)) - A (linearDriftFlow Λ u (D (t - u) ω)) from
      funext fun u ↦ by rw [reflectedDriver_def, linearDriftFlow_def, map_sub, map_sub,
        ← linearDriftFlow_def, ← linearDriftFlow_def],
      intervalIntegral.integral_sub (hcont_const.intervalIntegrable 0 t)
        (hcont_sub.intervalIntegrable 0 t)]
  rw [pathwiseStochasticConv_def, hD0, linearDriftFlow_zero_vec, sub_zero, hcomp_eq,
    pathwiseForwardConv_def, reflectedDriver_zero, sub_zero, hsplit, hint_const]
  simp only [reflectedDriver_def, sub_self, hD0, sub_zero]; abel

/-- Equality in law $\int_0^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s \stackrel{\mathrm{Law}}{=}
\int_0^t e^{-\Lambda u}\,\mathrm{d}D_u$ whenever $D$ has continuous sample paths with $D_0 = 0$
and its reflected increment process $\widetilde{D}_u = D_t - D_{t - u}$ matches $D$ in
finite-dimensional laws on $[0, t]$ (`foup_arxiv.tex`, Subsection 4.2, lines 665–676). -/
theorem pathwiseStochasticConv_law_of_stationary_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (hD_cont : ∀ ω, Continuous (fun s ↦ D s ω))
    (hD0 : ∀ ω, D 0 ω = 0) (hD_meas : ∀ s : ℝ, AEMeasurable (D s) P) {t : ℝ} (ht : 0 ≤ t)
    (hrefl : ∀ (N : ℕ) (ts : Fin N → ℝ), (∀ k, ts k ∈ Icc 0 t) →
      P.map (fun ω k ↦ reflectedDriver D t (ts k) ω) = P.map (fun ω k ↦ D (ts k) ω)) :
    P.map (pathwiseStochasticConv Λ D t) = P.map (pathwiseForwardConv Λ D t) := by
  let A := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
  let approx (X : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (N : ℕ) (ω : Ω) :
      EuclideanSpace ℝ (Fin m) :=
    linearDriftFlow Λ t (X t ω) - X 0 ω +
      ∑ k ∈ Finset.range N, (t / (N : ℝ)) •
        A (linearDriftFlow Λ ((k : ℝ) * t / (N : ℝ)) (X ((k : ℝ) * t / (N : ℝ)) ω))
  have hlim (X : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (hX : ∀ ω, Continuous (fun s ↦ X s ω))
      (ω : Ω) : Tendsto (fun N ↦ approx X N ω) atTop (𝓝 (pathwiseForwardConv Λ X t ω)) :=
    tendsto_const_nhds.add (tendsto_riemannSum_intervalIntegral
      (A.continuous.comp ((continuous_linearDriftFlow Λ).comp (continuous_id.prodMk (hX ω)))) ht)
  have hrefl_cont (ω : Ω) : Continuous (fun s ↦ reflectedDriver D t s ω) :=
    continuous_const.sub ((hD_cont ω).comp (continuous_const.sub continuous_id))
  have happrox_meas (X : ℝ → Ω → EuclideanSpace ℝ (Fin m))
      (hX_meas : ∀ s : ℝ, AEMeasurable (X s) P) (N : ℕ) : AEMeasurable (approx X N) P :=
    (((continuous_linearDriftFlow_const Λ t).measurable.comp_aemeasurable (hX_meas t)).sub
      (hX_meas 0)).add (aemeasurable_finset_sum_euc (Finset.range N) _ fun k _ ↦
        ((measurable_const_smul _).comp (A.measurable.comp
          (continuous_linearDriftFlow_const Λ _).measurable)).comp_aemeasurable
          (hX_meas ((k : ℝ) * t / (N : ℝ))))
  have hrefl_meas (s : ℝ) : AEMeasurable (reflectedDriver D t s) P :=
    (hD_meas t).sub (hD_meas (t - s))
  have happrox_law (N : ℕ) : P.map (approx (reflectedDriver D t) N) = P.map (approx D N) := by
    let ts : Fin (N + 2) → ℝ := fun idx ↦
      if idx.1 = 0 then 0 else if idx.1 = 1 then t else ((idx.1 - 2 : ℕ) : ℝ) * t / (N : ℝ)
    have hts_mem (idx : Fin (N + 2)) : ts idx ∈ Icc 0 t := by
      have hidx_lt : idx.1 < N + 2 := idx.isLt
      dsimp only [ts]; split_ifs with h0 h1
      · exact ⟨le_rfl, ht⟩
      · exact ⟨ht, le_rfl⟩
      · refine ⟨by positivity, ?_⟩
        rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
        · exfalso; omega
        · rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show idx.1 - 2 ≤ N by omega))
            ht).trans_eq (mul_comm _ _)
    let Φ : (Fin (N + 2) → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) := fun y ↦
      linearDriftFlow Λ t (y ⟨1, by omega⟩) - y ⟨0, by omega⟩ +
        ∑ k : Fin N, (t / (N : ℝ)) •
          A (linearDriftFlow Λ ((k.1 : ℝ) * t / (N : ℝ)) (y ⟨k.1 + 2, by omega⟩))
    have hΦ_cont : Continuous Φ :=
      (((continuous_linearDriftFlow_const Λ t).comp
        (continuous_apply (⟨1, by omega⟩ : Fin (N + 2)))).sub
        (continuous_apply (⟨0, by omega⟩ : Fin (N + 2)))).add
        (continuous_finset_sum_euc Finset.univ (fun (k : Fin N)
          (y : Fin (N + 2) → EuclideanSpace ℝ (Fin m)) ↦ (t / (N : ℝ)) •
            A (linearDriftFlow Λ ((k.1 : ℝ) * t / (N : ℝ)) (y ⟨k.1 + 2, by omega⟩))) fun k _ ↦
          (continuous_const : Continuous fun _ : Fin (N + 2) → EuclideanSpace ℝ (Fin m) ↦
            t / (N : ℝ)).smul (A.continuous.comp ((continuous_linearDriftFlow_const Λ
            ((k.1 : ℝ) * t / (N : ℝ))).comp
              (continuous_apply (⟨k.1 + 2, by omega⟩ : Fin (N + 2))))))
    have hcomp_eq (X : ℝ → Ω → EuclideanSpace ℝ (Fin m)) :
        approx X N = Φ ∘ (fun ω idx ↦ X (ts idx) ω) := by
      ext ω i; simp only [approx, Φ, Function.comp_apply, ← Fin.sum_univ_eq_sum_range]; simp [ts]
    rw [hcomp_eq _, hcomp_eq D,
      ← AEMeasurable.map_map_of_aemeasurable hΦ_cont.measurable.aemeasurable
        (aemeasurable_pi_iff.mpr fun idx ↦ hrefl_meas (ts idx)),
      ← AEMeasurable.map_map_of_aemeasurable hΦ_cont.measurable.aemeasurable
        (aemeasurable_pi_iff.mpr fun idx ↦ hD_meas (ts idx)),
      hrefl (N + 2) ts hts_mem]
  rw [show pathwiseStochasticConv Λ D t = pathwiseForwardConv Λ (reflectedDriver D t) t from
    funext fun ω ↦ pathwiseStochasticConv_eq_forwardConv_reflected Λ D (hD_cont ω) (hD0 ω) t]
  exact map_eq_of_tendsto_charFun (happrox_meas _ hrefl_meas) (happrox_meas D hD_meas)
    (fun ω ↦ hlim _ hrefl_cont ω) (fun ω ↦ hlim D hD_cont ω) happrox_law

end ConvolutionAndReflection

end Papers.arxiv_2502_07911

end
