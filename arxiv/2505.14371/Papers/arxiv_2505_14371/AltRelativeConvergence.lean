module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14371.AltAbsoluteConvergence

import Papers.arxiv_2505_14371.GeneralConvergence
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Convergence under `(Alt)` Schedule and Relative Noise without Cocoercivity

Formalization of Section 5 and Appendix G of `arXiv:2505.14371v1` (*Layer-wise Quantization for
Quantized Optimistic Dual Averaging*):

1. **Power-moment self-bounding (`lem_weird_alt`)**: internal proof of Lemma G.1
   (`\label{lem:weird}`, [Hsieh et al. 2022, Lemma 21]) via probability-measure Jensen's
   inequality (`ConvexOn.map_integral_le`) and finite convex sum inequality
   (`ConvexOn.map_sum_le`).
2. **Relative-noise `(Alt)` moment bounds (`lem_key_inequalities_relative`)**: Lemma G.2,
bounding $\mathbb{E}[(1 + \lambda_T)^{1/2+\hat{q}}]$,
   $\mathbb{E}[\sqrt{1 + \lambda_T}]$, weighted squared operator norms, and $\mathbb{E}[\mu_T]$
   independently of $T$ when $\hat{q} \in (0, 1/4]$.
3. **Ghost Dual Averaging and $\mathcal{O}(1 / T)$ convergence**: Hilbert-projected Ghost Dual
   Averaging on $\overline{B}(X_1, D)$ (`ghost_da_rel_noise_sup_le`), master stage-oracle theorem
   (`rel_noise_alt_master_convergence`), uncompressed and layer-wise quantized Theorem 5.2
   (`them_relative_A_uncompressed`, `them_relative_A`), and genuinely heterogeneous multi-stage
   specialization (`them_relative_A_multistage`, `avgQuantVar_eq_sup'_of_const_active`), with
   Appendix G errata counterexamples in `AltRelativeExamples` and `AltAbsoluteConvergence`.

## Main declarations

- **Power-moment and `(Alt)` relative-noise moment bounds**:
  `Papers.arxiv_2505_14371.lem_weird_alt`,
  `Papers.arxiv_2505_14371.lem_key_inequalities_relative`.
- **Ghost Dual Averaging and $\mathcal{O}(1 / T)$ convergence**:
  `Papers.arxiv_2505_14371.ghost_da_rel_noise_sup_le`,
  `Papers.arxiv_2505_14371.altRelNoiseBound`,
  `Papers.arxiv_2505_14371.altRelNoiseBound_def`,
  `Papers.arxiv_2505_14371.rel_noise_alt_master_convergence`,
  `Papers.arxiv_2505_14371.them_relative_A_uncompressed`,
  `Papers.arxiv_2505_14371.them_relative_A`,
  `Papers.arxiv_2505_14371.avgQuantVar_eq_sup'_of_const_active`,
  `Papers.arxiv_2505_14371.them_relative_A_multistage`.

## Source correspondence

- `asb_model.tex`: `\label{assumption:almostsure}`,
  `\label{relnoisealt}` (Theorem 5.2).
- `appendix.tex`: `\label{sec:rel_alt}`, `\label{lem:weird}` (Lemma G.1),
  `\label{lem:key_inequalities_relative}` (Lemma G.2).

## Formalization notes

- `arXiv:2505.14371v1`, `appendix.tex`, lines 1303–1305:
  omits $\hat{q} \in (0, 1/4]$ in the statement and prints $1 / (2 q)$ instead of $1 / (2 \hat{q})$
  (corrected to $\hat{q}$ in lines 1337–1341); line 1322 prints $V_{k, t+1/2}$ on the left-hand side
  instead of $\hat{V}_{k, t+1/2}$; line 1341 prints $\sum_{t=1}^T \|X_t - X_{t+1}\|^2 \le
  \sum_{t=1}^T \|X_t - X_{t+1}\|^2 / (8 \eta_t)$ instead of multiplying by $8$.
- `arXiv:2505.14371v1`, `asb_model.tex`, line 37 and `appendix.tex`, line 1350: display a
  numerator $(\sigma_R \overline{\varepsilon_Q} +
  \overline{\varepsilon_Q} + \sigma_R) D^4$ that vanishes when $\sigma_R =
  \overline{\varepsilon_Q} = 0$, whereas noiseless `(Alt)` QODA at $T = K = 1$ has strictly positive
  restricted gap (`errata_rel_noise_alt_zero_numerator_counterexample` in `AltRelativeExamples`).
  Moreover, on heterogeneous multi-stage schedules one can have
  `avgQuantVar < εQ_sup` (cf. `errata_rel_noise_avgQuantVar_vs_step_sup_counterexample` in
  `GeneralConvergence`), and step-wise relative variance bounding in `them_relative_A_multistage`
  uses the active-stage supremum `εQ_sup` (which collapses to `avgQuantVar` when all active stage
  variances are equal, `avgQuantVar_eq_sup'_of_const_active`).
-/

public section
noncomputable section

open scoped BigOperators RealInnerProductSpace Topology MeasureTheory Papers.arxiv_2505_14371
open MeasureTheory Filter
open Finset (Icc)
open Real (sqrt)
open GameTheory (hilbertProjection hilbertProjection_mem lipschitzWith_one_hilbertProjection)

namespace Papers.arxiv_2505_14371

private lemma sum_stage_filter_card_mul {R : ℕ} {J_st : Fin R → ℕ}
    (stage : ℕ → Σ m : Fin R, Fin (J_st m)) (εQ : ∀ m : Fin R, Fin (J_st m) → ℝ) (T : ℕ) :
    (∑ m : Fin R, ∑ j : Fin (J_st m),
      (((Icc 1 T).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ) * εQ m j) =
      ∑ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2 := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Icc 1 T)
    (t := (Finset.univ : Finset (Σ m : Fin R, Fin (J_st m))))
    (g := stage) (f := fun t ↦ εQ (stage t).1 (stage t).2)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : (∑ t ∈ (Icc 1 T).filter (fun t ↦ stage t = ⟨m, j⟩), εQ (stage t).1 (stage t).2) =
      ∑ _ ∈ (Icc 1 T).filter (fun t ↦ stage t = ⟨m, j⟩), εQ m j :=
    Finset.sum_congr rfl fun t ht ↦
      congrArg (fun p : Σ m : Fin R, Fin (J_st m) ↦ εQ p.1 p.2) (Finset.mem_filter.mp ht).2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

private lemma sumIntegrable {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (μ : Measure α) (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sumIntegral {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure α) (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s)) (sumIntegrable μ s hs), ih hs]

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_sm : StronglyMeasurable f) (hg_sm : StronglyMeasurable g)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧
      (∫ ω, f ω * g ω ∂μ) ≤ sqrt (∫ ω, f ω ^ 2 ∂μ) * sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hfg_i : Integrable (fun ω ↦ f ω * g ω) μ :=
    ((hf2.add hg2).div_const 2).mono' (hf_sm.mul hg_sm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn ω) (hg_nn ω))]
        nlinarith [sq_nonneg (f ω - g ω)])
  refine ⟨hfg_i, ?_⟩
  set A := ∫ ω, f ω ^ 2 ∂μ; set B := ∫ ω, g ω ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hae : (fun ω ↦ f ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hf2).mp hA0.symm
    have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 := by
      filter_upwards [hae] with ω hω
      have hf0 : f ω = 0 := sq_eq_zero_iff.mp hω
      simp [hf0]
    rw [integral_congr_ae hfg0]; simp [← hA0]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hae : (fun ω ↦ g ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg2).mp hB0.symm
      have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 := by
        filter_upwards [hae] with ω hω
        have hg0 : g ω = 0 := sq_eq_zero_iff.mp hω
        simp [hg0]
      rw [integral_congr_ae hfg0]; simp [← hB0]
    · have hpt : ∀ ω, 2 * sqrt B * sqrt A * (f ω * g ω) ≤ B * f ω ^ 2 + A * g ω ^ 2 :=
        fun ω ↦ by
          nlinarith [sq_nonneg (sqrt B * f ω - sqrt A * g ω), Real.sq_sqrt hA_pos.le,
            Real.sq_sqrt hB_pos.le]
      have hi := integral_mono (hfg_i.const_mul _) ((hf2.const_mul B).add (hg2.const_mul A))
        fun ω ↦ show 2 * sqrt B * sqrt A * (f ω * g ω) ≤ B * f ω ^ 2 + A * g ω ^ 2 from hpt ω
      have hadd_eq : (∫ x, ((fun x ↦ B * f x ^ 2) + fun x ↦ A * g x ^ 2) x ∂μ) =
          B * A + A * B := by
        simp only [Pi.add_apply]
        rw [integral_add (hf2.const_mul B) (hg2.const_mul A), integral_const_mul,
          integral_const_mul]
      rw [integral_const_mul, hadd_eq] at hi
      have hmul : 2 * sqrt B * sqrt A * (∫ ω, f ω * g ω ∂μ) ≤
          2 * sqrt B * sqrt A * (sqrt A * sqrt B) := by
        nlinarith [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]
      exact le_of_mul_le_mul_left hmul (by positivity)

/-! ### 1. Power-Moment Self-Bounding and `(Alt)` Relative-Noise Moment Bounds -/

section RelativeMomentBounds

/-- Lemma G.1 (`\label{lem:weird}`, [Hsieh et al. 2022, Lemma 21]): if $p > r > 0$, $s \ge 0$, and
nonnegative random variables $(a_1, \dots, a_N)$ satisfy
$\sum_{i=1}^N \mathbb{E}[a_i^p] \le s \sum_{i=1}^N \mathbb{E}[a_i^r]$, then
$\sum_{i=1}^N \mathbb{E}[a_i^p] \le N s^{p / (p - r)}$ and
$\sum_{i=1}^N \mathbb{E}[a_i^r] \le N s^{r / (p - r)}$. -/
theorem lem_weird_alt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {p r s : ℝ} (hr_pos : 0 < r) (hrp : r < p) (hs : 0 ≤ s)
    (a : Fin N → Ω → ℝ) (ha_nn : ∀ i ω, 0 ≤ a i ω) (ha_sm : ∀ i, AEStronglyMeasurable (a i) μ)
    (ha_int : ∀ i, Integrable (fun ω ↦ a i ω ^ p) μ)
    (hle : (∑ i : Fin N, ∫ ω, a i ω ^ p ∂μ) ≤ s * ∑ i : Fin N, ∫ ω, a i ω ^ r ∂μ) :
    (∑ i : Fin N, ∫ ω, a i ω ^ p ∂μ) ≤ (N : ℝ) * s ^ (p / (p - r)) ∧
      (∑ i : Fin N, ∫ ω, a i ω ^ r ∂μ) ≤ (N : ℝ) * s ^ (r / (p - r)) := by
  by_cases hN : N = 0
  · subst hN; simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hpr_ge1 : 1 ≤ p / r := by rw [one_le_div hr_pos]; exact hrp.le
  have hconv : ConvexOn ℝ (Set.Ici 0) fun x : ℝ ↦ x ^ (p / r) := convexOn_rpow hpr_ge1
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (p / r)) (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
  let Y : Fin N → Ω → ℝ := fun i ω ↦ a i ω ^ r
  have hYr_int : ∀ i, Integrable (Y i) μ := fun i ↦ by
    have hsm : AEStronglyMeasurable (Y i) μ :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hr_pos.le).comp_aestronglyMeasurable (ha_sm i)
    refine ((integrable_const (1 : ℝ)).add (ha_int i)).mono' hsm (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (ha_nn i ω) _)]
    rcases le_total (a i ω) 1 with h1 | h1
    · linarith [Real.rpow_le_one (ha_nn i ω) h1 hr_pos.le,
        Real.rpow_nonneg (ha_nn i ω) p]
    · linarith [Real.rpow_le_rpow_of_exponent_le h1 hrp.le]
  have hYpow_eq : ∀ i, (fun ω ↦ Y i ω ^ (p / r)) = fun ω ↦ a i ω ^ p := fun i ↦ funext fun ω ↦
    by dsimp only [Y]; rw [← Real.rpow_mul (ha_nn i ω)]; congr 1; field_simp [hr_pos.ne']
  have hjensen : ∀ i, (∫ ω, a i ω ^ r ∂μ) ^ (p / r) ≤ ∫ ω, a i ω ^ p ∂μ := fun i ↦ by
    have hi : (∫ ω, Y i ω ∂μ) ^ (p / r) ≤ ∫ ω, Y i ω ^ (p / r) ∂μ :=
      hconv.map_integral_le hcont isClosed_Ici
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (ha_nn i ω) r) (hYr_int i)
        (by change Integrable (fun ω ↦ Y i ω ^ (p / r)) μ; rw [hYpow_eq i]; exact ha_int i)
    rwa [hYpow_eq i] at hi
  let Er : Fin N → ℝ := fun i ↦ ∫ ω, a i ω ^ r ∂μ
  have hEr_nn : ∀ i, 0 ≤ Er i := fun i ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (ha_nn i ω) r
  let Sr : ℝ := ∑ i : Fin N, Er i
  have hSr_nn : 0 ≤ Sr := Finset.sum_nonneg fun i _ ↦ hEr_nn i
  let x : ℝ := Sr / (N : ℝ)
  have hx_nn : 0 ≤ x := div_nonneg hSr_nn hN_pos.le
  have hsum_j := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin N ↦ 1 / (N : ℝ))
    (p := Er) (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, hN_pos.ne'])
    (fun i _ ↦ hEr_nn i)
  have havg_eq : (∑ i : Fin N, (1 / (N : ℝ)) • Er i) = x := by
    simp only [smul_eq_mul, ← Finset.mul_sum]; dsimp only [x, Sr]; ring
  have hpow_le : x ^ (p / r) ≤ s * x := by
    calc x ^ (p / r) ≤ ∑ i : Fin N, (1 / (N : ℝ)) • (Er i ^ (p / r)) := by
          simpa only [havg_eq] using hsum_j
      _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, a i ω ^ p ∂μ := by
          simp only [smul_eq_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hjensen i) (by positivity)
      _ ≤ (1 / (N : ℝ)) * (s * Sr) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = s * x := by dsimp only [x]; ring
  have hSr_le : Sr ≤ (N : ℝ) * s ^ (r / (p - r)) := by
    rw [show Sr = (N : ℝ) * x by dsimp only [x]; field_simp [hN_pos.ne']]
    refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
    rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
    · rw [← hx0]; exact Real.rpow_nonneg hs _
    · have hexp_pos : 0 < (p - r) / r := div_pos (sub_pos.mpr hrp) hr_pos
      have hx_sub : x ^ ((p - r) / r) ≤ s := by
        rw [show (p - r) / r = p / r - 1 by field_simp [hr_pos.ne'], Real.rpow_sub hx_pos,
          Real.rpow_one, div_le_iff₀ hx_pos]
        exact hpow_le
      calc x = (x ^ ((p - r) / r)) ^ (r / (p - r)) := by
            conv_lhs => rw [← Real.rpow_one x]
            rw [← Real.rpow_mul hx_pos.le]; congr 1
            field_simp [hr_pos.ne', (sub_pos.mpr hrp).ne']
        _ ≤ s ^ (r / (p - r)) := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hx_sub
            (div_pos hr_pos (sub_pos.mpr hrp)).le
  refine ⟨?_, hSr_le⟩
  refine hle.trans ((mul_le_mul_of_nonneg_left hSr_le hs).trans ?_)
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [zero_mul]; exact mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg le_rfl _)
  · rw [mul_left_comm,
      show (N : ℝ) * (s * s ^ (r / (p - r))) = (N : ℝ) * (s ^ (1 : ℝ) * s ^ (r / (p - r))) by
        rw [Real.rpow_one],
      ← Real.rpow_add hs_pos,
      show 1 + r / (p - r) = p / (p - r) by field_simp [(sub_pos.mpr hrp).ne']; ring]

/-- Lemma G.2: under almost-sure sample boundedness
$\|G(s, x, \omega_0)\| \le J_{\mathrm{eff}}$, relative stagewise variance bounded by
$\sigma_{\mathrm{eff}}$, and $\hat{q} \in (0, 1/4]$, the `(Alt)` closed-loop schedule satisfies
$T$-independent moment bounds on $(1 + \lambda_T)^{1/2+\hat{q}}$, $\sqrt{1 + \lambda_T}$,
weighted squared operator norms, and $\mu_T$. -/
theorem lem_key_inequalities_relative {E Ω₀ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    [IsProbabilityMeasure μ₀] {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (X1 xStar : E)
    {qHat L D σ_eff J_eff : ℝ} (hq0 : 0 < qHat) (hq : qHat ≤ 1 / 4) {A : E → E}
    {G : ℕ → E → Ω₀ → E} (hmono : IsMonotoneOperator A) (hsol : IsVISolution A xStar)
    (hL : IsLipschitzOperator L A) (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff)
    (hD_sol : ‖X1 - xStar‖ ≤ D) (hσ_nn : 0 ≤ σ_eff)
    (hrel : ∀ t ∈ Icc 1 T, ∀ x : E,
      (∫ ω₀, ‖G (t - 1) x ω₀ - A x‖ ^ 2 ∂μ₀) ≤ σ_eff * ‖A x‖ ^ 2) :
    let μT := runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T
    let vhat := altQodaFeedback (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
      (stageBatchOracle K G)
    let X := altQodaPrimalX (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
      (stageBatchOracle K G)
    let xhalf := altQodaMidpointX (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
      (stageBatchOracle K G)
    let γ := fun ω t ↦ altGamma (vhat ω) qHat t
    let a := altNormBoundA L D
    let b := altNormBoundB L D J_eff 0
    let C_rel := (1 + σ_eff / (K : ℝ)) * (a + b) + 1
    Integrable (fun ω ↦ (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 + qHat)) μT ∧
    Integrable (fun ω ↦ sqrt (1 + cumFeedbackSq (vhat ω) T)) μT ∧
    Integrable (fun ω ↦ cumDiffSq (X ω) T) μT ∧
    (∫ ω, (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 + qHat) ∂μT) ≤
      C_rel ^ (1 + 1 / (2 * qHat)) ∧
    (∫ ω, sqrt (1 + cumFeedbackSq (vhat ω) T) ∂μT) ≤ C_rel ^ (1 / (2 * qHat)) ∧
    (∫ ω, (∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) ∂μT) ≤
      a * C_rel ^ (1 / (2 * qHat)) + b ∧
    (∫ ω, cumDiffSq (X ω) T ∂μT) ≤ 8 * a * C_rel ^ (1 / (2 * qHat)) + 8 * b := by
  intro μT vhat X xhalf γ a b C_rel
  have hq_half : qHat ≤ 1 / 2 := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint := altQoda_stage_integrability (K := K) (T := T) X1 hq_half hL hreg
  have hi_q : Integrable (fun ω ↦ (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 + qHat)) μT :=
    hint.2.2.2.2.2.2 (by linarith) (by linarith)
  have hi_sqrt : Integrable (fun ω ↦ sqrt (1 + cumFeedbackSq (vhat ω) T)) μT := by
    simpa only [← Real.sqrt_eq_rpow] using
      hint.2.2.2.2.2.2 (r := 1 / 2) (by norm_num) (by norm_num)
  have hi_mu : Integrable (fun ω ↦ cumDiffSq (X ω) T) μT := (hint.2.2.2.1 T).2.2.1
  have hsum := expected_sum_sq_norm_alt_le hK hT X1 xStar hq0.le hq hmono hsol hL hreg hJ
    hD_sol
  have hmart := altQoda_martingale_identities (T := T) hK X1 X1 hq_half hL hreg
  have hvar_rel := (hmart.2.2.2.2 (c₁ := σ_eff) (c₂ := fun _ ↦ 0) fun t ht x ↦ by
    simpa only [add_zero] using hrel t ht x).2.2
  have hγv_i : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ γ ω t * ‖avgFeedback (vhat ω) t‖ ^ 2) μT :=
    fun t ht ↦ by
      have hsm : StronglyMeasurable (fun ω ↦ avgFeedback (vhat ω) t) := by
        rw [show (fun ω ↦ avgFeedback (vhat ω) t) =
            fun ω ↦ (avgFeedback (vhat ω) t - A (xhalf ω t)) + A (xhalf ω t) by ext ω; abel]
        exact (hint.2.1 t ht).1.add (hL.continuous.comp_stronglyMeasurable (hint.1 t).1)
      exact (hint.2.1 t ht).2.2.mono'
        ((hint.2.2.2.2.1 t).2.stronglyMeasurable.mul
          (hsm.norm.measurable.pow_const 2).stronglyMeasurable).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (altGamma_pos _ _ _).le,
            abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_left (sq_nonneg _) (altGamma_le_one _ hq_half _))
  have hγA_i : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ γ ω t * ‖A (xhalf ω t)‖ ^ 2) μT :=
    fun t _ ↦ (hint.1 t).2.2.mono'
      ((hint.2.2.2.2.1 t).2.stronglyMeasurable.mul
        ((hL.continuous.comp_stronglyMeasurable (hint.1 t).1).norm.measurable.pow_const
          2).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (altGamma_pos _ _ _).le,
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (altGamma_le_one _ hq_half _))
  have hsum_v_le : (∫ ω, (∑ t ∈ Icc 1 T, γ ω t * ‖avgFeedback (vhat ω) t‖ ^ 2) ∂μT) ≤
      (1 + σ_eff / (K : ℝ)) * ∫ ω, (∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) ∂μT := by
    rw [sumIntegral μT (Icc 1 T) hγv_i, sumIntegral μT (Icc 1 T) hγA_i, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hv := hvar_rel t ht
    have hmul := hv.2
    simp only [zero_div, zero_mul, add_zero] at hmul
    linarith [hv.1]
  have hpt_lb : ∀ ω, (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 + qHat) ≤
      (∑ t ∈ Icc 1 T, γ ω t * ‖avgFeedback (vhat ω) t‖ ^ 2) + 1 := fun ω ↦ by
    set lam := cumFeedbackSq (vhat ω) T
    have hlam0 : 0 ≤ lam := cumFeedbackSq_nonneg _ _
    have h1lam : 1 ≤ 1 + lam := by linarith
    have h1lam_pos : 0 < 1 + lam := by linarith
    have hγ_lb : ∀ t ∈ Icc 1 T,
        1 / (1 + lam) ^ (1 / 2 - qHat) ≤ γ ω t := fun t ht ↦ by
      have htT := (Finset.mem_Icc.mp ht).2
      have hm := cumFeedbackSq_mono (vhat ω) (show t - 2 ≤ T by omega)
      exact one_div_le_one_div_of_le
        (Real.rpow_pos_of_pos (by linarith [cumFeedbackSq_nonneg (vhat ω) (t - 2)]) _)
        (Real.rpow_le_rpow (by linarith [cumFeedbackSq_nonneg (vhat ω) (t - 2)]) (by linarith)
          (by linarith))
    have hsum_lb : lam / (1 + lam) ^ (1 / 2 - qHat) ≤
        ∑ t ∈ Icc 1 T, γ ω t * ‖avgFeedback (vhat ω) t‖ ^ 2 := by
      have heq : lam / (1 + lam) ^ (1 / 2 - qHat) =
          ∑ t ∈ Icc 1 T, (1 / (1 + lam) ^ (1 / 2 - qHat)) * ‖avgFeedback (vhat ω) t‖ ^ 2 := by
        rw [← Finset.mul_sum]; dsimp only [lam]; rw [cumFeedbackSq_def]
        simp_rw [← avgFeedback_eq_nodeAvgVec]; ring
      rw [heq]
      exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hγ_lb t ht) (sq_nonneg _)
    have hpow_div : (1 + lam) ^ (1 / 2 + qHat) = (1 + lam) / (1 + lam) ^ (1 / 2 - qHat) := by
      refine eq_div_of_mul_eq (Real.rpow_pos_of_pos h1lam_pos _).ne' ?_
      rw [← Real.rpow_add h1lam_pos, show (1 / 2 + qHat) + (1 / 2 - qHat) = 1 by ring,
        Real.rpow_one]
    have hinv_le1 : 1 / (1 + lam) ^ (1 / 2 - qHat) ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos h1lam_pos _)]
      exact Real.one_le_rpow h1lam (by linarith)
    have hsub : (1 + lam) / (1 + lam) ^ (1 / 2 - qHat) =
        lam / (1 + lam) ^ (1 / 2 - qHat) + 1 / (1 + lam) ^ (1 / 2 - qHat) := by ring
    linarith
  have hsqrt_mono : (∫ ω, sqrt (cumFeedbackSq (vhat ω) (T - 1)) ∂μT) ≤
      ∫ ω, sqrt (1 + cumFeedbackSq (vhat ω) T) ∂μT :=
    integral_mono hsum.2.2.1 hi_sqrt fun ω ↦ Real.sqrt_le_sqrt <|
      (cumFeedbackSq_mono (vhat ω) (Nat.sub_le T 1)).trans (by linarith)
  have h1_le_int : (1 : ℝ) ≤ ∫ ω, sqrt (1 + cumFeedbackSq (vhat ω) T) ∂μT := by
    have h1 := integral_mono (integrable_const (1 : ℝ)) hi_sqrt fun ω ↦
      Real.sqrt_one.symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [cumFeedbackSq_nonneg (vhat ω) T]))
    simpa only [integral_const, probReal_univ, one_smul] using h1
  have hdiff_nn : 0 ≤ ∫ ω, (∑ t ∈ Icc 1 T,
      ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * altEta (vhat ω) (X ω) t)) ∂μT :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun t _ ↦
      div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (altEta_pos _ _ _)).le
  have hγA_le : (∫ ω, (∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) ∂μT) ≤
      a * (∫ ω, sqrt (1 + cumFeedbackSq (vhat ω) T) ∂μT) + b := by
    have ha_nn := altNormBoundA_nonneg hL.pos.le D
    nlinarith [hsum.2.2.2, mul_le_mul_of_nonneg_left hsqrt_mono ha_nn, hdiff_nn]
  have hself : (∫ ω, (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 + qHat) ∂μT) ≤
      C_rel * ∫ ω, (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 : ℝ) ∂μT := by
    have hi_sum := sumIntegrable μT (Icc 1 T) hγv_i
    have hi_sum1 : Integrable (fun ω ↦ (∑ i ∈ Icc 1 T, γ ω i * ‖avgFeedback (vhat ω) i‖ ^ 2) + 1)
        μT := hi_sum.add (integrable_const (1 : ℝ))
    have hi_lhs := integral_mono hi_q hi_sum1 hpt_lb
    rw [integral_add hi_sum (integrable_const (1 : ℝ)), integral_const, probReal_univ,
      one_smul] at hi_lhs
    have hJ_nn := (norm_operator_le_of_isRegularStageOracle_ae hreg hJ).1
    have hb_nn : 0 ≤ b := altNormBoundB_nonneg hL.pos.le D J_eff 0
    have hσK : 0 ≤ 1 + σ_eff / (K : ℝ) := by positivity
    have h1 : (1 + σ_eff / (K : ℝ)) * (a * (∫ ω, sqrt (1 + cumFeedbackSq (vhat ω) T) ∂μT) + b) +
        1 ≤ C_rel * ∫ ω, sqrt (1 + cumFeedbackSq (vhat ω) T) ∂μT := by
      dsimp only [C_rel]
      nlinarith [mul_le_mul_of_nonneg_left h1_le_int (mul_nonneg hσK hb_nn)]
    simp_rw [← Real.sqrt_eq_rpow]
    linarith [hi_lhs, hsum_v_le, mul_le_mul_of_nonneg_left hγA_le hσK]
  have hJ_nn := (norm_operator_le_of_isRegularStageOracle_ae hreg hJ).1
  have hC_nn : 0 ≤ C_rel := by
    dsimp only [C_rel, a, b]
    have ha_nn' := altNormBoundA_nonneg hL.pos.le D
    have hb_nn' := altNormBoundB_nonneg hL.pos.le D J_eff 0
    positivity
  have hweird := lem_weird_alt (N := 1) (p := 1 / 2 + qHat) (r := 1 / 2) (s := C_rel)
    (by norm_num) (by linarith) hC_nn
    (fun _ ω ↦ 1 + cumFeedbackSq (vhat ω) T)
    (fun _ ω ↦ by linarith [cumFeedbackSq_nonneg (vhat ω) T])
    (fun _ ↦ ((measurable_const.add <| by
      simp_rw [cumFeedbackSq_def, ← avgFeedback_eq_nodeAvgVec]
      exact Finset.measurable_sum (Icc 1 T) fun t ht ↦ by
        have hsm : StronglyMeasurable (fun ω ↦ avgFeedback (vhat ω) t) := by
          rw [show (fun ω ↦ avgFeedback (vhat ω) t) =
              fun ω ↦ (avgFeedback (vhat ω) t - A (xhalf ω t)) + A (xhalf ω t) by ext ω; abel]
          exact (hint.2.1 t ht).1.add (hL.continuous.comp_stronglyMeasurable (hint.1 t).1)
        exact hsm.norm.measurable.pow_const 2).aestronglyMeasurable))
    (fun _ ↦ hi_q)
    (by simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hself)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, one_mul]
    at hweird
  have hweird1 : (∫ ω, (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 + qHat) ∂μT) ≤
      C_rel ^ (1 + 1 / (2 * qHat)) := by
    have heq : (1 / 2 + qHat) / (1 / 2 + qHat - 1 / 2) = 1 + 1 / (2 * qHat) := by
      field_simp [hq0.ne']; ring
    have hw1 := hweird.1
    rwa [heq] at hw1
  have hweird2 : (∫ ω, sqrt (1 + cumFeedbackSq (vhat ω) T) ∂μT) ≤ C_rel ^ (1 / (2 * qHat)) := by
    have heq : (1 / 2 : ℝ) / (1 / 2 + qHat - 1 / 2) = 1 / (2 * qHat) := by
      field_simp [hq0.ne']; ring
    simpa only [← Real.sqrt_eq_rpow, heq] using hweird.2
  have ha_nn := altNormBoundA_nonneg hL.pos.le D
  have hγA_final : (∫ ω, (∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) ∂μT) ≤
      a * C_rel ^ (1 / (2 * qHat)) + b :=
    hγA_le.trans (by linarith [mul_le_mul_of_nonneg_left hweird2 ha_nn])
  have hmu_final : (∫ ω, cumDiffSq (X ω) T ∂μT) ≤ 8 * a * C_rel ^ (1 / (2 * qHat)) + 8 * b := by
    have hpt_mu : ∀ ω, cumDiffSq (X ω) T ≤
        8 * ∑ t ∈ Icc 1 T, ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * altEta (vhat ω) (X ω) t) :=
      fun ω ↦ by
        rw [cumDiffSq_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hη_pos := altEta_pos (vhat ω) (X ω) t
        have hη_le1 := altEta_le_one (vhat ω) (X ω) t
        rw [show 8 * (‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * altEta (vhat ω) (X ω) t)) =
            ‖X ω t - X ω (t + 1)‖ ^ 2 / altEta (vhat ω) (X ω) t by field_simp [hη_pos.ne']]
        exact le_div_self (sq_nonneg _) hη_pos hη_le1
    have hm :=
      (integral_mono hi_mu (hsum.2.1.const_mul 8) hpt_mu).trans_eq (integral_const_mul _ _)
    have hγA_nn : 0 ≤ ∫ ω, (∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) ∂μT :=
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun t _ ↦
        mul_nonneg (altGamma_pos _ _ _).le (sq_nonneg _)
    nlinarith [hsum.2.2.2, mul_le_mul_of_nonneg_left hweird2 ha_nn, hsqrt_mono]
  exact ⟨hi_q, hi_sqrt, hi_mu, hweird1, hweird2, hγA_final, hmu_final⟩

end RelativeMomentBounds

/-! ### 2. Ghost Dual Averaging and $\mathcal{O}(1 / T)$ Convergence without Cocoercivity -/

section GhostDAAndRelativeConvergence

private lemma avgFeedback_congr_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    {V₁ V₂ : ℕ → Fin K → E} {s : ℕ} (h : ∀ k, V₁ s k = V₂ s k) :
    avgFeedback V₁ s = avgFeedback V₂ s := by
  simp only [avgFeedback_apply, h]

private lemma projOdaMidpointX_congr_upto' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (proj : E → E) (X1 : E) (η0 : ℝ) {V₁ V₂ : ℕ → Fin K → E} {m t : ℕ} (ht : t ≤ m + 1)
    (h : ∀ s ≤ m, ∀ k, V₁ s k = V₂ s k) :
    projOdaMidpointX proj X1 (scaledAvgStepsize η0 V₁) (scaledAvgStepsize η0 V₁) V₁ t =
      projOdaMidpointX proj X1 (scaledAvgStepsize η0 V₂) (scaledAvgStepsize η0 V₂) V₂ t := by
  have hη : scaledAvgStepsize η0 V₁ t = scaledAvgStepsize η0 V₂ t := by
    have hsum : (∑ s ∈ Icc 1 (t - 1), ‖avgFeedback V₁ s - avgFeedback V₁ (s - 1)‖ ^ 2) =
        ∑ s ∈ Icc 1 (t - 1), ‖avgFeedback V₂ s - avgFeedback V₂ (s - 1)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le := (Finset.mem_Icc.mp hs).2
      rw [avgFeedback_congr_step (h s (by omega)), avgFeedback_congr_step (h (s - 1) (by omega))]
    rw [scaledAvgStepsize_def, scaledAvgStepsize_def, generalAvgStepsize_eq_one_div_sqrt,
      generalAvgStepsize_eq_one_div_sqrt, hsum]
  have hY : odaDualY V₁ t = odaDualY V₂ t := by
    rw [odaDualY_def, odaDualY_def]
    congr 1
    exact Finset.sum_congr rfl fun s hs ↦
      avgFeedback_congr_step (h s (by have := (Finset.mem_Icc.mp hs).2; omega))
  rw [projOdaMidpointX_def, projOdaMidpointX_def, projOdaPrimalX_def, projOdaPrimalX_def,
    hη, hY, avgFeedback_congr_step (h (t - 1) (by omega))]

private lemma stronglyMeasurable_vec_sum {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact stronglyMeasurable_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_of_smSq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {f : α → E} (hf_sm : StronglyMeasurable f)
    (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) : Integrable f μ :=
  ((integrable_const (1 : ℝ)).add hf2).mono' hf_sm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖f ω‖ - 1 / 2)])

/-- Ghost Dual Averaging noise-supremum bound for `(Alt)` QODA under relative noise:
$\mathbb{E}[\sup_{p \in \mathcal{X}} \langle \sum_{t=1}^T U_t, p - X_1 \rangle]$ is bounded
independently of $T$ via Hilbert-projected Ghost Dual Averaging on $\overline{B}(X_1, D)$,
martingale orthogonality (`altQoda_adapted_uStep_integral_zero`), Cauchy-Schwarz, and Lemma G.2. -/
theorem ghost_da_rel_noise_sup_le {E Ω₀ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (X1 xStar : E) {qHat L D σ_eff J_eff ηg0 : ℝ}
    (hq0 : 0 < qHat) (hq : qHat ≤ 1 / 4) (hηg0 : 0 < ηg0) {A : E → E}
    {G : ℕ → E → Ω₀ → E} {Xcal : Set E} (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A)
    (hsol : IsVISolution A xStar) (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff) (hD_nn : 0 ≤ D)
    (hD_sol : ‖X1 - xStar‖ ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hσ_nn : 0 ≤ σ_eff)
    (hrel : ∀ t ∈ Icc 1 T, ∀ x : E,
      (∫ ω₀, ‖G (t - 1) x ω₀ - A x‖ ^ 2 ∂μ₀) ≤ σ_eff * ‖A x‖ ^ 2) :
    let μT := runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T
    let vhat := altQodaFeedback (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
      (stageBatchOracle K G)
    let xhalf := altQodaMidpointX (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
      (stageBatchOracle K G)
    let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
    let a := altNormBoundA L D
    let b := altNormBoundB L D J_eff 0
    let C_rel := (1 + σ_eff / (K : ℝ)) * (a + b) + 1
    Integrable (fun ω ↦ sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal)) μT ∧
    (∫ ω, sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal) ∂μT) ≤
      (D ^ 2 / (2 * ηg0) + 6 * D + 4 * ηg0) *
        (1 + 2 * C_rel ^ (1 / (4 * qHat)) *
          sqrt ((σ_eff / (K : ℝ)) * (a * C_rel ^ (1 / (2 * qHat)) + b))) := by
  intro μT vhat xhalf uStep a b C_rel
  have hq_half : qHat ≤ 1 / 2 := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint := altQoda_stage_integrability (K := K) (T := T) X1 hq_half hL hreg
  have hZ_sm : StronglyMeasurable fun ω ↦ ∑ t ∈ Icc 1 T, uStep ω t :=
    stronglyMeasurable_vec_sum (Icc 1 T) fun t ht ↦ (hint.2.1 t ht).1
  have hZ_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, uStep ω t) μT :=
    sumIntegrable μT (Icc 1 T) fun t ht ↦
      integrable_of_smSq (hint.2.1 t ht).1 (hint.2.1 t ht).2.1
  have hsup_int := integrable_sSup_inner_sub_of_integrable hX_ne X1 hD hZ_sm hZ_int
  refine ⟨hsup_int, ?_⟩
  let B_dom : Set E := Metric.closedBall X1 D
  have hB_ne : B_dom.Nonempty := ⟨X1, Metric.mem_closedBall_self hD_nn⟩
  have hB_comp : IsComplete B_dom := Metric.isClosed_closedBall.isComplete
  have hB_conv : Convex ℝ B_dom := convex_closedBall X1 D
  have hX1_B : X1 ∈ B_dom := Metric.mem_closedBall_self hD_nn
  have hB_D : ∀ q ∈ B_dom, ‖X1 - q‖ ≤ D := fun q hqB ↦ by
    rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hqB
  have hX_B : ∀ p ∈ Xcal, p ∈ B_dom := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hD p hp
  let projG : E → E := hilbertProjection B_dom hB_ne hB_comp hB_conv
  let Vg : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → Fin 1 → E :=
    fun ω t _ ↦ if t = 0 then 0 else -uStep ω t
  let ηg : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → ℝ :=
    fun ω ↦ scaledAvgStepsize ηg0 (Vg ω)
  let Xh : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → E :=
    fun ω ↦ projOdaMidpointX projG X1 (ηg ω) (ηg ω) (Vg ω)
  have hVg_avg : ∀ ω s, avgFeedback (Vg ω) s = if s = 0 then 0 else -uStep ω s := fun ω s ↦ by
    simp only [avgFeedback_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Nat.cast_one, one_div_one, one_smul]; rfl
  let C_g : ℝ := D ^ 2 / (2 * ηg0) + 6 * D + 4 * ηg0
  have hCg_nn : 0 ≤ C_g := by dsimp only [C_g]; positivity
  have hpt_sup : ∀ ω,
      sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal) ≤
        C_g * (ηg0 / ηg ω (T + 1)) + ∑ t ∈ Icc 1 T, ⟪uStep ω t, Xh ω t - X1⟫ := fun ω ↦ by
    refine csSup_le (hX_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hloc := proj_oda_template_localized hB_ne hB_comp hB_conv hX1_B hD_nn hB_D hηg0
      (Vg ω) hT (hX_B p hp)
    have hdrop : 0 ≤ (1 / (4 * ηg0)) * ∑ t ∈ Icc 1 T,
        (‖projOdaPrimalX projG X1 (ηg ω) (Vg ω) t - Xh ω t‖ ^ 2 +
          ‖Xh ω t - projOdaPrimalX projG X1 (ηg ω) (Vg ω) (t + 1)‖ ^ 2) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hsum1 : (∑ t ∈ Icc 1 T, ⟪-uStep ω t, Xh ω t - p⟫) ≤ C_g * (ηg0 / ηg ω (T + 1)) := by
      have heq : (∑ t ∈ Icc 1 T, ⟪-uStep ω t, Xh ω t - p⟫) =
          ∑ t ∈ Icc 1 T, ⟪avgFeedback (Vg ω) t, Xh ω t - p⟫ :=
        Finset.sum_congr rfl fun t ht ↦ by
          have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
          rw [hVg_avg ω t]; simp only [ht0, ↓reduceIte]
      rw [heq]; exact hloc.trans (sub_le_self _ hdrop)
    have hid : ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫ =
        (∑ t ∈ Icc 1 T, ⟪-uStep ω t, Xh ω t - p⟫) + ∑ t ∈ Icc 1 T, ⟪uStep ω t, Xh ω t - X1⟫ := by
      rw [sum_inner, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hvec : p - X1 = -(Xh ω t - p) + (Xh ω t - X1) := by abel
      conv_lhs => rw [hvec]
      rw [inner_add_right, inner_neg_right, ← inner_neg_left]
    linarith
  have horth_term : ∀ t ∈ Icc 1 T,
      Integrable (fun ω ↦ ⟪uStep ω t, Xh ω t - X1⟫) μT ∧
        (∫ ω, ⟪uStep ω t, Xh ω t - X1⟫ ∂μT) = 0 := fun t ht ↦ by
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    have htle : t - 1 ≤ T := (Nat.sub_le t 1).trans ht2
    have hint_m := altQoda_stage_integrability (K := K) (T := t - 1) X1 hq_half hL hreg
    let vh : RunHistory (fun _ ↦ NodeBatch Ω₀ K) (t - 1) → ℕ → Fin K → E :=
      fun h ↦ altQodaFeedback X1 qHat (stageBatchOracle K G) h
    let xhh : RunHistory (fun _ ↦ NodeBatch Ω₀ K) (t - 1) → ℕ → E :=
      fun h s ↦ altQodaMidpointX X1 qHat (stageBatchOracle K G) h s
    let vgPref : RunHistory (fun _ ↦ NodeBatch Ω₀ K) (t - 1) → ℕ → Fin 1 → E :=
      fun h s _ ↦ if s = 0 then 0 else
        if s ≤ t - 1 then -(avgFeedback (vh h) s - A (xhh h s)) else 0
    let W : RunHistory (fun _ ↦ NodeBatch Ω₀ K) (t - 1) → E := fun h ↦
      projOdaMidpointX projG X1 (scaledAvgStepsize ηg0 (vgPref h))
        (scaledAvgStepsize ηg0 (vgPref h)) (vgPref h) t - X1
    have havgPref_sm : ∀ s, StronglyMeasurable (fun h ↦ avgFeedback (vgPref h) s) := fun s ↦ by
      have heq : (fun h ↦ avgFeedback (vgPref h) s) = fun h ↦ vgPref h s 0 := funext fun h ↦ by
        simp only [avgFeedback_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Nat.cast_one, one_div_one, one_smul]
      rw [heq]
      by_cases hs0 : s = 0
      · simp [vgPref, hs0, stronglyMeasurable_const]
      · by_cases hsm : s ≤ t - 1
        · simp only [vgPref, hs0, ↓reduceIte, hsm]
          exact (hint_m.2.1 s (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs0, hsm⟩)).1.neg
        · simp [vgPref, hs0, hsm, stronglyMeasurable_const]
    have hη_m : Measurable (fun h ↦ scaledAvgStepsize ηg0 (vgPref h) t) := by
      simp_rw [scaledAvgStepsize_def, generalAvgStepsize_eq_one_div_sqrt]
      refine measurable_const.mul (measurable_const.div ?_)
      refine (measurable_const.add (Finset.measurable_sum (Icc 1 (t - 1)) fun s _ ↦ ?_)).sqrt
      exact ((havgPref_sm s).sub (havgPref_sm (s - 1))).norm.measurable.pow_const 2
    have hY_sm : StronglyMeasurable (fun h ↦ odaDualY (vgPref h) t) := by
      simp_rw [odaDualY_def]
      exact (stronglyMeasurable_vec_sum (Icc 1 (t - 1)) fun s _ ↦ havgPref_sm s).neg
    have hproj_cont : Continuous projG :=
      (lipschitzWith_one_hilbertProjection B_dom hB_ne hB_comp hB_conv).continuous
    have hPr_sm : StronglyMeasurable
        (fun h ↦ projOdaPrimalX projG X1 (scaledAvgStepsize ηg0 (vgPref h)) (vgPref h) t) := by
      simp_rw [projOdaPrimalX_def]
      exact hproj_cont.comp_stronglyMeasurable
        (stronglyMeasurable_const.add (hη_m.stronglyMeasurable.smul hY_sm))
    have hW_sm : StronglyMeasurable W := by
      simp only [W, projOdaMidpointX_def]
      exact (hproj_cont.comp_stronglyMeasurable
        (hPr_sm.sub (hη_m.stronglyMeasurable.smul (havgPref_sm (t - 1))))).sub
          stronglyMeasurable_const
    have hW_bnd : ∀ h, ‖W h‖ ≤ D := fun h ↦ by
      rw [norm_sub_rev]
      exact hB_D _ (hilbertProjection_mem B_dom hB_ne hB_comp hB_conv _)
    have hW_sq : Integrable (fun h ↦ ‖W h‖ ^ 2)
        (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) (t - 1)) :=
      (integrable_const (D ^ 2)).mono'
        (hW_sm.norm.measurable.pow_const 2).stronglyMeasurable.aestronglyMeasurable
        (Eventually.of_forall fun h ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hW_bnd h) 2)
    have hW_eq : ∀ ω, Xh ω t - X1 = W (runPrefix htle ω) := fun ω ↦ by
      dsimp only [Xh, ηg, W]
      congr 1
      refine projOdaMidpointX_congr_upto' projG X1 ηg0 (m := t - 1) (by omega) fun s hs _ ↦ ?_
      by_cases hs0 : s = 0
      · simp [Vg, vgPref, hs0]
      · simp only [Vg, vgPref, hs0, ↓reduceIte, hs]
        have hfb : avgFeedback (vhat ω) s = avgFeedback (vh (runPrefix htle ω)) s :=
          avgFeedback_congr_step fun k ↦
            altQodaFeedback_eq_runPrefix X1 qHat (stageBatchOracle K G) htle hs ω k
        have hmh : xhalf ω s = xhh (runPrefix htle ω) s :=
          altQodaMidpointX_eq_runPrefix X1 qHat (stageBatchOracle K G) htle (by omega) ω
        dsimp only [uStep]
        rw [hfb, hmh]
    have hzero := altQoda_adapted_uStep_integral_zero hK ht1 ht2 X1 hq_half hL hreg W hW_sm hW_sq
    have hfun_eq : (fun ω ↦ ⟪uStep ω t, Xh ω t - X1⟫) =
        fun ω ↦ ⟪W (runPrefix htle ω), avgFeedback (vhat ω) t - A (xhalf ω t)⟫ :=
      funext fun ω ↦ by rw [real_inner_comm, hW_eq ω]
    rw [hfun_eq]
    exact hzero
  have horth_int : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, ⟪uStep ω t, Xh ω t - X1⟫) μT :=
    sumIntegrable μT (Icc 1 T) fun t ht ↦ (horth_term t ht).1
  have horth_zero : (∫ ω, (∑ t ∈ Icc 1 T, ⟪uStep ω t, Xh ω t - X1⟫) ∂μT) = 0 :=
    (sumIntegral μT (Icc 1 T) fun t ht ↦ (horth_term t ht).1).trans
      (Finset.sum_eq_zero fun t ht ↦ (horth_term t ht).2)
  have hinv_eq : ∀ ω, ηg0 / ηg ω (T + 1) =
      sqrt (1 + ∑ s ∈ Icc 1 T, ‖avgFeedback (Vg ω) s - avgFeedback (Vg ω) (s - 1)‖ ^ 2) :=
    fun ω ↦ div_scaledAvgStepsize_succ hηg0.ne' (Vg ω) T
  have hinv_sm : StronglyMeasurable fun ω ↦ ηg0 / ηg ω (T + 1) := by
    have hVg_sm : ∀ r ≤ T, StronglyMeasurable fun ω ↦ avgFeedback (Vg ω) r := fun r hr ↦ by
      simp_rw [hVg_avg]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [stronglyMeasurable_const]
      · simp only [hr0, ↓reduceIte]
        exact (hint.2.1 r (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hr⟩)).1.neg
    simp_rw [hinv_eq]
    refine Measurable.stronglyMeasurable
      ((measurable_const.add (Finset.measurable_sum (Icc 1 T) fun s hs ↦ ?_)).sqrt)
    have hs_le := (Finset.mem_Icc.mp hs).2
    exact ((hVg_sm s hs_le).sub (hVg_sm (s - 1) (by omega))).norm.measurable.pow_const 2
  have hinv_le_sqrt : ∀ ω, ηg0 / ηg ω (T + 1) ≤
      1 + 2 * sqrt (∑ s ∈ Icc 1 T, ‖uStep ω s‖ ^ 2) := fun ω ↦ by
    have hS0 : 0 ≤ ∑ s ∈ Icc 1 T, ‖uStep ω s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hfour := sum_avgFeedback_diff_sq_le_four_mul (Vhat := Vg ω) (fun _ ↦ by simp [Vg]) T
    have hV_sq : (∑ s ∈ Icc 1 T, ‖avgFeedback (Vg ω) s‖ ^ 2) =
        ∑ s ∈ Icc 1 T, ‖uStep ω s‖ ^ 2 := Finset.sum_congr rfl fun s hs ↦ by
      have hs0 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
      rw [hVg_avg ω s]; simp only [hs0, ↓reduceIte, norm_neg]
    rw [hinv_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 1 + 2 * sqrt (∑ s ∈ Icc 1 T, ‖uStep ω s‖ ^ 2))]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sq_sqrt hS0, Real.sqrt_nonneg (∑ s ∈ Icc 1 T, ‖uStep ω s‖ ^ 2), hV_sq]
  let γ : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → ℝ := fun ω t ↦ altGamma (vhat ω) qHat t
  let f : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ :=
    fun ω ↦ (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 4 : ℝ)
  let g : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ :=
    fun ω ↦ sqrt (∑ s ∈ Icc 1 T, γ ω s * ‖uStep ω s‖ ^ 2)
  have hrel_key := lem_key_inequalities_relative hK hT X1 xStar hq0 hq hmono hsol hL hreg hJ
    hD_sol hσ_nn hrel
  have havg_v_sm : ∀ s ∈ Icc 1 T, StronglyMeasurable fun ω ↦ avgFeedback (vhat ω) s :=
    fun s hs ↦ by
      rw [show (fun ω ↦ avgFeedback (vhat ω) s) =
          fun ω ↦ (avgFeedback (vhat ω) s - A (xhalf ω s)) + A (xhalf ω s) by ext ω; abel]
      exact (hint.2.1 s hs).1.add (hL.continuous.comp_stronglyMeasurable (hint.1 s).1)
  have hlam_m : Measurable fun ω ↦ cumFeedbackSq (vhat ω) T := by
    simp_rw [cumFeedbackSq_def, ← avgFeedback_eq_nodeAvgVec]
    exact Finset.measurable_sum (Icc 1 T) fun s hs ↦
      (havg_v_sm s hs).norm.measurable.pow_const 2
  have hf_sm : StronglyMeasurable f :=
    ((measurable_const.add hlam_m).pow_const _).stronglyMeasurable
  have hf2_eq : (fun ω ↦ f ω ^ 2) = fun ω ↦ sqrt (1 + cumFeedbackSq (vhat ω) T) := funext fun ω ↦ by
    dsimp only [f]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul
      (by linarith [cumFeedbackSq_nonneg (vhat ω) T])]
    norm_num
  have hf2_int : Integrable (fun ω ↦ f ω ^ 2) μT := by rw [hf2_eq]; exact hrel_key.2.1
  have hγu_int : ∀ s ∈ Icc 1 T, Integrable (fun ω ↦ γ ω s * ‖uStep ω s‖ ^ 2) μT :=
    fun s hs ↦ (hint.2.1 s hs).2.1.mono'
      ((hint.2.2.2.2.1 s).2.stronglyMeasurable.mul
        ((hint.2.1 s hs).1.norm.measurable.pow_const 2).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (altGamma_pos _ _ _).le,
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (altGamma_le_one _ hq_half _))
  have hg_sm : StronglyMeasurable g := by
    refine Measurable.stronglyMeasurable (Finset.measurable_sum (Icc 1 T) fun s hs ↦ ?_).sqrt
    exact (hint.2.2.2.2.1 s).2.mul ((hint.2.1 s hs).1.norm.measurable.pow_const 2)
  have hg2_eq : (fun ω ↦ g ω ^ 2) = fun ω ↦ ∑ s ∈ Icc 1 T, γ ω s * ‖uStep ω s‖ ^ 2 :=
    funext fun ω ↦ Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦
      mul_nonneg (altGamma_pos _ _ _).le (sq_nonneg _))
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) μT := by
    rw [hg2_eq]; exact sumIntegrable μT (Icc 1 T) hγu_int
  have hcs := integral_mul_le_sqrt_mul_sqrt
    (fun ω ↦ Real.rpow_nonneg (by linarith [cumFeedbackSq_nonneg (vhat ω) T]) _)
    (fun _ ↦ Real.sqrt_nonneg _) hf_sm hg_sm hf2_int hg2_int
  have hsqrt_sum_le : ∀ ω, sqrt (∑ s ∈ Icc 1 T, ‖uStep ω s‖ ^ 2) ≤ f ω * g ω := fun ω ↦ by
    have hlam0 := cumFeedbackSq_nonneg (vhat ω) T
    have h1lam : 1 ≤ 1 + cumFeedbackSq (vhat ω) T := by linarith
    have hterm : ∀ s ∈ Icc 1 T, ‖uStep ω s‖ ^ 2 ≤
        sqrt (1 + cumFeedbackSq (vhat ω) T) * (γ ω s * ‖uStep ω s‖ ^ 2) := fun s hs ↦ by
      have hsT := (Finset.mem_Icc.mp hs).2
      have hγ_pos : 0 < γ ω s := altGamma_pos _ _ _
      have h1γ : 1 / γ ω s ≤ sqrt (1 + cumFeedbackSq (vhat ω) T) := by
        have hm := cumFeedbackSq_mono (vhat ω) (show s - 2 ≤ T by omega)
        have hpow1 : (1 + cumFeedbackSq (vhat ω) (s - 2)) ^ (1 / 2 - qHat) ≤
            (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 - qHat) :=
          Real.rpow_le_rpow (by linarith [cumFeedbackSq_nonneg (vhat ω) (s - 2)])
            (by linarith) (by linarith)
        have hpow2 : (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 - qHat) ≤
            (1 + cumFeedbackSq (vhat ω) T) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1lam (by linarith)
        rw [Real.sqrt_eq_rpow]
        have heq_inv : 1 / γ ω s = (1 + cumFeedbackSq (vhat ω) (s - 2)) ^ (1 / 2 - qHat) := by
          dsimp only [γ]; rw [altGamma_def, one_div_one_div]
        linarith
      calc ‖uStep ω s‖ ^ 2 = (1 / γ ω s) * (γ ω s * ‖uStep ω s‖ ^ 2) := by
            field_simp [hγ_pos.ne']
        _ ≤ sqrt (1 + cumFeedbackSq (vhat ω) T) * (γ ω s * ‖uStep ω s‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1γ (mul_nonneg hγ_pos.le (sq_nonneg _))
    have hsum := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have hs_rt := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_mul (Real.sqrt_nonneg _)] at hs_rt
    have hrt4 : sqrt (sqrt (1 + cumFeedbackSq (vhat ω) T)) = f ω := by
      dsimp only [f]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
      norm_num
    rwa [hrt4] at hs_rt
  have hinv_int : Integrable (fun ω ↦ ηg0 / ηg ω (T + 1)) μT :=
    ((integrable_const (1 : ℝ)).add (hcs.1.const_mul 2)).mono' hinv_sm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply]
        have hpos : 0 ≤ ηg0 / ηg ω (T + 1) := div_nonneg hηg0.le (scaledAvgStepsize_pos hηg0 _ _).le
        rw [Real.norm_eq_abs, abs_of_nonneg hpos]
        linarith [hinv_le_sqrt ω, hsqrt_sum_le ω])
  have hmart := altQoda_martingale_identities (T := T) hK X1 X1 hq_half hL hreg
  have hvar_rel := (hmart.2.2.2.2 (c₁ := σ_eff) (c₂ := fun _ ↦ 0) fun t ht x ↦ by
    simpa only [add_zero] using hrel t ht x).2.2
  have hEg2_le : (∫ ω, g ω ^ 2 ∂μT) ≤
      (σ_eff / (K : ℝ)) * (a * C_rel ^ (1 / (2 * qHat)) + b) := by
    rw [hg2_eq, sumIntegral μT (Icc 1 T) hγu_int]
    have h1 : (∑ t ∈ Icc 1 T, ∫ ω, γ ω t * ‖uStep ω t‖ ^ 2 ∂μT) ≤
        (σ_eff / (K : ℝ)) * ∑ t ∈ Icc 1 T, ∫ ω, γ ω t * ‖A (xhalf ω t)‖ ^ 2 ∂μT := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hmul := (hvar_rel t ht).2
      simpa only [zero_div, zero_mul, add_zero] using hmul
    have hγA_i : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ γ ω t * ‖A (xhalf ω t)‖ ^ 2) μT :=
      fun t _ ↦ (hint.1 t).2.2.mono'
        ((hint.2.2.2.2.1 t).2.stronglyMeasurable.mul
          ((hL.continuous.comp_stronglyMeasurable (hint.1 t).1).norm.measurable.pow_const
            2).stronglyMeasurable).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (altGamma_pos _ _ _).le,
            abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_left (sq_nonneg _) (altGamma_le_one _ hq_half _))
    rw [← sumIntegral μT (Icc 1 T) hγA_i] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hrel_key.2.2.2.2.2.1 (by positivity))
  have hJ_nn := (norm_operator_le_of_isRegularStageOracle_ae hreg hJ).1
  have hC_nn : 0 ≤ C_rel := by
    dsimp only [C_rel, a, b]
    have ha_nn' := altNormBoundA_nonneg hL.pos.le D
    have hb_nn' := altNormBoundB_nonneg hL.pos.le D J_eff 0
    positivity
  have hEf_le : sqrt (∫ ω, f ω ^ 2 ∂μT) ≤ C_rel ^ (1 / (4 * qHat)) := by
    rw [hf2_eq, Real.sqrt_eq_rpow]
    calc (∫ ω, sqrt (1 + cumFeedbackSq (vhat ω) T) ∂μT) ^ (1 / 2 : ℝ)
        ≤ (C_rel ^ (1 / (2 * qHat))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
            hrel_key.2.2.2.2.1 (by norm_num)
      _ = C_rel ^ (1 / (4 * qHat)) := by
          rw [← Real.rpow_mul hC_nn]; congr 1; ring
  have hEfg_le : (∫ ω, f ω * g ω ∂μT) ≤
      C_rel ^ (1 / (4 * qHat)) * sqrt ((σ_eff / (K : ℝ)) * (a * C_rel ^ (1 / (2 * qHat)) + b)) :=
    hcs.2.trans (mul_le_mul hEf_le (Real.sqrt_le_sqrt hEg2_le) (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hC_nn _))
  have hEinv_le : (∫ ω, ηg0 / ηg ω (T + 1) ∂μT) ≤
      1 + 2 * C_rel ^ (1 / (4 * qHat)) *
        sqrt ((σ_eff / (K : ℝ)) * (a * C_rel ^ (1 / (2 * qHat)) + b)) := by
    have h12_int : Integrable (fun ω ↦ 1 + 2 * (f ω * g ω)) μT :=
      (integrable_const (1 : ℝ)).add (hcs.1.const_mul 2)
    have hm := integral_mono hinv_int h12_int fun ω ↦ by
      linarith [hinv_le_sqrt ω, hsqrt_sum_le ω]
    rw [integral_add (integrable_const (1 : ℝ)) (hcs.1.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hm
    linarith [hEfg_le]
  have hgap := integral_mono hsup_int ((hinv_int.const_mul C_g).add horth_int) hpt_sup
  have heq_gap : (∫ x, ((fun ω ↦ C_g * (ηg0 / ηg ω (T + 1))) +
      fun ω ↦ ∑ t ∈ Icc 1 T, ⟪uStep ω t, Xh ω t - X1⟫) x ∂μT) =
      C_g * (∫ ω, ηg0 / ηg ω (T + 1) ∂μT) := by
    simp only [Pi.add_apply]
    rw [integral_add (hinv_int.const_mul C_g) horth_int, integral_const_mul, horth_zero, add_zero]
  rw [heq_gap] at hgap
  exact hgap.trans (mul_le_mul_of_nonneg_left hEinv_le hCg_nn)

/-- Leading convergence constant for `(Alt)` QODA under almost-sure boundedness and relative
noise without cocoercivity, collecting the repaired zero-noise and moment-bound terms. -/
def altRelNoiseBound (qHat L D σ_eff J_eff : ℝ) (K : ℕ) : ℝ :=
  let a := altNormBoundA L D
  let b := altNormBoundB L D J_eff 0
  let C_rel := (1 + σ_eff / (K : ℝ)) * (a + b) + 1
  let M_rel := C_rel ^ (1 / (2 * qHat))
  (6 * L ^ 2 + 5 * L + D ^ 2 / 2 + 1) * M_rel +
    (D ^ 2 / 2) * sqrt (8 * a * M_rel + 8 * b) +
    (6 * L ^ 2 + 5 * L + 2) * J_eff ^ 2 + D ^ 2 / 2 +
    12 * L ^ 2 * (a * M_rel + b) +
    9 * D * (1 + 2 * C_rel ^ (1 / (4 * qHat)) *
      sqrt ((σ_eff / (K : ℝ)) * (a * M_rel + b)))

/-- Definitional unfolding of `altRelNoiseBound`. -/
lemma altRelNoiseBound_def (qHat L D σ_eff J_eff : ℝ) (K : ℕ) :
    altRelNoiseBound qHat L D σ_eff J_eff K =
      let a := altNormBoundA L D
      let b := altNormBoundB L D J_eff 0
      let C_rel := (1 + σ_eff / (K : ℝ)) * (a + b) + 1
      let M_rel := C_rel ^ (1 / (2 * qHat))
      (6 * L ^ 2 + 5 * L + D ^ 2 / 2 + 1) * M_rel +
        (D ^ 2 / 2) * sqrt (8 * a * M_rel + 8 * b) +
        (6 * L ^ 2 + 5 * L + 2) * J_eff ^ 2 + D ^ 2 / 2 +
        12 * L ^ 2 * (a * M_rel + b) +
        9 * D * (1 + 2 * C_rel ^ (1 / (4 * qHat)) *
          sqrt ((σ_eff / (K : ℝ)) * (a * M_rel + b))) := by
  unfold altRelNoiseBound; rfl

/-- Master end-to-end $\mathcal{O}(1 / T)$ expected restricted-gap convergence bound for
stage-oracle `(Alt)` QODA under almost-sure boundedness and relative noise without
cocoercivity. -/
theorem rel_noise_alt_master_convergence {E Ω₀ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (X1 xStar : E) {qHat L D σ_eff J_eff : ℝ}
    (hq0 : 0 < qHat) (hq : qHat ≤ 1 / 4) {A : E → E} {G : ℕ → E → Ω₀ → E} {Xcal : Set E}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A) (hsol : IsVISolution A xStar)
    (hL : IsLipschitzOperator L A) (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff)
    (hD_nn : 0 ≤ D) (hD_sol : ‖X1 - xStar‖ ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    (hσ_nn : 0 ≤ σ_eff)
    (hrel : ∀ t ∈ Icc 1 T, ∀ x : E,
      (∫ ω₀, ‖G (t - 1) x ω₀ - A x‖ ^ 2 ∂μ₀) ≤ σ_eff * ‖A x‖ ^ 2) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω)) (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω) ∂runHistoryMeasure ν T) ≤
      altRelNoiseBound qHat L D σ_eff J_eff K / (T : ℝ) := by
  intro ν
  let μT := runHistoryMeasure ν T
  let vhat := altQodaFeedback (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
    (stageBatchOracle K G)
  let X := altQodaPrimalX (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat (stageBatchOracle K G)
  let xhalf := altQodaMidpointX (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
    (stageBatchOracle K G)
  let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
  let a := altNormBoundA L D
  let b := altNormBoundB L D J_eff 0
  let C_rel := (1 + σ_eff / (K : ℝ)) * (a + b) + 1
  let M_rel := C_rel ^ (1 / (2 * qHat))
  have hq_half : qHat ≤ 1 / 2 := by linarith
  have hL0 := hL.pos.le
  have hint := altQoda_stage_integrability (K := K) (T := T) X1 hq_half hL hreg
  have hgap := altQoda_expected_gap_pre_noise_le hK hT X1 hq0.le hq hX_ne hmono hL hreg hJ hD_nn hD
  have hkey := lem_key_inequalities_relative hK hT X1 xStar hq0 hq hmono hsol hL hreg hJ
    hD_sol hσ_nn hrel
  have hlam1_le : (∫ ω, sqrt (cumFeedbackSq (vhat ω) (T - 1)) ∂μT) ≤ M_rel := by
    have hm := integral_mono hgap.2.1 hkey.2.1 fun ω ↦ Real.sqrt_le_sqrt <|
      (cumFeedbackSq_mono (vhat ω) (Nat.sub_le T 1)).trans (by linarith)
    exact hm.trans hkey.2.2.2.2.1
  have hlam_le : (∫ ω, sqrt (cumFeedbackSq (vhat ω) T) ∂μT) ≤ M_rel := by
    have hm := integral_mono hgap.2.2.1 hkey.2.1 fun ω ↦ Real.sqrt_le_sqrt <|
      by linarith
    exact hm.trans hkey.2.2.2.2.1
  have hmu_le : (∫ ω, cumDiffSq (X ω) (T - 1) ∂μT) ≤ 8 * a * M_rel + 8 * b := by
    have hm := integral_mono hgap.2.2.2.2.1 hkey.2.2.1 fun ω ↦
      cumDiffSq_mono (X ω) (Nat.sub_le T 1)
    exact hm.trans hkey.2.2.2.2.2.2
  have hsqrt_mu_le : (∫ ω, sqrt (cumDiffSq (X ω) (T - 1)) ∂μT) ≤ sqrt (8 * a * M_rel + 8 * b) :=
    (integral_sqrt_le_sqrt_integral μT (fun ω ↦ cumDiffSq_nonneg (X ω) (T - 1))
      hgap.2.2.2.1 hgap.2.2.2.2.1).trans (Real.sqrt_le_sqrt hmu_le)
  have hsup_le : (∫ ω, sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal) ∂μT) ≤
      9 * D * (1 + 2 * C_rel ^ (1 / (4 * qHat)) *
        sqrt ((σ_eff / (K : ℝ)) * (a * M_rel + b))) := by
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · have hcon : (fun ω ↦ sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal)) =
          fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        have himg : (fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal = {0} := by
          ext y; constructor
          · rintro ⟨p, hp, rfl⟩
            have hpX : p = X1 := (sub_eq_zero.mp (norm_le_zero_iff.mp (hD0 ▸ hD p hp))).symm
            simp [hpX]
          · rintro rfl; rcases hX_ne with ⟨p, hp⟩
            have hpX : p = X1 := (sub_eq_zero.mp (norm_le_zero_iff.mp (hD0 ▸ hD p hp))).symm
            exact ⟨p, hp, by simp [hpX]⟩
        rw [himg, csSup_singleton]
      rw [hcon, integral_const, probReal_univ, one_smul, ← hD0]
      norm_num
    · have hηg0 : 0 < D / 2 := by positivity
      have hg := (ghost_da_rel_noise_sup_le hK hT X1 xStar hq0 hq hηg0 hX_ne hmono hsol hL hreg
        hJ hD_nn hD_sol hD hσ_nn hrel).2
      have hcoeff : D ^ 2 / (2 * (D / 2)) + 6 * D + 4 * (D / 2) = 9 * D := by
        field_simp [hD_pos.ne']; ring
      rwa [hcoeff] at hg
  refine ⟨hgap.1, (hgap.2.2.2.2.2.trans ?_).trans_eq (one_div_mul_eq_div _ _)⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [altRelNoiseBound_def]; dsimp only
  change _ ≤ (6 * L ^ 2 + 5 * L + D ^ 2 / 2 + 1) * M_rel +
    (D ^ 2 / 2) * sqrt (8 * a * M_rel + 8 * b) +
    (6 * L ^ 2 + 5 * L + 2) * J_eff ^ 2 + D ^ 2 / 2 +
    12 * L ^ 2 * (a * M_rel + b) +
    9 * D * (1 + 2 * C_rel ^ (1 / (4 * qHat)) *
      sqrt ((σ_eff / (K : ℝ)) * (a * M_rel + b)))
  have ht1 := mul_le_mul_of_nonneg_left hlam1_le
    (by positivity : 0 ≤ 6 * L ^ 2 + 5 * L + D ^ 2 / 2)
  have ht2 := mul_le_mul_of_nonneg_left hsqrt_mu_le (by positivity : 0 ≤ D ^ 2 / 2)
  have ht3 : (3 * L ^ 2 / 2) * (∫ ω, cumDiffSq (X ω) (T - 1) ∂μT) ≤
      12 * L ^ 2 * (a * M_rel + b) :=
    (mul_le_mul_of_nonneg_left hmu_le (by positivity : 0 ≤ 3 * L ^ 2 / 2)).trans_eq (by ring)
  linarith

/-- End-to-end $\mathcal{O}(1 / T)$ expected restricted-gap convergence for uncompressed $K$-node
`(Alt)` QODA under almost-sure boundedness and relative noise without cocoercivity. -/
theorem them_relative_A_uncompressed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E} {Xcal : Set E}
    {xStar X1 : E} {qHat L D σR J : ℝ} {K T : ℕ} (hX_ne : Xcal.Nonempty)
    (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A) (hsol : IsVISolution A xStar)
    (hD_nn : 0 ≤ D) (hD_sol : ‖X1 - xStar‖ ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    (hU : IsRelativeNoise μ A U σR) (hU_meas : StronglyMeasurableNoise U)
    (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J) (hq0 : 0 < qHat)
    (hq_alt : qHat ≤ 1 / 4) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ K
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (uncompressedBatchOracle A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (uncompressedBatchOracle A U) T ω)
        ∂runHistoryMeasure ν T) ≤ altRelNoiseBound qHat L D σR J K / (T : ℝ) := by
  intro ν
  rw [uncompressedBatchOracle_eq_stageBatchOracle]
  exact rel_noise_alt_master_convergence hK hT X1 xStar hq0 hq_alt hX_ne hmono hsol hL
    (isRegularStageOracle_uncompressed (c₁ := 1 + σR) (c₂ := 0) hL hU_meas
      (by linarith [hU.nonneg]) le_rfl fun x ↦ ⟨hU.integrable x, hU.mean_zero x,
        hU.integrable_norm_sq x,
        by simpa only [add_zero] using hU.expected_norm_sq_stochasticDualVector_le x⟩)
    (fun _ x ↦ hJ.2 x) hD_nn hD_sol hD hU.nonneg
    fun _ _ x ↦ by simpa only [stochasticDualVector_sub_operator] using hU.variance_le x

/-- Theorem 5.2: end-to-end $\mathcal{O}(1 / T)$ expected restricted-gap
convergence for multi-stage layer-wise quantized $K$-node `(Alt)` QODA on
`EuclideanSpace ℝ (Fin d)` under almost-sure boundedness and relative noise without cocoercivity,
with repaired positive zero-noise leading terms. -/
theorem them_relative_A {d M : ℕ} (hd : 0 < d) (S : ℕ → LayerQuantScheme d M) {q : ℝ}
    (hq : 1 ≤ q) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))} {xStar X1 : EuclideanSpace ℝ (Fin d)}
    {qHat L D σR J εQ_sup : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D) (hD_sol : ‖X1 - xStar‖ ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hU : IsRelativeNoise μ A U σR)
    (hU_meas : StronglyMeasurableNoise U)
    (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J)
    (hq0 : 0 < qHat) (hq_alt : qHat ≤ 1 / 4) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hεQ_nn : 0 ≤ εQ_sup) (hS : ∀ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ εQ_sup) :
    let J_eff := (d : ℝ) * J
    let σ_eff := εQ_sup * σR + εQ_sup + σR
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (μ.prod (coinMeasure d)) K
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (quantizedBatchOracle S q A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (quantizedBatchOracle S q A U) T ω)
        ∂runHistoryMeasure ν T) ≤ altRelNoiseBound qHat L D σ_eff J_eff K / (T : ℝ) := by
  intro J_eff σ_eff ν
  rw [quantizedBatchOracle_eq_stageBatchOracle]
  have hσR := hU.nonneg
  exact rel_noise_alt_master_convergence hK hT X1 xStar hq0 hq_alt hX_ne hmono hsol hL
    (isRegularStageOracle_quantized (c₁ := 1 + σR) (c₂ := 0) S hq hL hU_meas
      (by linarith) le_rfl fun x ↦ ⟨hU.integrable x, hU.mean_zero x, hU.integrable_norm_sq x,
        by simpa only [add_zero] using hU.expected_norm_sq_stochasticDualVector_le x⟩)
    (fun s x ↦ ae_norm_quantSample_stochasticDualVector_le S hq hJ s x)
    hD_nn hD_sol hD (by dsimp only [σ_eff]; positivity)
    fun t ht x ↦ by
      rw [(quantSample_prod_properties (S (t - 1)) hq A hU_meas x (hU.integrable x)
        (hU.integrable_norm_sq x) (hU.mean_zero x)).2.2.2.2.2]
      exact le_trans (hU.expected_layerQuantEuclidean_sub_operator_le hd (S (t - 1)) hq x)
        (mul_le_mul_of_nonneg_right (by dsimp only [σ_eff]; nlinarith [hS t ht]) (sq_nonneg _))

/-- Constant-stage specialization: when all active stage variances on `1 ≤ t ≤ T` equal `εQ0`,
both the active-stage supremum `εQ_sup` and `avgQuantVar J_st T Tmj εQ` equal `εQ0` (and hence
`εQ_sup = avgQuantVar`). On heterogeneous schedules one can have `avgQuantVar < εQ_sup`
(`errata_rel_noise_avgQuantVar_vs_step_sup_counterexample` in `GeneralConvergence`), so step-wise
relative variance bounding in `them_relative_A_multistage` uses `εQ_sup`. -/
lemma avgQuantVar_eq_sup'_of_const_active {R : ℕ} (J_st : Fin R → ℕ) {T : ℕ} (hT : 1 ≤ T)
    (stage : ℕ → Σ m : Fin R, Fin (J_st m)) (εQ : ∀ m : Fin R, Fin (J_st m) → ℝ)
    {εQ0 : ℝ} (hconst : ∀ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2 = εQ0) :
    let Tmj : ∀ m : Fin R, Fin (J_st m) → ℝ :=
      fun m j ↦ (((Icc 1 T).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ)
    let εQ_sup := (Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
      fun t ↦ εQ (stage t).1 (stage t).2
    εQ_sup = avgQuantVar J_st (T : ℝ) Tmj εQ ∧ avgQuantVar J_st (T : ℝ) Tmj εQ = εQ0 := by
  intro Tmj εQ_sup
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_mem : (1 : ℕ) ∈ Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hsup : εQ_sup = εQ0 := le_antisymm
    (Finset.sup'_le _ _ fun t ht ↦ (hconst t ht).le)
    ((hconst 1 h1_mem).symm.trans_le
      (Finset.le_sup' (fun t ↦ εQ (stage t).1 (stage t).2) h1_mem))
  have havg : avgQuantVar J_st (T : ℝ) Tmj εQ = εQ0 := by
    rw [avgQuantVar_def, sum_stage_filter_card_mul]
    rw [Finset.sum_congr rfl hconst]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  exact ⟨hsup.trans havg.symm, havg⟩

/-- Heterogeneous multi-stage specialization of Theorem 5.2 for `(Alt)`
QODA under almost-sure boundedness and relative noise without cocoercivity: couples stage durations
`Tmj` to `S` via `stage`, proves `avgQuantVar J_st (T : ℝ) Tmj εQ ≤ εQ_sup`, and derives the
$\mathcal{O}(1 / T)$ convergence bound with the active-stage supremum `εQ_sup`. -/
theorem them_relative_A_multistage {d M R : ℕ} (hd : 0 < d) (S : ℕ → LayerQuantScheme d M)
    {q : ℝ} (hq : 1 ≤ q) {J_st : Fin R → ℕ}
    (stage : ℕ → Σ m : Fin R, Fin (J_st m)) (εQ : ∀ m : Fin R, Fin (J_st m) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))} {xStar X1 : EuclideanSpace ℝ (Fin d)}
    {qHat L D σR J : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D) (hD_sol : ‖X1 - xStar‖ ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hU : IsRelativeNoise μ A U σR)
    (hU_meas : StronglyMeasurableNoise U)
    (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J)
    (hq0 : 0 < qHat) (hq_alt : qHat ≤ 1 / 4) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hεQ_nn : ∀ (m : Fin R) (j : Fin (J_st m)), 0 ≤ εQ m j)
    (hS : ∀ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ εQ (stage t).1 (stage t).2) :
    let Tmj : ∀ m : Fin R, Fin (J_st m) → ℝ :=
      fun m j ↦ (((Icc 1 T).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ)
    let εQ_sup := (Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
      fun t ↦ εQ (stage t).1 (stage t).2
    let J_eff := (d : ℝ) * J
    let σ_eff := εQ_sup * σR + εQ_sup + σR
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (μ.prod (coinMeasure d)) K
    avgQuantVar J_st (T : ℝ) Tmj εQ ≤ εQ_sup ∧
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (quantizedBatchOracle S q A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (quantizedBatchOracle S q A U) T ω)
        ∂runHistoryMeasure ν T) ≤ altRelNoiseBound qHat L D σ_eff J_eff K / (T : ℝ) := by
  intro Tmj εQ_sup J_eff σ_eff ν
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_mem : (1 : ℕ) ∈ Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hεQ_sup_nn : 0 ≤ εQ_sup :=
    le_trans (hεQ_nn (stage 1).1 (stage 1).2)
      (Finset.le_sup' (fun t ↦ εQ (stage t).1 (stage t).2) h1_mem)
  have hS_sup : ∀ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ εQ_sup := fun t ht ↦
    le_trans (hS t ht) (Finset.le_sup' (fun s ↦ εQ (stage s).1 (stage s).2) ht)
  have havg_le : avgQuantVar J_st (T : ℝ) Tmj εQ ≤ εQ_sup := by
    rw [avgQuantVar_def, sum_stage_filter_card_mul]
    have hsum : (∑ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2) ≤ (T : ℝ) * εQ_sup := by
      calc ∑ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2
          ≤ ∑ _ ∈ Icc 1 T, εQ_sup := Finset.sum_le_sum fun t ht ↦
            Finset.le_sup' (fun s ↦ εQ (stage s).1 (stage s).2) ht
        _ = (T : ℝ) * εQ_sup := by simp [Nat.card_Icc, nsmul_eq_mul]
    rw [one_div_mul_eq_div, div_le_iff₀ hT_pos]; linarith
  exact ⟨havg_le, them_relative_A hd S hq hX_ne hmono hL hsol hD_nn hD_sol hD hU
    hU_meas hJ hq0 hq_alt hK hT hεQ_sup_nn hS_sup⟩

end GhostDAAndRelativeConvergence

end Papers.arxiv_2505_14371
