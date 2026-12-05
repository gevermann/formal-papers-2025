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

public import Papers.arxiv_2505_14371.AltBoundedExecution

/-!
# Convergence under `(Alt)` Schedule and Absolute Noise, and Appendix F Errata

Formalization of the `(Alt)` sum-of-squared-norms bound, $\mathcal{O}(T^{1 - \hat{q}})$
unweighted squared-norm bound, `(Alt)` general restricted-gap lemma, end-to-end
$\mathcal{O}(1 / \sqrt{T K} + 1 / \sqrt{T})$ absolute-noise convergence theorems (uncompressed
and layer-wise quantized via `avgQuantVar`), and Appendix F errata counterexamples for
`arXiv:2505.14371v1`.

## Main declarations

- **Sum-of-squared-norms & `(Alt)` gap reduction**:
  `Papers.arxiv_2505_14371.norm_operator_le_of_isRegularStageOracle_ae`,
  `Papers.arxiv_2505_14371.expected_sum_sq_norm_alt_le`,
  `Papers.arxiv_2505_14371.expected_unweighted_sum_sq_norm_alt_le`,
  `Papers.arxiv_2505_14371.altQoda_expected_gap_pre_noise_le`,
  `Papers.arxiv_2505_14371.lem_bound_for_gap_altQoda`.
- **Absolute-noise `(Alt)` convergence**:
  `Papers.arxiv_2505_14371.abs_noise_alt_master_convergence`,
  `Papers.arxiv_2505_14371.them_absolute_A_uncompressed`,
  `Papers.arxiv_2505_14371.them_absolute_A`,
  `Papers.arxiv_2505_14371.sqrt_avgQuantVar_eq_avgSqrtQuantVar_of_const`,
  `Papers.arxiv_2505_14371.avgSqrtQuantVar_lt_sqrt_avgQuantVar_of_ne`,
  `Papers.arxiv_2505_14371.them_absolute_A_avgQuantVar`.
- **Appendix F errata counterexamples**:
  `Papers.arxiv_2505_14371.errata_gamma_sq_index_shift_counterexample`,
  `Papers.arxiv_2505_14371.errata_alt_coeff_three_vs_six_counterexample`,
  `Papers.arxiv_2505_14371.errata_them_absolute_A_zero_numerator_counterexample`,
  `Papers.arxiv_2505_14371.errata_sqrt_mu_le_mu_counterexample`.

## Source correspondence

- `asb_model.tex`: `\label{assumption:almostsure}`, `\label{eq:learning_rate_alt}`.
- `appendix.tex`: `\label{lem:bound_on_sum_of_square_norms}` (Lemma F.12), lines 1128-1149,
  `\label{lem:bound_for_gap}` (Lemma F.14), `\label{them:absolute_A}` (Theorem F.15).

## Formalization notes

- `arXiv:2505.14371v1`, `appendix.tex`, line 1095: prints
  $\gamma_{t-1}^2 \le 1 / \sqrt{1 + \lambda_{t+1}}$ (refuted at $t = 2$ by
  `errata_gamma_sq_index_shift_counterexample`); the true shifted bound is
  $\gamma_{t+1}^2 \le 1 / \sqrt{1 + \lambda_{t-1}}$ (`altGamma_sq_le_inv_sqrt_cumFeedbackSq`).
- `arXiv:2505.14371v1`, `appendix.tex`, line 1187: prints coefficient $3 L^2 + 5 L$ instead of
  $6 L^2 + 5 L$ (refuted by `errata_alt_coeff_three_vs_six_counterexample`).
- `arXiv:2505.14371v1`, `appendix.tex`, `\label{them:absolute_A}` (line 1222): the displayed
  $\mathcal{O}$ numerator vanishes at $\sigma = \widehat{\varepsilon_Q} = 0$, whereas noiseless
  `(Alt)` QODA at $T = K = 1$ has strictly positive restricted gap
  (`errata_them_absolute_A_zero_numerator_counterexample`).
- `arXiv:2505.14371v1`, `appendix.tex`, line 1228: uses $\sqrt{\mu_{T-1}} \le \mu_{T-1}$ and
  $\eta_t \le 1/8$ (refuted on a closed-loop `(Alt)` trajectory by
  `errata_sqrt_mu_le_mu_counterexample`); we repair via Jensen's inequality
  $\mathbb{E}[\sqrt{\mu_{T-1}}] \le \sqrt{\mathbb{E}[\mu_{T-1}]}$ and $\eta_t \le 1$.
-/

public section
noncomputable section

open scoped BigOperators RealInnerProductSpace Topology MeasureTheory
open MeasureTheory Filter
open Finset (Icc)
open Real (sqrt)

namespace Papers.arxiv_2505_14371

private lemma iAdd {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg

private lemma iSub {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg

private lemma iSum {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] (μ : Measure α)
    (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact iAdd (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intSum {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure α) (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s)) (iSum μ s hs), ih hs]

private lemma sum_Icc_two_shift (f : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Icc 2 T, f t) = ∑ s ∈ Icc 1 (T - 1), f (s + 1) :=
  Finset.sum_bij (fun t _ ↦ t - 1)
    (fun _ ht ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
      by have := (Finset.mem_Icc.mp ht).2; omega⟩)
    (fun _ ha _ hb _ ↦ by
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
    (fun s hs ↦ ⟨s + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; omega,
      by have := (Finset.mem_Icc.mp hs).1; have := (Finset.mem_Icc.mp hs).2; omega⟩,
      Nat.add_sub_cancel s 1⟩)
    (fun t ht ↦ by have := (Finset.mem_Icc.mp ht).1; rw [Nat.sub_add_cancel (by omega : 1 ≤ t)])

private lemma sqrt_one_add_two_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sqrt (1 + a + b) ≤ 1 + sqrt a + sqrt b := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + sqrt a + sqrt b)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma altQodaMidpointX_one_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℕ → Type*} {K : ℕ} (X1 : E) (qHat : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E)
    {n : ℕ} (ω : RunHistory B n) :
    altQodaMidpointX X1 qHat oracle ω 1 = X1 := by
  rw [altQodaMidpointX_def]
  exact odaMidpointX_one_of_zero X1 _ _ (altQodaFeedback_zero_step X1 qHat oracle ω)

private lemma ae_cumFeedbackSq_le {E Ω₀ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {K T : ℕ} (hK : 1 ≤ K) (X1 : E) {qHat L J_eff : ℝ} (hq : qHat ≤ 1 / 2)
    {A : E → E} {G : ℕ → E → Ω₀ → E} (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G) (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff) :
    ∀ᵐ ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T
      ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T,
      (∀ t ∈ Icc 1 T, ‖nodeAvgVec (altQodaFeedback X1 qHat (stageBatchOracle K G) ω t)‖ ≤ J_eff) ∧
      (∀ m ≤ T, cumFeedbackSq (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) m ≤
        (m : ℝ) * J_eff ^ 2) := by
  filter_upwards [ae_altQodaFeedback_norm_le X1 hq hL hreg hJ] with ω hω
  have hv : ∀ t ∈ Icc 1 T,
      ‖nodeAvgVec (altQodaFeedback X1 qHat (stageBatchOracle K G) ω t)‖ ≤ J_eff :=
    fun t ht ↦ norm_nodeAvgVec_le_of_forall_le hK (hω t ht)
  refine ⟨hv, fun m hm ↦ ?_⟩
  rw [cumFeedbackSq_def]
  refine (Finset.sum_le_sum fun t ht ↦
    (show ‖nodeAvgVec (altQodaFeedback X1 qHat (stageBatchOracle K G) ω t)‖ ^ 2 ≤ J_eff ^ 2 from
      ?_)).trans_eq <| by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have htT := Finset.Icc_subset_Icc_right hm ht
  have h1 := hv t htT
  have hJ0 : 0 ≤ J_eff := (norm_nonneg _).trans h1
  nlinarith [norm_nonneg (nodeAvgVec (altQodaFeedback X1 qHat (stageBatchOracle K G) ω t))]

/-! ### 1. Operator Bound, Sum of Squared Norms, and `(Alt)` Gap Reduction -/

section AltSquaredNormsAndGap

variable {E Ω₀ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]

/-- From stagewise `IsRegularStageOracle` unbiasedness and an almost-sure stage bound
$\|G(s, x, \omega_0)\| \le J_{\mathrm{eff}}$, the exact operator satisfies $\|A(x)\| \le
J_{\mathrm{eff}}$ globally and $0 \le J_{\mathrm{eff}}$. -/
lemma norm_operator_le_of_isRegularStageOracle_ae {A : E → E} {G : ℕ → E → Ω₀ → E} {J_eff : ℝ}
    (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff) :
    0 ≤ J_eff ∧ ∀ x : E, ‖A x‖ ≤ J_eff := by
  have hAx : ∀ x : E, ‖A x‖ ≤ J_eff := fun x ↦ by
    have hsub := hreg.2.2 0 x
    have hG_eq : (fun ω₀ ↦ G 0 x ω₀) = fun ω₀ ↦ (G 0 x ω₀ - A x) + A x := funext fun _ ↦ by abel
    have hG_i : Integrable (fun ω₀ ↦ G 0 x ω₀) μ₀ := by
      rw [hG_eq]; exact hsub.1.add (integrable_const _)
    have hG_int : (∫ ω₀, G 0 x ω₀ ∂μ₀) = A x := by
      rw [hG_eq, integral_add hsub.1 (integrable_const _), hsub.2.1, zero_add, integral_const,
        probReal_univ, one_smul]
    calc ‖A x‖ = ‖∫ ω₀, G 0 x ω₀ ∂μ₀‖ := by rw [hG_int]
      _ ≤ ∫ ω₀, ‖G 0 x ω₀‖ ∂μ₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, J_eff ∂μ₀ := integral_mono_ae hG_i.norm (integrable_const _) (hJ 0 x)
      _ = J_eff := by rw [integral_const, probReal_univ, one_smul]
  exact ⟨(norm_nonneg (A 0)).trans (hAx 0), hAx⟩

/-- Lemma F.12: under almost-sure sample boundedness
$\|G(s, x, \omega_0)\| \le J_{\mathrm{eff}}$ and $\hat{q} \in [0, 1/4]$, the `(Alt)` closed-loop
expected $\gamma$-weighted squared operator norms and $\eta$-scaled iterate differences satisfy
$\mathbb{E}[\sum_{t=1}^T \gamma_t \|A(X_{t+1/2})\|^2 + \sum_{t=1}^T \|X_t - X_{t+1}\|^2 /
(8 \eta_t)] \le a \mathbb{E}[\sqrt{\lambda_{T-1}}] + b$ with the sharp `altNormBoundB` constant. -/
theorem expected_sum_sq_norm_alt_le {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (X1 xStar : E)
    {qHat L D J_eff : ℝ} (hq0 : 0 ≤ qHat) (hq : qHat ≤ 1 / 4) {A : E → E} {G : ℕ → E → Ω₀ → E}
    (hmono : IsMonotoneOperator A) (hsol : IsVISolution A xStar) (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G) (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff)
    (hD_sol : ‖X1 - xStar‖ ≤ D) :
    let μT := runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T
    let vhat := altQodaFeedback (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
      (stageBatchOracle K G)
    let X := altQodaPrimalX (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
      (stageBatchOracle K G)
    let xhalf := altQodaMidpointX (B := fun _ ↦ NodeBatch Ω₀ K) (n := T) X1 qHat
      (stageBatchOracle K G)
    let η := fun ω t ↦ altEta (vhat ω) (X ω) t
    let γ := fun ω t ↦ altGamma (vhat ω) qHat t
    Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) μT ∧
    Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * η ω t)) μT ∧
    Integrable (fun ω ↦ sqrt (cumFeedbackSq (vhat ω) (T - 1))) μT ∧
    (∫ ω, (∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) ∂μT) +
      (∫ ω, (∑ t ∈ Icc 1 T, ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * η ω t)) ∂μT) ≤
      altNormBoundA L D * (∫ ω, sqrt (cumFeedbackSq (vhat ω) (T - 1)) ∂μT) +
        altNormBoundB L D J_eff 0 := by
  intro μT vhat X xhalf η γ
  have hq_half : qHat ≤ 1 / 2 := by linarith
  have hint := altQoda_stage_integrability (K := K) (T := T) X1 hq_half hL hreg
  have hγA_i : ∀ t ∈ Icc 1 T, Integrable (fun ω ↦ γ ω t * ‖A (xhalf ω t)‖ ^ 2) μT :=
    fun t _ ↦ (hint.1 t).2.2.mono'
      (((hint.2.2.2.2.1 t).2.stronglyMeasurable).mul
        ((hL.continuous.comp_stronglyMeasurable (hint.1 t).1).norm.measurable.pow_const
          2).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (altGamma_pos _ _ _).le,
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (altGamma_le_one _ hq_half _))
  have hsum_γA_i : Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) μT :=
    iSum μT (Icc 1 T) hγA_i
  have hsum_diff_i :
      Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * η ω t)) μT :=
    iSum μT (Icc 1 T) fun t _ ↦ (hint.2.2.2.1 t).2.2.2.2.2
  have hsqrt_i : Integrable (fun ω ↦ sqrt (cumFeedbackSq (vhat ω) (T - 1))) μT :=
    (hint.2.2.2.1 (T - 1)).2.1
  refine ⟨hsum_γA_i, hsum_diff_i, hsqrt_i, ?_⟩
  rcases norm_operator_le_of_isRegularStageOracle_ae hreg hJ with ⟨hJ_nn, hA_bdd⟩
  have hae := ae_cumFeedbackSq_le (K := K) (T := T) hK X1 hq_half hL hreg hJ
  rcases eq_or_lt_of_le hT with rfl | hT2
  · have hpt : ∀ᵐ ω ∂μT, (∑ t ∈ Icc 1 1, γ ω t * ‖A (xhalf ω t)‖ ^ 2) +
        (∑ t ∈ Icc 1 1, ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * η ω t)) ≤
        altNormBoundA L D * sqrt (cumFeedbackSq (vhat ω) (1 - 1)) + altNormBoundB L D J_eff 0 := by
      filter_upwards [hae] with ω ⟨hv, _⟩
      have hX1 : X ω 1 = X1 := by dsimp only [X]; rw [altQodaPrimalX_def]; exact altPrimalX_one X1 _
      have hX2 : X ω 2 = X1 - avgFeedback (vhat ω) 1 := by
        dsimp only [X]
        rw [altQodaPrimalX_def, altPrimalX_eq_odaPrimalX, odaPrimalX_def, altEta_two, one_smul,
          odaDualY_def, show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
          ← sub_eq_add_neg]
      have hnorm12 : ‖X ω 1 - X ω 2‖ ≤ J_eff := by
        rw [hX1, hX2, sub_sub_cancel, avgFeedback_eq_nodeAvgVec]
        exact hv 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      have hAx1 : ‖A (xhalf ω 1)‖ ≤ J_eff := hA_bdd _
      have hB : (9 / 8 : ℝ) * J_eff ^ 2 ≤ altNormBoundB L D J_eff 0 := by
        rw [altNormBoundB_def]
        have hL0 := hL.pos.le
        have hEq : (12 * L ^ 2 + 10 * L + 8) * (J_eff ^ 2 + 0 ^ 2) =
            (12 * L ^ 2 + 10 * L) * J_eff ^ 2 + 8 * J_eff ^ 2 := by ring
        have hrest : 0 ≤ (12 * L ^ 2 + 10 * L) * J_eff ^ 2 + 432 * L ^ 6 + 24 * J_eff ^ 2 +
            D ^ 2 + 2 * D ^ 4 := by positivity
        linarith [sq_nonneg J_eff]
      dsimp only [γ, η]
      rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, altGamma_one, altEta_one,
        one_mul, mul_one, Nat.sub_self, cumFeedbackSq_zero, Real.sqrt_zero, mul_zero, zero_add]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm12 2,
        pow_le_pow_left₀ (norm_nonneg _) hAx1 2]
    have hm := integral_mono_ae (iAdd hsum_γA_i hsum_diff_i)
      (iAdd (hsqrt_i.const_mul _) (integrable_const _)) hpt
    rw [integral_add hsum_γA_i hsum_diff_i,
      integral_add (hsqrt_i.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hm
    exact hm
  · let V : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → Fin K → E :=
      fun ω t _ ↦ A (xhalf ω t)
    let U : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → Fin K → E :=
      fun ω t k ↦ vhat ω t k - A (xhalf ω t)
    have hmart := altQoda_martingale_identities (T := T) hK X1 xStar hq_half hL hreg
    have hcross_i : Integrable (fun ω ↦
        altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) xStar T) μT := hmart.1.1
    have hcross_0 : (∫ ω,
        altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) xStar T ∂μT) = 0 := hmart.1.2
    have hrem_i : Integrable (fun ω ↦ ∑ t ∈ Icc 2 T,
        γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) μT :=
      iSum μT (Icc 2 T) fun t ht ↦ (hmart.2.2.2.1 t ht).2.1
    have hrem_le : (∫ ω, (∑ t ∈ Icc 2 T, γ ω t ^ 2 *
        (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) ∂μT) ≤ 0 := by
      rw [intSum μT (Icc 2 T) fun t ht ↦ (hmart.2.2.2.1 t ht).2.1]
      exact Finset.sum_nonpos fun t ht ↦ (hmart.2.2.2.1 t ht).2.2
    have hK_pos : 0 < K := by omega
    have hD_sq : ‖X1 - xStar‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD_sol 2
    let dom : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ := fun ω ↦
      altNormBoundA L D * sqrt (cumFeedbackSq (vhat ω) (T - 1)) + altNormBoundB L D J_eff 0 +
        5 * L * (∑ t ∈ Icc 2 T,
          γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) -
        2 * altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) xStar T
    have hdom_i : Integrable dom μT :=
      iSub (iAdd (iAdd (hsqrt_i.const_mul _) (integrable_const _)) (hrem_i.const_mul _))
        (hcross_i.const_mul 2)
    have hpt : ∀ᵐ ω ∂μT, (∑ t ∈ Icc 1 T, γ ω t * ‖A (xhalf ω t)‖ ^ 2) +
        (∑ t ∈ Icc 1 T, ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * η ω t)) ≤ dom ω := by
      filter_upwards [hae] with ω ⟨hv, _⟩
      have hVU : (fun r j ↦ V ω r j + U ω r j) = vhat ω := funext fun r ↦ funext fun j ↦ by
        simp [V, U]
      have hVU_t : ∀ t, (fun k ↦ V ω t k + U ω t k) = vhat ω t :=
        fun t ↦ funext fun k ↦ add_sub_cancel _ _
      have hPr_eq : altPrimalX X1 (vhat ω) = X ω :=
        funext fun r ↦ (altQodaPrimalX_def _ _ _ _ r).symm
      have hGam_eq : altGamma (vhat ω) qHat = γ ω := rfl
      have hEta_eq : altEta (vhat ω) (X ω) = η ω := rfl
      have hQGam : altQodaGamma X1 qHat (stageBatchOracle K G) ω = γ ω :=
        funext fun s ↦ altQodaGamma_def _ _ _ _ s
      have hQEta : altQodaEta X1 qHat (stageBatchOracle K G) ω = η ω :=
        funext fun s ↦ altQodaEta_def _ _ _ _ s
      have hxh_eq : odaMidpointX X1 (γ ω) (η ω) (vhat ω) = xhalf ω := funext fun r ↦ by
        dsimp only [xhalf]; rw [altQodaMidpointX_def, hQGam, hQEta]
      have hVavg : ∀ t, ‖nodeAvgVec (V ω t)‖ ^ 2 = ‖A (xhalf ω t)‖ ^ 2 := fun t ↦ by
        rw [nodeAvgVec_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel (Nat.cast_pos.mpr hK_pos).ne',
          one_smul]
      have hp := sum_sq_norm_alt_pathwise_le (J := J_eff) (σ := 0) hK_pos X1 hq0 hq (fun _ ↦ A)
        (fun _ ↦ hL) (fun _ ↦ hA_bdd) (V ω) (U ω) xStar hT2
        (fun k ↦ by
          dsimp only [V, U]; rw [add_sub_cancel]; exact altQodaFeedback_zero_step _ _ _ _ k)
        hD_sq (fun t ht ↦ by
          rw [hVU_t]; have := pow_le_pow_left₀ (norm_nonneg _) (hv t ht) 2; nlinarith)
        (fun s _ k ↦ by dsimp only [V]; rw [hVU, hPr_eq, hGam_eq, hEta_eq, hxh_eq])
        (fun t _ ↦ by
          rw [nodeAvgVec_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel (Nat.cast_pos.mpr hK_pos).ne',
            one_smul, hVU, hPr_eq, hGam_eq, hEta_eq, hxh_eq]
          exact hmono.inner_nonneg_of_isVISolution hsol _)
      simp_rw [hVU_t, hVU, hPr_eq, hGam_eq, hEta_eq, hVavg] at hp
      exact hp
    have hm := integral_mono_ae (iAdd hsum_γA_i hsum_diff_i) hdom_i hpt
    have hdom_int : (∫ ω, dom ω ∂μT) =
        altNormBoundA L D * (∫ ω, sqrt (cumFeedbackSq (vhat ω) (T - 1)) ∂μT) +
          altNormBoundB L D J_eff 0 +
          5 * L * (∫ ω, (∑ t ∈ Icc 2 T, γ ω t ^ 2 *
            (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) ∂μT) -
          2 * (∫ ω, altMartingaleCross X1 (γ ω) (η ω) (fun _ ↦ A) (V ω) (U ω) xStar T ∂μT) := by
      dsimp only [dom]
      rw [integral_sub (iAdd (iAdd (hsqrt_i.const_mul _) (integrable_const _)) (hrem_i.const_mul _))
          (hcross_i.const_mul 2),
        integral_add (iAdd (hsqrt_i.const_mul _) (integrable_const _)) (hrem_i.const_mul _),
        integral_add (hsqrt_i.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    rw [integral_add hsum_γA_i hsum_diff_i, hdom_int, hcross_0, mul_zero, sub_zero] at hm
    have hL0 := hL.pos.le
    nlinarith [mul_nonneg (by positivity : 0 ≤ 5 * L) (neg_nonneg.mpr hrem_le)]

/-- Unweighted $\mathcal{O}(T^{1 - \hat{q}})$ bound for
$\sum_{t=1}^T \mathbb{E}[\|A(X_{t+1/2})\|^2]$ under the `(Alt)` schedule (`appendix.tex`,
lines 1128-1149). -/
theorem expected_unweighted_sum_sq_norm_alt_le {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (X1 xStar : E)
    {qHat L D J_eff : ℝ} (hq0 : 0 ≤ qHat) (hq : qHat ≤ 1 / 4) {A : E → E} {G : ℕ → E → Ω₀ → E}
    (hmono : IsMonotoneOperator A) (hsol : IsVISolution A xStar) (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G) (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff)
    (hD_sol : ‖X1 - xStar‖ ≤ D) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let xhalf := fun ω t ↦ altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t
    (∑ t ∈ Icc 1 T, ∫ ω, ‖A (xhalf ω t)‖ ^ 2 ∂μT) ≤
      (altNormBoundA L D * sqrt ((T : ℝ) * J_eff ^ 2) + altNormBoundB L D J_eff 0) *
        (1 + (T : ℝ) * J_eff ^ 2) ^ (1 / 2 - qHat) := by
  intro ν μT xhalf
  have hq_half : qHat ≤ 1 / 2 := by linarith
  have hint := altQoda_stage_integrability (K := K) (T := T) X1 hq_half hL hreg
  have hsum := expected_sum_sq_norm_alt_le hK hT X1 xStar hq0 hq hmono hsol hL hreg hJ hD_sol
  have hae := ae_cumFeedbackSq_le (K := K) (T := T) hK X1 hq_half hL hreg hJ
  let B : ℝ := 1 + (T : ℝ) * J_eff ^ 2
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hγ_i := iSum μT (Icc 1 T) fun t _ ↦ (hint.1 t).2.2
  have hpt : ∀ᵐ ω ∂μT, (∑ t ∈ Icc 1 T, ‖A (xhalf ω t)‖ ^ 2) ≤
      B ^ (1 / 2 - qHat) * ∑ t ∈ Icc 1 T,
        altGamma (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) qHat t *
          ‖A (xhalf ω t)‖ ^ 2 := by
    filter_upwards [hae] with ω ⟨_, hlam⟩
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT := (Finset.mem_Icc.mp ht).2
    have hlam_t : cumFeedbackSq (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) (t - 2) ≤
        (T : ℝ) * J_eff ^ 2 :=
      (hlam (t - 2) (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
        (sq_nonneg _))
    have hpos : 0 < 1 + cumFeedbackSq (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) (t - 2) :=
      by linarith [cumFeedbackSq_nonneg (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) (t - 2)]
    have h1 : 1 ≤ B ^ (1 / 2 - qHat) *
        (1 / (1 + cumFeedbackSq (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) (t - 2)) ^
          (1 / 2 - qHat)) := by
      rw [mul_one_div, one_le_div (Real.rpow_pos_of_pos hpos _)]
      exact Real.rpow_le_rpow hpos.le (by dsimp only [B]; linarith) (sub_nonneg.mpr hq_half)
    rw [altGamma_def]; linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖A (xhalf ω t)‖)]
  have hle1 : (∑ t ∈ Icc 1 T, ∫ ω, ‖A (xhalf ω t)‖ ^ 2 ∂μT) ≤
      B ^ (1 / 2 - qHat) * ∫ ω, (∑ t ∈ Icc 1 T,
        altGamma (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) qHat t *
          ‖A (xhalf ω t)‖ ^ 2) ∂μT := by
    rw [← intSum μT (Icc 1 T) fun t _ ↦ (hint.1 t).2.2]
    exact (integral_mono_ae hγ_i (hsum.1.const_mul _) hpt).trans_eq (integral_const_mul _ _)
  have hsqrt_le : (∫ ω, sqrt (cumFeedbackSq
      (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) (T - 1)) ∂μT) ≤
      sqrt ((T : ℝ) * J_eff ^ 2) := by
    refine (integral_mono_ae hsum.2.2.1 (integrable_const _) ?_).trans_eq <| by
      rw [integral_const, probReal_univ, one_smul]
    filter_upwards [hae] with ω ⟨_, hlam⟩
    exact Real.sqrt_le_sqrt <| (hlam (T - 1) (Nat.sub_le T 1)).trans <|
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T 1)) (sq_nonneg _)
  have hdiff_nn : 0 ≤ ∫ ω, (∑ t ∈ Icc 1 T,
      ‖altQodaPrimalX X1 qHat (stageBatchOracle K G) ω t -
        altQodaPrimalX X1 qHat (stageBatchOracle K G) ω (t + 1)‖ ^ 2 /
        (8 * altEta (altQodaFeedback X1 qHat (stageBatchOracle K G) ω)
          (altQodaPrimalX X1 qHat (stageBatchOracle K G) ω) t)) ∂μT :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun t _ ↦
      div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (altEta_pos _ _ _)).le
  have hgam_le : (∫ ω, (∑ t ∈ Icc 1 T,
        altGamma (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) qHat t *
          ‖A (xhalf ω t)‖ ^ 2) ∂μT) ≤
      altNormBoundA L D * sqrt ((T : ℝ) * J_eff ^ 2) + altNormBoundB L D J_eff 0 := by
    have := hsum.2.2.2
    have hA_nn := altNormBoundA_nonneg hL.pos.le D
    nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hA_nn]
  exact hle1.trans ((mul_le_mul_of_nonneg_left hgam_le
    (Real.rpow_pos_of_pos hB_pos _).le).trans_eq (mul_comm _ _))

private lemma altQoda_expected_gap_core [SecondCountableTopology E] {K T : ℕ} (hK : 1 ≤ K)
    (hT : 1 ≤ T) (X1 : E) {qHat L D J_eff : ℝ} (hq0 : 0 ≤ qHat) (hq : qHat ≤ 1 / 4)
    {A : E → E} {G : ℕ → E → Ω₀ → E} {Xcal : Set E} (hX_ne : Xcal.Nonempty)
    (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff)
    (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) :
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω))
      (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) ∧
    Integrable (fun ω ↦ sqrt (cumFeedbackSq
      (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) (T - 1)))
      (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) ∧
    Integrable (fun ω ↦ sqrt (cumFeedbackSq
      (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) T))
      (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) ∧
    Integrable (fun ω ↦ sqrt (cumDiffSq
      (altQodaPrimalX X1 qHat (stageBatchOracle K G) ω) (T - 1)))
      (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) ∧
    Integrable (fun ω ↦ cumDiffSq
      (altQodaPrimalX X1 qHat (stageBatchOracle K G) ω) (T - 1))
      (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω)
        ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) ≤
      (1 / (T : ℝ)) *
        ((6 * L ^ 2 + 5 * L + D ^ 2 / 2) * (∫ ω, sqrt (cumFeedbackSq
            (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) (T - 1))
            ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) +
          (∫ ω, sqrt (cumFeedbackSq
            (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) T)
            ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) +
          (D ^ 2 / 2) * (∫ ω, sqrt (cumDiffSq
            (altQodaPrimalX X1 qHat (stageBatchOracle K G) ω) (T - 1))
            ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) +
          (6 * L ^ 2 + 5 * L) * J_eff ^ 2 + D ^ 2 / 2 + 2 * J_eff ^ 2 +
          (3 * L ^ 2 / 2) * (∫ ω, cumDiffSq
            (altQodaPrimalX X1 qHat (stageBatchOracle K G) ω) (T - 1)
            ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) +
          ∫ ω, sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T,
            (avgFeedback (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) t -
              A (altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t)),
            p - X1⟫) '' Xcal) ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) ∧
    (∫ ω, sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T,
        (avgFeedback (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) t -
          A (altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t)),
        p - X1⟫) '' Xcal) ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) ≤
      D * sqrt (∑ t ∈ Icc 1 T, ∫ ω,
        ‖avgFeedback (altQodaFeedback X1 qHat (stageBatchOracle K G) ω) t -
          A (altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t)‖ ^ 2
        ∂runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T) := by
  let μT := runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T
  let vhat : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → Fin K → E :=
    altQodaFeedback X1 qHat (stageBatchOracle K G)
  let X : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → E :=
    altQodaPrimalX X1 qHat (stageBatchOracle K G)
  let xhalf : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → E :=
    altQodaMidpointX X1 qHat (stageBatchOracle K G)
  let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
  have hq_half : qHat ≤ 1 / 2 := by linarith
  have hK_pos : 0 < K := by omega
  have hL0 := hL.pos.le
  have hint := altQoda_stage_integrability (K := K) (T := T) X1 hq_half hL hreg
  have hmart := altQoda_martingale_identities (T := T) hK X1 X1 hq_half hL hreg
  rcases hmart.2.1 with ⟨martRem, hmart_i, hmart_0, hmart_eq⟩
  let V : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → Fin K → E := fun ω t _ ↦ A (xhalf ω t)
  let U : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → Fin K → E :=
    fun ω t k ↦ vhat ω t k - A (xhalf ω t)
  let γ : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → ℝ := fun ω t ↦ altGamma (vhat ω) qHat t
  let η : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℕ → ℝ := fun ω t ↦ altEta (vhat ω) (X ω) t
  let R : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ := fun ω ↦
    (6 * L ^ 2 + 5 * L + D ^ 2 / 2) * sqrt (cumFeedbackSq (vhat ω) (T - 1)) +
      sqrt (cumFeedbackSq (vhat ω) T) +
      (D ^ 2 / 2) * sqrt (cumDiffSq (X ω) (T - 1)) +
      (6 * L ^ 2 + 5 * L) * J_eff ^ 2 + D ^ 2 / 2 + 2 * J_eff ^ 2 +
      (3 * L ^ 2 / 2) * cumDiffSq (X ω) (T - 1) +
      (5 * L / 2) * ∑ t ∈ Icc 2 T,
        γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) +
      martRem ω
  have hlam1_i := (hint.2.2.2.1 (T - 1)).2.1
  have hlam_i := (hint.2.2.2.1 T).2.1
  have hmu1_i := (hint.2.2.2.1 (T - 1)).2.2.2.1
  have hmu_i := (hint.2.2.2.1 (T - 1)).2.2.1
  have hrem_i : Integrable (fun ω ↦ ∑ t ∈ Icc 2 T,
      γ ω t ^ 2 * (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) μT :=
    iSum μT (Icc 2 T) fun t ht ↦ (hmart.2.2.2.1 t ht).2.1
  have hrem_le : (∫ ω, (∑ t ∈ Icc 2 T, γ ω t ^ 2 *
      (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) ∂μT) ≤ 0 := by
    rw [intSum μT (Icc 2 T) fun t ht ↦ (hmart.2.2.2.1 t ht).2.1]
    exact Finset.sum_nonpos fun t ht ↦ (hmart.2.2.2.1 t ht).2.2
  have hR_i : Integrable R μT :=
    iAdd (iAdd (iAdd (iAdd (iAdd (iAdd (iAdd (iAdd (hlam1_i.const_mul _) hlam_i)
      (hmu1_i.const_mul _)) (integrable_const _)) (integrable_const _)) (integrable_const _))
      (hmu_i.const_mul _)) (hrem_i.const_mul _)) hmart_i
  have hae := ae_cumFeedbackSq_le (K := K) (T := T) hK X1 hq_half hL hreg hJ
  have hgap := altQoda_expected_restrictedGap_le hK hT X1 hq_half hX_ne hmono hL hreg hD_nn hD
    hR_i (by
      filter_upwards [hae] with ω ⟨hv, _⟩ p hp
      have hVU : (fun r j ↦ V ω r j + U ω r j) = vhat ω := funext fun r ↦ funext fun j ↦ by
        simp [V, U]
      have hVU_t : ∀ t, (fun k ↦ V ω t k + U ω t k) = vhat ω t :=
        fun t ↦ funext fun k ↦ add_sub_cancel _ _
      have hU_avg : ∀ t, nodeAvgVec (U ω t) = avgFeedback (vhat ω) t - A (xhalf ω t) := fun t ↦ by
        dsimp only [U]
        rw [nodeAvgVec_sub, ← avgFeedback_eq_nodeAvgVec, nodeAvgVec_def, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          one_div_mul_cancel (Nat.cast_pos.mpr hK_pos).ne', one_smul]
      have hV_avg : ∀ t, nodeAvgVec (V ω t) = A (xhalf ω t) := fun t ↦ by
        dsimp only [V]
        rw [nodeAvgVec_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          one_div_mul_cancel (Nat.cast_pos.mpr hK_pos).ne', one_smul]
      have hsplit_fb : (∑ t ∈ Icc 1 T, ⟪avgFeedback (vhat ω) t, xhalf ω t - p⟫) =
          (∑ t ∈ Icc 1 T, ⟪nodeAvgVec (V ω t), xhalf ω t - p⟫) +
            ∑ t ∈ Icc 1 T, ⟪nodeAvgVec (U ω t), xhalf ω t - p⟫ := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hV_avg, hU_avg, ← inner_add_left, add_sub_cancel]
      have hPr_eq : altPrimalX X1 (vhat ω) = X ω :=
        funext fun r ↦ (altQodaPrimalX_def _ _ _ _ r).symm
      have hGam_eq : γ ω = altQodaGamma X1 qHat (stageBatchOracle K G) ω :=
        funext fun r ↦ (altQodaGamma_def _ _ _ _ r).symm
      have hEta_eq : η ω = altQodaEta X1 qHat (stageBatchOracle K G) ω :=
        funext fun r ↦ (altQodaEta_def _ _ _ _ r).symm
      have hXeq : odaPrimalX X1 (η ω) (vhat ω) = X ω := funext fun r ↦ by
        have h1 : altEta (vhat ω) (altPrimalX X1 (vhat ω)) = η ω := by
          dsimp only [η]; rw [hPr_eq]
        rw [← h1, ← altPrimalX_eq_odaPrimalX, hPr_eq]
      have hXheq : odaMidpointX X1 (γ ω) (η ω) (vhat ω) = xhalf ω := funext fun r ↦ by
        dsimp only [xhalf]; rw [altQodaMidpointX_def, ← hGam_eq, ← hEta_eq]
      have htempl := alt_template_inequality hK_pos X1 (η ω) (γ ω) (fun _ ↦ A) (fun _ ↦ hL)
        (V ω) (U ω) p hT
        (fun k ↦ by
          dsimp only [V, U]; rw [add_sub_cancel]; exact altQodaFeedback_zero_step _ _ _ _ k)
        (altEta_pos (vhat ω) (X ω)) (altEta_antitone (vhat ω) (X ω))
        (altEta_one_eq_two (vhat ω) (X ω)) (altGamma_antitone (vhat ω) hq_half)
        (altEta_le_altGamma (vhat ω) (X ω) hq0)
        (fun s _ k ↦ by dsimp only [V]; rw [hVU, hXheq])
      simp_rw [hVU_t, hVU, hXeq, hXheq] at htempl
      have hJ0 : 0 ≤ J_eff := (norm_nonneg _).trans (hv 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))
      have hstep_all : ∀ t ∈ Icc 1 T, ‖nodeAvgVec (vhat ω t)‖ ^ 2 ≤ 2 * (J_eff ^ 2 + 0 ^ 2) :=
        fun t ht ↦ by have := pow_le_pow_left₀ (norm_nonneg _) (hv t ht) 2; nlinarith
      have hD_term : ‖X ω 1 - p‖ ^ 2 / (2 * η ω (T + 1)) ≤
          (D ^ 2 / 2) * (1 + sqrt (cumFeedbackSq (vhat ω) (T - 1)) +
            sqrt (cumDiffSq (X ω) (T - 1))) := by
        have h1 : X ω 1 = X1 := by dsimp only [X]; rw [altQodaPrimalX_def]; exact altPrimalX_one _ _
        have h2 : ‖X ω 1 - p‖ ^ 2 ≤ D ^ 2 := by
          rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) (hD p hp) 2
        have h3 : ‖X ω 1 - p‖ ^ 2 / (2 * η ω (T + 1)) ≤ D ^ 2 / (2 * η ω (T + 1)) :=
          div_le_div_of_nonneg_right h2 (mul_pos zero_lt_two (altEta_pos _ _ _)).le
        have h4 : D ^ 2 / (2 * η ω (T + 1)) =
            (D ^ 2 / 2) * sqrt (1 + cumFeedbackSq (vhat ω) (T - 1) + cumDiffSq (X ω) (T - 1)) := by
          rw [show D ^ 2 / (2 * η ω (T + 1)) = (D ^ 2 / 2) * (1 / η ω (T + 1)) by ring,
            show η ω (T + 1) = altEta (vhat ω) (X ω) (T + 1) from rfl, one_div_altEta,
            show T + 1 - 2 = T - 1 by omega]
        exact h3.trans (h4 ▸ mul_le_mul_of_nonneg_left
          (sqrt_one_add_two_le (cumFeedbackSq_nonneg _ _) (cumDiffSq_nonneg _ _))
          (by positivity))
      have hη_term : (∑ t ∈ Icc 1 T, (η ω t / 2) * ‖nodeAvgVec (vhat ω t)‖ ^ 2) ≤
          sqrt (cumFeedbackSq (vhat ω) T) + 2 * J_eff ^ 2 := by
        have hada := sum_div_cumFeedbackSq_shift_le (vhat ω) T 2 (r := 1 / 2) (J := J_eff)
          (σ := 0) (by norm_num) (by norm_num) (by positivity) hstep_all
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hada
        have hle1 : (∑ t ∈ Icc 1 T, η ω t * ‖nodeAvgVec (vhat ω t)‖ ^ 2) ≤
            ∑ t ∈ Icc 1 T, ‖nodeAvgVec (vhat ω t)‖ ^ 2 /
              (1 + cumFeedbackSq (vhat ω) (t - 2)) ^ (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ by
            have hle := altEta_le_inv_sqrt_cumFeedbackSq (vhat ω) (X ω) t
            rw [Real.sqrt_eq_rpow] at hle
            have hm := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖nodeAvgVec (vhat ω t)‖)
            rw [one_div_mul_eq_div] at hm; exact hm
        have hhalf : (∑ t ∈ Icc 1 T, (η ω t / 2) * ‖nodeAvgVec (vhat ω t)‖ ^ 2) =
            (1 / 2) * ∑ t ∈ Icc 1 T, η ω t * ‖nodeAvgVec (vhat ω t)‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hhalf]; linarith [hle1.trans hada]
      have hγ3_term : 3 * L ^ 2 * (∑ t ∈ Icc 2 T, γ ω t ^ 3 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) +
          (5 * L / 2) * (∑ t ∈ Icc 2 T, γ ω t ^ 2 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) ≤
          (6 * L ^ 2 + 5 * L) * sqrt (cumFeedbackSq (vhat ω) (T - 1)) +
            (6 * L ^ 2 + 5 * L) * J_eff ^ 2 := by
        have hγ3 : (∑ t ∈ Icc 2 T, γ ω t ^ 3 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) ≤
            ∑ t ∈ Icc 2 T, γ ω t ^ 2 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
            (by nlinarith [altGamma_le_one (vhat ω) hq_half t, (altGamma_pos (vhat ω) qHat t).le,
              sq_nonneg (γ ω t)]) (sq_nonneg _)
        have hγ2_le : (∑ t ∈ Icc 2 T, γ ω t ^ 2 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) ≤
            2 * sqrt (cumFeedbackSq (vhat ω) (T - 1)) + 2 * J_eff ^ 2 := by
          rw [sum_Icc_two_shift]
          have h1 : (∑ s ∈ Icc 1 (T - 1), γ ω (s + 1) ^ 2 * ‖nodeAvgVec (vhat ω s)‖ ^ 2) ≤
              ∑ s ∈ Icc 1 (T - 1), ‖nodeAvgVec (vhat ω s)‖ ^ 2 /
                (1 + cumFeedbackSq (vhat ω) (s - 1)) ^ (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ by
              have hsq := altGamma_sq_le_inv_sqrt_cumFeedbackSq (vhat ω) hq (s + 1)
              rw [show s + 1 - 2 = s - 1 by omega, Real.sqrt_eq_rpow] at hsq
              exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring)
          have hada := sum_div_cumFeedbackSq_shift_le (vhat ω) (T - 1) 1 (r := 1 / 2)
            (J := J_eff) (σ := 0) (by norm_num) (by norm_num) (by positivity)
            fun s hs ↦ hstep_all s (Finset.Icc_subset_Icc_right (Nat.sub_le T 1) hs)
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hada
          simp only [Nat.add_sub_cancel]; linarith [h1.trans hada]
        have h6L := mul_le_mul_of_nonneg_left hγ3 (by positivity : 0 ≤ 3 * L ^ 2)
        have hcomb : 3 * L ^ 2 * (∑ t ∈ Icc 2 T, γ ω t ^ 2 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) +
            (5 * L / 2) * (∑ t ∈ Icc 2 T, γ ω t ^ 2 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) =
            ((6 * L ^ 2 + 5 * L) / 2) *
              (∑ t ∈ Icc 2 T, γ ω t ^ 2 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) := by ring
        nlinarith [mul_le_mul_of_nonneg_left hγ2_le
          (by positivity : 0 ≤ (6 * L ^ 2 + 5 * L) / 2)]
      have hdiff_term : (3 * L ^ 2 / 2) *
            (∑ t ∈ Icc 2 T, γ ω t * ‖X ω t - X ω (t - 1)‖ ^ 2) ≤
          (3 * L ^ 2 / 2) * cumDiffSq (X ω) (T - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [cumDiffSq_def, sum_Icc_two_shift]
        exact Finset.sum_le_sum fun s _ ↦ by
          rw [Nat.add_sub_cancel, norm_sub_rev]
          exact mul_le_of_le_one_left (sq_nonneg _) (altGamma_le_one _ hq_half _)
      have hnoise_split : (5 * L / 2) *
            (∑ t ∈ Icc 2 T, γ ω t ^ 2 * ‖nodeAvgVec (U ω (t - 1))‖ ^ 2) =
          (5 * L / 2) * (∑ t ∈ Icc 2 T, γ ω t ^ 2 * ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2) +
            (5 * L / 2) * (∑ t ∈ Icc 2 T, γ ω t ^ 2 *
              (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hmart_p := hmart_eq p ω
      dsimp only [R, V, U, γ, η, vhat, X, xhalf] at hsplit_fb htempl hD_term hη_term
      dsimp only [R, V, U, γ, η, vhat, X, xhalf] at hγ3_term hdiff_term hnoise_split hmart_p ⊢
      linarith)
  refine ⟨hgap.1, hlam1_i, hlam_i, hmu1_i, hmu_i, hgap.2.1.trans ?_, hgap.2.2.2.2⟩
  rw [hgap.2.2.2.1]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
  have hR_int : (∫ ω, R ω ∂μT) =
      (6 * L ^ 2 + 5 * L + D ^ 2 / 2) * (∫ ω, sqrt (cumFeedbackSq (vhat ω) (T - 1)) ∂μT) +
        (∫ ω, sqrt (cumFeedbackSq (vhat ω) T) ∂μT) +
        (D ^ 2 / 2) * (∫ ω, sqrt (cumDiffSq (X ω) (T - 1)) ∂μT) +
        (6 * L ^ 2 + 5 * L) * J_eff ^ 2 + D ^ 2 / 2 + 2 * J_eff ^ 2 +
        (3 * L ^ 2 / 2) * (∫ ω, cumDiffSq (X ω) (T - 1) ∂μT) +
        (5 * L / 2) * (∫ ω, (∑ t ∈ Icc 2 T, γ ω t ^ 2 *
          (‖nodeAvgVec (U ω (t - 1))‖ ^ 2 - ‖nodeAvgVec (vhat ω (t - 1))‖ ^ 2)) ∂μT) +
        (∫ ω, martRem ω ∂μT) := by
    dsimp only [R]
    rw [integral_add (iAdd (iAdd (iAdd (iAdd (iAdd (iAdd (iAdd (hlam1_i.const_mul _) hlam_i)
          (hmu1_i.const_mul _)) (integrable_const _)) (integrable_const _))
          (integrable_const _)) (hmu_i.const_mul _)) (hrem_i.const_mul _)) hmart_i,
      integral_add (iAdd (iAdd (iAdd (iAdd (iAdd (iAdd (hlam1_i.const_mul _) hlam_i)
          (hmu1_i.const_mul _)) (integrable_const _)) (integrable_const _))
          (integrable_const _)) (hmu_i.const_mul _)) (hrem_i.const_mul _),
      integral_add (iAdd (iAdd (iAdd (iAdd (iAdd (hlam1_i.const_mul _) hlam_i)
          (hmu1_i.const_mul _)) (integrable_const _)) (integrable_const _))
          (integrable_const _)) (hmu_i.const_mul _),
      integral_add (iAdd (iAdd (iAdd (iAdd (hlam1_i.const_mul _) hlam_i)
          (hmu1_i.const_mul _)) (integrable_const _)) (integrable_const _))
          (integrable_const _),
      integral_add (iAdd (iAdd (iAdd (hlam1_i.const_mul _) hlam_i) (hmu1_i.const_mul _))
          (integrable_const _)) (integrable_const _),
      integral_add (iAdd (iAdd (hlam1_i.const_mul _) hlam_i) (hmu1_i.const_mul _))
          (integrable_const _),
      integral_add (iAdd (hlam1_i.const_mul _) hlam_i) (hmu1_i.const_mul _),
      integral_add (hlam1_i.const_mul _) hlam_i]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [vhat, X, μT]
  rw [hR_int, hmart_0, add_zero]
  nlinarith [mul_nonneg (by positivity : 0 ≤ 5 * L / 2) (neg_nonneg.mpr hrem_le)]

/-- Sharp `(Alt)` expected restricted-gap reduction prior to bounding the noise supremum
$\mathbb{E}[\sup_{p \in \mathcal{X}} \langle \sum_{t=1}^T U_t, p - X_1 \rangle]$, repairing the
$3 L^2 + 5 L$ typo in `appendix.tex:1187` to $6 L^2 + 5 L$. -/
theorem altQoda_expected_gap_pre_noise_le [SecondCountableTopology E] {K T : ℕ} (hK : 1 ≤ K)
    (hT : 1 ≤ T) (X1 : E) {qHat L D J_eff : ℝ} (hq0 : 0 ≤ qHat) (hq : qHat ≤ 1 / 4)
    {A : E → E} {G : ℕ → E → Ω₀ → E} {Xcal : Set E} (hX_ne : Xcal.Nonempty)
    (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff)
    (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
      altQodaFeedback X1 qHat (stageBatchOracle K G) ω
    let X := fun ω t ↦ altQodaPrimalX X1 qHat (stageBatchOracle K G) ω t
    let xhalf := fun ω t ↦ altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t
    let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω)) μT ∧
    Integrable (fun ω ↦ sqrt (cumFeedbackSq (vhat ω) (T - 1))) μT ∧
    Integrable (fun ω ↦ sqrt (cumFeedbackSq (vhat ω) T)) μT ∧
    Integrable (fun ω ↦ sqrt (cumDiffSq (X ω) (T - 1))) μT ∧
    Integrable (fun ω ↦ cumDiffSq (X ω) (T - 1)) μT ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω) ∂μT) ≤
      (1 / (T : ℝ)) *
        ((6 * L ^ 2 + 5 * L + D ^ 2 / 2) * (∫ ω, sqrt (cumFeedbackSq (vhat ω) (T - 1)) ∂μT) +
          (∫ ω, sqrt (cumFeedbackSq (vhat ω) T) ∂μT) +
          (D ^ 2 / 2) * (∫ ω, sqrt (cumDiffSq (X ω) (T - 1)) ∂μT) +
          (6 * L ^ 2 + 5 * L) * J_eff ^ 2 + D ^ 2 / 2 + 2 * J_eff ^ 2 +
          (3 * L ^ 2 / 2) * (∫ ω, cumDiffSq (X ω) (T - 1) ∂μT) +
          ∫ ω, sSup ((fun p ↦ ⟪∑ t ∈ Icc 1 T, uStep ω t, p - X1⟫) '' Xcal) ∂μT) := by
  have hc := altQoda_expected_gap_core hK hT X1 hq0 hq hX_ne hmono hL hreg hJ hD_nn hD
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩

/-- Lemma F.14: expected restricted-gap upper bound under `(Alt)`
with the repaired `6 L^2 + 5 L` coefficient and stochastic noise-supremum term
`D * sqrt (∑ E[‖uStep‖^2])`. -/
theorem lem_bound_for_gap_altQoda [SecondCountableTopology E] {K T : ℕ} (hK : 1 ≤ K)
    (hT : 1 ≤ T) (X1 : E) {qHat L D J_eff : ℝ} (hq0 : 0 ≤ qHat) (hq : qHat ≤ 1 / 4)
    {A : E → E} {G : ℕ → E → Ω₀ → E} {Xcal : Set E} (hX_ne : Xcal.Nonempty)
    (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff)
    (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
      altQodaFeedback X1 qHat (stageBatchOracle K G) ω
    let X := fun ω t ↦ altQodaPrimalX X1 qHat (stageBatchOracle K G) ω t
    let xhalf := fun ω t ↦ altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t
    let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω)) μT ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω) ∂μT) ≤
      (1 / (T : ℝ)) *
        ((6 * L ^ 2 + 5 * L + D ^ 2 / 2) * (∫ ω, sqrt (cumFeedbackSq (vhat ω) (T - 1)) ∂μT) +
          (∫ ω, sqrt (cumFeedbackSq (vhat ω) T) ∂μT) +
          (D ^ 2 / 2) * (∫ ω, sqrt (cumDiffSq (X ω) (T - 1)) ∂μT) +
          (6 * L ^ 2 + 5 * L) * J_eff ^ 2 + D ^ 2 / 2 + 2 * J_eff ^ 2 +
          (3 * L ^ 2 / 2) * (∫ ω, cumDiffSq (X ω) (T - 1) ∂μT) +
          D * sqrt (∑ t ∈ Icc 1 T, ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT)) := by
  have hc := altQoda_expected_gap_core hK hT X1 hq0 hq hX_ne hmono hL hreg hJ hD_nn hD
  refine ⟨hc.1, hc.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  linarith [hc.2.2.2.2.2.2]

end AltSquaredNormsAndGap

/-! ### 2. End-to-End Absolute-Noise Convergence under `(Alt)` -/

section AltAbsoluteConvergence

private lemma sqrt_mul_sq_div_div {T K : ℕ} (hT : (0 : ℝ) < (T : ℝ)) (hK : (0 : ℝ) < (K : ℝ))
    {W : ℝ} (hW : 0 ≤ W) :
    sqrt ((T : ℝ) * W ^ 2 / (K : ℝ)) / (T : ℝ) = W / sqrt ((T : ℝ) * (K : ℝ)) := by
  have h1 : (T : ℝ) * W ^ 2 / (K : ℝ) = ((T : ℝ) * W ^ 2 * (K : ℝ)) / (K : ℝ) ^ 2 := by
    field_simp [hK.ne']
  have hK_sqrt : 0 < sqrt (K : ℝ) := Real.sqrt_pos.mpr hK
  have hT_sqrt : 0 < sqrt (T : ℝ) := Real.sqrt_pos.mpr hT
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hK.le,
    show (T : ℝ) * W ^ 2 * (K : ℝ) = W ^ 2 * ((T : ℝ) * (K : ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW, Real.sqrt_mul hT.le, div_div,
    show (K : ℝ) * (T : ℝ) =
      (sqrt (K : ℝ) * sqrt (K : ℝ)) * (sqrt (T : ℝ) * sqrt (T : ℝ)) by
        rw [Real.mul_self_sqrt hK.le, Real.mul_self_sqrt hT.le]]
  field_simp [hT_sqrt.ne', hK_sqrt.ne']

/-- Master end-to-end $\mathcal{O}(1 / \sqrt{T} + \sigma_{\mathrm{eff}} / \sqrt{T K})$ convergence
bound for stage-oracle `(Alt)` QODA under almost-sure boundedness $\|G(s, x, \omega_0)\| \le
J_{\mathrm{eff}}$ and stagewise absolute variance `V t`. -/
theorem abs_noise_alt_master_convergence {E Ω₀ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (X1 xStar : E) {qHat L D J_eff : ℝ}
    (hq0 : 0 ≤ qHat) (hq : qHat ≤ 1 / 4) {A : E → E} {G : ℕ → E → Ω₀ → E} {Xcal : Set E}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A) (hsol : IsVISolution A xStar)
    (hL : IsLipschitzOperator L A) (hreg : IsRegularStageOracle μ₀ A G)
    (hJ : ∀ (s : ℕ) (x : E), ∀ᵐ ω₀ ∂μ₀, ‖G s x ω₀‖ ≤ J_eff)
    (hD_nn : 0 ≤ D) (hD_sol : ‖X1 - xStar‖ ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    (V : ℕ → ℝ) (hvar : ∀ t ∈ Icc 1 T, ∀ x : E, (∫ ω₀, ‖G (t - 1) x ω₀ - A x‖ ^ 2 ∂μ₀) ≤ V t) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let M_alt := altNormBoundA L D * J_eff + altNormBoundB L D J_eff 0
    let C0 := (6 * L ^ 2 + 5 * L + D ^ 2 / 2 + 1) * J_eff + (D ^ 2 / 2) * sqrt (8 * M_alt) +
      (6 * L ^ 2 + 5 * L + 2) * J_eff ^ 2 + D ^ 2 / 2 + 12 * L ^ 2 * M_alt
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω)) (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (stageBatchOracle K G) T ω) ∂runHistoryMeasure ν T) ≤
      C0 / sqrt (T : ℝ) + D * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ)) / (T : ℝ) := by
  intro ν M_alt C0
  let μT := runHistoryMeasure ν T
  let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
    altQodaFeedback X1 qHat (stageBatchOracle K G) ω
  let X := fun (ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T) t ↦
    altQodaPrimalX X1 qHat (stageBatchOracle K G) ω t
  let xhalf := fun (ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T) t ↦
    altQodaMidpointX X1 qHat (stageBatchOracle K G) ω t
  let uStep := fun (ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T) t ↦
    avgFeedback (vhat ω) t - A (xhalf ω t)
  have hq_half : qHat ≤ 1 / 2 := by linarith
  have hL0 := hL.pos.le
  rcases norm_operator_le_of_isRegularStageOracle_ae hreg hJ with ⟨hJ_nn, _⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_le_sqrtT : 1 ≤ sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hsqrtT_le_T : sqrt (T : ℝ) ≤ (T : ℝ) := by
    nlinarith [Real.mul_self_sqrt hT_pos.le]
  have hc := altQoda_expected_gap_core hK hT X1 hq0 hq hX_ne hmono hL hreg hJ hD_nn hD
  have hsum := expected_sum_sq_norm_alt_le hK hT X1 xStar hq0 hq hmono hsol hL hreg hJ hD_sol
  have hae := ae_cumFeedbackSq_le (K := K) (T := T) hK X1 hq_half hL hreg hJ
  have hsqrt_lam_le : ∀ m ≤ T,
      (∫ ω, sqrt (cumFeedbackSq (vhat ω) m) ∂μT) ≤ J_eff * sqrt (T : ℝ) := fun m hm ↦ by
    have hint := (altQoda_stage_integrability (K := K) (T := T) X1 hq_half hL hreg).2.2.2.1 m
    have h1 : (∫ ω, sqrt (cumFeedbackSq (vhat ω) m) ∂μT) ≤ sqrt ((T : ℝ) * J_eff ^ 2) := by
      refine (integral_mono_ae hint.2.1 (integrable_const _) ?_).trans_eq <| by
        rw [integral_const, probReal_univ, one_smul]
      filter_upwards [hae] with ω ⟨_, hlam⟩
      exact Real.sqrt_le_sqrt <| (hlam m hm).trans <|
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)
    rwa [Real.sqrt_mul hT_pos.le, Real.sqrt_sq hJ_nn, mul_comm (sqrt (T : ℝ)) J_eff] at h1
  have hlam1_le := hsqrt_lam_le (T - 1) (Nat.sub_le T 1)
  have hlam_le := hsqrt_lam_le T le_rfl
  have hCA_nn : 0 ≤ altNormBoundA L D := altNormBoundA_nonneg hL0 D
  have hCB_nn : 0 ≤ altNormBoundB L D J_eff 0 := by
    rw [altNormBoundB_def]; positivity
  have hM_nn : 0 ≤ M_alt := by dsimp only [M_alt]; positivity
  have hSnorm_le : (∫ ω, (∑ t ∈ Icc 1 T,
        ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * altEta (vhat ω) (X ω) t)) ∂μT) ≤
      M_alt * sqrt (T : ℝ) := by
    have hgam_nn : 0 ≤ ∫ ω, (∑ t ∈ Icc 1 T,
        altGamma (vhat ω) qHat t * ‖A (xhalf ω t)‖ ^ 2) ∂μT :=
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun t _ ↦
        mul_nonneg (altGamma_pos _ _ _).le (sq_nonneg _)
    have hA_le := mul_le_mul_of_nonneg_left hlam1_le hCA_nn
    have hCB_le : altNormBoundB L D J_eff 0 ≤ altNormBoundB L D J_eff 0 * sqrt (T : ℝ) :=
      le_mul_of_one_le_right hCB_nn h1_le_sqrtT
    have := hsum.2.2.2
    dsimp only [M_alt]; nlinarith
  have hmu_le : (∫ ω, cumDiffSq (X ω) (T - 1) ∂μT) ≤ 8 * M_alt * sqrt (T : ℝ) := by
    have hint := (altQoda_stage_integrability (K := K) (T := T) X1 hq_half hL hreg).2.2.2.1 (T - 1)
    have hpt : ∀ ω, cumDiffSq (X ω) (T - 1) ≤
        8 * ∑ t ∈ Icc 1 T, ‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * altEta (vhat ω) (X ω) t) := fun ω ↦ by
      rw [cumDiffSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le T 1))
        (fun t _ _ ↦ mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _)
          (mul_pos (by norm_num) (altEta_pos _ _ _)).le)) |>.trans' (Finset.sum_le_sum fun t _ ↦ ?_)
      have hη_pos := altEta_pos (vhat ω) (X ω) t
      have hη_le1 := altEta_le_one (vhat ω) (X ω) t
      rw [show 8 * (‖X ω t - X ω (t + 1)‖ ^ 2 / (8 * altEta (vhat ω) (X ω) t)) =
          ‖X ω t - X ω (t + 1)‖ ^ 2 / altEta (vhat ω) (X ω) t by field_simp [hη_pos.ne']]
      exact le_div_self (sq_nonneg _) hη_pos hη_le1
    have hm :=
      (integral_mono hint.2.2.1 (hsum.2.1.const_mul 8) hpt).trans_eq (integral_const_mul _ _)
    linarith
  have hsqrt_mu_le : (∫ ω, sqrt (cumDiffSq (X ω) (T - 1)) ∂μT) ≤
      sqrt (8 * M_alt) * sqrt (T : ℝ) := by
    have hj := integral_sqrt_le_sqrt_integral μT (fun ω ↦ cumDiffSq_nonneg (X ω) (T - 1))
      hc.2.2.2.1 hc.2.2.2.2.1
    have h8 : sqrt (∫ ω, cumDiffSq (X ω) (T - 1) ∂μT) ≤ sqrt (8 * M_alt * (T : ℝ)) :=
      Real.sqrt_le_sqrt (hmu_le.trans (mul_le_mul_of_nonneg_left hsqrtT_le_T (by positivity)))
    rw [Real.sqrt_mul (by positivity : 0 ≤ 8 * M_alt)] at h8
    exact hj.trans h8
  have hmart := altQoda_martingale_identities (T := T) hK X1 X1 hq_half hL hreg
  have hu_le : (∑ t ∈ Icc 1 T, ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT) ≤ (∑ t ∈ Icc 1 T, V t) / (K : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := (hmart.2.2.2.2 (c₁ := 0) (c₂ := V) fun t ht x ↦ by
      simpa only [zero_mul, zero_add] using hvar t ht x).1
    have h2 : (∑ t ∈ Icc 1 T, ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT) ≤ ∑ t ∈ Icc 1 T, V t / (K : ℝ) :=
      Finset.sum_le_sum fun t ht ↦ by simpa only [zero_div, zero_mul, zero_add] using h1 t ht
    simpa only [Finset.sum_div] using h2
  have hconst_le : (6 * L ^ 2 + 5 * L) * J_eff ^ 2 + D ^ 2 / 2 + 2 * J_eff ^ 2 ≤
      ((6 * L ^ 2 + 5 * L + 2) * J_eff ^ 2 + D ^ 2 / 2) * sqrt (T : ℝ) := by
    have hnn : 0 ≤ (6 * L ^ 2 + 5 * L + 2) * J_eff ^ 2 + D ^ 2 / 2 := by positivity
    linarith [le_mul_of_one_le_right hnn h1_le_sqrtT]
  have hsum_main :
      (6 * L ^ 2 + 5 * L + D ^ 2 / 2) * (∫ ω, sqrt (cumFeedbackSq (vhat ω) (T - 1)) ∂μT) +
        (∫ ω, sqrt (cumFeedbackSq (vhat ω) T) ∂μT) +
        (D ^ 2 / 2) * (∫ ω, sqrt (cumDiffSq (X ω) (T - 1)) ∂μT) +
        (6 * L ^ 2 + 5 * L) * J_eff ^ 2 + D ^ 2 / 2 + 2 * J_eff ^ 2 +
        (3 * L ^ 2 / 2) * (∫ ω, cumDiffSq (X ω) (T - 1) ∂μT) +
        D * sqrt (∑ t ∈ Icc 1 T, ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT) ≤
      C0 * sqrt (T : ℝ) + D * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ)) := by
    have ht1 := mul_le_mul_of_nonneg_left hlam1_le
      (by positivity : 0 ≤ 6 * L ^ 2 + 5 * L + D ^ 2 / 2)
    have ht2 := mul_le_mul_of_nonneg_left hsqrt_mu_le (by positivity : 0 ≤ D ^ 2 / 2)
    have ht3 := mul_le_mul_of_nonneg_left hmu_le (by positivity : 0 ≤ 3 * L ^ 2 / 2)
    have ht4 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le) hD_nn
    dsimp only [C0]; linarith
  have hdiv_C0 : (1 / (T : ℝ)) * (C0 * sqrt (T : ℝ) + D * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ))) =
      C0 / sqrt (T : ℝ) + D * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ)) / (T : ℝ) := by
    have hsqT := Real.mul_self_sqrt hT_pos.le
    have hsqrtT_pos := Real.sqrt_pos.mpr hT_pos
    calc (1 / (T : ℝ)) * (C0 * sqrt (T : ℝ) + D * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ)))
        = C0 * (sqrt (T : ℝ) / (T : ℝ)) + D * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ)) / (T : ℝ) := by
            ring
      _ = C0 / sqrt (T : ℝ) + D * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ)) / (T : ℝ) := by
            rw [show C0 * (sqrt (T : ℝ) / (T : ℝ)) = C0 / sqrt (T : ℝ) by
              field_simp [hT_pos.ne', hsqrtT_pos.ne']; rw [Real.sq_sqrt hT_pos.le]]
  refine ⟨hc.1, (hc.2.2.2.2.2.1.trans ?_).trans_eq hdiv_C0⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [hc.2.2.2.2.2.2, hsum_main]

/-- End-to-end $\mathcal{O}(1 / \sqrt{T} + \sigma / \sqrt{T K})$ expected restricted-gap
convergence for uncompressed `(Alt)` QODA under almost-sure boundedness and absolute noise. -/
theorem them_absolute_A_uncompressed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E} {Xcal : Set E}
    {xStar X1 : E} {qHat L D σ J : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D) (hD_sol : ‖X1 - xStar‖ ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hσ : 0 ≤ σ) (hU : IsAbsoluteNoise μ U σ)
    (hU_meas : StronglyMeasurableNoise U) (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J)
    (hq0 : 0 ≤ qHat) (hq_alt : qHat ≤ 1 / 4) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ K
    let M_alt := altNormBoundA L D * J + altNormBoundB L D J 0
    let C0 := (6 * L ^ 2 + 5 * L + D ^ 2 / 2 + 1) * J + (D ^ 2 / 2) * sqrt (8 * M_alt) +
      (6 * L ^ 2 + 5 * L + 2) * J ^ 2 + D ^ 2 / 2 + 12 * L ^ 2 * M_alt
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (uncompressedBatchOracle A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (uncompressedBatchOracle A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      C0 / sqrt (T : ℝ) + D * σ / sqrt ((T : ℝ) * (K : ℝ)) := by
  intro ν M_alt C0
  rw [uncompressedBatchOracle_eq_stageBatchOracle]
  have hm := abs_noise_alt_master_convergence hK hT X1 xStar hq0 hq_alt hX_ne hmono hsol hL
    (isRegularStageOracle_uncompressed (c₁ := 1) (c₂ := σ ^ 2) hL hU_meas zero_le_one
      (sq_nonneg σ) fun x ↦ ⟨hU.integrable x, hU.mean_zero x, hU.integrable_norm_sq x,
        by simpa only [one_mul] using hU.expected_norm_sq_stochasticDualVector_le A x⟩)
    (fun _ x ↦ hJ.2 x) hD_nn hD_sol hD (fun _ ↦ σ ^ 2) fun _ _ x ↦ by
      simpa only [stochasticDualVector_sub_operator] using hU.variance_le x
  refine ⟨hm.1, hm.2.trans_eq ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (∑ _ ∈ Icc 1 T, σ ^ 2) = (T : ℝ) * σ ^ 2 by simp [Nat.card_Icc, nsmul_eq_mul]]
  rw [mul_div_assoc D, sqrt_mul_sq_div_div hT_pos hK_pos hσ, ← mul_div_assoc]

/-- Repaired Theorem F.15: end-to-end
$\mathcal{O}(1 / \sqrt{T} + ((J + \sigma) \sqrt{\bar{\varepsilon}_Q} + \sigma) / \sqrt{T K})$
expected restricted-gap convergence for layer-wise quantized `(Alt)` QODA under almost-sure
boundedness and absolute noise. -/
theorem them_absolute_A {d M : ℕ} (hd : 0 < d) (S : ℕ → LayerQuantScheme d M) {q : ℝ}
    (hq : 1 ≤ q) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))} {xStar X1 : EuclideanSpace ℝ (Fin d)}
    {qHat L D σ J εQ_bar : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D) (hD_sol : ‖X1 - xStar‖ ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hσ : 0 ≤ σ) (hU : IsAbsoluteNoise μ U σ)
    (hU_meas : StronglyMeasurableNoise U) (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J)
    (hq0 : 0 ≤ qHat) (hq_alt : qHat ≤ 1 / 4) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hεQ_nn : 0 ≤ εQ_bar)
    (hS : (1 / (T : ℝ)) * (∑ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q) ≤ εQ_bar) :
    let J_eff := (d : ℝ) * J
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (μ.prod (coinMeasure d)) K
    let M_alt := altNormBoundA L D * J_eff + altNormBoundB L D J_eff 0
    let C0 := (6 * L ^ 2 + 5 * L + D ^ 2 / 2 + 1) * J_eff + (D ^ 2 / 2) * sqrt (8 * M_alt) +
      (6 * L ^ 2 + 5 * L + 2) * J_eff ^ 2 + D ^ 2 / 2 + 12 * L ^ 2 * M_alt
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (quantizedBatchOracle S q A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (quantizedBatchOracle S q A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      C0 / sqrt (T : ℝ) + D * ((J + σ) * sqrt εQ_bar + σ) / sqrt ((T : ℝ) * (K : ℝ)) := by
  intro J_eff ν M_alt C0
  rw [quantizedBatchOracle_eq_stageBatchOracle]
  have hA_bdd : ∀ x, ‖A x‖ ≤ J := fun x ↦ hJ.norm_operator_le hU.integrable hU.mean_zero x
  have hm := abs_noise_alt_master_convergence hK hT X1 xStar hq0 hq_alt hX_ne hmono hsol hL
    (isRegularStageOracle_quantized (c₁ := 1) (c₂ := σ ^ 2) S hq hL hU_meas zero_le_one
      (sq_nonneg σ) fun x ↦ ⟨hU.integrable x, hU.mean_zero x, hU.integrable_norm_sq x,
        by simpa only [one_mul] using hU.expected_norm_sq_stochasticDualVector_le A x⟩)
    (fun s x ↦ ae_norm_quantSample_stochasticDualVector_le S hq hJ s x)
    hD_nn hD_sol hD (fun t ↦ (S (t - 1)).varianceBoundCoeff q * (J ^ 2 + σ ^ 2) + σ ^ 2)
    fun t ht x ↦ by
      rw [(quantSample_prod_properties (S (t - 1)) hq A hU_meas x (hU.integrable x)
        (hU.integrable_norm_sq x) (hU.mean_zero x)).2.2.2.2.2]
      have h1 := hU.expected_layerQuantEuclidean_sub_operator_le hd (S (t - 1)) hq A x
      have h2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hA_bdd x) 2)
        ((S (t - 1)).varianceBoundCoeff_nonneg hd hq)
      linarith
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let W := (J + σ) * sqrt εQ_bar + σ
  have hW_nn : 0 ≤ W := by have := hJ.1; dsimp only [W]; positivity
  have hsum_le : (∑ t ∈ Icc 1 T, ((S (t - 1)).varianceBoundCoeff q * (J ^ 2 + σ ^ 2) + σ ^ 2)) ≤
      (T : ℝ) * W ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    have h1 : ∑ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ (T : ℝ) * εQ_bar := by
      rw [one_div_mul_eq_div, div_le_iff₀ hT_pos] at hS; linarith
    have h2 := hJ.1.le
    have hB_le : J ^ 2 + σ ^ 2 ≤ (J + σ) ^ 2 := by nlinarith [mul_nonneg h2 hσ]
    have hmul := mul_le_mul h1 hB_le (by positivity) (mul_nonneg hT_pos.le hεQ_nn)
    have hsq : ((J + σ) * sqrt εQ_bar) ^ 2 = εQ_bar * (J + σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hεQ_nn]; ring
    dsimp only [W]; nlinarith [show 0 ≤ (J + σ) * sqrt εQ_bar * σ by positivity]
  have hm2 := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hsum_le hK_pos.le)) hT_pos.le).trans_eq
      (sqrt_mul_sq_div_div hT_pos hK_pos hW_nn)) hD_nn
  dsimp only [W] at hm2
  rw [← mul_div_assoc D, ← mul_div_assoc D] at hm2
  exact add_le_add le_rfl hm2

/-- When all stages share a common variance bound `εQ m j = εQ0` and total stage duration
equals `T > 0`, `sqrt (avgQuantVar J_st T Tmj εQ)` specializes to `avgSqrtQuantVar J_st T Tmj εQ`
(both equal `sqrt εQ0`). In general, `sq_avgSqrtQuantVar_le_avgQuantVar` yields
`avgSqrtQuantVar J_st T Tmj εQ ≤ sqrt (avgQuantVar J_st T Tmj εQ)`, with strict inequality
whenever two positively weighted stages have distinct variances
(`avgSqrtQuantVar_lt_sqrt_avgQuantVar_of_ne`). -/
lemma sqrt_avgQuantVar_eq_avgSqrtQuantVar_of_const {R : ℕ} (J_st : Fin R → ℕ) {T εQ0 : ℝ}
    (Tmj εQ : ∀ m : Fin R, Fin (J_st m) → ℝ) (hT : 0 < T)
    (hsumT : (∑ m : Fin R, ∑ j : Fin (J_st m), Tmj m j) = T)
    (hεQ_eq : ∀ (m : Fin R) (j : Fin (J_st m)), εQ m j = εQ0) :
    sqrt (avgQuantVar J_st T Tmj εQ) = avgSqrtQuantVar J_st T Tmj εQ := by
  have h1 : avgQuantVar J_st T Tmj εQ = εQ0 := by
    rw [avgQuantVar_def]; simp_rw [hεQ_eq, ← Finset.sum_mul, hsumT]; field_simp [hT.ne']
  have h2 : avgSqrtQuantVar J_st T Tmj εQ = sqrt εQ0 := by
    rw [avgSqrtQuantVar_def]; simp_rw [hεQ_eq, ← Finset.sum_mul, hsumT]; field_simp [hT.ne']
  rw [h1, h2]

/-- For heterogeneous stage variances, `avgSqrtQuantVar` is strictly smaller than
`sqrt (avgQuantVar)` whenever two positively weighted stages have distinct variances. -/
lemma avgSqrtQuantVar_lt_sqrt_avgQuantVar_of_ne {R : ℕ} (J_st : Fin R → ℕ) {T : ℝ}
    (Tmj εQ : ∀ m : Fin R, Fin (J_st m) → ℝ) (hT : 0 < T)
    (hTmj : ∀ (m : Fin R) (j : Fin (J_st m)), 0 ≤ Tmj m j)
    (hεQ : ∀ (m : Fin R) (j : Fin (J_st m)), 0 ≤ εQ m j)
    (hsumT : (∑ m : Fin R, ∑ j : Fin (J_st m), Tmj m j) = T)
    {m₁ m₂ : Fin R} {j₁ : Fin (J_st m₁)} {j₂ : Fin (J_st m₂)}
    (hT₁ : 0 < Tmj m₁ j₁) (hT₂ : 0 < Tmj m₂ j₂) (hne : εQ m₁ j₁ ≠ εQ m₂ j₂) :
    avgSqrtQuantVar J_st T Tmj εQ < sqrt (avgQuantVar J_st T Tmj εQ) := by
  let μ := avgSqrtQuantVar J_st T Tmj εQ
  have hdiff_ne : sqrt (εQ m₁ j₁) ≠ sqrt (εQ m₂ j₂) := fun h ↦ hne (by
    have hsq := congrArg (· ^ 2) h
    simpa [Real.sq_sqrt (hεQ m₁ j₁), Real.sq_sqrt (hεQ m₂ j₂)] using hsq)
  have hsum_pos : 0 < ∑ m : Fin R, ∑ j : Fin (J_st m), Tmj m j * (sqrt (εQ m j) - μ) ^ 2 := by
    have hnonneg : ∀ m : Fin R, 0 ≤ ∑ j : Fin (J_st m), Tmj m j * (sqrt (εQ m j) - μ) ^ 2 :=
      fun m ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hTmj m j) (sq_nonneg _)
    have hterm_nn : ∀ (m : Fin R) (j : Fin (J_st m)),
        0 ≤ Tmj m j * (sqrt (εQ m j) - μ) ^ 2 :=
      fun m j ↦ mul_nonneg (hTmj m j) (sq_nonneg _)
    have hpos_of : ∀ {m : Fin R} {j : Fin (J_st m)}, 0 < Tmj m j → sqrt (εQ m j) ≠ μ →
        0 < ∑ m' : Fin R, ∑ j' : Fin (J_st m'), Tmj m' j' * (sqrt (εQ m' j') - μ) ^ 2 :=
      fun {m j} hTm hjne ↦ lt_of_lt_of_le (mul_pos hTm (sq_pos_of_ne_zero (sub_ne_zero.mpr hjne)))
        ((Finset.single_le_sum (fun j' _ ↦ hterm_nn m j') (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun m' _ ↦ hnonneg m') (Finset.mem_univ m)))
    by_cases h1 : sqrt (εQ m₁ j₁) = μ
    · exact hpos_of hT₂ (fun h2 ↦ hdiff_ne (h1.trans h2.symm))
    · exact hpos_of hT₁ h1
  have hterm : ∀ (m : Fin R) (j : Fin (J_st m)),
      Tmj m j * (sqrt (εQ m j) - μ) ^ 2 =
        (Tmj m j * εQ m j - 2 * μ * (Tmj m j * sqrt (εQ m j))) + μ ^ 2 * Tmj m j := fun m j ↦ by
    have hsq := Real.sq_sqrt (hεQ m j)
    calc Tmj m j * (sqrt (εQ m j) - μ) ^ 2
        = Tmj m j * (sqrt (εQ m j) ^ 2 - 2 * μ * sqrt (εQ m j) + μ ^ 2) := by ring
      _ = (Tmj m j * εQ m j - 2 * μ * (Tmj m j * sqrt (εQ m j))) + μ ^ 2 * Tmj m j := by
          rw [hsq]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsumT] at hsum_pos
  have hmul_pos := mul_pos (one_div_pos.mpr hT) hsum_pos
  have hrew : (1 / T) * ((∑ m : Fin R, ∑ j : Fin (J_st m), Tmj m j * εQ m j -
      2 * μ * ∑ m : Fin R, ∑ j : Fin (J_st m), Tmj m j * sqrt (εQ m j)) + μ ^ 2 * T) =
      avgQuantVar J_st T Tmj εQ - μ ^ 2 := by
    dsimp only [μ]; rw [avgQuantVar_def, avgSqrtQuantVar_def]; field_simp [hT.ne']; ring
  rw [hrew, sub_pos] at hmul_pos
  exact Real.lt_sqrt_of_sq_lt hmul_pos

/-- Heterogeneous multi-stage specialization of repaired Theorem F.15
in terms of `sqrt (avgQuantVar J_st T Tmj εQ)`, where stage durations `Tmj m j` count iterations
`t ∈ Icc 1 T` assigned to stage `⟨m, j⟩` via `stage`. When stage variances are uniform
(`εQ m j = εQ0`), `sqrt (avgQuantVar)` specializes to `avgSqrtQuantVar`
(`sqrt_avgQuantVar_eq_avgSqrtQuantVar_of_const`); in general `avgSqrtQuantVar < sqrt (avgQuantVar)`
whenever positively weighted stages have distinct variances
(`avgSqrtQuantVar_lt_sqrt_avgQuantVar_of_ne`). -/
theorem them_absolute_A_avgQuantVar {d M R : ℕ} (hd : 0 < d) (S : ℕ → LayerQuantScheme d M)
    {q : ℝ} (hq : 1 ≤ q) {J_st : Fin R → ℕ} (stage : ℕ → Σ m : Fin R, Fin (J_st m))
    (εQ : ∀ m : Fin R, Fin (J_st m) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))} {xStar X1 : EuclideanSpace ℝ (Fin d)}
    {qHat L D σ J : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator A) (hL : IsLipschitzOperator L A)
    (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D) (hD_sol : ‖X1 - xStar‖ ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hσ : 0 ≤ σ) (hU : IsAbsoluteNoise μ U σ)
    (hU_meas : StronglyMeasurableNoise U) (hJ : IsAlmostSureBounded μ (stochasticDualVector A U) J)
    (hq0 : 0 ≤ qHat) (hq_alt : qHat ≤ 1 / 4) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hεQ_nn : ∀ (m : Fin R) (j : Fin (J_st m)), 0 ≤ εQ m j)
    (hS : ∀ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ εQ (stage t).1 (stage t).2) :
    let Tmj : ∀ m : Fin R, Fin (J_st m) → ℝ :=
      fun m j ↦ (((Icc 1 T).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ)
    let εQ_bar := avgQuantVar J_st (T : ℝ) Tmj εQ
    let J_eff := (d : ℝ) * J
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (μ.prod (coinMeasure d)) K
    let M_alt := altNormBoundA L D * J_eff + altNormBoundB L D J_eff 0
    let C0 := (6 * L ^ 2 + 5 * L + D ^ 2 / 2 + 1) * J_eff + (D ^ 2 / 2) * sqrt (8 * M_alt) +
      (6 * L ^ 2 + 5 * L + 2) * J_eff ^ 2 + D ^ 2 / 2 + 12 * L ^ 2 * M_alt
    Integrable (fun ω ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint X1 qHat (quantizedBatchOracle S q A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (altQodaErgodicMidpoint X1 qHat (quantizedBatchOracle S q A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      C0 / sqrt (T : ℝ) + D * ((J + σ) * sqrt εQ_bar + σ) / sqrt ((T : ℝ) * (K : ℝ)) := by
  intro Tmj εQ_bar J_eff ν M_alt C0
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hεQ_bar_nn : 0 ≤ εQ_bar := by
    dsimp only [εQ_bar]; rw [avgQuantVar_def]
    exact mul_nonneg (one_div_pos.mpr hT_pos).le (Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hεQ_nn m j))
  have hfib : (∑ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2) =
      ∑ m : Fin R, ∑ j : Fin (J_st m), Tmj m j * εQ m j := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := Icc 1 T) (t := (Finset.univ : Finset (Σ m : Fin R, Fin (J_st m))))
      (g := stage) (fun _ _ ↦ Finset.mem_univ _) (fun t ↦ εQ (stage t).1 (stage t).2)
    rw [← h1]
    have h2 : ∀ p : Σ m : Fin R, Fin (J_st m),
        (∑ t ∈ (Icc 1 T).filter (fun t ↦ stage t = p), εQ (stage t).1 (stage t).2) =
        (((Icc 1 T).filter (fun t ↦ stage t = p)).card : ℝ) * εQ p.1 p.2 := fun p ↦ by
      rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
        Finset.sum_const, nsmul_eq_mul]
    simp_rw [h2, Fintype.sum_sigma]
    rfl
  have havg_le : (1 / (T : ℝ)) * (∑ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q) ≤ εQ_bar := by
    dsimp only [εQ_bar]; rw [avgQuantVar_def, ← hfib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS) (one_div_pos.mpr hT_pos).le
  exact them_absolute_A hd S hq hX_ne hmono hL hsol hD_nn hD_sol hD hσ hU hU_meas hJ
    hq0 hq_alt hK hT hεQ_bar_nn havg_le

end AltAbsoluteConvergence

/-! ### 3. Concrete Counterexamples for Appendix F Source Discrepancies -/

section ErrataCounterexamples

private lemma clipped_half_regular :
    let A : ℝ → ℝ := fun x ↦ max (-2 : ℝ) (min 2 (x - 1 / 2))
    IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧ IsVISolution A (1 / 2) ∧
      (∀ x : ℝ, ‖A x‖ ≤ 2) ∧ (1 / 16 : ℝ) ≤ restrictedGap A (Set.Icc (-1 : ℝ) 1) 0 := by
  intro A
  have hmono : IsMonotoneOperator A := fun x y ↦ by
    have hle : ∀ a b : ℝ, a ≤ b → A a ≤ A b := fun a b hab ↦
      max_le_max le_rfl (min_le_min le_rfl (by linarith))
    simp only [RCLike.inner_apply, conj_trivial]
    rcases le_total x y with h | h <;> nlinarith [hle _ _ h]
  have hlip : IsLipschitzOperator 1 A := ⟨zero_lt_one, fun x y ↦ by
    dsimp only [A]; rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_le]
    exact ⟨by grind, by grind⟩⟩
  have hsol : IsVISolution A (1 / 2) := (isVISolution_iff_eq_zero A (1 / 2)).mpr (by
    dsimp only [A]; norm_num)
  have hbdd : ∀ x : ℝ, ‖A x‖ ≤ 2 := fun x ↦ by
    dsimp only [A]; rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hgap : (1 / 16 : ℝ) ≤ restrictedGap A (Set.Icc (-1 : ℝ) 1) 0 := by
    have hle := le_restrictedGap_of_mem (x := (1 / 4 : ℝ))
      (show (1 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (bddAbove_restrictedGap_image_of_isCompact (X := Set.Icc (-1 : ℝ) 1) isCompact_Icc
        hlip.continuous.continuousOn 0)
    have hA4 : A (1 / 4) = -(1 / 4 : ℝ) := by dsimp only [A]; norm_num
    linarith [show ⟪A (1 / 4), (0 : ℝ) - 1 / 4⟫ = 1 / 16 by
      rw [hA4]; simp only [RCLike.inner_apply, conj_trivial]; norm_num]
  exact ⟨hmono, hlip, hsol, hbdd, hgap⟩

private lemma id_op_regular :
    IsMonotoneOperator (id : ℝ → ℝ) ∧ IsLipschitzOperator 1 (id : ℝ → ℝ) ∧
      IsVISolution (id : ℝ → ℝ) 0 := by
  have hmono : IsMonotoneOperator (id : ℝ → ℝ) := fun x y ↦ by
    simp only [id_eq, RCLike.inner_apply, conj_trivial]; nlinarith
  have hlip : IsLipschitzOperator 1 (id : ℝ → ℝ) := ⟨zero_lt_one, fun x y ↦ by simp⟩
  exact ⟨hmono, hlip, (isVISolution_iff_eq_zero id 0).mpr rfl⟩

/-- Counterexample on a closed-loop `(Alt)` QODA trajectory showing that the printed shifted bound
$\gamma_{t-1}^2 \le 1 / \sqrt{1 + \lambda_{t+1}}$ (`appendix.tex:1095`) fails at $t = 2$ (whereas
the true bound is $\gamma_{t+1}^2 \le 1 / \sqrt{1 + \lambda_{t-1}}$). -/
theorem errata_gamma_sq_index_shift_counterexample :
    ∃ (A : ℝ → ℝ) (xStar X1 qHat : ℝ) (T : ℕ),
      IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧ IsVISolution A xStar ∧
      0 ≤ qHat ∧ qHat ≤ 1 / 4 ∧ 2 ≤ T ∧
      ∀ ω : RunHistory (fun _ ↦ NodeBatch PUnit 1) T,
        let vhat := altQodaFeedback X1 qHat
          (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω
        1 / sqrt (1 + cumFeedbackSq vhat (2 + 1)) < altGamma vhat qHat (2 - 1) ^ 2 := by
  refine ⟨id, 0, 1, 1 / 4, 3, id_op_regular.1, id_op_regular.2.1, id_op_regular.2.2,
    by norm_num, by norm_num, by norm_num, fun ω ↦ ?_⟩
  have h1 : altQodaFeedback (1 : ℝ) (1 / 4)
      (uncompressedBatchOracle id (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω 1 0 = 1 := by
    rw [uncompressedBatchOracle_eq_stageBatchOracle,
      altQodaFeedback_succ_eq_oracle (s := 0) (T := 3) 1 (1 / 4) _ (by omega) ω 0,
      altQodaMidpointX_one_of_zero 1 (1 / 4) _ ω]
    simp [stageBatchOracle_def]
  have hlam1 : 1 ≤ cumFeedbackSq (altQodaFeedback (1 : ℝ) (1 / 4)
      (uncompressedBatchOracle id (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω) 3 := by
    have hm := cumFeedbackSq_mono (altQodaFeedback (1 : ℝ) (1 / 4)
      (uncompressedBatchOracle id (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω) (show 1 ≤ 3 by omega)
    rw [cumFeedbackSq_def, Finset.Icc_self, Finset.sum_singleton, nodeAvgVec_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1] at hm
    norm_num at hm; linarith
  dsimp only
  rw [show (2 : ℕ) - 1 = 1 from rfl, altGamma_one, one_pow, div_lt_one (Real.sqrt_pos.mpr
    (by linarith [cumFeedbackSq_nonneg (altQodaFeedback (1 : ℝ) (1 / 4)
      (uncompressedBatchOracle id (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω) 3])),
    Real.lt_sqrt zero_le_one]
  linarith

/-- Counterexample on a closed-loop `(Alt)` QODA trajectory showing that the printed coefficient
$(3 L^2 + 5 L) / (2 K^2)$ in `appendix.tex:1187` is strictly smaller than the true left-hand side
$(6 L^2 + 5 L) / (2 K^2) \sum_{t=1}^{T-1} \gamma_{t+1}^2 \|\sum_{k=1}^K \hat{V}_{k,t+1/2}\|^2$.
-/
theorem errata_alt_coeff_three_vs_six_counterexample :
    ∃ (A : ℝ → ℝ) (xStar X1 qHat L : ℝ) (K T : ℕ),
      IsMonotoneOperator A ∧ IsLipschitzOperator L A ∧ IsVISolution A xStar ∧
      0 ≤ qHat ∧ qHat ≤ 1 / 4 ∧ 1 ≤ K ∧ 2 ≤ T ∧
      ∀ ω : RunHistory (fun _ ↦ NodeBatch PUnit K) T,
        let vhat := altQodaFeedback X1 qHat
          (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω
        ((3 * L ^ 2 + 5 * L) / (2 * (K : ℝ) ^ 2)) *
            ∑ t ∈ Icc 1 (T - 1), altGamma vhat qHat (t + 1) ^ 2 * ‖∑ k : Fin K, vhat t k‖ ^ 2 <
          ((6 * L ^ 2 + 5 * L) / (2 * (K : ℝ) ^ 2)) *
            ∑ t ∈ Icc 1 (T - 1),
              altGamma vhat qHat (t + 1) ^ 2 * ‖∑ k : Fin K, vhat t k‖ ^ 2 := by
  refine ⟨id, 0, 1, 1 / 4, 1, 1, 2, id_op_regular.1, id_op_regular.2.1, id_op_regular.2.2,
    by norm_num, by norm_num, le_rfl, le_rfl, fun ω ↦ ?_⟩
  have h1 : altQodaFeedback (1 : ℝ) (1 / 4)
      (uncompressedBatchOracle id (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω 1 0 = 1 := by
    rw [uncompressedBatchOracle_eq_stageBatchOracle,
      altQodaFeedback_succ_eq_oracle (s := 0) (T := 2) 1 (1 / 4) _ (by omega) ω 0,
      altQodaMidpointX_one_of_zero 1 (1 / 4) _ ω]
    simp [stageBatchOracle_def]
  dsimp only
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton, altGamma_two,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1]
  norm_num

/-- Counterexample on $\mathbb{R}$ showing that the displayed $\mathcal{O}$ numerator in
Theorem F.15 (`\label{them:absolute_A}`, `appendix.tex:1222`) vanishes at
$\sigma = \widehat{\varepsilon_Q} = 0$, whereas noiseless `(Alt)` QODA at $T = K = 1$ under all
hypotheses of Theorem F.15 has strictly positive expected restricted gap. -/
theorem errata_them_absolute_A_zero_numerator_counterexample :
    ∃ (A : ℝ → ℝ) (Xcal : Set ℝ) (xStar : ℝ),
      Xcal.Nonempty ∧ IsCompact Xcal ∧ Convex ℝ Xcal ∧ (0 : ℝ) ∈ Xcal ∧ xStar ∈ Xcal ∧
      Xcal ∈ 𝓝 xStar ∧
      IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧ IsVISolution A xStar ∧
      (∀ p ∈ Xcal, ‖(0 : ℝ) - p‖ ≤ 1) ∧
      IsAbsoluteNoise (Measure.dirac PUnit.unit) (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ)) 0 ∧
      IsAlmostSureBounded (Measure.dirac PUnit.unit)
        (stochasticDualVector A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) 2 ∧
      let ν := fun _ : ℕ ↦ nodeBatchMeasure (Measure.dirac PUnit.unit) 1
      ((1 * 1 + ‖A 0‖ + 0) * 0 + 0) * (1 : ℝ) ^ 4 / sqrt (1 : ℝ) <
        ∫ ω, restrictedGap A Xcal
          (altQodaErgodicMidpoint 0 (1 / 4)
            (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) 1 ω)
          ∂runHistoryMeasure ν 1 := by
  let A : ℝ → ℝ := fun x ↦ max (-2 : ℝ) (min 2 (x - 1 / 2))
  let Xcal : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hreg := clipped_half_regular
  refine ⟨A, Xcal, 1 / 2, ⟨0, by simp [Xcal]⟩, isCompact_Icc, convex_Icc (-1) 1,
    by simp [Xcal], ⟨by norm_num, by norm_num⟩,
    Icc_mem_nhds (by norm_num) (by norm_num), hreg.1, hreg.2.1, hreg.2.2.1,
    fun p hp ↦ by rwa [zero_sub, norm_neg, Real.norm_eq_abs, abs_le],
    ⟨fun _ ↦ integrable_zero _ _ _, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩,
    ⟨by norm_num, fun x ↦ (ae_of_all (Measure.dirac PUnit.unit) fun _ ↦ by
      dsimp only [A]; simpa [stochasticDualVector_apply] using hreg.2.2.2.1 x)⟩, ?_⟩
  have hcongr : (fun ω : RunHistory (fun _ ↦ NodeBatch PUnit 1) 1 ↦ restrictedGap A Xcal
      (altQodaErgodicMidpoint 0 (1 / 4)
        (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) 1 ω)) =
      fun _ ↦ restrictedGap A Xcal 0 := funext fun ω ↦ congrArg _ (by
    rw [altQodaErgodicMidpoint_def, ergodicMidpoint_def, Finset.Icc_self, Finset.sum_singleton,
      Nat.cast_one, one_div_one, one_smul]
    exact altQodaMidpointX_one_of_zero 0 (1 / 4) _ ω)
  dsimp only; rw [hcongr, integral_const, probReal_univ, one_smul]
  linarith [hreg.2.2.2.2,
    show ((1 * 1 + ‖A 0‖ + 0) * 0 + 0) * (1 : ℝ) ^ 4 / sqrt (1 : ℝ) = 0 by ring]

/-- Counterexample on a closed-loop `(Alt)` QODA trajectory showing that both $\sqrt{\mu_{T-1}} \le
\mu_{T-1}$ and $\sum_{t=1}^{T-1} \|X_{t+1} - X_t\|^2 \le \sum_{t=1}^{T-1} \|X_{t+1} - X_t\|^2 /
(8 \eta_t)$ (`appendix.tex:1228`) fail at $T = 2$, $K = 1$, $L = D = 1$. -/
theorem errata_sqrt_mu_le_mu_counterexample :
    ∃ (A : ℝ → ℝ) (Xcal : Set ℝ) (xStar X1 qHat : ℝ),
      IsCompact Xcal ∧ Convex ℝ Xcal ∧ X1 ∈ Xcal ∧ xStar ∈ Xcal ∧ Xcal ∈ 𝓝 xStar ∧
      IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧ IsVISolution A xStar ∧
      (∀ p ∈ Xcal, ‖X1 - p‖ ≤ 1) ∧
      IsAlmostSureBounded (Measure.dirac PUnit.unit)
        (stochasticDualVector A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) 2 ∧
      0 ≤ qHat ∧ qHat ≤ 1 / 4 ∧
      ∀ ω : RunHistory (fun _ ↦ NodeBatch PUnit 1) 2,
        let vhat := altQodaFeedback X1 qHat
          (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω
        let X := altQodaPrimalX X1 qHat
          (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω
        let η := altEta vhat X
        cumDiffSq X (2 - 1) < sqrt (cumDiffSq X (2 - 1)) ∧
          (∑ t ∈ Icc 1 (2 - 1), ‖X (t + 1) - X t‖ ^ 2 / (8 * η t)) <
            (∑ t ∈ Icc 1 (2 - 1), ‖X (t + 1) - X t‖ ^ 2) ∧
          ((1 : ℝ) ^ 2 / 2 + 3 * (1 : ℝ) ^ 2 / 2) *
              (∑ t ∈ Icc 1 (2 - 1), ‖X (t + 1) - X t‖ ^ 2 / (8 * η t)) <
            ((1 : ℝ) ^ 2 / 2) * sqrt (cumDiffSq X (2 - 1)) +
              (3 * (1 : ℝ) ^ 2 / 2) * cumDiffSq X (2 - 1) := by
  let A : ℝ → ℝ := fun x ↦ max (-2 : ℝ) (min 2 (x - 1 / 2))
  let Xcal : Set ℝ := Set.Icc (0 : ℝ) 1
  have hreg := clipped_half_regular
  refine ⟨A, Xcal, 1 / 2, 0, 1 / 4, isCompact_Icc, convex_Icc 0 1, ⟨le_rfl, zero_le_one⟩,
    ⟨by norm_num, by norm_num⟩, Icc_mem_nhds (by norm_num) (by norm_num),
    hreg.1, hreg.2.1, hreg.2.2.1, fun p hp ↦ by
      rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩,
    ⟨by norm_num, fun x ↦ (ae_of_all (Measure.dirac PUnit.unit) fun _ ↦ by
      dsimp only [A]; simpa [stochasticDualVector_apply] using hreg.2.2.2.1 x)⟩,
    by norm_num, by norm_num, fun ω ↦ ?_⟩
  have hv1 : altQodaFeedback (0 : ℝ) (1 / 4)
      (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω 1 0 = -(1 / 2) := by
    rw [uncompressedBatchOracle_eq_stageBatchOracle,
      altQodaFeedback_succ_eq_oracle (s := 0) (T := 2) 0 (1 / 4) _ (by omega) ω 0,
      altQodaMidpointX_one_of_zero 0 (1 / 4) _ ω]
    simp only [stageBatchOracle_def, A]
    norm_num
  have hX1 : altQodaPrimalX (0 : ℝ) (1 / 4)
      (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω 1 = 0 := by
    rw [altQodaPrimalX_def]; exact altPrimalX_one _ _
  have hX2 : altQodaPrimalX (0 : ℝ) (1 / 4)
      (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω 2 = 1 / 2 := by
    rw [altQodaPrimalX_def, altPrimalX_eq_odaPrimalX, odaPrimalX_def, altEta_two, one_smul,
      odaDualY_def, show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
      avgFeedback_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hv1]
    norm_num
  have hmu : cumDiffSq (altQodaPrimalX (0 : ℝ) (1 / 4)
      (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) ω) 1 = 1 / 4 := by
    rw [cumDiffSq_def, Finset.Icc_self, Finset.sum_singleton, hX1, hX2, Real.norm_eq_abs]; norm_num
  have hsq_mu : sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only
  rw [show (2 : ℕ) - 1 = 1 from rfl, hmu, hsq_mu]
  simp only [Finset.Icc_self, Finset.sum_singleton, altEta_one, Nat.reduceAdd, hX1, hX2,
    Real.norm_eq_abs]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2505_14371
