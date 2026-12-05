module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13416.AuxiliaryLemmas
public import Papers.arxiv_2505_13416.Examples

import all Papers.arxiv_2505_13416.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Stochastic Gluon with Momentum: Convergence Analysis and UnScion Witness

Formalization of Section 3.2 (Theorem 2, lines 336–342) and Appendix D.2
(`\label{sec:thm_stoch_proof}`, Theorem 8, lines 1108–1292) of
`arXiv:2505.13416v1` under standard Lean axioms:

* `momentum_err_decomp` and `stochMomentum_telescoping` (`eq:main_eq_momentum`).
* `integral_inner_gradNoise_eq_zero` (`q < l` martingale orthogonality) and
  `integral_dualNorm_sum_gradNoise_le` (carrying `dualNormEquivRatio (N i)` for general definite
  norms, repairing line 1190).
* `stochMomentum_convergence_part1_equivRatio`, `stochMomentum_convergence_part2_equivRatio`,
  `stochMomentum_main_rate_equivRatio`, and their exact Euclidean specializations
  `stochMomentum_convergence_part1_euclidean`, `stochMomentum_convergence_part2_euclidean`,
  `stochMomentum_main_rate_euclidean` under `normSeminorm ℝ (S i)`.
* `stochMomentum_unScion_nonvacuity`: joint non-vacuity on `UnScionLLMParamSpace (q := 1) ![2, 2]
  ![2, 2]` with `f X = (1/2) * ‖X‖^2`, `L1 = ![1, 1]`, `σ = 1`.

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`): lines 336–342 (Theorem 2) and lines 1104–1292 (Appendix
  D.2, Theorem 8).

## Formalization Notes

* Line 1190 of `arXiv:2505.13416v1` commutes `dualNorm` past Euclidean orthogonality; for general
  definite norms this introduces `dualNormEquivRatio (N i)` (`≤ 1` and `= 1` for nontrivial
  Euclidean layers).
* Line 1203 of `arXiv:2505.13416v1` uses `X^{τ+1} - X^τ` for `S_i^τ = ∇_i f(X^{τ-1}) - ∇_i f(X^τ)`;
  the sharp bound applies Assumption 1 at `(X (τ - 1), X τ)` with radius `tk (τ - 1) i`.
-/

public section

namespace Papers.arxiv_2505_13416

open MeasureTheory ProbabilityTheory Optimization Set
open scoped InnerProductSpace

/-! ### 1. Trajectory Boundedness, Measurability, and Integrability -/

private lemma integrable_dualNorm_of {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {N : Seminorm ℝ E} (hN : N.IsDefinite) {u : Ω → E}
    (hm : Measurable u) (hi : Integrable u P) : Integrable (fun ω ↦ dualNorm N (u ω)) P :=
  (hi.norm.const_mul (euclidSupOnPrimalUnit N)).mono'
    ((measurable_dualNorm hN).comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (dualNorm_nonneg N hN _)]
      exact dualNorm_le_euclidSupOnPrimalUnit_mul_norm hN _)

section TrajectorySetup

variable {Ω Ξ ι : Type*} [MeasurableSpace Ξ] {S : ι → Type*}
  [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)] [∀ i, MeasurableSpace (S i)]
  {N : ∀ i, Seminorm ℝ (S i)} {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} {D : Measure Ξ}
  {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ} {ξ : ℕ → Ω → Ξ}
  {β : ℕ → ℝ} {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}

private lemma traj_step_le {tk : ℕ → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β (fun k _ i ↦ tk k i) X0 M_init X M)
    (k : ℕ) (ω : Ω) (i : ι) : N i (X (k + 1) ω i - X k ω i) ≤ tk k i :=
  mem_seminormBall_iff.mp (hX.2.2.2.2 k ω i).2.mem

private lemma traj_exists_sub_X0_bound {tk : ℕ → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β (fun k _ i ↦ tk k i) X0 M_init X M) (k : ℕ) :
    ∃ B : ι → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ ω i, N i (X k ω i - X0 i) ≤ B i := by
  induction k with
  | zero => exact ⟨0, fun _ ↦ le_rfl, fun ω i ↦ by simp [hX.1 ω]⟩
  | succ k ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    refine ⟨fun i ↦ max 0 (tk k i) + B i, fun i ↦ add_nonneg (le_max_left _ _) (hB0 i),
      fun ω i ↦ ?_⟩
    rw [show X (k + 1) ω i - X0 i = (X (k + 1) ω i - X k ω i) + (X k ω i - X0 i) by abel]
    exact (map_add_le_add (N i) _ _).trans
      (add_le_add ((traj_step_le hX k ω i).trans (le_max_right _ _)) (hB ω i))

section FiniteDimMeas

variable [Fintype ι] [∀ i, FiniteDimensional ℝ (S i)]

private lemma var_parts (hvar : IsUnbiasedBoundedVar N D f g_stoch σ) :
    Measurable (Function.uncurry g_stoch) ∧ 0 ≤ σ ∧
      ∀ X i, Integrable (fun ξ ↦ dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ^ 2) D ∧
        ∫ ξ, dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ^ 2 ∂D ≤ σ ^ 2 :=
  let h := (isUnbiasedBoundedVar_def N D f g_stoch σ).mp hvar; ⟨h.1, h.2.1, h.2.2.2⟩

variable [∀ i, BorelSpace (S i)]

private lemma measurable_blockSigma_gradNoise (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {tk : ℕ → Ω → ι → ℝ} (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M)
    (k : ℕ) (i : ι) :
    Measurable[TauCeti.Probability.blockSigma ξ {m | m ≤ k}]
      (fun ω ↦ g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i) := by
  let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {m | m ≤ k}
  have hXk : Measurable (X k) := (hX.2.1 k).mono
    (TauCeti.Probability.blockSigma_mono fun _ hm ↦ Nat.le_of_lt hm) le_rfl
  have hξk : Measurable (ξ k) := TauCeti.Probability.measurable_blockSigma_of_mem (le_refl k)
  exact ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
    ((var_parts hvar).1.comp (hξk.prodMk hXk)))).sub
    ((hsmooth.continuous_layerGrad hN i).measurable.comp hXk)

variable [MeasurableSpace Ω] {P : Measure Ω}

private lemma traj_integrable_obj (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hξ : IsIIDSample ξ D P) {tk : ℕ → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β (fun k _ i ↦ tk k i) X0 M_init X M) (k : ℕ) :
    Integrable (fun ω ↦ f (X k ω)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨B, _, hB⟩ := traj_exists_sub_X0_bound hX k
  let C : ℝ := Real.sqrt (∑ i : ι, (euclidSupOnPrimalUnit (N i) * B i) ^ 2)
  have hC : ∀ ω, ‖X k ω - X0‖ ≤ C := fun ω ↦ Real.le_sqrt_of_sq_le <| by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_euclidSupOnPrimalUnit_mul_seminorm (hN i) _).trans
        (mul_le_mul_of_nonneg_left (hB ω i) (euclidSupOnPrimalUnit_nonneg (hN i)))) 2
  let K0 : ℝ := ∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i)) / 2 *
    primalSupOnEuclidUnit (N i) ^ 2
  have hK0 : 0 ≤ K0 := Finset.sum_nonneg fun i _ ↦ by
    have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
    have := dualNorm_nonneg (N i) (hN i) (layerGrad f X0 i)
    have := primalSupOnEuclidUnit_nonneg (hN i); positivity
  have hmeas : Measurable (fun ω ↦ f (X k ω)) := hsmooth.differentiable.continuous.measurable.comp
    (measurable_of_blockSigma_lt hξ (hX.2.1 k))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (|f X0| + ‖gradient f X0‖ * C + K0 * C ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hCk := hC ω; rw [Real.norm_eq_abs]
  exact (abs_apply_le hN hsmooth X0 (X k ω)).trans (by gcongr)

private lemma traj_integrable_dualNorm_layerGrad (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hξ : IsIIDSample ξ D P) {tk : ℕ → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β (fun k _ i ↦ tk k i) X0 M_init X M)
    (k : ℕ) (i : ι) : Integrable (fun ω ↦ dualNorm (N i) (layerGrad f (X k ω) i)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨B, _, hB⟩ := traj_exists_sub_X0_bound hX k
  have hmeas : Measurable (fun ω ↦ dualNorm (N i) (layerGrad f (X k ω) i)) :=
    (measurable_dualNorm (hN i)).comp ((hsmooth.continuous_layerGrad hN i).measurable.comp
      (measurable_of_blockSigma_lt hξ (hX.2.1 k)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (dualNorm (N i) (layerGrad f X0 i) +
      (L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i)) * B i)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hc0 : 0 ≤ L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i) := by
    have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
    have := dualNorm_nonneg (N i) (hN i) (layerGrad f X0 i); positivity
  have hsymm : N i (X0 i - X k ω i) ≤ B i := by
    rw [← neg_sub (X k ω i) (X0 i), map_neg_eq_map]; exact hB ω i
  rw [Real.norm_of_nonneg (dualNorm_nonneg (N i) (hN i) _)]
  exact (hsmooth.dualNorm_layerGrad_le hN i X0 (X k ω)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hsymm hc0) _)

private lemma traj_integrable_layerGrad (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hξ : IsIIDSample ξ D P) {tk : ℕ → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β (fun k _ i ↦ tk k i) X0 M_init X M)
    (k : ℕ) (i : ι) : Integrable (fun ω ↦ layerGrad f (X k ω) i) P :=
  ((traj_integrable_dualNorm_layerGrad hN hsmooth hξ hX k i).const_mul
    (primalSupOnEuclidUnit (N i))).mono' ((hsmooth.continuous_layerGrad hN i).measurable.comp
      (measurable_of_blockSigma_lt hξ (hX.2.1 k))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ norm_le_primalSupOnEuclidUnit_mul_dualNorm (hN i) _)

private lemma measurable_gradNoise (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    (hξ : IsIIDSample ξ D P) {tk : ℕ → Ω → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M) (k : ℕ) (i : ι) :
    Measurable (fun ω ↦ g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i) :=
  (measurable_blockSigma_gradNoise hN hsmooth hvar hX k i).mono
    (TauCeti.Probability.blockSigma_le _ fun m _ ↦ hξ.measurable m) le_rfl

private lemma measurable_M (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    (hξ : IsIIDSample ξ D P) {tk : ℕ → Ω → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M) (k : ℕ) : Measurable (M k) := by
  have hstep : ∀ n : ℕ, Measurable[TauCeti.Probability.blockSigma ξ {m | m ≤ n}] (M n) := by
    intro n; induction n with
    | zero =>
      let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {m | m ≤ 0}
      have hX0 : Measurable (X 0) := by
        rw [show X 0 = fun _ ↦ X0 from funext hX.1]; exact measurable_const
      have hg0 : Measurable (fun ω ↦ g_stoch (ξ 0 ω) (X 0 ω)) :=
        (var_parts hvar).1.comp
          ((TauCeti.Probability.measurable_blockSigma_of_mem (le_refl 0)).prodMk hX0)
      rw [show M 0 = fun ω ↦ WithLp.toLp 2 fun i ↦
          β 0 • M_init i + (1 - β 0) • g_stoch (ξ 0 ω) (X 0 ω) i from funext fun ω ↦
        by ext i; exact hX.2.2.1 ω i]
      exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ measurable_const.add
        (((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hg0)).const_smul _))
    | succ n ih =>
      let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {m | m ≤ n + 1}
      have hMn : Measurable (M n) := ih.mono
        (TauCeti.Probability.blockSigma_mono fun _ hm ↦ Nat.le_succ_of_le hm) le_rfl
      have hXn1 : Measurable (X (n + 1)) := (hX.2.1 (n + 1)).mono
        (TauCeti.Probability.blockSigma_mono fun _ hm ↦ Nat.le_of_lt hm) le_rfl
      have hgn1 : Measurable (fun ω ↦ g_stoch (ξ (n + 1) ω) (X (n + 1) ω)) :=
        (var_parts hvar).1.comp
          ((TauCeti.Probability.measurable_blockSigma_of_mem (le_refl (n + 1))).prodMk hXn1)
      rw [show M (n + 1) = fun ω ↦ WithLp.toLp 2 fun i ↦ β (n + 1) • M n ω i +
          (1 - β (n + 1)) • g_stoch (ξ (n + 1) ω) (X (n + 1) ω) i from funext fun ω ↦
        by ext i; exact hX.2.2.2.1 n ω i]
      exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
        (((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hMn)).const_smul _).add
          (((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hgn1)).const_smul _))
  exact (hstep k).mono (TauCeti.Probability.blockSigma_le _ fun m _ ↦ hξ.measurable m) le_rfl

private lemma integrable_dualNorm_gradNoise_sq (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    (hξ : IsIIDSample ξ D P) {tk : ℕ → Ω → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M) (k : ℕ) (i : ι) :
    Integrable (fun ω ↦ dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i) ^ 2)
      P ∧
      ∫ ω, dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i) ^ 2 ∂P ≤ σ ^ 2 := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure D := hξ.isProbabilityMeasure_right
  let Φ : PiLp 2 S × Ξ → ℝ := fun p ↦ dualNorm (N i) (g_stoch p.2 p.1 i - layerGrad f p.1 i) ^ 2
  have hΦ_meas : Measurable Φ := ((measurable_dualNorm (hN i)).comp
    (((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
      ((var_parts hvar).1.comp (measurable_snd.prodMk measurable_fst)))).sub
      ((hsmooth.continuous_layerGrad hN i).measurable.comp measurable_fst))).pow_const 2
  have hXk_meas : Measurable (X k) := measurable_of_blockSigma_lt hξ (hX.2.1 k)
  have hpair_meas : Measurable (fun ω ↦ (X k ω, ξ k ω)) := hXk_meas.prodMk (hξ.measurable k)
  have hmap := map_prod_sample_of_blockSigma_lt hξ (hX.2.1 k)
  have : IsProbabilityMeasure (P.map (X k)) :=
    ⟨by rw [Measure.map_apply hXk_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (Φ (X k ω, ξ k ω)) ∂P ≤ ENNReal.ofReal (σ ^ 2) := calc
    ∫⁻ ω, ENNReal.ofReal (Φ (X k ω, ξ k ω)) ∂P
        = ∫⁻ p, ENNReal.ofReal (Φ p) ∂(P.map (fun ω ↦ (X k ω, ξ k ω))) :=
          (lintegral_map hΦ_meas.ennreal_ofReal hpair_meas).symm
    _ = ∫⁻ u, ∫⁻ x, ENNReal.ofReal (Φ (u, x)) ∂D ∂(P.map (X k)) := by
          rw [hmap]; exact lintegral_prod _ hΦ_meas.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (σ ^ 2) ∂(P.map (X k)) := lintegral_mono fun u ↦ by
          obtain ⟨hint_u, hle_u⟩ := (var_parts hvar).2.2 u i
          rw [← ofReal_integral_eq_lintegral_ofReal hint_u
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hle_u
    _ = ENNReal.ofReal (σ ^ 2) := by simp
  have hf_meas : Measurable (fun ω ↦ Φ (X k ω, ξ k ω)) := hΦ_meas.comp hpair_meas
  refine ⟨⟨hf_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hlin_le.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hf_meas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg σ))

private lemma integrable_gradNoise (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    (hξ : IsIIDSample ξ D P) {tk : ℕ → Ω → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M) (k : ℕ) (i : ι) :
    Integrable (fun ω ↦ g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hdom : Integrable (fun ω ↦ 1 +
      dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i) ^ 2) P :=
    (integrable_const (1 : ℝ)).add (integrable_dualNorm_gradNoise_sq hN hsmooth hvar hξ hX k i).1
  have hdn : Integrable (fun ω ↦
      dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i)) P :=
    hdom.mono' ((measurable_dualNorm (hN i)).comp
      (measurable_gradNoise hN hsmooth hvar hξ hX k i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (dualNorm_nonneg (N i) (hN i) _)]
        nlinarith [sq_nonneg (dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i -
          layerGrad f (X k ω) i) - 1 / 2)])
  exact (hdn.const_mul (primalSupOnEuclidUnit (N i))).mono'
    (measurable_gradNoise hN hsmooth hvar hξ hX k i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ norm_le_primalSupOnEuclidUnit_mul_dualNorm (hN i) _)

private lemma integrable_norm_gradNoise_sq (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    (hξ : IsIIDSample ξ D P) {tk : ℕ → Ω → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M) (k : ℕ) (i : ι) :
    Integrable (fun ω ↦ ‖g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i‖ ^ 2) P :=
  ((integrable_dualNorm_gradNoise_sq hN hsmooth hvar hξ hX k i).1.const_mul
    (primalSupOnEuclidUnit (N i) ^ 2)).mono'
    ((measurable_gradNoise hN hsmooth hvar hξ hX k i).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_primalSupOnEuclidUnit_mul_dualNorm (hN i) _) 2).trans_eq (by ring))

private lemma integrable_M_sub_layerGrad (hN : ∀ i, (N i).IsDefinite)
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    (hξ : IsIIDSample ξ D P) {tk : ℕ → ι → ℝ}
    (hX : IsStochGluonTrajectory N ξ g_stoch β (fun k _ i ↦ tk k i) X0 M_init X M)
    (k : ℕ) (i : ι) :
    Integrable (fun ω ↦ dualNorm (N i) (M k ω i - layerGrad f (X k ω) i)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hM_int : ∀ n : ℕ, Integrable (fun ω ↦ M n ω i) P := fun n ↦ by
    induction n with
    | zero =>
      rw [show (fun ω ↦ M 0 ω i) = fun ω ↦ β 0 • M_init i + (1 - β 0) •
          ((g_stoch (ξ 0 ω) (X 0 ω) i - layerGrad f (X 0 ω) i) + layerGrad f (X 0 ω) i) from
        funext fun ω ↦ by rw [hX.2.2.1 ω i, sub_add_cancel]]
      exact (integrable_const _).add (((integrable_gradNoise hN hsmooth hvar hξ hX 0 i).add
        (traj_integrable_layerGrad hN hsmooth hξ hX 0 i)).smul _)
    | succ n ih =>
      rw [show (fun ω ↦ M (n + 1) ω i) = fun ω ↦ β (n + 1) • M n ω i + (1 - β (n + 1)) •
          ((g_stoch (ξ (n + 1) ω) (X (n + 1) ω) i - layerGrad f (X (n + 1) ω) i) +
            layerGrad f (X (n + 1) ω) i) from
        funext fun ω ↦ by rw [hX.2.2.2.1 n ω i, sub_add_cancel]]
      exact (ih.smul _).add (((integrable_gradNoise hN hsmooth hvar hξ hX (n + 1) i).add
        (traj_integrable_layerGrad hN hsmooth hξ hX (n + 1) i)).smul _)
  exact integrable_dualNorm_of (hN i)
    (((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
        (measurable_M hvar hξ hX k))).sub
      ((hsmooth.continuous_layerGrad hN i).measurable.comp
        (measurable_of_blockSigma_lt hξ (hX.2.1 k))))
    ((hM_int k).sub (traj_integrable_layerGrad hN hsmooth hξ hX k i))

end FiniteDimMeas

end TrajectorySetup

/-! ### 2. Momentum Decomposition and Telescoping Inequality (`eq:main_eq_momentum`) -/

section TelescopingAndMomentum

variable {Ω Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι] {S : ι → Type*}
  [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)] [∀ i, MeasurableSpace (S i)]

/-- **Momentum error decomposition** (`arXiv:2505.13416v1`, lines 1170–1184): since `β 0 = 0`,
`M_i^k - ∇_i f(X^k) = ∑_{τ=0}^k (∏_{κ=τ+1}^k β_κ)(1 - β_τ) γ_i^τ +`
`∑_{τ=1}^k (∏_{κ=τ}^k β_κ) S_i^τ`. -/
theorem momentum_err_decomp [∀ i, CompleteSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {ξ : ℕ → Ω → Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S}
    {β : ℕ → ℝ} (hβ0 : β 0 = 0) {tk : ℕ → Ω → ι → ℝ}
    {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M)
    (f : PiLp 2 S → ℝ) (k : ℕ) (ω : Ω) (i : ι) :
    M k ω i - layerGrad f (X k ω) i =
      (∑ τ ∈ Finset.range (k + 1),
        ((∏ κ ∈ Finset.Icc (τ + 1) k, β κ) * (1 - β τ)) •
          (g_stoch (ξ τ ω) (X τ ω) i - layerGrad f (X τ ω) i)) +
        ∑ τ ∈ Finset.Icc 1 k, (∏ κ ∈ Finset.Icc τ k, β κ) •
          (layerGrad f (X (τ - 1) ω) i - layerGrad f (X τ ω) i) := by
  induction k with
  | zero => simp [hX.2.2.1 ω i, hβ0]
  | succ k ih =>
    have hrec : M (k + 1) ω i - layerGrad f (X (k + 1) ω) i =
        β (k + 1) • (M k ω i - layerGrad f (X k ω) i) +
          (1 - β (k + 1)) • (g_stoch (ξ (k + 1) ω) (X (k + 1) ω) i - layerGrad f (X (k + 1) ω) i) +
          β (k + 1) • (layerGrad f (X k ω) i - layerGrad f (X (k + 1) ω) i) := by
      rw [hX.2.2.2.1 k ω i, smul_sub, smul_sub, smul_sub]; module
    rw [hrec, ih, smul_add, Finset.smul_sum, Finset.smul_sum,
      show ∀ A B C D : S i, A + B + C + D = (A + C) + (B + D) from fun _ _ _ _ ↦ by abel]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_range_succ (n := k + 1),
        show Finset.Icc (k + 1 + 1) (k + 1) = ∅ by simp, Finset.prod_empty, one_mul]
      refine congrArg (· + _) (Finset.sum_congr rfl fun τ hτ ↦ ?_)
      rw [Finset.prod_Icc_succ_top (Finset.mem_range.mp hτ), smul_smul]; congr 1; ring
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.Icc_self, Finset.prod_singleton,
        Nat.add_sub_cancel]
      refine congrArg (· + _) (Finset.sum_congr rfl fun τ hτ ↦ ?_)
      rw [Finset.prod_Icc_succ_top ((Finset.mem_Icc.mp hτ).2.trans (Nat.le_succ k)), smul_smul,
        mul_comm (β (k + 1))]

private lemma integral_affine4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g e : Ω → ℝ} (hg : Integrable g P) (he : Integrable e P)
    (a b c d : ℝ) :
    ∫ ω, (a * g ω + b * e ω + c + d * g ω) ∂P =
      a * ∫ ω, g ω ∂P + b * ∫ ω, e ω ∂P + c + d * ∫ ω, g ω ∂P := by
  have h12 : Integrable (fun ω ↦ a * g ω + b * e ω) P := (hg.const_mul a).add (he.const_mul b)
  have h123 : Integrable (fun ω ↦ a * g ω + b * e ω + c) P := h12.add (integrable_const c)
  rw [integral_add h123 (hg.const_mul d), integral_add h12 (integrable_const c),
    integral_add (hg.const_mul a) (he.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]

/-- **Stochastic Gluon telescoping inequality** (`arXiv:2505.13416v1`, `eq:main_eq_momentum`,
lines 1164–1168) for any adapted deterministic stepsize schedule `tk : ℕ → ι → ℝ`. -/
theorem stochMomentum_telescoping [MeasurableSpace Ω]
    [∀ i, FiniteDimensional ℝ (S i)] [∀ i, BorelSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hbdd : BddBelow (Set.range f))
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {β : ℕ → ℝ} {tk : ℕ → ι → ℝ} {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch β (fun k _ i ↦ tk k i) X0 M_init X M)
    (K : ℕ) :
    ∑ i : ι, ∑ k ∈ Finset.range K,
      tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
      initSuboptimality f X0 + ∑ i : ι,
        (2 * ∑ k ∈ Finset.range K,
            tk k i * ∫ ω, dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) ∂P +
          (L0 i / 2) * ∑ k ∈ Finset.range K, tk k i ^ 2 +
          (L1 i / 2) * ∑ k ∈ Finset.range K,
            tk k i ^ 2 * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hstep_pw : ∀ (k : ℕ) (ω : Ω), f (X (k + 1) ω) ≤ f (X k ω) + ∑ i : ι,
      (-tk k i * dualNorm (N i) (layerGrad f (X k ω) i) +
        2 * tk k i * dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) +
        (L0 i / 2) * tk k i ^ 2 +
        (L1 i / 2) * tk k i ^ 2 * dualNorm (N i) (layerGrad f (X k ω) i)) := fun k ω ↦ by
    have hdesc := apply_le_add_inner_gradient_add_sum hN hsmooth (X k ω) (X (k + 1) ω)
    rw [inner_gradient_eq_sum_layerGrad, add_assoc, ← Finset.sum_add_distrib] at hdesc
    refine hdesc.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_))
    obtain ⟨htk_nn, hLMO⟩ := hX.2.2.2.2 k ω i
    have hstep_norm : N i (X k ω i - X (k + 1) ω i) ≤ tk k i := by
      rw [← neg_sub (X (k + 1) ω i) (X k ω i), map_neg_eq_map]; exact traj_step_le hX k ω i
    have hLMO_inner := inner_sub_eq_neg_mul_dualNorm (hN i) htk_nn hLMO
    have hdn_sym : dualNorm (N i) (layerGrad f (X k ω) i - M k ω i) =
        dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) := by
      rw [← neg_sub (M k ω i) (layerGrad f (X k ω) i), dualNorm_neg]
    have hcs : ⟪layerGrad f (X k ω) i - M k ω i, X (k + 1) ω i - X k ω i⟫_ℝ ≤
        dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) * tk k i :=
      (inner_le_dualNorm_mul (hN i) _ _).trans (by
        rw [hdn_sym]; exact mul_le_mul_of_nonneg_left (traj_step_le hX k ω i)
          (dualNorm_nonneg (N i) (hN i) _))
    have hinner_split : ⟪layerGrad f (X k ω) i, X (k + 1) ω i - X k ω i⟫_ℝ =
        ⟪M k ω i, X (k + 1) ω i - X k ω i⟫_ℝ +
          ⟪layerGrad f (X k ω) i - M k ω i, X (k + 1) ω i - X k ω i⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have htri : dualNorm (N i) (layerGrad f (X k ω) i) ≤
        dualNorm (N i) (M k ω i) + dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) := by
      have h := dualNorm_add_le (hN i) (M k ω i) (layerGrad f (X k ω) i - M k ω i)
      rwa [add_sub_cancel, hdn_sym] at h
    have hm := mul_le_mul_of_nonneg_left htri htk_nn
    have hc0 : 0 ≤ (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k ω) i)) / 2 := by
      have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
      have := dualNorm_nonneg (N i) (hN i) (layerGrad f (X k ω) i); positivity
    have hquad_le : (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k ω) i)) / 2 *
        N i (X k ω i - X (k + 1) ω i) ^ 2 ≤ (L0 i / 2) * tk k i ^ 2 +
          (L1 i / 2) * tk k i ^ 2 * dualNorm (N i) (layerGrad f (X k ω) i) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg (N i) _) hstep_norm 2)
        hc0).trans_eq (by ring)
    rw [PiLp.sub_apply]; linarith
  have hstep_int : ∀ k : ℕ, ∑ i : ι, tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
      (∫ ω, f (X k ω) ∂P - ∫ ω, f (X (k + 1) ω) ∂P) + ∑ i : ι,
        (2 * tk k i * ∫ ω, dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) ∂P +
          (L0 i / 2) * tk k i ^ 2 +
          (L1 i / 2) * tk k i ^ 2 * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) := fun k ↦ by
    have hg := fun i ↦ traj_integrable_dualNorm_layerGrad hN hsmooth hξ hX k i
    have hm := fun i ↦ integrable_M_sub_layerGrad hN hsmooth hvar hξ hX k i
    let term : ι → Ω → ℝ := fun i ω ↦
      -tk k i * dualNorm (N i) (layerGrad f (X k ω) i) +
        2 * tk k i * dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) +
        (L0 i / 2) * tk k i ^ 2 +
        (L1 i / 2) * tk k i ^ 2 * dualNorm (N i) (layerGrad f (X k ω) i)
    have ht : ∀ i, Integrable (term i) P := fun i ↦
      ((((hg i).const_mul _).add ((hm i).const_mul _)).add (integrable_const _)).add
        ((hg i).const_mul _)
    have hsum_int : Integrable (fun ω ↦ ∑ i : ι, term i ω) P :=
      integrable_finsetSum _ fun i _ ↦ ht i
    have hrhs_int : Integrable (fun ω ↦ f (X k ω) + ∑ i : ι, term i ω) P :=
      (traj_integrable_obj hN hsmooth hξ hX k).add hsum_int
    have hmono := integral_mono (traj_integrable_obj hN hsmooth hξ hX (k + 1)) hrhs_int (hstep_pw k)
    rw [integral_add (traj_integrable_obj hN hsmooth hξ hX k) hsum_int,
      integral_finsetSum _ fun i _ ↦ ht i,
      Finset.sum_congr rfl fun i _ ↦ integral_affine4 (hg i) (hm i) _ _ _ _] at hmono
    have heq : (∑ i : ι, (-tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P +
        2 * tk k i * ∫ ω, dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) ∂P +
        (L0 i / 2) * tk k i ^ 2 +
        (L1 i / 2) * tk k i ^ 2 * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)) =
        -(∑ i : ι, tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) +
          ∑ i : ι, (2 * tk k i * ∫ ω, dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) ∂P +
            (L0 i / 2) * tk k i ^ 2 +
            (L1 i / 2) * tk k i ^ 2 * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have htel : ∑ k ∈ Finset.range K,
        ∑ i : ι, tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
      (∫ ω, f (X 0 ω) ∂P - ∫ ω, f (X K ω) ∂P) + ∑ i : ι,
        (2 * ∑ k ∈ Finset.range K,
            tk k i * ∫ ω, dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) ∂P +
          (L0 i / 2) * ∑ k ∈ Finset.range K, tk k i ^ 2 +
          (L1 i / 2) * ∑ k ∈ Finset.range K,
            tk k i ^ 2 * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) := by
    refine (Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_int k).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ ∫ ω, f (X k ω) ∂P) K,
      Finset.sum_comm]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hX0_int : ∫ ω, f (X 0 ω) ∂P = f X0 := by simp [hX.1]
  have hinf_le : sInf (Set.range f) ≤ ∫ ω, f (X K ω) ∂P := by
    simpa using integral_mono (integrable_const (sInf (Set.range f)))
      (traj_integrable_obj hN hsmooth hξ hX K) (fun ω ↦ sInf_range_le_apply hbdd (X K ω))
  have hgap : ∫ ω, f (X 0 ω) ∂P - ∫ ω, f (X K ω) ∂P ≤ initSuboptimality f X0 := by
    rw [hX0_int, initSuboptimality_def]; linarith
  rw [Finset.sum_comm] at htel; exact htel.trans (add_le_add hgap le_rfl)

end TelescopingAndMomentum

/-! ### 3. Martingale Orthogonality and Norm-Equivalence Variance Bound -/

section MartingaleOrthogonality

variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι] {S : ι → Type*}
  [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)] [∀ i, FiniteDimensional ℝ (S i)]
  [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]

private lemma sq_integral_le_integral_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P) :
    (∫ ω, Z ω ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω, Z ω ∂P
  have hnn : 0 ≤ ∫ ω, (Z ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h12 : Integrable (fun ω ↦ Z ω ^ 2 - (2 * m) * Z ω) P := hZ2.sub (hZ.const_mul (2 * m))
  rw [show (fun ω ↦ (Z ω - m) ^ 2) = fun ω ↦ (Z ω ^ 2 - (2 * m) * Z ω) + m ^ 2 from
      funext fun ω ↦ by ring,
    integral_add h12 (integrable_const _), integral_sub hZ2 (hZ.const_mul (2 * m)),
    integral_const_mul, integral_const] at hnn
  simp only [probReal_univ, smul_eq_mul] at hnn
  have hm : ∫ ω, Z ω ∂P = m := rfl; rw [hm] at hnn ⊢; linarith

/-- **Martingale orthogonality of stochastic gradient noise** (`arXiv:2505.13416v1`, lines
1192–1196): for `q < l`, `𝔼[⟪γ_i^l, γ_i^q⟫] = 0`. -/
theorem integral_inner_gradNoise_eq_zero
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {β : ℕ → ℝ} {tk : ℕ → Ω → ι → ℝ} {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M)
    {q l : ℕ} (hql : q < l) (i : ι) :
    ∫ ω, ⟪g_stoch (ξ l ω) (X l ω) i - layerGrad f (X l ω) i,
      g_stoch (ξ q ω) (X q ω) i - layerGrad f (X q ω) i⟫_ℝ ∂P = 0 := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure D := hξ.isProbabilityMeasure_right
  let γq : Ω → S i := fun ω ↦ g_stoch (ξ q ω) (X q ω) i - layerGrad f (X q ω) i
  let U : Ω → PiLp 2 S × S i := fun ω ↦ (X l ω, γq ω)
  have hU_meas : Measurable[TauCeti.Probability.blockSigma ξ {m | m < l}] U :=
    (hX.2.1 l).prodMk ((measurable_blockSigma_gradNoise hN hsmooth hvar hX q i).mono
      (TauCeti.Probability.blockSigma_mono fun _ hm ↦ lt_of_le_of_lt hm hql) le_rfl)
  let Φ : (PiLp 2 S × S i) × Ξ → ℝ := fun p ↦
    ⟪g_stoch p.2 p.1.1 i - layerGrad f p.1.1 i, p.1.2⟫_ℝ
  have hΦ_meas : Measurable Φ := continuous_inner.measurable.comp
    ((((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
      ((var_parts hvar).1.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))).sub
      ((hsmooth.continuous_layerGrad hN i).measurable.comp
        (measurable_fst.comp measurable_fst))).prodMk (measurable_snd.comp measurable_fst))
  have hint_prod : Integrable (fun ω ↦ Φ (U ω, ξ l ω)) P := by
    have hdom : Integrable (fun ω ↦
        (‖g_stoch (ξ l ω) (X l ω) i - layerGrad f (X l ω) i‖ ^ 2 + ‖γq ω‖ ^ 2) / 2) P :=
      ((integrable_norm_gradNoise_sq hN hsmooth hvar hξ hX l i).add
        (integrable_norm_gradNoise_sq hN hsmooth hvar hξ hX q i)).div_const 2
    refine hdom.mono' (continuous_inner.measurable.comp
      ((measurable_gradNoise hN hsmooth hvar hξ hX l i).prodMk
        (measurable_gradNoise hN hsmooth hvar hξ hX q i))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖g_stoch (ξ l ω) (X l ω) i - layerGrad f (X l ω) i‖ - ‖γq ω‖)]
  change ∫ ω, Φ (U ω, ξ l ω) ∂P = 0
  rw [integral_sample_of_blockSigma_lt hξ hU_meas hΦ_meas.aestronglyMeasurable hint_prod]
  have hinner_zero : ∀ u : PiLp 2 S × S i, ∫ x, Φ (u, x) ∂D = 0 := fun u ↦ by
    obtain ⟨hg_int, hg_eq⟩ := hvar.integral_layer_eq u.1 i
    have hsub_eq : ∫ x, (g_stoch x u.1 i - layerGrad f u.1 i) ∂D = 0 := by
      rw [integral_sub hg_int (integrable_const _), hg_eq, integral_const]; simp
    let L : S i →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (S i) u.2
    have hcomm := L.integral_comp_comm (hg_int.sub (integrable_const (layerGrad f u.1 i)))
    simp only [Pi.sub_apply] at hcomm
    have hrew : (fun x ↦ Φ (u, x)) = fun x ↦ L (g_stoch x u.1 i - layerGrad f u.1 i) := by
      ext x; simp [Φ, L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hrew, hcomm, hsub_eq, map_zero]
  simp [hinner_zero]

/-- **Expected dual-norm bound on martingale gradient-noise sums** (repair of `arXiv:2505.13416v1`,
line 1190): for any deterministic coefficients `c : ℕ → ℝ`,
`𝔼[‖∑_{τ=0}^k c_τ γ_i^τ‖_{(i)⋆}] ≤ dualNormEquivRatio (N i) * σ * √(∑_{τ=0}^k c_τ^2)`. -/
theorem integral_dualNorm_sum_gradNoise_le
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {β : ℕ → ℝ} {tk : ℕ → Ω → ι → ℝ} {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch β tk X0 M_init X M)
    (c : ℕ → ℝ) (k : ℕ) (i : ι) :
    ∫ ω, dualNorm (N i)
        (∑ τ ∈ Finset.range (k + 1),
          c τ • (g_stoch (ξ τ ω) (X τ ω) i - layerGrad f (X τ ω) i)) ∂P ≤
      dualNormEquivRatio (N i) * σ * Real.sqrt (∑ τ ∈ Finset.range (k + 1), c τ ^ 2) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  let γ : ℕ → Ω → S i := fun τ ω ↦ g_stoch (ξ τ ω) (X τ ω) i - layerGrad f (X τ ω) i
  let sumγ : Ω → S i := fun ω ↦ ∑ τ ∈ Finset.range (k + 1), c τ • γ τ ω
  have hsumγ_int : Integrable sumγ P := integrable_finsetSum _ fun τ _ ↦
    (integrable_gradNoise hN hsmooth hvar hξ hX τ i).smul (c τ)
  have hdual_int : Integrable (fun ω ↦ dualNorm (N i) (sumγ ω)) P :=
    integrable_dualNorm_of (hN i) (Finset.measurable_sum _ fun τ _ ↦
      (measurable_gradNoise hN hsmooth hvar hξ hX τ i).const_smul (c τ)) hsumγ_int
  have hpair_int : ∀ τ σ' : ℕ, Integrable (fun ω ↦ (c τ * c σ') * ⟪γ τ ω, γ σ' ω⟫_ℝ) P :=
    fun τ σ' ↦ by
    have hdom : Integrable (fun ω ↦ |c τ * c σ'| * ((‖γ τ ω‖ ^ 2 + ‖γ σ' ω‖ ^ 2) / 2)) P :=
      (((integrable_norm_gradNoise_sq hN hsmooth hvar hξ hX τ i).add
        (integrable_norm_gradNoise_sq hN hsmooth hvar hξ hX σ' i)).div_const 2).const_mul _
    refine hdom.mono' ((continuous_inner.measurable.comp
      ((measurable_gradNoise hN hsmooth hvar hξ hX τ i).prodMk
        (measurable_gradNoise hN hsmooth hvar hξ hX σ' i))).const_mul _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
    nlinarith [sq_nonneg (‖γ τ ω‖ - ‖γ σ' ω‖)]
  have hnorm_sq_eq : ∀ ω, ‖sumγ ω‖ ^ 2 =
      ∑ τ ∈ Finset.range (k + 1), ∑ σ' ∈ Finset.range (k + 1),
        (c τ * c σ') * ⟪γ τ ω, γ σ' ω⟫_ℝ := fun ω ↦ by
    dsimp only [sumγ]; rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun σ' _ ↦ by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hnorm_sq_int : Integrable (fun ω ↦ ‖sumγ ω‖ ^ 2) P := by
    simp_rw [hnorm_sq_eq]
    exact integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hpair_int _ _
  have horth : ∫ ω, ‖sumγ ω‖ ^ 2 ∂P =
      ∑ τ ∈ Finset.range (k + 1), c τ ^ 2 * ∫ ω, ‖γ τ ω‖ ^ 2 ∂P := by
    simp_rw [hnorm_sq_eq]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hpair_int _ _]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ hpair_int τ _, Finset.sum_eq_single τ]
    · simp_rw [integral_const_mul, real_inner_self_eq_norm_sq, sq]
    · intro σ' _ hne; rw [integral_const_mul]; dsimp only [γ]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [integral_inner_gradNoise_eq_zero hN hsmooth hvar hξ hX hlt i, mul_zero]
      · rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _),
          integral_inner_gradNoise_eq_zero hN hsmooth hvar hξ hX hgt i, mul_zero]
    · exact fun hmem ↦ absurd hτ hmem
  have hsum_sq_le : ∫ ω, ‖sumγ ω‖ ^ 2 ∂P ≤
      (primalSupOnEuclidUnit (N i) * σ) ^ 2 * ∑ τ ∈ Finset.range (k + 1), c τ ^ 2 := by
    rw [horth, Finset.mul_sum]; refine Finset.sum_le_sum fun τ _ ↦ ?_
    have h2 := integrable_dualNorm_gradNoise_sq hN hsmooth hvar hξ hX τ i
    have hmono := integral_mono (integrable_norm_gradNoise_sq hN hsmooth hvar hξ hX τ i)
      (h2.1.const_mul (primalSupOnEuclidUnit (N i) ^ 2)) (fun ω ↦
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_primalSupOnEuclidUnit_mul_dualNorm (hN i)
          (γ τ ω)) 2).trans_eq (by ring))
    rw [integral_const_mul] at hmono
    exact (mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left h2.2 (sq_nonneg _)))
      (sq_nonneg _)).trans_eq (by ring)
  have hstep1 : ∫ ω, dualNorm (N i) (sumγ ω) ∂P ≤
      euclidSupOnPrimalUnit (N i) * ∫ ω, ‖sumγ ω‖ ∂P := by
    have hmono := integral_mono hdual_int (hsumγ_int.norm.const_mul (euclidSupOnPrimalUnit (N i)))
      (fun ω ↦ dualNorm_le_euclidSupOnPrimalUnit_mul_norm (hN i) (sumγ ω))
    rwa [integral_const_mul] at hmono
  have hstep2 := Real.le_sqrt_of_sq_le
    (by simpa using sq_integral_le_integral_sq hsumγ_int.norm hnorm_sq_int)
  have hstep3 : Real.sqrt (∫ ω, ‖sumγ ω‖ ^ 2 ∂P) ≤
      primalSupOnEuclidUnit (N i) * σ * Real.sqrt (∑ τ ∈ Finset.range (k + 1), c τ ^ 2) := by
    refine (Real.sqrt_le_sqrt hsum_sq_le).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (mul_nonneg (primalSupOnEuclidUnit_nonneg (hN i)) (var_parts hvar).2.1)]
  calc ∫ ω, dualNorm (N i) (sumγ ω) ∂P ≤ euclidSupOnPrimalUnit (N i) * ∫ ω, ‖sumγ ω‖ ∂P := hstep1
    _ ≤ euclidSupOnPrimalUnit (N i) * Real.sqrt (∫ ω, ‖sumγ ω‖ ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_left hstep2 (euclidSupOnPrimalUnit_nonneg (hN i))
    _ ≤ euclidSupOnPrimalUnit (N i) *
          (primalSupOnEuclidUnit (N i) * σ * Real.sqrt (∑ τ ∈ Finset.range (k + 1), c τ ^ 2)) :=
      mul_le_mul_of_nonneg_left hstep3 (euclidSupOnPrimalUnit_nonneg (hN i))
    _ = dualNormEquivRatio (N i) * σ * Real.sqrt (∑ τ ∈ Finset.range (k + 1), c τ ^ 2) := by
      rw [dualNormEquivRatio_def]; ring

end MartingaleOrthogonality

/-! ### 4. Momentum Bounds (`I_1`–`I_4`), Theorem 8, and Theorem 2 (`theorem:3`) -/

section ConvergenceTheorems

private lemma prod_beta_nonneg (s : Finset ℕ) :
    0 ≤ ∏ κ ∈ s, (1 - ((κ + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
  Finset.prod_nonneg fun κ _ ↦ by
    have h1 : (1 : ℝ) ≤ (κ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) κ]
    rw [Real.rpow_neg (by positivity)]
    linarith [inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2))]

private lemma sum_Ico_tk_prod_le {t : ℝ} (ht : 0 < t) {τ K : ℕ} (hτ1 : 1 ≤ τ) (hτK : τ < K) :
    ∑ k ∈ Finset.Ico τ K, (t * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
        (∏ κ ∈ Finset.Icc τ k, (1 - ((κ + 1 : ℝ) ^ (-(1 / 2 : ℝ))))) ≤
      t * ((τ : ℝ) ^ (-(1 / 4 : ℝ))) *
        Real.exp (2 * (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ))) := by
  rw [show (∑ k ∈ Finset.Ico τ K, (t * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
        (∏ κ ∈ Finset.Icc τ k, (1 - ((κ + 1 : ℝ) ^ (-(1 / 2 : ℝ)))))) =
      t * ∑ k ∈ Finset.Ico ((τ + 1) - 1) K, ((1 + k : ℝ) ^ (-(3 / 4 : ℝ))) *
        (∏ κ ∈ Finset.Icc ((τ + 1) - 1) k, (1 - ((κ + 1 : ℝ) ^ (-(1 / 2 : ℝ))))) by
    rw [Finset.mul_sum, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm (1 : ℝ) (k : ℝ), mul_assoc]]
  have hlem4 := sum_rpow_neg_mul_prod_one_sub_le (q := 1 / 2) (p := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (a := τ + 1) (b := K) (by omega) hτK
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    show (1 / 2 : ℝ) - 3 / 4 = -(1 / 4 : ℝ) by norm_num,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    show (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ)) / (1 / 2) =
      2 * (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ)) by ring] at hlem4
  linarith [mul_le_mul_of_nonneg_left hlem4 ht.le]

private lemma sum_Ico_tk_prod_le_seven {t : ℝ} (ht : 0 < t) {τ K : ℕ} (hτ1 : 1 ≤ τ)
    (hτK : τ < K) :
    ∑ k ∈ Finset.Ico τ K, (t * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
        (∏ κ ∈ Finset.Icc τ k, (1 - ((κ + 1 : ℝ) ^ (-(1 / 2 : ℝ))))) ≤
      7 * t * ((τ : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have h1 : 1 ≤ Real.sqrt (τ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hτ1)
  have hle : Real.sqrt ((τ : ℝ) + 1) ≤ Real.sqrt (τ : ℝ) + 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ τ)]⟩
  have hexp : Real.exp (2 * (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ))) ≤ 7 :=
    (Real.exp_le_exp.mpr (by linarith :
        2 * (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ)) ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9])
  exact (sum_Ico_tk_prod_le ht hτ1 hτK).trans <| (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg ht.le (Real.rpow_nonneg (Nat.cast_nonneg τ) _))).trans_eq (by ring)

private lemma sum_Ico_tk_prod_le_exp2 {t : ℝ} (ht : 0 < t) {τ K : ℕ} (hτ1 : 1 ≤ τ)
    (hτK : τ < K) :
    ∑ k ∈ Finset.Ico τ K, (t * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
        (∏ κ ∈ Finset.Icc τ k, (1 - ((κ + 1 : ℝ) ^ (-(1 / 2 : ℝ))))) ≤
      t * Real.exp (2 * (Real.sqrt 2 - 1)) := by
  have hrp1 : (τ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg τ)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hτ1) (by norm_num))
  have hsum_le : Real.sqrt 2 + 1 ≤ Real.sqrt ((τ : ℝ) + 1) + Real.sqrt (τ : ℝ) :=
    add_le_add (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hτ1))
      (Real.one_le_sqrt.mpr (by exact_mod_cast hτ1))
  have hid : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) =
      (Real.sqrt ((τ : ℝ) + 1) + Real.sqrt (τ : ℝ)) *
        (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ)) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (τ : ℝ) + 1),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (τ : ℝ))]
  have hdiff := le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hsum_le
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))).trans_eq hid.symm) (by positivity)
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 2))
  refine (sum_Ico_tk_prod_le ht hτ1 hτK).trans ?_
  simpa using mul_le_mul (mul_le_mul_of_nonneg_left hrp1 ht.le) hexp (Real.exp_pos _).le
    (mul_nonneg ht.le zero_le_one)

private lemma sum_Ico_inv_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ τ ∈ Finset.Ico 1 K, ((τ : ℝ)⁻¹) ≤ 3 + Real.log K := by
  rcases eq_or_lt_of_le hK with rfl | hKgt
  · simp
  · rw [show Finset.Ico 1 K = insert 1 (Finset.Ico 2 K) by ext x; simp; omega,
      Finset.sum_insert (by simp), Nat.cast_one, inv_one]
    have hstep : ∀ τ ∈ Finset.Ico 1 (K - 1),
        (((τ + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((τ + 1 : ℕ) : ℝ) - Real.log (τ : ℝ) := fun τ hτ ↦ by
      have h1 : (0 : ℝ) < τ := by exact_mod_cast (Finset.mem_Ico.mp hτ).1
      have h2 : (0 : ℝ) < (τ : ℝ) + 1 := by linarith
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne',
        show (τ : ℝ) / ((τ : ℝ) + 1) - 1 = -(((τ + 1 : ℕ) : ℝ)⁻¹) by
          push_cast; field_simp; ring] at hlog
      rw [Nat.cast_add, Nat.cast_one] at hlog ⊢; linarith
    have hshift : ∑ τ ∈ Finset.Ico 2 K, ((τ : ℝ)⁻¹) =
        ∑ τ ∈ Finset.Ico 1 (K - 1), (((τ + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show K - 2 = (K - 1) - 1 by omega]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [show 2 + x = 1 + x + 1 by omega]
    have htel : ∑ τ ∈ Finset.Ico 1 (K - 1),
        (Real.log ((τ + 1 : ℕ) : ℝ) - Real.log (τ : ℝ)) = Real.log ((K - 1 : ℕ) : ℝ) := by
      simpa using Finset.sum_Ico_sub (fun n : ℕ ↦ Real.log (n : ℝ)) (by omega : 1 ≤ K - 1)
    have hlog_mono : Real.log ((K - 1 : ℕ) : ℝ) ≤ Real.log K :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < K - 1))
        (by exact_mod_cast Nat.sub_le K 1)
    linarith [Finset.sum_le_sum hstep]

private lemma sum_range_mul_sum_Icc {K : ℕ} (a : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range K, a k * ∑ τ ∈ Finset.Icc 1 k, b k τ * g τ) =
      ∑ τ ∈ Finset.Ico 1 K, g τ * ∑ k ∈ Finset.Ico τ K, a k * b k τ := by
  have hset : ∀ P : ℕ → ℕ → Prop, [DecidablePred (Function.uncurry P)] →
      (∑ k ∈ Finset.range K, ∑ τ ∈ Finset.Icc 1 k, a k * b k τ * g τ) =
        ∑ τ ∈ Finset.Ico 1 K, ∑ k ∈ Finset.Ico τ K, g τ * (a k * b k τ) := by
    intro P _
    have h1 : (∑ k ∈ Finset.range K, ∑ τ ∈ Finset.Icc 1 k, a k * b k τ * g τ) =
        ∑ k ∈ Finset.range K, ∑ τ ∈ Finset.range K,
          if 1 ≤ τ ∧ τ ≤ k then g τ * (a k * b k τ) else 0 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext τ; simp; have := Finset.mem_range.mp hk; omega)
          fun _ _ ↦ by ring
    have h2 : (∑ τ ∈ Finset.Ico 1 K, ∑ k ∈ Finset.Ico τ K, g τ * (a k * b k τ)) =
        ∑ τ ∈ Finset.range K, ∑ k ∈ Finset.range K,
          if 1 ≤ τ ∧ τ ≤ k then g τ * (a k * b k τ) else 0 := by
      rw [show Finset.Ico 1 K = (Finset.range K).filter (1 ≤ ·) by ext; simp; omega,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases hτ : 1 ≤ τ
      · simp only [hτ, ↓reduceIte, true_and, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp; omega) fun _ _ ↦ rfl
      · simp [hτ]
    rw [h1, h2, Finset.sum_comm]
  simpa [Finset.mul_sum, mul_assoc] using hset (fun _ _ ↦ True)

private lemma inf'_le_inv_rpow_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {S : ι → Type*}
    [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] {X : ℕ → Ω → PiLp 2 S}
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite) (f : PiLp 2 S → ℝ)
    (P : Measure Ω) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {K : ℕ} (hK : 1 ≤ K) :
    (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∑ i : ι, w i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
      (∑ i : ι, ∑ k ∈ Finset.range K,
        (w i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
          ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) /
        (K : ℝ) ^ (1 / 4 : ℝ) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hK14_pos : (0 : ℝ) < (K : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hK_pos _
  set m := (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
    (fun k ↦ ∑ i : ι, w i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)
  have hsum_inf : (K : ℝ) * m ≤
      ∑ k ∈ Finset.range K, ∑ i : ι, w i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range K) (f := fun _ ↦ m) fun k hk ↦ Finset.inf'_le _ hk
  have hK_split : (K : ℝ)⁻¹ = ((K : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ((K : ℝ) ^ (-(3 / 4 : ℝ))) := by
    rw [← Real.rpow_neg hK_pos.le, ← Real.rpow_neg_one (K : ℝ), ← Real.rpow_add hK_pos]; norm_num
  have hstep : m ≤ ((K : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ∑ k ∈ Finset.range K, ∑ i : ι,
      (w i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
        ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P := by
    refine ((le_inv_mul_iff₀ hK_pos).mpr hsum_inf).trans ?_
    rw [hK_split, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (inv_nonneg.mpr hK14_pos.le)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrpow : (K : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (k + 1 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg hK_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Finset.mem_range.mp hk) (by norm_num))
    exact (mul_le_mul_of_nonneg_right hrpow (mul_nonneg (hw i)
      (integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _))).trans_eq (by ring)
  rw [Finset.sum_comm] at hstep; simpa [div_eq_mul_inv, mul_comm] using hstep

variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι] {S : ι → Type*}
  [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)] [∀ i, FiniteDimensional ℝ (S i)]
  [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]

private lemma momentum_err_integral_le
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P) {tk : ℕ → ι → ℝ}
    {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) (fun k _ i ↦ tk k i) X0 M_init X M)
    (k : ℕ) (i : ι) :
    let β : ℕ → ℝ := fun n ↦ 1 - ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    let c : ℕ → ℝ := fun τ ↦ (∏ κ ∈ Finset.Icc (τ + 1) k, β κ) * (1 - β τ)
    let b : ℕ → ℝ := fun τ ↦ ∏ κ ∈ Finset.Icc τ k, β κ
    ∫ ω, dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) ∂P ≤
      dualNormEquivRatio (N i) * σ * Real.sqrt (∑ τ ∈ Finset.range (k + 1), c τ ^ 2) +
        L0 i * ∑ τ ∈ Finset.Icc 1 k, b τ * tk (τ - 1) i +
        L1 i * ∑ τ ∈ Finset.Icc 1 k,
          b τ * tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P := by
  intro β c b
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hb_nn : ∀ τ, 0 ≤ b τ := fun _ ↦ prod_beta_nonneg _
  let gn : ℕ → Ω → S i := fun τ ω ↦ g_stoch (ξ τ ω) (X τ ω) i - layerGrad f (X τ ω) i
  have hsum_tri : ∀ (s : Finset ℕ) (u : ℕ → S i),
      dualNorm (N i) (∑ τ ∈ s, u τ) ≤ ∑ τ ∈ s, dualNorm (N i) (u τ) := by
    classical
    intro s u; induction s using Finset.induction with
    | empty => simp
    | insert a s ha ihs =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (dualNorm_add_le (hN i) _ _).trans (add_le_add le_rfl ihs)
  have hp_pw : ∀ ω, dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) ≤
      dualNorm (N i) (∑ τ ∈ Finset.range (k + 1), c τ • gn τ ω) +
        ∑ τ ∈ Finset.Icc 1 k, b τ *
          ((L0 i + L1 i * dualNorm (N i) (layerGrad f (X (τ - 1) ω) i)) * tk (τ - 1) i) := by
    intro ω
    rw [momentum_err_decomp (by norm_num : (fun n : ℕ ↦ 1 - ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) 0 = 0)
      hX f k ω i]
    refine (dualNorm_add_le (hN i) _ _).trans (add_le_add le_rfl ((hsum_tri _ _).trans ?_))
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    have hτ1 : 1 ≤ τ := (Finset.mem_Icc.mp hτ).1
    rw [dualNorm_smul (hN i), abs_of_nonneg (hb_nn τ)]
    refine mul_le_mul_of_nonneg_left ?_ (hb_nn τ)
    have hstep_len : N i (X (τ - 1) ω i - X τ ω i) ≤ tk (τ - 1) i := by
      rw [← neg_sub (X τ ω i) (X (τ - 1) ω i), map_neg_eq_map,
        show X τ ω i = X ((τ - 1) + 1) ω i by rw [Nat.sub_add_cancel hτ1]]
      exact traj_step_le hX (τ - 1) ω i
    have hc0 : 0 ≤ L0 i + L1 i * dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) := by
      have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
      have := dualNorm_nonneg (N i) (hN i) (layerGrad f (X (τ - 1) ω) i); positivity
    exact (hsmooth.dualNorm_layerGrad_sub_le i (X (τ - 1) ω) (X τ ω)).trans
      (mul_le_mul_of_nonneg_left hstep_len hc0)
  have hint_g := fun τ ↦ traj_integrable_dualNorm_layerGrad hN hsmooth hξ hX τ i
  have hint_sum_gn :
      Integrable (fun ω ↦ dualNorm (N i) (∑ τ ∈ Finset.range (k + 1), c τ • gn τ ω)) P :=
    integrable_dualNorm_of (hN i)
      (Finset.measurable_sum _ fun τ _ ↦
        (measurable_gradNoise hN hsmooth hvar hξ hX τ i).const_smul _)
      (integrable_finsetSum _ fun τ _ ↦
        (integrable_gradNoise hN hsmooth hvar hξ hX τ i).smul _)
  let det : ℕ → Ω → ℝ := fun τ ω ↦
    b τ * ((L0 i + L1 i * dualNorm (N i) (layerGrad f (X (τ - 1) ω) i)) * tk (τ - 1) i)
  have hint_det_i : ∀ τ ∈ Finset.Icc 1 k, Integrable (det τ) P := fun τ _ ↦
    (((integrable_const _).add ((hint_g (τ - 1)).const_mul _)).mul_const _).const_mul _
  have hint_det : Integrable (fun ω ↦ ∑ τ ∈ Finset.Icc 1 k, det τ ω) P :=
    integrable_finsetSum _ hint_det_i
  have hrhs_int : Integrable (fun ω ↦
      dualNorm (N i) (∑ τ ∈ Finset.range (k + 1), c τ • gn τ ω) +
        ∑ τ ∈ Finset.Icc 1 k, det τ ω) P :=
    hint_sum_gn.add hint_det
  have hmono := integral_mono (integrable_M_sub_layerGrad hN hsmooth hvar hξ hX k i) hrhs_int hp_pw
  rw [integral_add hint_sum_gn hint_det, integral_finsetSum _ hint_det_i] at hmono
  have hint_τ : ∀ τ : ℕ, ∫ ω, det τ ω ∂P = L0 i * (b τ * tk (τ - 1) i) +
      L1 i * (b τ * tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P) :=
    fun τ ↦ by
    have hrew : det τ = fun ω ↦ L0 i * (b τ * tk (τ - 1) i) +
        (L1 i * (b τ * tk (τ - 1) i)) * dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) := by
      ext ω; dsimp [det]; ring
    rw [hrew, integral_add (integrable_const _) ((hint_g (τ - 1)).const_mul _),
      integral_const, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_assoc]
  have hdet_eq : (∑ τ ∈ Finset.Icc 1 k, ∫ ω, det τ ω ∂P) =
      L0 i * ∑ τ ∈ Finset.Icc 1 k, b τ * tk (τ - 1) i +
        L1 i * ∑ τ ∈ Finset.Icc 1 k,
          b τ * tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P := by
    rw [Finset.sum_congr rfl fun τ _ ↦ hint_τ τ, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  linarith [integral_dualNorm_sum_gradNoise_le hN hsmooth hvar hξ hX c k i]

private theorem stochMomentum_sum_bound_core
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hbdd : BddBelow (Set.range f))
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun k _ i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M)
    {K : ℕ} (hK : 1 ≤ K) :
    let tk : ℕ → ι → ℝ := fun k i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))
    ∑ i : ι, ∑ k ∈ Finset.range K,
      tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
      initSuboptimality f X0 + ∑ i : ι,
        (dualNormEquivRatio (N i) * σ * t i *
            (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
          L0 i * t i ^ 2 * (87 / 2 + 14 * Real.log K) +
          (2 * Real.exp (2 * (Real.sqrt 2 - 1)) + 1 / 2) * L1 i * t i *
            ∑ k ∈ Finset.range K, tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) := by
  intro tk
  let β : ℕ → ℝ := fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
  have htk_nn : ∀ k i, 0 ≤ tk k i := fun k i ↦ mul_nonneg (ht i).le (by positivity)
  refine (stochMomentum_telescoping hN hsmooth hbdd hvar hξ hX K).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_))
  let c : ℕ → ℕ → ℝ := fun k τ ↦ (∏ κ ∈ Finset.Icc (τ + 1) k, β κ) * (1 - β τ)
  let b : ℕ → ℕ → ℝ := fun k τ ↦ ∏ κ ∈ Finset.Icc τ k, β κ
  have hI1 : 2 * ∑ k ∈ Finset.range K, tk k i *
      (dualNormEquivRatio (N i) * σ * Real.sqrt (∑ τ ∈ Finset.range (k + 1), c k τ ^ 2)) ≤
      dualNormEquivRatio (N i) * σ * t i *
        (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) := by
    have hrew : (∑ k ∈ Finset.range K, tk k i *
        (dualNormEquivRatio (N i) * σ * Real.sqrt (∑ τ ∈ Finset.range (k + 1), c k τ ^ 2))) =
        (dualNormEquivRatio (N i) * σ) * ∑ k ∈ Finset.range K, tk k i *
          Real.sqrt (∑ τ ∈ Finset.range (k + 1),
            (1 - β τ) ^ 2 * ∏ κ ∈ Finset.Icc (τ + 1) k, β κ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (∑ τ ∈ Finset.range (k + 1), c k τ ^ 2) =
          ∑ τ ∈ Finset.range (k + 1), (1 - β τ) ^ 2 * ∏ κ ∈ Finset.Icc (τ + 1) k, β κ ^ 2 from
        Finset.sum_congr rfl fun τ _ ↦ by dsimp [c]; rw [mul_pow, Finset.prod_pow, mul_comm]]
      ring
    rw [hrew]; linarith [mul_le_mul_of_nonneg_left (tech2_part1 (ht i) hK)
      (mul_nonneg (dualNormEquivRatio_nonneg (hN i)) (var_parts hvar).2.1)]
  have hI2 : 2 * L0 i * ∑ k ∈ Finset.range K, tk k i * ∑ τ ∈ Finset.Icc 1 k, b k τ * tk (τ - 1) i ≤
      14 * L0 i * t i ^ 2 * (3 + Real.log K) := by
    rw [sum_range_mul_sum_Icc (fun k ↦ tk k i) b (fun τ ↦ tk (τ - 1) i)]
    have hinner : ∑ τ ∈ Finset.Ico 1 K, tk (τ - 1) i * ∑ k ∈ Finset.Ico τ K, tk k i * b k τ ≤
        7 * t i ^ 2 * (3 + Real.log K) := calc
      _ ≤ ∑ τ ∈ Finset.Ico 1 K, 7 * t i ^ 2 * ((τ : ℝ)⁻¹) := Finset.sum_le_sum fun τ hτ ↦ by
            obtain ⟨hτ1, hτK⟩ := Finset.mem_Ico.mp hτ
            have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast hτ1
            have hrpow : ((τ : ℝ) ^ (-(3 / 4 : ℝ))) * ((τ : ℝ) ^ (-(1 / 4 : ℝ))) = (τ : ℝ)⁻¹ := by
              rw [← Real.rpow_add hτ_pos]; norm_num [Real.rpow_neg_one]
            refine (mul_le_mul_of_nonneg_left (sum_Ico_tk_prod_le_seven (ht i) hτ1 hτK)
              (htk_nn (τ - 1) i)).trans_eq ?_
            rw [show tk (τ - 1) i = t i * ((τ : ℝ) ^ (-(3 / 4 : ℝ))) by
              dsimp [tk]; rw [Nat.cast_sub hτ1, Nat.cast_one, sub_add_cancel]]
            linear_combination 7 * t i ^ 2 * hrpow
      _ = 7 * t i ^ 2 * ∑ τ ∈ Finset.Ico 1 K, ((τ : ℝ)⁻¹) := (Finset.mul_sum _ _ _).symm
      _ ≤ 7 * t i ^ 2 * (3 + Real.log K) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_le hK) (by positivity)
    exact (mul_le_mul_of_nonneg_left hinner
      (mul_nonneg (by norm_num) (hsmooth.L0_nonneg i))).trans_eq (by ring)
  have hI3 : 2 * L1 i * ∑ k ∈ Finset.range K, tk k i * ∑ τ ∈ Finset.Icc 1 k,
      b k τ * tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P ≤
      2 * Real.exp (2 * (Real.sqrt 2 - 1)) * L1 i * t i *
        ∑ k ∈ Finset.range K, tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P := by
    simp_rw [mul_assoc (b _ _)]
    rw [sum_range_mul_sum_Icc (fun k ↦ tk k i) b
      (fun τ ↦ tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P)]
    have hτ_le : ∀ τ ∈ Finset.Ico 1 K,
        (tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P) *
          ∑ k ∈ Finset.Ico τ K, tk k i * b k τ ≤
        (t i * Real.exp (2 * (Real.sqrt 2 - 1))) *
          (tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P) := fun τ hτ ↦ by
      obtain ⟨hτ1, hτK⟩ := Finset.mem_Ico.mp hτ
      exact (mul_le_mul_of_nonneg_left (sum_Ico_tk_prod_le_exp2 (ht i) hτ1 hτK)
        (mul_nonneg (htk_nn _ _) (integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _))).trans_eq
        (mul_comm _ _)
    have hreindex : ∑ τ ∈ Finset.Ico 1 K,
        tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P ≤
        ∑ k ∈ Finset.range K, tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P := by
      rw [Finset.sum_Ico_eq_sum_range, show (∑ x ∈ Finset.range (K - 1),
          tk (1 + x - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (1 + x - 1) ω) i) ∂P) =
          ∑ m ∈ Finset.range (K - 1),
            tk m i * ∫ ω, dualNorm (N i) (layerGrad f (X m ω) i) ∂P from
        Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_sub_cancel_left]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le K 1))
        fun m _ _ ↦ mul_nonneg (htk_nn m i)
          (integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _)
    have hsum1 := ((Finset.sum_le_sum hτ_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left hreindex (mul_nonneg (ht i).le (Real.exp_pos _).le))
    exact (mul_le_mul_of_nonneg_left hsum1
      (mul_nonneg (by norm_num) (hsmooth.L1_nonneg i))).trans_eq (by ring)
  have hI4 : (L0 i / 2) * ∑ k ∈ Finset.range K, tk k i ^ 2 ≤ (3 / 2 : ℝ) * L0 i * t i ^ 2 := by
    have hsq : ∑ k ∈ Finset.range K, tk k i ^ 2 =
        t i ^ 2 * ∑ k ∈ Finset.range K, ((1 + k : ℝ) ^ (-(3 / 2 : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show tk k i ^ 2 = t i ^ 2 * (((k + 1 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) by dsimp [tk]; ring,
        ← Real.rpow_natCast ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ))) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), add_comm (1 : ℝ) (k : ℝ)]
      norm_num
    rw [hsq]; linarith [mul_le_mul_of_nonneg_left (sum_rpow_neg_three_halves_le_three K)
      (mul_nonneg (div_nonneg (hsmooth.L0_nonneg i) (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (t i)))]
  have hL1_term : (L1 i / 2) * ∑ k ∈ Finset.range K,
      tk k i ^ 2 * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
      (1 / 2 : ℝ) * L1 i * t i *
        ∑ k ∈ Finset.range K, tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P := by
    have hterm : ∑ k ∈ Finset.range K, tk k i ^ 2 * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
        t i * ∑ k ∈ Finset.range K, tk k i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hrp : ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by norm_num))
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (ht i).le hrp) (mul_nonneg
        (htk_nn k i) (integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _))).trans_eq' (by ring)
    exact (mul_le_mul_of_nonneg_left hterm
      (div_nonneg (hsmooth.L1_nonneg i) (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)
  have h2mom : 2 * ∑ k ∈ Finset.range K,
      tk k i * ∫ ω, dualNorm (N i) (M k ω i - layerGrad f (X k ω) i) ∂P ≤
      2 * ∑ k ∈ Finset.range K, tk k i *
          (dualNormEquivRatio (N i) * σ * Real.sqrt (∑ τ ∈ Finset.range (k + 1), c k τ ^ 2)) +
        2 * L0 i * ∑ k ∈ Finset.range K, tk k i * ∑ τ ∈ Finset.Icc 1 k, b k τ * tk (τ - 1) i +
        2 * L1 i * ∑ k ∈ Finset.range K, tk k i * ∑ τ ∈ Finset.Icc 1 k,
          b k τ * tk (τ - 1) i * ∫ ω, dualNorm (N i) (layerGrad f (X (τ - 1) ω) i) ∂P := by
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
      mul_le_mul_of_nonneg_left (momentum_err_integral_le hN hsmooth hvar hξ hX k i) (htk_nn k i))
      zero_le_two
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (tk _ i) (L0 i),
      mul_left_comm (tk _ i) (L1 i), ← Finset.mul_sum] at hsum
    linarith
  linarith

/-- **Theorem 8, Part 1 (`theorem:3_appendix`, `arXiv:2505.13416v1`, lines 1111–1115)** for
general definite layer norms `N i` (carrying `dualNormEquivRatio (N i)` on the noise term). -/
theorem stochMomentum_convergence_part1_equivRatio
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hbdd : BddBelow (Set.range f))
    (hL1 : ∀ i, L1 i = 0)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun k _ i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M)
    {K : ℕ} (hK : 1 ≤ K) :
    (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∑ i : ι, t i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
      initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
        (∑ i : ι,
          (dualNormEquivRatio (N i) * σ * t i *
              (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
            L0 i * t i ^ 2 * (87 / 2 + 14 * Real.log K))) /
          (K : ℝ) ^ (1 / 4 : ℝ) := by
  have hK14_pos : (0 : ℝ) < (K : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hK) _
  have hcore := stochMomentum_sum_bound_core hN hsmooth hbdd hvar hξ ht hX hK
  dsimp only at hcore; simp only [hL1, mul_zero, zero_mul, add_zero] at hcore
  refine (inf'_le_inv_rpow_sum hN f P (fun i ↦ (ht i).le) hK).trans ?_
  rw [← add_div]; exact div_le_div_of_nonneg_right hcore hK14_pos.le

/-- **Theorem 8, Part 2 (`theorem:3_appendix`, `arXiv:2505.13416v1`, lines 1116–1121)** for
general definite layer norms `N i` with stepsizes `t_i = (12 L_i^1)⁻¹`. -/
theorem stochMomentum_convergence_part2_equivRatio
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hbdd : BddBelow (Set.range f))
    (hL1 : ∀ i, L1 i ≠ 0)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun k _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M)
    {K : ℕ} (hK : 1 ≤ K) :
    (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∑ i : ι, (12 * L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
      2 * initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
        (∑ i : ι,
          (dualNormEquivRatio (N i) * σ / (6 * L1 i) *
              (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
            L0 i / (144 * L1 i ^ 2) * (87 + 28 * Real.log K))) /
          (K : ℝ) ^ (1 / 4 : ℝ) := by
  have hK14_pos : (0 : ℝ) < (K : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hK) _
  have hL1_pos : ∀ i, 0 < L1 i := fun i ↦ lt_of_le_of_ne (hsmooth.L1_nonneg i) (Ne.symm (hL1 i))
  let t : ι → ℝ := fun i ↦ (12 * L1 i)⁻¹
  have ht : ∀ i, 0 < t i := fun i ↦ inv_pos.mpr (mul_pos (by norm_num) (hL1_pos i))
  have hcore := stochMomentum_sum_bound_core hN hsmooth hbdd hvar hξ ht hX hK
  dsimp only at hcore
  have hC_le : 2 * Real.exp (2 * (Real.sqrt 2 - 1)) + 1 / 2 ≤ 6 := by
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hexp : Real.exp (2 * (Real.sqrt 2 - 1)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_lt_d9]
  have hsum_abs : (∑ i : ι, (2 * Real.exp (2 * (Real.sqrt 2 - 1)) + 1 / 2) * L1 i * t i *
      ∑ k ∈ Finset.range K, (t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
        ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
      (1 / 2 : ℝ) * ∑ i : ι, ∑ k ∈ Finset.range K, (t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
        ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (ht i).le (by positivity))
        (integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _))
    have hmul := mul_le_mul_of_nonneg_right hC_le (mul_nonneg (hL1_pos i).le (ht i).le)
    have hid : 6 * (L1 i * (12 * L1 i)⁻¹) = 1 / 2 := by have hne := hL1 i; field_simp; ring
    linarith [mul_assoc (2 * Real.exp (2 * (Real.sqrt 2 - 1)) + 1 / 2) (L1 i) (t i)]
  rw [Finset.sum_add_distrib] at hcore
  have h2 : ∑ i : ι, ∑ k ∈ Finset.range K, (t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
      ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
      2 * initSuboptimality f X0 + 2 * ∑ i : ι,
        (dualNormEquivRatio (N i) * σ * t i *
            (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
          L0 i * t i ^ 2 * (87 / 2 + 14 * Real.log K)) := by linarith
  have hhalf : ∑ i : ι, ∑ k ∈ Finset.range K, (t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) *
      ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
      2 * initSuboptimality f X0 + ∑ i : ι,
        (dualNormEquivRatio (N i) * σ / (6 * L1 i) *
            (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
          L0 i / (144 * L1 i ^ 2) * (87 + 28 * Real.log K)) := by
    refine h2.trans_eq ?_; rw [Finset.mul_sum]
    refine congrArg (2 * initSuboptimality f X0 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hne := hL1 i; dsimp [t]; field_simp; ring
  refine (inf'_le_inv_rpow_sum hN f P (fun i ↦ (ht i).le) hK).trans ?_
  rw [← add_div]; exact div_le_div_of_nonneg_right hhalf hK14_pos.le

/-- **Theorem 2 (`theorem:3`, `eq:stoch_rate`, `arXiv:2505.13416v1`, lines 336–342)** for general
definite layer norms `N i`, with explicit numerical constants and `(1 + Real.log K)` factor. -/
theorem stochMomentum_main_rate_equivRatio
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hbdd : BddBelow (Set.range f))
    (hL1 : ∀ i, L1 i ≠ 0)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar N D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun k _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M)
    {K : ℕ} (hK : 1 ≤ K) :
    (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∑ i : ι, (12 * L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
      2 * initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
        ((1 + Real.log K) / (K : ℝ) ^ (1 / 4 : ℝ)) *
          ∑ i : ι, (2 * (dualNormEquivRatio (N i) * σ / L1 i) + L0 i / L1 i ^ 2) := by
  have hK14 : 0 ≤ (K : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have hsqrt2e : Real.sqrt (2 * Real.exp 1 ^ 2) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]⟩
  refine (stochMomentum_convergence_part2_equivRatio hN hsmooth hbdd hL1 hvar hξ hX hK).trans
    (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ hK14
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hL1_pos := lt_of_le_of_ne (hsmooth.L1_nonneg i) (Ne.symm (hL1 i))
  have hc1 : (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) / 6 ≤ 2 * (1 + Real.log K) := by
    have : 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K ≤ 8 * Real.log K :=
      mul_le_mul_of_nonneg_right (by linarith) hlog
    linarith
  have h1 := mul_le_mul_of_nonneg_left hc1 (div_nonneg
    (mul_nonneg (dualNormEquivRatio_nonneg (hN i)) (var_parts hvar).2.1) hL1_pos.le)
  have h2 := mul_le_mul_of_nonneg_left (by linarith : (87 + 28 * Real.log K) / 144 ≤ 1 + Real.log K)
    (div_nonneg (hsmooth.L0_nonneg i) (sq_nonneg (L1 i)))
  calc dualNormEquivRatio (N i) * σ / (6 * L1 i) *
          (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
        L0 i / (144 * L1 i ^ 2) * (87 + 28 * Real.log K)
      = (dualNormEquivRatio (N i) * σ / L1 i) *
          ((7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) / 6) +
        (L0 i / L1 i ^ 2) * ((87 + 28 * Real.log K) / 144) := by ring
    _ ≤ (dualNormEquivRatio (N i) * σ / L1 i) * (2 * (1 + Real.log K)) +
        (L0 i / L1 i ^ 2) * (1 + Real.log K) := add_le_add h1 h2
    _ = (1 + Real.log K) * (2 * (dualNormEquivRatio (N i) * σ / L1 i) + L0 i / L1 i ^ 2) := by
        ring

private lemma dualNormEquivRatio_normSeminorm_mul_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : ℝ} (hx : 0 ≤ x) :
    dualNormEquivRatio (normSeminorm ℝ E) * x ≤ x := by
  simpa using mul_le_mul_of_nonneg_right (dualNormEquivRatio_normSeminorm_le_one (E := E)) hx

/-- **Theorem 8, Part 1 (`theorem:3_appendix`, `arXiv:2505.13416v1`, lines 1111–1115)** under
Euclidean layer norms `normSeminorm ℝ (S i)` (exact statement with no norm-equivalence factor). -/
theorem stochMomentum_convergence_part1_euclidean
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth (fun i ↦ normSeminorm ℝ (S i)) L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (hL1 : ∀ i, L1 i = 0)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar (fun i ↦ normSeminorm ℝ (S i)) D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory (fun i ↦ normSeminorm ℝ (S i)) ξ g_stoch
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun k _ i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M)
    {K : ℕ} (hK : 1 ≤ K) :
    (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∑ i : ι, t i * ∫ ω, ‖layerGrad f (X k ω) i‖ ∂P) ≤
      initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
        (∑ i : ι,
          (σ * t i * (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
            L0 i * t i ^ 2 * (87 / 2 + 14 * Real.log K))) /
          (K : ℝ) ^ (1 / 4 : ℝ) := by
  have hK14 : 0 ≤ (K : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have h := stochMomentum_convergence_part1_equivRatio
    (fun i ↦ Seminorm.isDefinite_normSeminorm ℝ (S i)) hsmooth hbdd hL1 hvar hξ ht hX hK
  simp only [dualNorm_normSeminorm] at h
  refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ add_le_add ?_ le_rfl) hK14))
  simpa only [mul_assoc] using dualNormEquivRatio_normSeminorm_mul_le (S i)
    (mul_nonneg (var_parts hvar).2.1 (mul_nonneg (ht i).le (by positivity)))

/-- **Theorem 8, Part 2 (`theorem:3_appendix`, `arXiv:2505.13416v1`, lines 1116–1121)** under
Euclidean layer norms `normSeminorm ℝ (S i)`. -/
theorem stochMomentum_convergence_part2_euclidean
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth (fun i ↦ normSeminorm ℝ (S i)) L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (hL1 : ∀ i, L1 i ≠ 0)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar (fun i ↦ normSeminorm ℝ (S i)) D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory (fun i ↦ normSeminorm ℝ (S i)) ξ g_stoch
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun k _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M)
    {K : ℕ} (hK : 1 ≤ K) :
    (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∑ i : ι, (12 * L1 i)⁻¹ * ∫ ω, ‖layerGrad f (X k ω) i‖ ∂P) ≤
      2 * initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
        (∑ i : ι,
          (σ / (6 * L1 i) * (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
            L0 i / (144 * L1 i ^ 2) * (87 + 28 * Real.log K))) /
          (K : ℝ) ^ (1 / 4 : ℝ) := by
  have hK14 : 0 ≤ (K : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have h := stochMomentum_convergence_part2_equivRatio
    (fun i ↦ Seminorm.isDefinite_normSeminorm ℝ (S i)) hsmooth hbdd hL1 hvar hξ hX hK
  simp only [dualNorm_normSeminorm] at h
  refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ add_le_add ?_ le_rfl) hK14))
  have hL1_pos := lt_of_le_of_ne (hsmooth.L1_nonneg i) (Ne.symm (hL1 i))
  simpa only [mul_div_assoc, mul_assoc] using dualNormEquivRatio_normSeminorm_mul_le (S i)
    (mul_nonneg (div_nonneg (var_parts hvar).2.1 (by linarith)) (by positivity))

/-- **Theorem 2 (`theorem:3`, `eq:stoch_rate`, `arXiv:2505.13416v1`, lines 336–342)** under
Euclidean layer norms `normSeminorm ℝ (S i)`. -/
theorem stochMomentum_main_rate_euclidean
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth (fun i ↦ normSeminorm ℝ (S i)) L0 L1 f)
    (hbdd : BddBelow (Set.range f)) (hL1 : ∀ i, L1 i ≠ 0)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (hvar : IsUnbiasedBoundedVar (fun i ↦ normSeminorm ℝ (S i)) D f g_stoch σ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory (fun i ↦ normSeminorm ℝ (S i)) ξ g_stoch
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun k _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M)
    {K : ℕ} (hK : 1 ≤ K) :
    (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∑ i : ι, (12 * L1 i)⁻¹ * ∫ ω, ‖layerGrad f (X k ω) i‖ ∂P) ≤
      2 * initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
        ((1 + Real.log K) / (K : ℝ) ^ (1 / 4 : ℝ)) *
          ∑ i : ι, (2 * (σ / L1 i) + L0 i / L1 i ^ 2) := by
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have h := stochMomentum_main_rate_equivRatio
    (fun i ↦ Seminorm.isDefinite_normSeminorm ℝ (S i)) hsmooth hbdd hL1 hvar hξ hX hK
  simp only [dualNorm_normSeminorm] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ add_le_add ?_ le_rfl) (by positivity)))
  have hL1_pos := lt_of_le_of_ne (hsmooth.L1_nonneg i) (Ne.symm (hL1 i))
  rw [show 2 * (dualNormEquivRatio (normSeminorm ℝ (S i)) * σ / L1 i) =
      dualNormEquivRatio (normSeminorm ℝ (S i)) * (2 * (σ / L1 i)) by ring]
  exact dualNormEquivRatio_normSeminorm_mul_le (S i)
    (mul_nonneg zero_le_two (div_nonneg (var_parts hvar).2.1 hL1_pos.le))

end ConvergenceTheorems

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness (`unScion` LLM) -/

section NonVacuity

private lemma dualNorm_unScionHidden_22_le (A : Matrix (Fin 2) (Fin 2) ℝ) :
    dualNorm (unScionHiddenSeminorm 2 2) A ≤ 2 * unScionHiddenSeminorm 2 2 A := by
  rw [unScionHiddenSeminorm_apply, dualNorm_unScionHiddenSeminorm (by norm_num) (by norm_num)]
  norm_num [div_self]
  have : NeZero (Fintype.card (Fin 2)) := by simp only [Fintype.card_fin]; infer_instance
  rw [Matrix.nuclearNorm_eq_sum_singularValues]
  calc ∑ i : Fin (Fintype.card (Fin 2)), A.toEuclideanLin.singularValues i
      ≤ ∑ _i : Fin (Fintype.card (Fin 2)), A.toEuclideanLin.singularValues 0 :=
        Finset.sum_le_sum fun i _ ↦ A.singularValue_antitone (Nat.zero_le i)
    _ = 2 * A.spectralNorm := by
        simp [← Matrix.singularValue_def, Matrix.singularValue_zero_eq_spectralNorm]

private lemma dualNorm_unScionEmbed_22_le (A : Matrix (Fin 2) (Fin 2) ℝ) :
    dualNorm (unScionEmbedSeminorm 2 2) A ≤ 2 * unScionEmbedSeminorm 2 2 A := by
  rw [unScionEmbedSeminorm_apply, dualNorm_unScionEmbedSeminorm 2 (by norm_num)]
  have h := abs_entry_le_l1ToLinftySeminorm A
  have hsum : ∑ r : Fin 2, ∑ c : Fin 2, |A r c| ≤ 4 * l1ToLinftySeminorm 2 2 A := by
    simp only [Fin.sum_univ_two]; linarith [h 0 0, h 0 1, h 1 0, h 1 1]
  have hnn := apply_nonneg (l1ToLinftySeminorm 2 2) A
  norm_num at hsum ⊢; linarith

private lemma dualNorm_unScionLLM_two_le (i : Fin 2) (A : UnScionLLMLayer ![2, 2] ![2, 2] i) :
    dualNorm (unScionLLMSeminorm ![2, 2] ![2, 2] i) A ≤
      2 * unScionLLMSeminorm ![2, 2] ![2, 2] i A := by
  revert i A; refine Fin.forall_fin_two.mpr ⟨fun A ↦ ?_, fun A ↦ ?_⟩
  · change dualNorm (unScionLLMSeminorm ![2, 2] ![2, 2] (0 : Fin 1).castSucc) A ≤
      2 * unScionLLMSeminorm ![2, 2] ![2, 2] (0 : Fin 1).castSucc A
    rw [unScionLLMSeminorm_castSucc]; exact dualNorm_unScionHidden_22_le A
  · change dualNorm (unScionLLMSeminorm ![2, 2] ![2, 2] (Fin.last 1)) A ≤
      2 * unScionLLMSeminorm ![2, 2] ![2, 2] (Fin.last 1) A
    rw [unScionLLMSeminorm_last]; exact dualNorm_unScionEmbed_22_le A

/-- **Joint intended-domain non-vacuity witness (`unScion` for LLM)**: on the 2-layer
`UnScionLLMParamSpace (q := 1) ![2, 2] ![2, 2]` equipped with `unScionLLMSeminorm` and
`unScionLLMUnitBallLMO`, `f X = (1/2) * ‖X‖^2` with `L0 = ![2, 2]`, `L1 = ![1, 1]`, `σ = 1`, and
Rademacher stochastic gradient noise jointly inhabit `IsLayerwiseL0L1Smooth`,
`IsUnbiasedBoundedVar`, `IsIIDSample`, `IsStochGluonTrajectory` (for Theorem 2 / Theorem 8
stepsizes), and satisfy the Theorem 2 convergence bound for every `K ≥ 1`. -/
theorem stochMomentum_unScion_nonvacuity :
    let m : Fin 2 → ℕ := ![2, 2]
    let n : Fin 2 → ℕ := ![2, 2]
    let N := unScionLLMSeminorm m n
    let L0 : Fin 2 → ℝ := ![2, 2]
    let L1 : Fin 2 → ℝ := ![1, 1]
    let f : UnScionLLMParamSpace m n → ℝ := fun X ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2
    let σ : ℝ := 1
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Ω : Type) (_ : MeasurableSpace Ω)
      (D : Measure Ξ) (g_stoch : Ξ → UnScionLLMParamSpace m n → UnScionLLMParamSpace m n)
      (ξ : ℕ → Ω → Ξ) (P : Measure Ω) (X0 M_init : UnScionLLMParamSpace m n)
      (X M : ℕ → Ω → UnScionLLMParamSpace m n),
      (∀ i, (N i).IsDefinite) ∧ IsLayerwiseL0L1Smooth N L0 L1 f ∧ BddBelow (Set.range f) ∧
      (∀ i, L1 i ≠ 0) ∧ 0 < σ ∧ 0 < initSuboptimality f X0 ∧
      IsUnbiasedBoundedVar N D f g_stoch σ ∧ IsIIDSample ξ D P ∧
      IsStochGluonTrajectory N ξ g_stoch
        (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))))
        (fun k _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M ∧
      ∀ K : ℕ, (hK : 1 ≤ K) →
        (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
            (fun k ↦ ∑ i : Fin 2, (12 * L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
          2 * initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
            ((1 + Real.log K) / (K : ℝ) ^ (1 / 4 : ℝ)) *
              ∑ i : Fin 2, (2 * (dualNormEquivRatio (N i) * σ / L1 i) + L0 i / L1 i ^ 2) := by
  intro m n N L0 L1 f σ
  let hm : ∀ i : Fin 2, 0 < m i := Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩
  let hn : ∀ i : Fin 2, 0 < n i := Fin.forall_fin_two.mpr ⟨by norm_num [n], by norm_num [n]⟩
  have hN : ∀ i : Fin 2, (N i).IsDefinite := isDefinite_unScionLLMSeminorm hm hn
  let E0_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let E1_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let E0 : UnScionLLMParamSpace m n :=
    WithLp.toLp 2 fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => E0_mat | ⟨1, _⟩ => E1_mat
  let g_stoch : ℝ → UnScionLLMParamSpace m n → UnScionLLMParamSpace m n := fun r X ↦ X + r • E0
  let D : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ D)
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let X0 : UnScionLLMParamSpace m n :=
    WithLp.toLp 2 fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1
  let M_init : UnScionLLMParamSpace m n := 0
  let β : ℕ → ℝ := fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
  let stepRule : ℕ → UnScionLLMParamSpace m n → UnScionLLMParamSpace m n →
      UnScionLLMParamSpace m n → Fin 2 → ℝ :=
    fun k _ _ _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))
  let lmo := unScionLLMUnitBallLMO hm hn
  let X := stochGluonIter lmo ξ g_stoch β stepRule X0 M_init
  let M := stochGluonMom lmo ξ g_stoch β stepRule X0 M_init
  have hgrad : ∀ Z : UnScionLLMParamSpace m n, HasGradientAt f Z Z := fun Z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasStrictFDerivAt_norm_sq Z).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext W; simp
  have hgrad_eq : ∀ Z : UnScionLLMParamSpace m n, gradient f Z = Z := fun Z ↦ (hgrad Z).gradient
  have hlayer_eq : ∀ (Z : UnScionLLMParamSpace m n) (i : Fin 2), layerGrad f Z i = Z i :=
    fun Z i ↦ by simp [hgrad_eq Z]
  have hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f := by
    rw [isLayerwiseL0L1Smooth_def]
    refine ⟨fun Z ↦ (hgrad Z).differentiableAt,
      Fin.forall_fin_two.mpr ⟨⟨by norm_num [L0], by norm_num [L1]⟩,
        ⟨by norm_num [L0], by norm_num [L1]⟩⟩, fun i X Y ↦ ?_⟩
    rw [hlayer_eq X i, hlayer_eq Y i]
    have hL0 : (2 : ℝ) ≤ L0 i := by fin_cases i <;> norm_num [L0]
    have hL1 : (0 : ℝ) ≤ L1 i := by fin_cases i <;> norm_num [L1]
    have h2 : (2 : ℝ) ≤ L0 i + L1 i * dualNorm (N i) (X i) := by
      nlinarith [dualNorm_nonneg (N i) (hN i) (X i)]
    exact (dualNorm_unScionLLM_two_le i (X i - Y i)).trans
      (mul_le_mul_of_nonneg_right h2 (apply_nonneg (N i) _))
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨Z, rfl⟩; dsimp [f]; positivity⟩
  have hL1 : ∀ i : Fin 2, L1 i ≠ 0 := Fin.forall_fin_two.mpr ⟨by norm_num [L1], by norm_num [L1]⟩
  have hE0_dn : ∀ i : Fin 2, dualNorm (N i) (E0 i) ≤ 1 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change dualNorm (unScionLLMSeminorm ![2, 2] ![2, 2] (0 : Fin 1).castSucc) E0_mat ≤ 1
      rw [unScionLLMSeminorm_castSucc]
      change dualNorm (unScionHiddenSeminorm 2 2) E0_mat ≤ 1
      rw [dualNorm_unScionHiddenSeminorm (by norm_num) (by norm_num), Matrix.nuclearNorm_diagonal]
      norm_num [E0_mat, Fin.sum_univ_two]
    · change dualNorm (unScionLLMSeminorm ![2, 2] ![2, 2] (Fin.last 1)) E1_mat ≤ 1
      rw [unScionLLMSeminorm_last]
      change dualNorm (unScionEmbedSeminorm 2 2) E1_mat ≤ 1
      rw [dualNorm_unScionEmbedSeminorm 2 (by norm_num)]
      norm_num [E1_mat, Fin.sum_univ_two]
  have hvar : IsUnbiasedBoundedVar N D f g_stoch σ := by
    rw [isUnbiasedBoundedVar_def]
    refine ⟨?_, by norm_num [σ], fun Z ↦ ⟨TauCeti.Probability.integrable_rademacherMeasure _, ?_⟩,
      fun Z i ↦ ⟨TauCeti.Probability.integrable_rademacherMeasure _, ?_⟩⟩
    · have heq : Function.uncurry g_stoch = fun p : ℝ × UnScionLLMParamSpace m n ↦
          WithLp.toLp 2 fun i ↦ p.2 i + p.1 • E0 i := by ext ⟨r, Z⟩ i; rfl
      rw [heq]; refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
      refine Measurable.of_eval_matrix (fun p : ℝ × UnScionLLMParamSpace m n ↦ p.2 i + p.1 • E0 i)
        fun r c ↦ ?_
      have hZ : Measurable (fun p : ℝ × UnScionLLMParamSpace m n ↦ p.2 i r c) :=
        (Matrix.measurable_apply (i := r) (j := c)).comp
          ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))
      exact hZ.add (measurable_fst.mul_const _)
    · rw [TauCeti.Probability.integral_rademacherMeasure, hgrad_eq Z]
      dsimp [g_stoch]; simp only [smul_add]; module
    · rw [TauCeti.Probability.integral_rademacherMeasure]
      have hval : ∀ r : ℝ, dualNorm (N i) (g_stoch r Z i - layerGrad f Z i) ^ 2 =
          r ^ 2 * dualNorm (N i) (E0 i) ^ 2 := fun r ↦ by
        rw [show g_stoch r Z i - layerGrad f Z i = r • E0 i by
            dsimp [g_stoch]; rw [hlayer_eq Z i]; simp,
          dualNorm_smul (hN i), mul_pow, sq_abs]
      simp only [hval, smul_eq_mul]
      have hdn := hE0_dn i; have hdn_nn := dualNorm_nonneg (N i) (hN i) (E0 i); nlinarith
  have hξ : IsIIDSample ξ D P := isIIDSample_eval_rademacherMeasure
  have hstep_meas : ∀ (k : ℕ) (i : Fin 2), Measurable fun p :
      UnScionLLMParamSpace m n × UnScionLLMParamSpace m n × UnScionLLMParamSpace m n ↦
      stepRule k p.1 p.2.1 p.2.2 i := fun _ _ ↦ by dsimp [stepRule]; exact measurable_const
  have hstep_nonneg : ∀ (k : ℕ) (A B C : UnScionLLMParamSpace m n) (i : Fin 2),
      0 ≤ stepRule k A B C i := fun k _ _ _ i ↦ by
    dsimp [stepRule]
    have hpos : 0 < L1 i := by fin_cases i <;> norm_num [L1]
    positivity
  have htraj : IsStochGluonTrajectory N ξ g_stoch β
      (fun k _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 M_init X M :=
    isStochGluonTrajectory_stochGluonIter hN (isMeasurableUnitBallLMO_unScionLLM hm hn)
      ξ (var_parts hvar).1 β hstep_meas hstep_nonneg X0 M_init
  have hinit_pos : 0 < initSuboptimality f X0 := by
    rw [initSuboptimality_def]
    have hinf_eq : sInf (Set.range f) = 0 := le_antisymm (csInf_le hbdd ⟨0, by simp [f]⟩)
      (le_csInf ⟨f 0, ⟨0, rfl⟩⟩ fun _ ⟨Z, hZ⟩ ↦ hZ ▸ by dsimp [f]; positivity)
    have hX0_ne : X0 ≠ 0 := fun h0 ↦ by
      have h00 : (1 : Matrix (Fin (m 0)) (Fin (n 0)) ℝ) ⟨0, hm 0⟩ ⟨0, hn 0⟩ = 0 := by
        simpa [X0] using congrArg (fun Z : UnScionLLMParamSpace m n ↦ Z 0 ⟨0, hm 0⟩ ⟨0, hn 0⟩) h0
      norm_num [Matrix.one_apply_eq] at h00
    rw [hinf_eq, sub_zero]; exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hX0_ne))
  have hrate : ∀ K : ℕ, (hK : 1 ≤ K) →
      (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
          (fun k ↦ ∑ i : Fin 2, (12 * L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
        2 * initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
          ((1 + Real.log K) / (K : ℝ) ^ (1 / 4 : ℝ)) *
            ∑ i : Fin 2, (2 * (dualNormEquivRatio (N i) * σ / L1 i) + L0 i / L1 i ^ 2) :=
    fun K hK ↦ stochMomentum_main_rate_equivRatio hN hsmooth hbdd hL1 hvar hξ htraj hK
  exact ⟨ℝ, inferInstance, ℕ → ℝ, inferInstance, D, g_stoch, ξ, P, X0, M_init, X, M,
    hN, hsmooth, hbdd, hL1, by norm_num [σ], hinit_pos, hvar, hξ, htraj, hrate⟩

end NonVacuity

end Papers.arxiv_2505_13416
