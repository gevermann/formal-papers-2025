module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06379.GPUESMS
public import Papers.arxiv_2511_06379.StabilityRates

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Mean-Square and First-Moment Practical Exponential Stability Analysis

Completes the stability analysis of `distGDFlow` from Weber, Strachan, and Ebenbauer
(`arXiv:2511.06379v1`), building on and re-exporting `Papers.arxiv_2511_06379.GPUESMS`
(`IsGPUESMSWith`, `IsGPUESMS`, `isGPUESMS_multi_of_lyapunov`, `isGPUESMS_of_lyapunov`) and
`Papers.arxiv_2511_06379.StabilityRates` (`norm_M21VarMatrix_le`, `uniformRho`,
`rateThresholdOfWeights`, `stabilizingRateBound`, `desiredRateBound`, `clampCoeffs`):

## Main declarations

- `Papers.arxiv_2511_06379.isGPUESMSWith_distGDFlow_of_rateBound`,
  `practical_exponential_stability_ms_part_a`, `practical_exponential_stability_ms_part_b`,
  `practical_exponential_stability_ms`: mean-square practical exponential stability
  (`thm:practical-exponential-stability-ms`) with overshoot $\alpha = (2|\iota| + 2)^2$.
- `Papers.arxiv_2511_06379.distGDFlow_clampCoeffs_eq`,
  `practical_exponential_stability_ms_from_init`,
  `first_moment_practical_exponential_stability`: `[t_init, ∞)` clamped extension and
  first-moment bound (`03-main-results.tex:199`, repaired $\sqrt{\alpha} = 2|\iota| + 2$).
- `Papers.arxiv_2511_06379.multiPoissonJumpGenerator_lyapunov_norm_sq_zero_drift_le`,
  `mean_square_exponential_stability_zero_drift`,
  `first_moment_exponential_stability_zero_drift`: zero-drift mean-square and first-moment
  exponential stability (`cor:mean-square-exponential-stability`, $\gamma = 0$).

## Source correspondence

`03-main-results.tex`, `def.gpues-ms.tex`, `lemma.gpues-ms-lyapunov-like-theorem.tex`,
`thm.pes-ms.tex`, `thm.pes-ms.proof.tex`, and `cor.mean-square-exponential-stability.tex` in
`src/`. All results hold under the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); see `Papers/arxiv_2511_06379/README.md`
(`## Formalization Notes`) for $\sqrt{|\iota| - 1}$, $\sqrt{\alpha} = 2|\iota| + 2$, and
$\gamma = c_2 \gamma' / (c_1 c_3)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2511_06379

/-! ### Practical Exponential Stability (`thm:practical-exponential-stability-ms`) -/

section PracticalStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

private lemma memLp_two_distGDFlow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ} (ha_cont : ∀ e, Continuous (a e))
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) {N : CommEdge ι → ℝ≥0 → Ω → ℕ}
    {lam : CommEdge ι → ℝ≥0} (hN : IsFilteredIndepPoisson ℱ P N lam) (t₀ : ℝ≥0)
    (s₀ : DistGDState ι d) (t : ℝ≥0) :
    MemLp (fun ω ↦ distGDFlow Q q a N t₀ s₀ t ω) 2 P := by
  obtain ⟨Ld, hLd⟩ := lipschitz_distGDDrift Q q ha_bound
  obtain ⟨Bd, hBd⟩ := norm_distGDDrift_zero_le Q q a
  obtain ⟨Lg, hLg⟩ := lipschitz_distGDJump (ι := ι) (d := d)
  obtain ⟨Bg, hBg⟩ := norm_distGDJump_zero_le (ι := ι) (d := d)
  rw [show (fun ω ↦ distGDFlow Q q a N t₀ s₀ t ω) =
      multiPoissonJumpSDEFlow (distGDDrift Q q a) (fun e ↦ distGDJump e) N t₀ s₀ t from
    funext fun ω ↦ distGDFlow_def Q q a N t₀ s₀ t ω]
  exact memLp_two_multiPoissonJumpSDEFlow (continuous_distGDDrift Q q ha_cont)
    hLd hBd continuous_distGDJump hLg hBg hN t₀ s₀ t

private lemma dotProduct_blockMatrix_ge_of_rateThreshold [Nonempty (AgentCoord ι d)]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef)
    (a : CommEdge ι → ℝ → ℝ) (aBound : CommEdge ι → ℝ) (t : ℝ)
    (ha : ∀ e, |a e t| ≤ aBound e) (lam : CommEdge ι → ℝ≥0) {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hβ₀ : 0 < β) (hβ : β < 2 * hQ.isHermitian.minEigenvalue)
    (hlam : ∀ e, rateThresholdOfWeights Q hQ aBound ρ β ≤ (lam e : ℝ)) (s : DistGDState ι d) :
    β * ‖s‖ ^ 2 ≤ s.ofLp ⬝ᵥ (blockMatrix ((2 : ℝ) • Q) (M21Matrix Q a t)ᵀ
      (RMatrix Q (fun _ ↦ ρ) a t) (fun c ↦ (lam c.1 : ℝ))) *ᵥ s.ofLp := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have h2Q : ((2 : ℝ) • Q).PosDef := hQ.smul zero_lt_two
  have h2Q_min : h2Q.isHermitian.minEigenvalue = 2 * hQ.isHermitian.minEigenvalue :=
    minEigenvalue_two_smul hQ.isHermitian h2Q.isHermitian
  have hv : ‖(M21VarMatrix (d := d) a t)ᵀ‖ ≤
      Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) * uniformABound aBound := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact norm_M21VarMatrix_le a t (uniformABound_nonneg aBound)
      fun e ↦ abs_le_uniformABound (ha e)
  have hpsd := posSemidef_blockMatrix_sub_smul_one_of_add_l2OpNorm_bound h2Q
    (M21ConstMatrix Q)ᵀ (M21VarMatrix a t)ᵀ
    (isHermitian_RBoundMatrix (fun _ ↦ ρ) aBound hQ.isHermitian) (fun c ↦ (lam c.1 : ℝ))
    hβ₀ (h2Q_min ▸ hβ) hv fun hp c ↦ by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose, h2Q_min]
      simpa only [rateThresholdOfWeights_of_nonempty Q hQ aBound ρ β hp] using hlam c.1
  have hquad1 : 0 ≤ s.ofLp ⬝ᵥ (blockMatrix ((2 : ℝ) • Q)
      ((M21ConstMatrix Q)ᵀ + (M21VarMatrix a t)ᵀ) (RBoundMatrix Q (fun _ ↦ ρ) aBound)
      (fun c ↦ (lam c.1 : ℝ)) - β • (1 : Matrix _ _ ℝ)) *ᵥ s.ofLp := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg s.ofLp
  have hblk2 : 0 ≤ s.ofLp ⬝ᵥ (Matrix.fromBlocks (0 : Matrix _ _ ℝ) 0 0
      (RMatrix Q (fun _ ↦ ρ) a t - RBoundMatrix Q (fun _ ↦ ρ) aBound)) *ᵥ s.ofLp := by
    rw [← Sum.elim_comp_inl_inr s.ofLp, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inr, Matrix.zero_mulVec, dotProduct_zero, add_zero, zero_add]
    have hdiff := posSemidef_RMatrix_sub_RBoundMatrix Q (fun _ ↦ hρ) a aBound t ha
    simpa only [star_trivial] using hdiff.dotProduct_mulVec_nonneg (s.ofLp ∘ Sum.inr)
  have hsplit : blockMatrix ((2 : ℝ) • Q) (M21Matrix Q a t)ᵀ (RMatrix Q (fun _ ↦ ρ) a t)
        (fun c ↦ (lam c.1 : ℝ)) =
      blockMatrix ((2 : ℝ) • Q) ((M21ConstMatrix Q)ᵀ + (M21VarMatrix a t)ᵀ)
        (RBoundMatrix Q (fun _ ↦ ρ) aBound) (fun c ↦ (lam c.1 : ℝ)) +
      Matrix.fromBlocks 0 0 0
        (RMatrix Q (fun _ ↦ ρ) a t - RBoundMatrix Q (fun _ ↦ ρ) aBound) := by
    rw [blockMatrix_def, blockMatrix_def, M21Matrix_def, Matrix.transpose_add]
    ext (i | c₁) (j | c₂) <;> simp; ring
  have hnorm_eq : s.ofLp ⬝ᵥ s.ofLp = ‖s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hsplit, Matrix.add_mulVec, dotProduct_add]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hnorm_eq] at hquad1
  linarith

private lemma isGPUESMSWith_distGDFlow_of_rateBound_gen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Nonempty (AgentCoord ι d)] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ} (ha_cont : ∀ e, Continuous (a e))
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) {ρ₀ β γ' : ℝ} (hρ₀ : 0 ≤ ρ₀) (hβ₀ : 0 < β)
    (hβ : β < 2 * hQ.isHermitian.minEigenvalue) (hγ' : 0 ≤ γ')
    {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N lam)
    (hlam : ∀ e, rateThresholdOfWeights Q hQ aBound ρ₀ β ≤ (lam e : ℝ))
    (hgen_le : ∀ t s, multiPoissonJumpGenerator (lyapunovDrift Q q a)
      (fun e ↦ lyapunovJump e) lam (fun s ↦ ‖s‖ ^ 2) t s ≤
        -(s.ofLp ⬝ᵥ (blockMatrix ((2 : ℝ) • Q) (M21Matrix Q a t)ᵀ
          (RMatrix Q (fun _ ↦ ρ₀) a t) (fun c ↦ (lam c.1 : ℝ))) *ᵥ s.ofLp) + γ') :
    IsGPUESMSWith P (distGDFlow Q q a N) (distGDEquilibrium Q q)
      ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β ((2 * (Fintype.card ι : ℝ) + 2) * (γ' / β)) := by
  obtain ⟨Ll, hLl⟩ := lipschitz_lyapunovDrift Q q ha_bound
  obtain ⟨Bl, hBl⟩ := norm_lyapunovDrift_zero_le Q q ha_bound
  obtain ⟨Lg, hLg⟩ := lipschitz_lyapunovJump (ι := ι) (d := d)
  obtain ⟨Bg, hBg⟩ := norm_lyapunovJump_zero_le (ι := ι) (d := d)
  have hlyap : IsGPUESMSWith P (lyapunovErrorFlow Q q a N) 0 1 β (γ' / β) := by
    rw [show lyapunovErrorFlow Q q a N = multiPoissonJumpSDEFlow (lyapunovDrift Q q a)
        (fun e ↦ lyapunovJump e) N from funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
          funext fun _ ↦ lyapunovErrorFlow_def _ _ _ _ _ _ _ _]
    refine isGPUESMS_multi_of_lyapunov_unit (continuous_lyapunovDrift Q q ha_cont) hLl hBl
      continuous_lyapunovJump hLg hBg hN 0 (fun s ↦ ‖s‖ ^ 2)
      contDiff_norm_sq_distGDState norm_fderiv_norm_sq_distGDState_le hβ₀
      hγ' (fun _ ↦ by simp) (fun _ ↦ by simp) fun t s _ ↦ ?_
    rw [sub_zero]
    linarith [hgen_le t s, dotProduct_blockMatrix_ge_of_rateThreshold hQ a aBound t
      (fun e ↦ ha_bound e t) lam hρ₀ hβ₀ hβ hlam s]
  let α₀ : ℝ := 2 * (Fintype.card ι : ℝ) + 2
  have hα₀ : 0 < α₀ := by dsimp [α₀]; positivity
  refine (isGPUESMSWith_iff _ _ _ _ _ _).mpr
    ⟨sq_pos_of_pos hα₀, hβ₀, mul_nonneg hα₀.le (div_nonneg hγ' hβ₀.le),
      fun t₀ s₀ t ht₀t ↦ ?_⟩
  let y₀ : DistGDState ι d := errorToLyapunovEquiv (s₀ - distGDEquilibrium Q q)
  have hlyap_bd := hlyap.integral_sq_norm_le ht₀t y₀
  rw [sub_zero, one_mul] at hlyap_bd
  have hint_lyap := hlyap.integrable_sq_norm ht₀t y₀
  have hinit := norm_sq_lyapunov_init_le Q q s₀
  have hmem := memLp_two_distGDFlow Q q ha_cont ha_bound hN t₀ s₀ t
  have hint : Integrable (fun ω ↦
      ‖distGDFlow Q q a N t₀ s₀ t ω - distGDEquilibrium Q q‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hmem.aestronglyMeasurable.sub
      aestronglyMeasurable_const)).mp (hmem.sub (memLp_const _))
  refine ⟨hmem.aestronglyMeasurable, hint, ?_⟩
  calc (∫ ω, ‖distGDFlow Q q a N t₀ s₀ t ω - distGDEquilibrium Q q‖ ^ 2 ∂P)
      ≤ α₀ * ∫ ω, ‖lyapunovErrorFlow Q q a N t₀ y₀ t ω - 0‖ ^ 2 ∂P := by
        rw [← integral_const_mul]
        exact integral_mono hint (hint_lyap.const_mul α₀) fun ω ↦ by
          simpa only [sub_zero] using
            norm_sq_distGDFlow_sub_equilibrium_le hQ q ha_cont ha_bound N t₀ s₀ t ω
    _ ≤ α₀ * (‖y₀‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ' / β) :=
        mul_le_mul_of_nonneg_left hlyap_bd hα₀.le
    _ ≤ α₀ * (α₀ * ‖s₀ - distGDEquilibrium Q q‖ ^ 2 *
          Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ' / β) := by gcongr
    _ = α₀ ^ 2 * ‖s₀ - distGDEquilibrium Q q‖ ^ 2 *
          Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + α₀ * (γ' / β) := by ring

/-- Core Lyapunov-rate stability theorem (`thm:practical-exponential-stability-ms`): if every
communication rate $\lambda_e$ satisfies `rateThresholdOfWeights ... (uniformRho Q q β γ) β ≤
λ_e` for $\beta \in (0, 2\lambda_{\min}(Q))$ and $\gamma > 0$, then `distGDFlow Q q a N` is
globally practically uniformly exponentially stable in mean square around `distGDEquilibrium Q q`
with overshoot $\alpha = (2|\iota| + 2)^2$, decay rate $\beta$, and ultimate bound $\gamma$. -/
theorem isGPUESMSWith_distGDFlow_of_rateBound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Nonempty (AgentCoord ι d)] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ} (ha_cont : ∀ e, Continuous (a e))
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) {β γ : ℝ} (hβ₀ : 0 < β)
    (hβ : β < 2 * hQ.isHermitian.minEigenvalue) (hγ : 0 < γ)
    {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N lam)
    (hlam : ∀ e, rateThresholdOfWeights Q hQ aBound (uniformRho Q q β γ) β ≤ (lam e : ℝ)) :
    IsGPUESMSWith P (distGDFlow Q q a N) (distGDEquilibrium Q q)
      ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β γ := by
  let ρ₀ := uniformRho Q q β γ
  have hρ₀ : 0 < ρ₀ := uniformRho_pos Q q hβ₀ hγ
  exact (isGPUESMSWith_distGDFlow_of_rateBound_gen hQ q ha_cont ha_bound hρ₀.le hβ₀ hβ
    (gammaPrime_nonneg Q q fun _ ↦ hρ₀.le) hN hlam fun t s ↦
      multiPoissonJumpGenerator_lyapunov_norm_sq_le hQ.isHermitian q a lam
        (fun _ ↦ hρ₀) t s).mono le_rfl hβ₀ le_rfl (le_gamma_of_uniformRho Q q hβ₀ hγ)

/-- Explicit Part `(a)` of `thm:practical-exponential-stability-ms`: when every communication rate
satisfies `stabilizingRateBound Q q hQ aBound γ ≤ lam e`, `distGDFlow Q q a N` is globally
practically uniformly exponentially stable in mean square with decay rate $\lambda_{\min}(Q)$
and ultimate bound $\gamma$. -/
theorem practical_exponential_stability_ms_part_a {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Nonempty (AgentCoord ι d)] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ} (ha_cont : ∀ e, Continuous (a e))
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) {γ : ℝ} (hγ : 0 < γ)
    {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N lam)
    (hlam : ∀ e, stabilizingRateBound Q q hQ aBound γ ≤ (lam e : ℝ)) :
    IsGPUESMSWith P (distGDFlow Q q a N) (distGDEquilibrium Q q)
      ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) hQ.isHermitian.minEigenvalue γ :=
  isGPUESMSWith_distGDFlow_of_rateBound hQ q ha_cont ha_bound hQ.minEigenvalue_pos
    (by linarith [hQ.minEigenvalue_pos]) hγ hN fun e ↦
      (le_max_right 0 _).trans ((stabilizingRateBound_def Q q hQ aBound γ).symm ▸ hlam e)

/-- Explicit Part `(b)` of `thm:practical-exponential-stability-ms`: for any $\beta \in (0,
2\lambda_{\min}(Q))$ and $\gamma > 0$, when every communication rate satisfies
`desiredRateBound Q q hQ aBound β γ ≤ lam e`, `distGDFlow Q q a N` achieves decay rate $\beta$
and ultimate bound $\gamma$. -/
theorem practical_exponential_stability_ms_part_b {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Nonempty (AgentCoord ι d)] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ} (ha_cont : ∀ e, Continuous (a e))
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) {β γ : ℝ} (hβ₀ : 0 < β)
    (hβ : β < 2 * hQ.isHermitian.minEigenvalue) (hγ : 0 < γ)
    {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N lam)
    (hlam : ∀ e, desiredRateBound Q q hQ aBound β γ ≤ (lam e : ℝ)) :
    IsGPUESMSWith P (distGDFlow Q q a N) (distGDEquilibrium Q q)
      ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β γ :=
  isGPUESMSWith_distGDFlow_of_rateBound hQ q ha_cont ha_bound hβ₀ hβ hγ hN
    fun e ↦ (rateThresholdOfWeights_le_desiredRateBound Q q hQ aBound β γ).trans (hlam e)

/-- **Theorem (`thm:practical-exponential-stability-ms`)**: For every $\gamma > 0$ there exists
a nonnegative stabilizing rate $\lambda_{\mathrm{s}} \ge 0$ (uniform across probability spaces,
coefficient families bounded by `aBound`, and Poisson drivers) giving both `(a)` stability with
ultimate bound $\gamma$ for $\lambda_e > \lambda_{\mathrm{s}}$ and `(b)` prescribed decay rate
$\beta \in (0, 2\lambda_{\min}(Q))$ for $\lambda_e > \lambda_{\mathrm{d}} \ge
\lambda_{\mathrm{s}}$. -/
theorem practical_exponential_stability_ms [Nonempty (AgentCoord ι d)]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef) (q : AgentCoord ι d → ℝ)
    (aBound : CommEdge ι → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ lamS : ℝ, 0 ≤ lamS ∧
      (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {a : CommEdge ι → ℝ → ℝ}
        (_ha_cont : ∀ e, Continuous (a e)) (_ha_bound : ∀ e t, |a e t| ≤ aBound e)
        {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
        (_hN : IsFilteredIndepPoisson ℱ P N lam) (_hlam : ∀ e, lamS < (lam e : ℝ)),
        ∃ β > 0, IsGPUESMSWith P (distGDFlow Q q a N)
          (distGDEquilibrium Q q) ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β γ) ∧
      (∀ {β : ℝ}, 0 < β → β < 2 * hQ.isHermitian.minEigenvalue →
        ∃ lamD : ℝ, lamS ≤ lamD ∧
          ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
            [IsProbabilityMeasure P] {a : CommEdge ι → ℝ → ℝ}
            (_ha_cont : ∀ e, Continuous (a e)) (_ha_bound : ∀ e t, |a e t| ≤ aBound e)
            {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
            (_hN : IsFilteredIndepPoisson ℱ P N lam) (_hlam : ∀ e, lamD < (lam e : ℝ)),
            IsGPUESMSWith P (distGDFlow Q q a N)
              (distGDEquilibrium Q q) ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β γ) := by
  refine ⟨stabilizingRateBound Q q hQ aBound γ, stabilizingRateBound_nonneg Q q hQ aBound γ,
    ?_, ?_⟩
  · intro Ω mΩ ℱ P _ a ha_cont ha_bound N lam hN hlam
    exact ⟨hQ.isHermitian.minEigenvalue, hQ.minEigenvalue_pos,
      practical_exponential_stability_ms_part_a hQ q ha_cont ha_bound hγ hN fun e ↦ (hlam e).le⟩
  · intro β hβ₀ hβ
    refine ⟨desiredRateBound Q q hQ aBound β γ,
      stabilizingRateBound_le_desiredRateBound Q q hQ aBound β γ, ?_⟩
    intro Ω mΩ ℱ P _ a ha_cont ha_bound N lam hN hlam
    exact practical_exponential_stability_ms_part_b hQ q ha_cont ha_bound hβ₀ hβ hγ hN
      fun e ↦ (hlam e).le

private lemma distGDDrift_clampCoeffs_eq (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (q : AgentCoord ι d → ℝ) (t_init : ℝ≥0) (a : CommEdge ι → ℝ → ℝ) {t : ℝ}
    (ht : (t_init : ℝ) ≤ t) (s : DistGDState ι d) :
    distGDDrift Q q (clampCoeffs t_init a) t s = distGDDrift Q q a t s :=
  distGDState_ext (fun _ ↦ by simp) (fun _ ↦ by simp [max_eq_left ht])

private lemma timeDepODEFlow_distGDDrift_clampCoeffs_eq
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ} (ha_cont : ∀ e, Continuous (a e))
    (ha_bound : ∀ e t, |a e t| ≤ aBound e) (t_init : ℝ≥0) {τ₁ τ₂ : ℝ}
    (htinit : (t_init : ℝ) ≤ τ₁) (hτ : τ₁ ≤ τ₂) (s₁ : DistGDState ι d) :
    timeDepODEFlow (distGDDrift Q q (clampCoeffs t_init a)) τ₁ s₁ τ₂ =
      timeDepODEFlow (distGDDrift Q q a) τ₁ s₁ τ₂ := by
  obtain ⟨L, hL⟩ := lipschitz_distGDDrift Q q ha_bound
  obtain ⟨B, hB⟩ := norm_distGDDrift_zero_le Q q a
  have ha_cont' := continuous_clampCoeffs (t_init := t_init) fun e ↦ (ha_cont e).continuousOn
  have ha_bound' := abs_clampCoeffs_le (t_init := t_init) fun e t _ ↦ ha_bound e t
  obtain ⟨L', hL'⟩ := lipschitz_distGDDrift Q q ha_bound'
  obtain ⟨B', hB'⟩ := norm_distGDDrift_zero_le Q q (clampCoeffs t_init a)
  have hd (u : ℝ) := hasDerivAt_timeDepODEFlow (continuous_distGDDrift Q q ha_cont) hL hB τ₁ s₁ u
  have hd' (u : ℝ) :=
    hasDerivAt_timeDepODEFlow (continuous_distGDDrift Q q ha_cont') hL' hB' τ₁ s₁ u
  exact ODE_solution_unique (fun u ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm] using hL u x y)
    (fun u _ ↦ (hd' u).continuousAt.continuousWithinAt)
    (fun u hu ↦ by
      rw [← distGDDrift_clampCoeffs_eq Q q t_init a (htinit.trans hu.1)]
      exact (hd' u).hasDerivWithinAt)
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd u).hasDerivWithinAt) (by rw [timeDepODEFlow_self, timeDepODEFlow_self])
    ⟨hτ, le_rfl⟩

private lemma eq_of_natRec_eq {α : Type*} {x₀ : α} {f₁ f₂ : ℕ → α → α} {n : ℕ}
    {g₁ g₂ : α → α} (hf : ∀ j x, f₁ j x = f₂ j x) (hg : ∀ x, g₁ x = g₂ x) :
    g₁ (Nat.rec (motive := fun _ ↦ α) x₀ f₁ n) =
      g₂ (Nat.rec (motive := fun _ ↦ α) x₀ f₂ n) := by
  have hrec : Nat.rec (motive := fun _ ↦ α) x₀ f₁ n =
      Nat.rec (motive := fun _ ↦ α) x₀ f₂ n := by
    induction n with
    | zero => rfl
    | succ k ih => exact (congrArg (f₁ k) ih).trans (hf k _)
  rw [hrec, hg]

/-- Congruence lemma for clamped channel drift coefficients: when `a` is globally continuous and
bounded, `distGDFlow` under `clampCoeffs t_init a` agrees pathwise with `distGDFlow` under `a` for
all `t_init ≤ t₀ ≤ t`. -/
theorem distGDFlow_clampCoeffs_eq {Ω : Type*} (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ)
    (q : AgentCoord ι d → ℝ) {a : CommEdge ι → ℝ → ℝ} {aBound : CommEdge ι → ℝ}
    (ha_cont : ∀ e, Continuous (a e)) (ha_bound : ∀ e t, |a e t| ≤ aBound e)
    (t_init : ℝ≥0) (N : CommEdge ι → ℝ≥0 → Ω → ℕ) {t₀ t : ℝ≥0} (htinit : t_init ≤ t₀)
    (ht₀t : t₀ ≤ t) (s₀ : DistGDState ι d) (ω : Ω) :
    distGDFlow Q q (clampCoeffs t_init a) N t₀ s₀ t ω = distGDFlow Q q a N t₀ s₀ t ω := by
  rw [distGDFlow_def, distGDFlow_def, multiPoissonJumpSDEFlow_def, multiPoissonJumpSDEFlow_def]
  split_ifs
  dsimp only
  refine eq_of_natRec_eq
    (g₁ := fun xm ↦ timeDepODEFlow (distGDDrift Q q (clampCoeffs t_init a)) _ xm (t : ℝ))
    (g₂ := fun xm ↦ timeDepODEFlow (distGDDrift Q q a) _ xm (t : ℝ))
    (fun j xj ↦ ?_) (fun xm ↦ ?_)
  · rw [timeDepODEFlow_distGDDrift_clampCoeffs_eq Q q ha_cont ha_bound t_init]
    · exact NNReal.coe_le_coe.mpr (htinit.trans (jumpTimeSeq_mem_Icc _ ht₀t j).1)
    · exact NNReal.coe_le_coe.mpr (monotone_jumpTimeSeq _ t₀ t (Nat.le_succ j))
  · exact timeDepODEFlow_distGDDrift_clampCoeffs_eq Q q ha_cont ha_bound t_init
      (NNReal.coe_le_coe.mpr (htinit.trans (jumpTimeSeq_mem_Icc _ ht₀t _).1))
      (NNReal.coe_le_coe.mpr (jumpTimeSeq_mem_Icc _ ht₀t _).2) xm

/-- Clamped `[t_init, ∞)` version of `practical_exponential_stability_ms`, assuming only
continuity and uniform boundedness of `a e` on `Set.Ici (t_init : ℝ)` (`thm.pes-ms.tex:9`). -/
theorem practical_exponential_stability_ms_from_init [Nonempty (AgentCoord ι d)]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef) (q : AgentCoord ι d → ℝ)
    (aBound : CommEdge ι → ℝ) (t_init : ℝ≥0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ lamS : ℝ, 0 ≤ lamS ∧
      (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {a : CommEdge ι → ℝ → ℝ}
        (_ha_cont : ∀ e, ContinuousOn (a e) (Set.Ici (t_init : ℝ)))
        (_ha_bound : ∀ e t, (t_init : ℝ) ≤ t → |a e t| ≤ aBound e)
        {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
        (_hN : IsFilteredIndepPoisson ℱ P N lam) (_hlam : ∀ e, lamS < (lam e : ℝ)),
        ∃ β > 0, IsGPUESMSWith P (distGDFlow Q q (clampCoeffs t_init a) N)
          (distGDEquilibrium Q q) ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β γ) ∧
      (∀ {β : ℝ}, 0 < β → β < 2 * hQ.isHermitian.minEigenvalue →
        ∃ lamD : ℝ, lamS ≤ lamD ∧
          ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
            [IsProbabilityMeasure P] {a : CommEdge ι → ℝ → ℝ}
            (_ha_cont : ∀ e, ContinuousOn (a e) (Set.Ici (t_init : ℝ)))
            (_ha_bound : ∀ e t, (t_init : ℝ) ≤ t → |a e t| ≤ aBound e)
            {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
            (_hN : IsFilteredIndepPoisson ℱ P N lam) (_hlam : ∀ e, lamD < (lam e : ℝ)),
            IsGPUESMSWith P (distGDFlow Q q (clampCoeffs t_init a) N)
              (distGDEquilibrium Q q) ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β γ) := by
  obtain ⟨lamS, hlamS0, ha, hb⟩ := practical_exponential_stability_ms hQ q aBound hγ
  refine ⟨lamS, hlamS0, ?_, ?_⟩
  · intro Ω mΩ ℱ P _ a ha_cont ha_bound N lam hN hlam
    exact ha (continuous_clampCoeffs ha_cont) (abs_clampCoeffs_le ha_bound) hN hlam
  · intro β hβ₀ hβ
    obtain ⟨lamD, hlamD, hb'⟩ := hb hβ₀ hβ
    refine ⟨lamD, hlamD, ?_⟩
    intro Ω mΩ ℱ P _ a ha_cont ha_bound N lam hN hlam
    exact hb' (continuous_clampCoeffs ha_cont) (abs_clampCoeffs_le ha_bound) hN hlam

/-- First-moment practical exponential stability bound (`03-main-results.tex:199`) deduced via
Jensen's inequality and $\sqrt{u + v} \le \sqrt{u} + \sqrt{v}$, with repaired overshoot factor
$\sqrt{\alpha} = 2|\iota| + 2$. -/
theorem first_moment_practical_exponential_stability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (q : AgentCoord ι d → ℝ)
    {a : CommEdge ι → ℝ → ℝ} {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {β γ : ℝ}
    (h : IsGPUESMSWith P (distGDFlow Q q a N) (distGDEquilibrium Q q)
      ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β γ)
    {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (s₀ : DistGDState ι d) :
    ∫ ω, ‖distGDFlow Q q a N t₀ s₀ t ω - distGDEquilibrium Q q‖ ∂P ≤
      (2 * (Fintype.card ι : ℝ) + 2) * ‖s₀ - distGDEquilibrium Q q‖ *
        Real.exp (-(β / 2) * ((t : ℝ) - (t₀ : ℝ))) + Real.sqrt γ := by
  have hj := h.integral_norm_sub_le ht₀t s₀
  rwa [Real.sqrt_sq (by positivity)] at hj

end PracticalStability

/-! ### Zero-Drift Mean-Square Exponential Stability (`cor:mean-square-exponential-stability`) -/

section ZeroDrift

private lemma M21VarMatrix_zero_drift {ι : Type*} [DecidableEq ι] {d : ι → ℕ} (t : ℝ) :
    M21VarMatrix (d := d) (fun _ _ ↦ 0) t = 0 := by
  ext c p; rw [M21VarMatrix_apply, Matrix.zero_apply]; split_ifs <;> rfl

private lemma RMatrix_zero_drift {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ) (t : ℝ) :
    RMatrix Q ρ (fun _ _ ↦ 0) t = ROffMatrix Q := by
  rw [RMatrix_def]
  convert zero_add (ROffMatrix Q)
  ext c₁ c₂; simp [Matrix.diagonal_apply]

private lemma RBoundMatrix_zero {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (ρ : ι → ℝ) :
    RBoundMatrix Q ρ (fun _ ↦ 0) = ROffMatrix Q := by
  rw [RBoundMatrix_def]; exact RMatrix_zero_drift Q ρ 0

private lemma lyapunovDrift_zero_drift {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ) (q : AgentCoord ι d → ℝ) :
    lyapunovDrift Q q (fun _ _ ↦ 0) = lyapunovDrift Q 0 (fun _ _ ↦ 0) := by
  ext t s (⟨i, k⟩ | ⟨e, k⟩) <;> simp [← primalPart_apply, ← copyPart_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- Zero-drift generator bound: when $a \equiv 0$, $W_7 \equiv 0$ so the remainder term $\gamma'$
vanishes identically for arbitrary linear objective vectors $q$ (without assuming $y^* = 0$). -/
theorem multiPoissonJumpGenerator_lyapunov_norm_sq_zero_drift_le
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.IsHermitian)
    (q : AgentCoord ι d → ℝ) (lam : CommEdge ι → ℝ≥0) (t : ℝ) (s : DistGDState ι d) :
    multiPoissonJumpGenerator (lyapunovDrift Q q (fun _ _ ↦ 0))
        (fun e ↦ lyapunovJump e) lam (fun s ↦ ‖s‖ ^ 2) t s ≤
      -(s.ofLp ⬝ᵥ (blockMatrix ((2 : ℝ) • Q) (M21ConstMatrix Q)ᵀ (ROffMatrix Q)
        (fun c ↦ (lam c.1 : ℝ))) *ᵥ s.ofLp) := by
  have hle := multiPoissonJumpGenerator_lyapunov_norm_sq_le hQ 0 (fun _ _ ↦ 0) lam
    (fun _ ↦ one_pos) t s
  have hgamma0 : gammaPrime Q 0 (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [gammaPrime_const_eq, quadraticMinimizer_def, Matrix.mulVec_zero, neg_zero]; simp
  rwa [← lyapunovDrift_zero_drift Q q, M21Matrix_def, M21VarMatrix_zero_drift, add_zero,
    RMatrix_zero_drift, hgamma0, add_zero] at hle

private lemma isGPUESMSWith_distGDFlow_zero_drift_of_rateBound {Ω : Type*}
    {mΩ : MeasurableSpace Ω} [Nonempty (AgentCoord ι d)] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef)
    (q : AgentCoord ι d → ℝ) {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
    {β : ℝ} (hβ₀ : 0 < β) (hβ : β < 2 * hQ.isHermitian.minEigenvalue)
    (hN : IsFilteredIndepPoisson ℱ P N lam)
    (hlam : ∀ e, rateThresholdOfWeights Q hQ (fun _ ↦ 0) 1 β ≤ (lam e : ℝ)) :
    IsGPUESMSWith P (distGDFlow Q q (fun _ _ ↦ 0) N) (distGDEquilibrium Q q)
      ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β 0 := by
  simpa only [zero_div, mul_zero] using isGPUESMSWith_distGDFlow_of_rateBound_gen hQ q
    (fun _ ↦ continuous_const) (fun _ _ ↦ by simp : ∀ (_ : CommEdge ι) (_ : ℝ), |(0 : ℝ)| ≤ 0)
    zero_le_one hβ₀ hβ le_rfl hN hlam fun t s ↦ by
      rw [M21Matrix_def, M21VarMatrix_zero_drift, add_zero, RMatrix_zero_drift, add_zero]
      exact multiPoissonJumpGenerator_lyapunov_norm_sq_zero_drift_le hQ.isHermitian q lam t s

/-- **Corollary (`cor:mean-square-exponential-stability`)**: When all communication channel drift
rates vanish ($a_{(j, i)} \equiv 0$), the practical stability offset disappears ($\gamma = 0$) in
both parts `(a)` and `(b)` of `thm:practical-exponential-stability-ms`, giving pure mean-square
exponential stability around `distGDEquilibrium Q q`. -/
theorem mean_square_exponential_stability_zero_drift [Nonempty (AgentCoord ι d)]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (hQ : Q.PosDef) (q : AgentCoord ι d → ℝ) :
    ∃ lamS : ℝ, 0 ≤ lamS ∧
      (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
        (_hN : IsFilteredIndepPoisson ℱ P N lam) (_hlam : ∀ e, lamS < (lam e : ℝ)),
        ∃ β > 0, IsGPUESMSWith P (distGDFlow Q q (fun _ _ ↦ 0) N)
          (distGDEquilibrium Q q) ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β 0) ∧
      (∀ {β : ℝ}, 0 < β → β < 2 * hQ.isHermitian.minEigenvalue →
        ∃ lamD : ℝ, lamS ≤ lamD ∧
          ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
            [IsProbabilityMeasure P] {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {lam : CommEdge ι → ℝ≥0}
            (_hN : IsFilteredIndepPoisson ℱ P N lam) (_hlam : ∀ e, lamD < (lam e : ℝ)),
            IsGPUESMSWith P (distGDFlow Q q (fun _ _ ↦ 0) N)
              (distGDEquilibrium Q q) ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β 0) := by
  have hrate_indep (ρ β : ℝ) : rateThresholdOfWeights Q hQ (fun _ ↦ 0) ρ β =
      rateThresholdOfWeights Q hQ (fun _ ↦ 0) 1 β := by
    by_cases hp : Nonempty (CopyCoord ι d)
    · rw [rateThresholdOfWeights_of_nonempty _ _ _ _ _ hp,
        rateThresholdOfWeights_of_nonempty _ _ _ _ _ hp, Matrix.IsHermitian.minEigenvalue_congr
          ((RBoundMatrix_zero Q (fun _ ↦ ρ)).trans (RBoundMatrix_zero Q (fun _ ↦ 1)).symm)]
    · rw [rateThresholdOfWeights_of_isEmpty _ _ _ _ _ hp,
        rateThresholdOfWeights_of_isEmpty _ _ _ _ _ hp]
  refine ⟨stabilizingRateBound Q q hQ (fun _ ↦ 0) 1,
    stabilizingRateBound_nonneg Q q hQ (fun _ ↦ 0) 1, ?_, ?_⟩
  · intro Ω mΩ ℱ P _ N lam hN hlam
    refine ⟨hQ.isHermitian.minEigenvalue, hQ.minEigenvalue_pos,
      isGPUESMSWith_distGDFlow_zero_drift_of_rateBound hQ q hQ.minEigenvalue_pos
        (by linarith [hQ.minEigenvalue_pos]) hN fun e ↦ ?_⟩
    rw [← hrate_indep (uniformRho Q q hQ.isHermitian.minEigenvalue 1)
      hQ.isHermitian.minEigenvalue]
    exact (le_max_right 0 _).trans
      ((stabilizingRateBound_def Q q hQ (fun _ ↦ 0) 1).symm ▸ (hlam e).le)
  · intro β hβ₀ hβ
    refine ⟨desiredRateBound Q q hQ (fun _ ↦ 0) β 1,
      stabilizingRateBound_le_desiredRateBound Q q hQ (fun _ ↦ 0) β 1, ?_⟩
    intro Ω mΩ ℱ P _ N lam hN hlam
    refine isGPUESMSWith_distGDFlow_zero_drift_of_rateBound hQ q hβ₀ hβ hN fun e ↦ ?_
    rw [← hrate_indep (uniformRho Q q β 1) β]
    exact (rateThresholdOfWeights_le_desiredRateBound Q q hQ (fun _ ↦ 0) β 1).trans (hlam e).le

/-- First-moment exponential stability corollary under zero channel drift ($a \equiv 0$,
$\gamma = 0$), simplifying the residual offset $\sqrt{0} = 0$. -/
theorem first_moment_exponential_stability_zero_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Matrix (AgentCoord ι d) (AgentCoord ι d) ℝ} (q : AgentCoord ι d → ℝ)
    {N : CommEdge ι → ℝ≥0 → Ω → ℕ} {β : ℝ}
    (h : IsGPUESMSWith P (distGDFlow Q q (fun _ _ ↦ 0) N)
      (distGDEquilibrium Q q) ((2 * (Fintype.card ι : ℝ) + 2) ^ 2) β 0)
    {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (s₀ : DistGDState ι d) :
    ∫ ω, ‖distGDFlow Q q (fun _ _ ↦ 0) N t₀ s₀ t ω - distGDEquilibrium Q q‖ ∂P ≤
      (2 * (Fintype.card ι : ℝ) + 2) * ‖s₀ - distGDEquilibrium Q q‖ *
        Real.exp (-(β / 2) * ((t : ℝ) - (t₀ : ℝ))) := by
  have hj := h.integral_norm_sub_le ht₀t s₀
  rw [Real.sqrt_sq (by positivity), Real.sqrt_zero, add_zero] at hj
  exact hj

end ZeroDrift

end Papers.arxiv_2511_06379
