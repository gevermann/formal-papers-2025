module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Optimal Control for Transformer
   Architectures: Enhancing Generalization, Robustness and Efficiency", arXiv:2505.13499 (v1),
   https://arxiv.org/abs/2505.13499v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Papers.arxiv_2505_13499.Defs
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier

import Mathlib.Tactic

/-!
# Multihead Self-Attention Derivation and Optimal Transport Training Formulation

This module formalizes the architectural derivations and optimal-transport / Lagrange-multiplier
training formulations for `arXiv:2505.13499v1` under standard Lean axioms:

1. **Multihead self-attention matrix-form derivation**: step-by-step algebraic equivalence between
   the token-wise inner-product formulation of multihead self-attention and the parallelizable
   matrix-vector formulation, with arbitrary layer normalization and in the unnormalized identity
   specialization.
2. **Forward-Euler regularization accumulator, single-step consistency, and optimal-transport
   formulation**: equivalence of the iterative forward-pass regularization accumulator with the
   discrete transport energy sum, single-step consistency at $T = 1$ and $M = 1$, connection of
   quadratic Wasserstein distance $W_2^2$ on vectorized hidden-state space to the dynamic
   Benamou–Brenier continuity-equation action and Lagrangian pushforward flows, and Lagrange
   multiplier / soft-penalty equivalence with the continuous-time optimal-control objective.

## Main declarations

- `Papers.arxiv_2505_13499.inner_queryVec_keyVec_eq_mulVec`,
  `Papers.arxiv_2505_13499.attentionWeight_eq_matrix_softmax`,
  `Papers.arxiv_2505_13499.thickstunMHSAUpdate_eq_matrix_mulVec`,
  `Papers.arxiv_2505_13499.thickstunMHSACol_eq_matrixMHSAColWithLN`,
  `Papers.arxiv_2505_13499.thickstunMHSACol_id_eq_selfAttentionCol`
- `Papers.arxiv_2505_13499.otDiscreteRegAux_eq_otDiscreteReg`,
  `Papers.arxiv_2505_13499.otEulerTrajectory_one_step`,
  `Papers.arxiv_2505_13499.otDiscreteSampleObjective_one_step`,
  `Papers.arxiv_2505_13499.wassersteinEDist_sq_hidden_eq_sInf_continuityEquation`,
  `Papers.arxiv_2505_13499.isContinuityEquation_flow_pushforward`,
  `Papers.arxiv_2505_13499.mul_softConstrainedSampleObjective_eq_controlSampleObjective`,
  `Papers.arxiv_2505_13499.isMinOn_softConstrained_iff_controlSampleObjective`,
  `Papers.arxiv_2505_13499.isMinOn_hardConstrained_of_isMinOn_controlSampleObjective`,
  `Papers.arxiv_2505_13499.saddlePoint_hardConstrained_iff_controlSampleObjective`,
  `Papers.arxiv_2505_13499.exact_penalty_hardConstrained_of_gt_multiplier`

## Source correspondence

- `main_arxiv_neurips2025.tex` (`arXiv:2505.13499v1`):
  - Appendix D:
    `inner_queryVec_keyVec_eq_dotProduct`, `inner_queryVec_keyVec_eq_mulVec`,
    `attentionWeight_eq_matrix_softmax`, `thickstunMHSAUpdate_eq_matrix_mulVec`,
    `thickstunMHSACol_eq_matrixMHSAColWithLN`, `thickstunMHSACol_id_eq_selfAttentionCol`.
  - Section 3 and Appendix B:
    `otDiscreteRegAux_eq_sum`, `otDiscreteRegAux_eq_otDiscreteReg`,
    `otEulerTrajectory_one_step`, `otDiscreteReg_one_step`,
    `otDiscreteSampleObjective_one_step`.
  - Appendix E:
    `edist_sq_vecMatrix_eq_ofReal_frobeniusNorm_sq`,
    `wassersteinEDist_sq_hidden_eq_sInf_continuityEquation`,
    `wassersteinEDist_sq_hidden_le_horizon_mul_action`,
    `isContinuityEquation_flow_pushforward`,
    `mul_softConstrainedSampleObjective_eq_controlSampleObjective`,
    `isMinOn_softConstrained_iff_controlSampleObjective`,
    `isMinOn_hardConstrained_of_isMinOn_controlSampleObjective`,
    `saddlePoint_hardConstrained_iff_controlSampleObjective`,
    `exact_penalty_hardConstrained_of_gt_multiplier`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_13499

open Finset Function MeasureTheory Real
open scoped ENNReal NNReal Matrix Topology

/-! ### 1. Derivation of the Multihead Self-Attention Equation -/

/-- The Euclidean inner product between query vector $Q(\mathbf{x}_j) = \mathbf{Q}\mathbf{x}_j$
and key vector $K(\mathbf{x}_{j'}) = \mathbf{K}\mathbf{x}_{j'}$ equals the reversed dot product
$(\mathbf{K}\mathbf{x}_{j'})^\top (\mathbf{Q}\mathbf{x}_j)$. -/
theorem inner_queryVec_keyVec_eq_dotProduct {d k n : ℕ} (head : AttentionHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j j' : Fin n) :
    inner ℝ (head.queryVec (tokenCol X j)) (head.keyVec (tokenCol X j')) =
      (head.key *ᵥ (tokenCol X j').ofLp) ⬝ᵥ (head.query *ᵥ (tokenCol X j).ofLp) := by
  calc
    inner ℝ (head.queryVec (tokenCol X j)) (head.keyVec (tokenCol X j'))
      = (head.query *ᵥ (tokenCol X j).ofLp) ⬝ᵥ (head.key *ᵥ (tokenCol X j').ofLp) := by
          rw [PiLp.inner_apply, dotProduct]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [mul_comm]
    _ = (head.key *ᵥ (tokenCol X j').ofLp) ⬝ᵥ (head.query *ᵥ (tokenCol X j).ofLp) :=
          dotProduct_comm _ _

/-- The Euclidean inner product $\langle Q(\mathbf{x}_j), K(\mathbf{x}_{j'}) \rangle$ equals the
$j'$-th entry of $(\mathbf{K}\mathbf{X})^\top (\mathbf{Q}\mathbf{x}_j)$. -/
theorem inner_queryVec_keyVec_eq_mulVec {d k n : ℕ} (head : AttentionHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j j' : Fin n) :
    inner ℝ (head.queryVec (tokenCol X j)) (head.keyVec (tokenCol X j')) =
      (((head.key * X)ᵀ *ᵥ (head.query *ᵥ (tokenCol X j).ofLp)) j') := by
  rw [inner_queryVec_keyVec_eq_dotProduct]
  have hcol : head.key *ᵥ (tokenCol X j').ofLp = fun r : Fin k ↦ (head.key * X) r j' := by
    ext r
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  rw [hcol]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Matrix-vector representation of the token-to-token attention weights:
$\alpha_{j,j'} = \mathrm{softmax}_{j'}\bigl(((\mathbf{K}\mathbf{X})^\top
(\mathbf{Q}\mathbf{x}_j)) / \sqrt{k}\bigr)$. -/
theorem attentionWeight_eq_matrix_softmax {d k n : ℕ} (head : AttentionHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (j j' : Fin n) :
    attentionWeight head X j j' =
      (Finset.univ : Finset (Fin n)).softmax
        (fun l : Fin n ↦
          ((((head.key * X)ᵀ *ᵥ (head.query *ᵥ (tokenCol X j).ofLp)) l) / Real.sqrt k)) j' := by
  rw [attentionWeight_def]
  congr 2
  ext l
  rw [inner_queryVec_keyVec_eq_mulVec]

private lemma head_weighted_sum_eq_mulVec {d k n : ℕ} (head : AttentionHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (α : Fin n → ℝ) :
    outputLin head.proj (∑ j' : Fin n, α j' • head.valueVec (tokenCol X j')) =
      WithLp.toLp 2 (((head.proj * head.value * X) *ᵥ α)) := by
  rw [map_sum]
  ext r
  have hlhs :
      (∑ j' : Fin n, outputLin head.proj (α j' • head.valueVec (tokenCol X j'))).ofLp r =
        ∑ j' : Fin n, α j' * (head.proj *ᵥ (head.value *ᵥ (tokenCol X j').ofLp)) r := by
    simp [map_smul, ofLp_outputLin_apply, AttentionHead.ofLp_valueVec]
  rw [hlhs]
  change ∑ j' : Fin n, α j' * (head.proj *ᵥ (head.value *ᵥ (tokenCol X j').ofLp)) r =
    ((head.proj * head.value * X) *ᵥ α) r
  calc
    ∑ j' : Fin n, α j' * (head.proj *ᵥ (head.value *ᵥ (tokenCol X j').ofLp)) r
      = ∑ j' : Fin n, ((head.proj *ᵥ (head.value *ᵥ (tokenCol X j').ofLp)) r) * α j' :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ j' : Fin n, (head.proj * head.value * X) r j' * α j' := by
          refine Finset.sum_congr rfl fun j' _ ↦ congrArg (· * α j') ?_
          rw [Matrix.mulVec_mulVec]
          simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
    _ = ((head.proj * head.value * X) *ᵥ α) r := by
          simp [Matrix.mulVec, dotProduct]

/-- Matrix-vector form of the multihead self-attention token update $\mathbf{u}_j'$. -/
theorem thickstunMHSAUpdate_eq_matrix_mulVec {d k n H : ℕ}
    (heads : Fin H → AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    thickstunMHSAUpdate heads X j =
      ∑ h : Fin H,
        WithLp.toLp 2
          (((heads h).proj * (heads h).value * X) *ᵥ
            (Finset.univ : Finset (Fin n)).softmax
              (fun j' : Fin n ↦
                ((((heads h).key * X)ᵀ *ᵥ ((heads h).query *ᵥ (tokenCol X j).ofLp)) j') /
                  Real.sqrt k)) := by
  rw [thickstunMHSAUpdate_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [head_weighted_sum_eq_mulVec]
  congr 2
  ext j'
  exact attentionWeight_eq_matrix_softmax (heads h) X j j'

/-- Equivalence between the token-wise inner-product formulation of a multihead self-attention
column with residual connection and layer normalization and its matrix-vector formulation. -/
theorem thickstunMHSACol_eq_matrixMHSAColWithLN {d k n H : ℕ}
    (layerNorm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (heads : Fin H → AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    thickstunMHSACol layerNorm heads X j = matrixMHSAColWithLN layerNorm heads X j := by
  rw [thickstunMHSACol_def, matrixMHSAColWithLN_def, thickstunMHSAUpdate_eq_matrix_mulVec]

/-- Specialization of the multihead self-attention derivation when layer normalization is omitted
(`layerNorm = id`). -/
theorem thickstunMHSACol_id_eq_selfAttentionCol {d k n H : ℕ}
    (heads : Fin H → AttentionHead d k) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    thickstunMHSACol id heads X j = selfAttentionCol heads X j := by
  rw [selfAttentionCol_def, thickstunMHSACol_eq_matrixMHSAColWithLN]

/-! ### 2. Forward-Euler Accumulator, Single-Step Consistency, and Optimal Transport -/

/-- After $k$ forward-Euler steps, the iterative regularization accumulator `otDiscreteRegAux`
equals $\Delta t \sum_{m=0}^{k-1} \|f(\mathbf{X}_m, t_m)\|_F^2$ with $\Delta t = T / M$. -/
theorem otDiscreteRegAux_eq_sum {d n : ℕ}
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    otDiscreteRegAux f T M X₀ k =
      (T / (M : ℝ)) *
        ∑ m ∈ Finset.range k,
          frobeniusNorm (f (otEulerTrajectory f T M X₀ m) ((m : ℝ) * (T / (M : ℝ)))) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [otDiscreteRegAux_succ, ih, Finset.sum_range_succ, mul_add]

/-- At terminal step $k = M$, the iterative accumulator `otDiscreteRegAux f T M X₀ M` equals the
discrete transport energy `otDiscreteReg f T M X₀`. -/
theorem otDiscreteRegAux_eq_otDiscreteReg {d n : ℕ}
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otDiscreteRegAux f T M X₀ M = otDiscreteReg f T M X₀ := by
  rw [otDiscreteReg_def, otDiscreteRegAux_eq_sum]

/-- Rewriting the discretized OT-Transformer sample objective in terms of the iterative
regularization accumulator `otDiscreteRegAux`. -/
theorem otDiscreteSampleObjective_eq_otDiscreteRegAux {d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ)
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (lam T : ℝ) (M : ℕ) (X₀ : Matrix (Fin d) (Fin n) ℝ) (y : Y) :
    otDiscreteSampleObjective G f lam T M X₀ y =
      G (otEulerTrajectory f T M X₀ M) y + (lam / 2) * otDiscreteRegAux f T M X₀ M := by
  rw [otDiscreteSampleObjective_def, otDiscreteRegAux_eq_otDiscreteReg]

/-- Single-step consistency of the forward-Euler trajectory: when $T = 1$ and $M = 1$, a single
discretization step produces $\mathbf{X}_0 + f(\mathbf{X}_0, 0)$. -/
theorem otEulerTrajectory_one_step {d n : ℕ}
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otEulerTrajectory f 1 1 X₀ 1 = X₀ + f X₀ 0 := by
  simp [otEulerTrajectory_succ]

/-- Single-step discrete transport energy: when $T = 1$ and $M = 1$, `otDiscreteReg` evaluates to
$\|f(\mathbf{X}_0, 0)\|_F^2$. -/
theorem otDiscreteReg_one_step {d n : ℕ}
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (X₀ : Matrix (Fin d) (Fin n) ℝ) :
    otDiscreteReg f 1 1 X₀ = frobeniusNorm (f X₀ 0) ^ 2 := by
  simp [otDiscreteReg_def]

/-- Single-step consistency of the discretized OT-Transformer objective at $T = 1$ and $M = 1$:
$G(\mathbf{X}_0 + f(\mathbf{X}_0, 0), \mathbf{y}) + \frac{\lambda}{2}\|f(\mathbf{X}_0, 0)\|_F^2$. -/
theorem otDiscreteSampleObjective_one_step {d n : ℕ} {Y : Type*}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ)
    (f : Matrix (Fin d) (Fin n) ℝ → ℝ → Matrix (Fin d) (Fin n) ℝ)
    (lam : ℝ) (X₀ : Matrix (Fin d) (Fin n) ℝ) (y : Y) :
    otDiscreteSampleObjective G f lam 1 1 X₀ y =
      G (X₀ + f X₀ 0) y + (lam / 2) * frobeniusNorm (f X₀ 0) ^ 2 := by
  rw [otDiscreteSampleObjective_def, otEulerTrajectory_one_step, otDiscreteReg_one_step]

/-- On vectorized hidden-state space `EuclideanSpace ℝ (Fin d × Fin n)`, the squared extended
distance `edist (vecMatrix X) (vecMatrix Y) ^ 2` equals
`ENNReal.ofReal (frobeniusNorm (X - Y) ^ 2)`. -/
theorem edist_sq_vecMatrix_eq_ofReal_frobeniusNorm_sq {d n : ℕ}
    (X Y : Matrix (Fin d) (Fin n) ℝ) :
    edist (vecMatrix X) (vecMatrix Y) ^ (2 : ℝ) =
      ENNReal.ofReal (frobeniusNorm (X - Y) ^ 2) := by
  have hsub : vecMatrix X - vecMatrix Y = vecMatrix (X - Y) := by
    ext ⟨i, j⟩
    simp [ofLp_vecMatrix_apply]
  rw [edist_dist, dist_eq_norm, hsub, norm_vecMatrix]
  have hrpow : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hrpow, ENNReal.rpow_natCast, ENNReal.ofReal_pow (frobeniusNorm_nonneg (X - Y)) 2]

/-- Dynamic Benamou–Brenier characterization of the squared $2$-Wasserstein distance $W_2^2$
between Borel probability distributions $\rho_0, \rho_1$ on vectorized hidden-state space
`EuclideanSpace ℝ (Fin d × Fin n)`. -/
theorem wassersteinEDist_sq_hidden_eq_sInf_continuityEquation {d n : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d × Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin d × Fin n))]
    (ρ₀ ρ₁ : Measure (EuclideanSpace ℝ (Fin d × Fin n)))
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ₁] :
    TauCeti.wassersteinEDist 2 ρ₀ ρ₁ ^ (2 : ℝ) =
      sInf {A | ∃ (ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d × Fin n)))
          (v : ℝ → EuclideanSpace ℝ (Fin d × Fin n) → EuclideanSpace ℝ (Fin d × Fin n)),
        TauCeti.IsContinuityEquation
          (fun t ↦ (ν t : Measure (EuclideanSpace ℝ (Fin d × Fin n)))) v 0 1 ∧
        ContinuousOn ν (Set.Icc 0 1) ∧
        (ν 0 : Measure (EuclideanSpace ℝ (Fin d × Fin n))) = ρ₀ ∧
        (ν 1 : Measure (EuclideanSpace ℝ (Fin d × Fin n))) = ρ₁ ∧
        ∫⁻ t in Set.Ioo 0 1,
          ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure (EuclideanSpace ℝ (Fin d × Fin n))) = A} := by
  simpa using TauCeti.wassersteinEDist_rpow_eq_sInf_lintegral_isContinuityEquation
    (μ₀ := ρ₀) (μ₁ := ρ₁) (p := 2) (by norm_num) (by simp)

/-- Benamou–Brenier dynamic lower bound over an arbitrary horizon $[0, T]$ ($T \ge 0$) on
vectorized hidden-state space: $W_2(\nu_0, \nu_T)^2 \le T \int_0^T \int \|v_t(x)\|^2\,d\nu_t\,dt$.
-/
theorem wassersteinEDist_sq_hidden_le_horizon_mul_action {d n : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d × Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin d × Fin n))]
    {ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d × Fin n))}
    {v : ℝ → EuclideanSpace ℝ (Fin d × Fin n) → EuclideanSpace ℝ (Fin d × Fin n)}
    {T : ℝ} (hT : 0 ≤ T)
    (hce : TauCeti.IsContinuityEquation
      (fun t ↦ (ν t : Measure (EuclideanSpace ℝ (Fin d × Fin n)))) v 0 T)
    (hν : ContinuousOn ν (Set.Icc 0 T))
    [IsProbabilityMeasure (ν 0 : Measure (EuclideanSpace ℝ (Fin d × Fin n)))] :
    TauCeti.wassersteinEDist 2 (ν 0 : Measure (EuclideanSpace ℝ (Fin d × Fin n)))
        (ν T : Measure (EuclideanSpace ℝ (Fin d × Fin n))) ^ (2 : ℝ) ≤
      ENNReal.ofReal T *
        ∫⁻ t in Set.Ioo 0 T,
          ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure (EuclideanSpace ℝ (Fin d × Fin n))) := by
  have h := hce.wassersteinEDist_rpow_le hν hT (p := 2) (by norm_num) (by simp)
  have hexp : (2 : ℝ≥0∞).toReal - 1 = 1 := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rwa [sub_zero, hexp, Real.rpow_one, h2] at h

/-- Pushforward of an initial hidden-state distribution $\rho_0$ along an ODE solution operator
$\mathcal{S}(\mathbf{x}_0, t)$ solving $\frac{d}{dt}\mathcal{S}(\mathbf{x}_0, t) =
v_t(\mathcal{S}(\mathbf{x}_0, t))$ solves the continuity equation on $(0, T)$ and identifies the
Eulerian kinetic action with the Tonelli-swapped Lagrangian sample expectation. -/
theorem isContinuityEquation_flow_pushforward {d n : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d × Fin n))]
    [BorelSpace (EuclideanSpace ℝ (Fin d × Fin n))]
    (ρ₀ : Measure (EuclideanSpace ℝ (Fin d × Fin n))) [IsFiniteMeasure ρ₀]
    {S : EuclideanSpace ℝ (Fin d × Fin n) → ℝ → EuclideanSpace ℝ (Fin d × Fin n)}
    {v : ℝ → EuclideanSpace ℝ (Fin d × Fin n) → EuclideanSpace ℝ (Fin d × Fin n)}
    {T : ℝ}
    (hS : Measurable (uncurry S)) (hv : Measurable (uncurry v))
    (hac : ∀ᵐ x₀ ∂ρ₀, AbsolutelyContinuousOnInterval (S x₀) 0 T)
    (hderiv : ∀ᵐ x₀ ∂ρ₀, ∀ᵐ t, t ∈ Set.Ioo 0 T → HasDerivAt (S x₀) (v t (S x₀ t)) t)
    (hint : ∫⁻ x₀, (∫⁻ t in Set.Ioo 0 T, ‖v t (S x₀ t)‖ₑ) ∂ρ₀ < ∞) :
    TauCeti.IsContinuityEquation (fun t ↦ ρ₀.map (S · t)) v 0 T ∧
      ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ρ₀.map (S · t)) =
        ∫⁻ x₀, (∫⁻ t in Set.Ioo 0 T, ‖v t (S x₀ t)‖ₑ ^ (2 : ℝ)) ∂ρ₀ := by
  refine ⟨TauCeti.isContinuityEquation_map ρ₀ hS hv hac hderiv hint, ?_⟩
  have hSt (t : ℝ) : Measurable (S · t) := hS.comp measurable_prodMk_right
  have hv_sq (t : ℝ) : Measurable fun x ↦ ‖v t x‖ₑ ^ (2 : ℝ) :=
    ((hv.comp measurable_prodMk_left).eNorm).pow_const (2 : ℝ)
  have hslice (t : ℝ) :
      ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ρ₀.map (S · t)) =
        ∫⁻ x₀, ‖v t (S x₀ t)‖ₑ ^ (2 : ℝ) ∂ρ₀ :=
    lintegral_map (hv_sq t) (hSt t)
  simp_rw [hslice]
  have hjoint : Measurable (uncurry fun t x₀ ↦ ‖v t (S x₀ t)‖ₑ ^ (2 : ℝ)) := by
    have hpair : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d × Fin n) ↦ (q.1, S q.2 q.1) :=
      measurable_fst.prodMk (hS.comp measurable_swap)
    exact ((hv.comp hpair).eNorm).pow_const (2 : ℝ)
  exact lintegral_lintegral_swap hjoint.aemeasurable

/-- Scaling equivalence between the soft-constrained Lagrange-multiplier penalty objective with
multiplier $\mu = 1 / \lambda$ ($\lambda \ne 0$) and the continuous-time optimal-control sample
objective on $[0, T]$. -/
theorem mul_softConstrainedSampleObjective_eq_controlSampleObjective
    {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (T : ℝ) (y : Y) (X u : ℝ → E) :
    lam * softConstrainedSampleObjective G (1 / lam) T y X u =
      controlSampleObjective G lam 0 T y X u := by
  rw [softConstrainedSampleObjective_def, controlSampleObjective_def]
  field_simp [hlam]

/-- Inverse scaling identity expressing `softConstrainedSampleObjective G (1 / lam)` as
$(1 / \lambda)$ times `controlSampleObjective G lam 0`. -/
theorem softConstrainedSampleObjective_eq_inv_mul_controlSampleObjective
    {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (T : ℝ) (y : Y) (X u : ℝ → E) :
    softConstrainedSampleObjective G (1 / lam) T y X u =
      (1 / lam) * controlSampleObjective G lam 0 T y X u := by
  rw [← mul_softConstrainedSampleObjective_eq_controlSampleObjective G hlam T y X u]
  field_simp [hlam]

/-- For $\lambda > 0$ and $\mu = 1 / \lambda$, a trajectory-control pair minimizes the
soft-constrained objective over an admissible set $S$ if and only if it minimizes the
continuous-time OT-Transformer control objective over $S$. -/
theorem isMinOn_softConstrained_iff_controlSampleObjective
    {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) {lam : ℝ} (hlam : 0 < lam) (T : ℝ) (y : Y)
    (S : Set ((ℝ → E) × (ℝ → E))) (pstar : (ℝ → E) × (ℝ → E)) :
    IsMinOn (fun p ↦ softConstrainedSampleObjective G (1 / lam) T y p.1 p.2) S pstar ↔
      IsMinOn (fun p ↦ controlSampleObjective G lam 0 T y p.1 p.2) S pstar := by
  simp only [isMinOn_iff]
  refine forall₂_congr fun p _ ↦ ?_
  rw [← mul_le_mul_iff_of_pos_left hlam,
    mul_softConstrainedSampleObjective_eq_controlSampleObjective G hlam.ne' T y pstar.1 pstar.2,
    mul_softConstrainedSampleObjective_eq_controlSampleObjective G hlam.ne' T y p.1 p.2]

/-- Any minimizer $(X^*, u^*) \in S$ of `controlSampleObjective G lam 0 T y` ($\lambda > 0$) that
satisfies the hard terminal condition $G(X^*(T), y) = 0$ also minimizes the kinetic transport
energy $\frac{1}{2}\int_0^T \|u(s)\|^2\,ds$ over the hard-constrained set
$\{(X, u) \in S \mid G(X(T), y) = 0\}$. -/
theorem isMinOn_hardConstrained_of_isMinOn_controlSampleObjective
    {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) {lam : ℝ} (hlam : 0 < lam) (T : ℝ) (y : Y)
    (S : Set ((ℝ → E) × (ℝ → E))) {pstar : (ℝ → E) × (ℝ → E)}
    (hmin : IsMinOn (fun p ↦ controlSampleObjective G lam 0 T y p.1 p.2) S pstar)
    (hzero : G (pstar.1 T) y = 0) :
    IsMinOn (fun p : (ℝ → E) × (ℝ → E) ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖p.2 s‖ ^ 2)
      {p ∈ S | G (p.1 T) y = 0} pstar := by
  have hsoft :=
    (isMinOn_softConstrained_iff_controlSampleObjective G hlam T y S pstar).mpr hmin
  intro p hp
  change (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖pstar.2 s‖ ^ 2 ≤
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖p.2 s‖ ^ 2
  have hineq : softConstrainedSampleObjective G (1 / lam) T y pstar.1 pstar.2 ≤
      softConstrainedSampleObjective G (1 / lam) T y p.1 p.2 := hsoft hp.1
  rw [softConstrainedSampleObjective_def, softConstrainedSampleObjective_def, hzero, hp.2] at hineq
  linarith

/-- Lagrangian saddle-point correspondence at $\lambda = 1 / \mu^*$ ($\mu^* > 0$): for any
feasible pair $(X^*, u^*) \in S$ satisfying the hard terminal constraint $G(X^*(T), y) = 0$,
$(X^*, u^*, \mu^*)$ is a saddle point of the soft-constrained Lagrangian $(p, \mu) \mapsto
\mu G(X(T), y) + \frac{1}{2}\int_0^T \|u(s)\|^2\,ds$ on $S \times \mathbb{R}$ if and only if
$(X^*, u^*)$ minimizes `controlSampleObjective G (1 / μstar) 0 T y` on $S$; in that case
$(X^*, u^*)$ also solves the hard-constrained kinetic-energy minimization problem on
$\{p \in S \mid G(p.1(T), y) = 0\}$. -/
theorem saddlePoint_hardConstrained_iff_controlSampleObjective
    {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) {μstar : ℝ} (hμ : 0 < μstar) (T : ℝ) (y : Y)
    (S : Set ((ℝ → E) × (ℝ → E))) {pstar : (ℝ → E) × (ℝ → E)}
    (hzero : G (pstar.1 T) y = 0) :
    ((∀ μ : ℝ, softConstrainedSampleObjective G μ T y pstar.1 pstar.2 ≤
        softConstrainedSampleObjective G μstar T y pstar.1 pstar.2) ∧
      ∀ p ∈ S, softConstrainedSampleObjective G μstar T y pstar.1 pstar.2 ≤
        softConstrainedSampleObjective G μstar T y p.1 p.2) ↔
      IsMinOn (fun p ↦ controlSampleObjective G (1 / μstar) 0 T y p.1 p.2) S pstar := by
  have hlam : 0 < 1 / μstar := one_div_pos.mpr hμ
  have hinv : 1 / (1 / μstar) = μstar := one_div_one_div μstar
  constructor
  · rintro ⟨_, hmin_μ⟩
    rw [← isMinOn_softConstrained_iff_controlSampleObjective G hlam T y S pstar, hinv]
    exact hmin_μ
  · intro hmin_ctrl
    refine ⟨fun μ ↦ ?_, ?_⟩
    · simp [softConstrainedSampleObjective_def, hzero]
    · have hsoft :=
        (isMinOn_softConstrained_iff_controlSampleObjective G hlam T y S pstar).mpr hmin_ctrl
      rwa [hinv] at hsoft

/-- Exact penalty recovery for nonnegative terminal losses: if $(X^*, u^*) \in S$ satisfies
$G(X^*(T), y) = 0$ and minimizes `softConstrainedSampleObjective G μstar T y` on $S$, then for
every strictly larger multiplier $\mu > \mu^*$ (corresponding to $0 < \lambda = 1 / \mu <
1 / \mu^*$) and nonnegative $G(\cdot, y)$, every minimizer $p \in S$ of
`controlSampleObjective G (1 / μ) 0 T y` automatically satisfies $G(p.1(T), y) = 0$ and attains
the exact minimum hard-constrained kinetic energy. -/
theorem exact_penalty_hardConstrained_of_gt_multiplier
    {E Y : Type*} [NormedAddCommGroup E]
    (G : E → Y → ℝ) {y : Y} (hG : ∀ x, 0 ≤ G x y) {μstar μ : ℝ} (hμ_pos : 0 < μ) (hμ_gt : μstar < μ)
    (T : ℝ) (S : Set ((ℝ → E) × (ℝ → E))) {pstar p : (ℝ → E) × (ℝ → E)}
    (hpstar_mem : pstar ∈ S) (hzero : G (pstar.1 T) y = 0)
    (hpstar_min : IsMinOn (fun q ↦ softConstrainedSampleObjective G μstar T y q.1 q.2) S pstar)
    (hp_mem : p ∈ S)
    (hp_min : IsMinOn (fun q ↦ controlSampleObjective G (1 / μ) 0 T y q.1 q.2) S p) :
    G (p.1 T) y = 0 ∧
      IsMinOn (fun q : (ℝ → E) × (ℝ → E) ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..T, ‖q.2 s‖ ^ 2)
        {q ∈ S | G (q.1 T) y = 0} p := by
  have hlam : 0 < 1 / μ := one_div_pos.mpr hμ_pos
  have hp_soft : IsMinOn (fun q ↦ softConstrainedSampleObjective G μ T y q.1 q.2) S p := by
    have h := (isMinOn_softConstrained_iff_controlSampleObjective G hlam T y S p).mpr hp_min
    rwa [one_div_one_div] at h
  have h1 : softConstrainedSampleObjective G μ T y p.1 p.2 ≤
      softConstrainedSampleObjective G μ T y pstar.1 pstar.2 := hp_soft hpstar_mem
  have h2 : softConstrainedSampleObjective G μstar T y pstar.1 pstar.2 ≤
      softConstrainedSampleObjective G μstar T y p.1 p.2 := hpstar_min hp_mem
  simp only [softConstrainedSampleObjective_def, hzero, mul_zero, zero_add] at h1 h2
  have hGp_le : G (p.1 T) y ≤ 0 := by
    nlinarith [h1, h2]
  have hGp_eq : G (p.1 T) y = 0 := le_antisymm hGp_le (hG (p.1 T))
  exact ⟨hGp_eq,
    isMinOn_hardConstrained_of_isMinOn_controlSampleObjective G hlam T y S hp_min hGp_eq⟩

end Papers.arxiv_2505_13499

end
