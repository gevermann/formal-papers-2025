module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_04160.ObserverAndProjection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ensemble Error Vectors and Closed-Loop Error System Dynamics

This module formalizes Section 4.3 (Ensemble Analysis) and the concatenated closed-loop error
state dynamics from Section 5 of `arXiv:2501.04160v1`:

- **Ensemble stacking operators**: `stack3`, `unstack3` (`Fin N → EuclideanSpace ℝ (Fin 3)` ↔
  `EuclideanSpace ℝ (Fin N × Fin 3)`) and `stackP`, `unstackP` (`Fin N → EuclideanSpace ℝ (Fin p)`
  ↔ `EuclideanSpace ℝ (Fin N × Fin p)`), with squared-norm preservation `norm_sq_stack3`,
  `norm_sq_stackP`, inner-product identities, and `HasDerivAt` characterizations.
- **Section 4.3 ensemble identities**:
  - `stack3_relPosError_eq` (`\label{eq:ensembleEta}`): $\eta = \mathcal{H} e$.
  - `interactionMatrix_stack3_filteredError` (`\label{eq:Hr}`):
    $\mathcal{H} r = \dot{\eta} + k_1 \eta$.
  - `stack3_distributedController_eq` (`\label{eq:ensemble controller}`):
    $u = \mathbf{g}^{-1}(\Phi + k_2 \mathcal{H} r - k_2 \tilde{r})$.
  - `closedLoop_hasDerivAt_r` (`\label{eq:rDot}`):
    $\dot{r} = \nabla_{\hat{\theta}} \Phi \tilde{\theta} - k_2 \mathcal{H} r + k_2 \tilde{r}
    + k_1 r - k_1^2 e - \mathbf{w} + \tilde{f} + \Delta$.
  - `closedLoop_hasDerivAt_rtilde` (`\label{eq:rTildeDot}`):
    $\dot{\tilde{r}} = \mathcal{H}(h - \mathbf{w} + \tilde{f}) + (k_3 + k_4)\rho
    - \tilde{\eta} - k_4 \tilde{r}$, showing exact cancellation of $\mathcal{H}\mathbf{g}u$.
  - `closedLoop_hasDerivAt_ρ` (`\label{eq:rho}`) and `closedLoop_hasDerivAt_θtilde`
    (`\label{eq:thetaTildeDot}`).
- **Section 5 concatenated closed-loop state (`\label{eq:CLES}`)**: `ClosedLoopState`,
  `ClosedLoopState.normSq`, `ClosedLoopState.norm`, and `closedLoopStateOfTraj`.

## Main declarations

- `stack3`, `unstack3`, `norm_sq_stack3`, `norm_unstack3_le`, `sum_norm_le_mul_norm_stack3`,
  `inner_stack3`, `hasDerivAt_stack3_iff`
- `stackP`, `unstackP`, `norm_sq_stackP`, `norm_unstackP_le`, `sum_norm_le_mul_norm_stackP`,
  `inner_stackP`, `unstackP_paramInteractionMatrix_toEuclideanLin`
- `stack3_relPosError_eq`, `hasDerivAt_relPosError`, `interactionMatrix_stack3_filteredError`,
  `stack3_distributedController_eq`
- `closedLoop_hasDerivAt_e`, `closedLoop_hasDerivAt_r`, `closedLoop_hasDerivAt_ηtilde`,
  `closedLoop_hasDerivAt_rtilde`, `closedLoop_hasDerivAt_ρ`, `closedLoop_hasDerivAt_θtilde`
- `ClosedLoopState`, `ClosedLoopState.normSq`, `ClosedLoopState.norm`, `closedLoopStateOfTraj`

## Source correspondence

- Section 4.3 (`\label{eq:ensembleEta}`, `\label{eq:Hr}`, `\label{eq:ensemble controller}`,
  `\label{eq:observer}`, `\label{eq:rho}`, `\label{eq:rDot}`, `\label{eq:rTildeDot}`,
  `\label{eq:updateLaw}`, `\label{eq:thetaTildeDot}`): `stack3_relPosError_eq`,
  `interactionMatrix_stack3_filteredError`, `stack3_distributedController_eq`,
  `closedLoop_hasDerivAt_r`, `closedLoop_hasDerivAt_rtilde`, `closedLoop_hasDerivAt_ρ`,
  `closedLoop_hasDerivAt_θtilde`.
- Section 5 (`\label{eq:CLES}`): `ClosedLoopState`, `closedLoopStateOfTraj`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Ensemble Vector Stacking (`ℝ^{3N}` and `ℝ^{pN}`) -/

section EnsembleVectors

/-- Stack `N` 3-vectors `x_i ∈ EuclideanSpace ℝ (Fin 3)` into a single ensemble vector
`(x_i)_{i ∈ V} ∈ EuclideanSpace ℝ (Fin N × Fin 3)` (Section 2, line 219). -/
def stack3 {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin N × Fin 3) :=
  WithLp.toLp 2 fun ia : Fin N × Fin 3 ↦ x ia.1 ia.2

/-- Extract the `i`-th 3-vector block from an ensemble vector in
`EuclideanSpace ℝ (Fin N × Fin 3)`. -/
def unstack3 {N : ℕ} (v : EuclideanSpace ℝ (Fin N × Fin 3)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a : Fin 3 ↦ v (i, a)

@[simp, grind =]
lemma stack3_apply {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (a : Fin 3) :
    stack3 x (i, a) = x i a := rfl

@[simp, grind =]
lemma unstack3_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin N × Fin 3)) (i : Fin N) (a : Fin 3) :
    unstack3 v i a = v (i, a) := rfl

@[simp, grind =]
lemma unstack3_stack3 {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    unstack3 (stack3 x) = x := by
  ext i a
  rfl

@[simp, grind =]
lemma stack3_unstack3 {N : ℕ} (v : EuclideanSpace ℝ (Fin N × Fin 3)) :
    stack3 (unstack3 v) = v := by
  ext ⟨i, a⟩
  rfl

@[simp]
lemma stack3_zero (N : ℕ) :
    stack3 (fun _ : Fin N ↦ (0 : EuclideanSpace ℝ (Fin 3))) = 0 := by
  ext ⟨i, a⟩
  rfl

lemma stack3_add {N : ℕ} (x y : Fin N → EuclideanSpace ℝ (Fin 3)) :
    stack3 (fun i ↦ x i + y i) = stack3 x + stack3 y := by
  ext ⟨i, a⟩
  rfl

lemma stack3_sub {N : ℕ} (x y : Fin N → EuclideanSpace ℝ (Fin 3)) :
    stack3 (fun i ↦ x i - y i) = stack3 x - stack3 y := by
  ext ⟨i, a⟩
  rfl

lemma stack3_neg {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    stack3 (fun i ↦ -x i) = -stack3 x := by
  ext ⟨i, a⟩
  rfl

lemma stack3_smul {N : ℕ} (c : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    stack3 (fun i ↦ c • x i) = c • stack3 x := by
  ext ⟨i, a⟩
  rfl

/-- Euclidean squared norm of `stack3 x` equals `∑ i, ‖x i‖ ^ 2`. -/
theorem norm_sq_stack3 {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖stack3 x‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Block norm bound `‖unstack3 v i‖ ≤ ‖v‖`. -/
theorem norm_unstack3_le {N : ℕ} (v : EuclideanSpace ℝ (Fin N × Fin 3)) (i : Fin N) :
    ‖unstack3 v i‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsq : ‖v‖ ^ 2 = ∑ j : Fin N, ‖unstack3 v j‖ ^ 2 := by
    simpa [stack3_unstack3] using norm_sq_stack3 (unstack3 v)
  rw [hsq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖unstack3 v j‖) (Finset.mem_univ i)

/-- Sum of block norms bounded by `N * ‖stack3 x‖`. -/
theorem sum_norm_le_mul_norm_stack3 {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin N, ‖x i‖ ≤ (N : ℝ) * ‖stack3 x‖ := by
  have hterm : ∀ i : Fin N, ‖x i‖ ≤ ‖stack3 x‖ := fun i ↦ by
    simpa using norm_unstack3_le (stack3 x) i
  calc
    ∑ i : Fin N, ‖x i‖ ≤ ∑ _i : Fin N, ‖stack3 x‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (N : ℝ) * ‖stack3 x‖ := by simp

/-- Inner product of stacked 3-vectors equals the sum of agent inner products. -/
theorem inner_stack3 {N : ℕ} (x y : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ⟪stack3 x, stack3 y⟫_ℝ = ∑ i : Fin N, ⟪x i, y i⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type, stack3_apply]

/-- Derivative characterization for curves `t ↦ stack3 (fun i ↦ x i t)`. -/
theorem hasDerivAt_stack3_iff {N : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (x' : Fin N → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ stack3 (fun i ↦ x i s)) (stack3 x') t ↔
      ∀ i : Fin N, HasDerivAt (x i) (x' i) t := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [hasDerivAt_euclid_iff]
    intro a
    exact (EuclideanSpace.proj (𝕜 := ℝ) (i, a)).hasFDerivAt.comp_hasDerivAt t h
  · have hpi :
        HasDerivAt (fun s ↦ fun ia : Fin N × Fin 3 ↦ x ia.1 s ia.2)
          (fun ia : Fin N × Fin 3 ↦ x' ia.1 ia.2) t :=
      (hasFDerivAt_pi.mpr fun ia : Fin N × Fin 3 ↦
        ((hasDerivAt_euclid_iff (x ia.1) (x' ia.1) t).mp
          (h ia.1) ia.2).hasFDerivAt).hasDerivAt.congr_deriv (by ext ia; simp)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t hpi

/-- Stack `N` parameter vectors `x_i ∈ EuclideanSpace ℝ (Fin p)` into
`EuclideanSpace ℝ (Fin N × Fin p)`. -/
def stackP {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin N × Fin p) :=
  WithLp.toLp 2 fun ic : Fin N × Fin p ↦ x ic.1 ic.2

/-- Extract the `i`-th `p`-vector block from `EuclideanSpace ℝ (Fin N × Fin p)`. -/
def unstackP {N p : ℕ} (v : EuclideanSpace ℝ (Fin N × Fin p)) (i : Fin N) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun c : Fin p ↦ v (i, c)

@[simp, grind =]
lemma stackP_apply {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin p)) (i : Fin N) (c : Fin p) :
    stackP x (i, c) = x i c := rfl

@[simp, grind =]
lemma unstackP_apply {N p : ℕ} (v : EuclideanSpace ℝ (Fin N × Fin p)) (i : Fin N) (c : Fin p) :
    unstackP v i c = v (i, c) := rfl

@[simp, grind =]
lemma unstackP_stackP {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin p)) :
    unstackP (stackP x) = x := by
  ext i c
  rfl

@[simp, grind =]
lemma stackP_unstackP {N p : ℕ} (v : EuclideanSpace ℝ (Fin N × Fin p)) :
    stackP (unstackP v) = v := by
  ext ⟨i, c⟩
  rfl

/-- Euclidean squared norm of `stackP x` equals `∑ i, ‖x i‖ ^ 2`. -/
theorem norm_sq_stackP {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin p)) :
    ‖stackP x‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Block norm bound `‖unstackP v i‖ ≤ ‖v‖`. -/
theorem norm_unstackP_le {N p : ℕ} (v : EuclideanSpace ℝ (Fin N × Fin p)) (i : Fin N) :
    ‖unstackP v i‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsq : ‖v‖ ^ 2 = ∑ j : Fin N, ‖unstackP v j‖ ^ 2 := by
    simpa [stackP_unstackP] using norm_sq_stackP (unstackP v)
  rw [hsq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖unstackP v j‖) (Finset.mem_univ i)

/-- Sum of block norms bounded by `N * ‖stackP x‖`. -/
theorem sum_norm_le_mul_norm_stackP {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin N, ‖x i‖ ≤ (N : ℝ) * ‖stackP x‖ := by
  have hterm : ∀ i : Fin N, ‖x i‖ ≤ ‖stackP x‖ := fun i ↦ by
    simpa using norm_unstackP_le (stackP x) i
  calc
    ∑ i : Fin N, ‖x i‖ ≤ ∑ _i : Fin N, ‖stackP x‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (N : ℝ) * ‖stackP x‖ := by simp

/-- Inner product of stacked `p`-vectors equals the sum of agent inner products. -/
theorem inner_stackP {N p : ℕ} (x y : Fin N → EuclideanSpace ℝ (Fin p)) :
    ⟪stackP x, stackP y⟫_ℝ = ∑ i : Fin N, ⟪x i, y i⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type, stackP_apply]

/-- Block action of `J = (L_G + I_N) ⊗ I_p` (`eq:weightinteractionmatrix`). -/
theorem unstackP_paramInteractionMatrix_toEuclideanLin {N p : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (v : Fin N → EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    unstackP ((paramInteractionMatrix G p).toEuclideanLin (stackP v)) i =
      v i - ∑ j ∈ G.neighborFinset i, (v j - v i) := by
  ext c
  rw [paramInteractionMatrix_def]
  simp only [unstackP_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.add_kronecker, Matrix.one_kronecker_one, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, PiLp.sub_apply]
  have hsum_apply : ∀ (s : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin p)),
      (∑ j ∈ s, f j) c = ∑ j ∈ s, f j c := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  rw [hsum_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, stackP_apply]
  have hkron :
      (∑ k : Fin N, ∑ d : Fin p,
        G.lapMatrix ℝ i k * (if c = d then (1 : ℝ) else 0) * v k d) =
        (G.lapMatrix ℝ *ᵥ fun k ↦ v k c) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hdc
      simp [hdc.symm]
    · intro hc
      exact False.elim (hc (Finset.mem_univ c))
  rw [hkron, lapMatrix_mulVec_apply]
  simp only [PiLp.sub_apply]
  have hneg :
      (∑ j ∈ G.neighborFinset i, ((v i).ofLp c - (v j).ofLp c)) =
        - ∑ j ∈ G.neighborFinset i, (-(v i).ofLp c + (v j).ofLp c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [sub_eq_neg_add] at hneg ⊢
  linarith [hneg]

end EnsembleVectors

/-! ### 2. Section 4.3 Ensemble Algebraic Identities (`eq:ensembleEta`–`eq:ensemble controller`) -/

section EnsembleIdentities

/-- **Ensemble synchronization identity (`eq:ensembleEta`, line 701)**:
`\eta = \mathcal{H} e` where `\eta = (\eta_i)_{i \in V}` and `e = (e_i)_{i \in V}`. -/
theorem stack3_relPosError_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (q0 : EuclideanSpace ℝ (Fin 3)) (q : Fin N → EuclideanSpace ℝ (Fin 3)) :
    stack3 (relPosError G b C q0 q) =
      (interactionMatrix G b C).toEuclideanLin (stack3 (fun i ↦ trackingError q0 (q i))) := by
  ext ⟨i, a⟩
  rw [stack3_apply, relPosError_eq_synchronization]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, interactionMatrix_mulVec_apply, stack3_apply, trackingError_def]
  have hsum_apply : ∀ (s : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin 3)),
      (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  rw [hsum_apply]
  simp only [PiLp.sub_apply]
  have hvec : (q0 - q i).ofLp = fun c ↦ q0.ofLp c - (q i).ofLp c := rfl
  rw [hvec]
  simp only [sub_eq_neg_add]
  have hneg :
      -∑ j ∈ G.neighborFinset i, (-(-(q i).ofLp a + q0.ofLp a) + (-(q j).ofLp a + q0.ofLp a)) =
        ∑ j ∈ G.neighborFinset i, (-(-(q j).ofLp a + q0.ofLp a) + (-(q i).ofLp a + q0.ofLp a)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hneg]

/-- Time derivative of the implementable relative position error `\eta_i(t)` along differentiable
trajectories `q_0(t)` and `q_i(t)`. -/
theorem hasDerivAt_relPosError {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {q0 : ℝ → EuclideanSpace ℝ (Fin 3)} {q0dot : EuclideanSpace ℝ (Fin 3)}
    {q : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {qdot : Fin N → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hq0 : HasDerivAt q0 q0dot t) (hq : ∀ i, HasDerivAt (q i) (qdot i) t) (i : Fin N) :
    HasDerivAt (fun s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i)
      (relPosError G b C q0dot qdot i) t := by
  rw [hasDerivAt_euclid_iff]
  intro a
  have hq0_a : ∀ c : Fin 3, HasDerivAt (fun s ↦ q0 s c) (q0dot c) t :=
    (hasDerivAt_euclid_iff q0 q0dot t).mp hq0
  have hq_a : ∀ (j : Fin N) (c : Fin 3), HasDerivAt (fun s ↦ q j s c) (qdot j c) t :=
    fun j ↦ (hasDerivAt_euclid_iff (q j) (qdot j) t).mp (hq j)
  have hsum :
      HasDerivAt (fun s ↦ ∑ j ∈ G.neighborFinset i, (q j s a - q i s a))
        (∑ j ∈ G.neighborFinset i, (qdot j a - qdot i a)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hq_a j a).sub (hq_a i a)
  have hlin :
      HasDerivAt
        (fun s ↦ b i * (((C i)ᵀ * C i) *ᵥ fun c ↦ q0 s c - q i s c) a)
        (b i * (((C i)ᵀ * C i) *ᵥ fun c ↦ q0dot c - qdot i c) a) t := by
    simp only [Matrix.mulVec, dotProduct]
    refine (HasDerivAt.fun_sum fun c _ ↦ ?_).const_mul (b i)
    exact ((hq0_a c).sub (hq_a i c)).const_mul (((C i)ᵀ * C i) a c)
  have hcomb := hsum.add hlin
  have hrew :
      (fun s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i a) =
        fun s ↦ (∑ j ∈ G.neighborFinset i, (q j s a - q i s a)) +
          b i * (((C i)ᵀ * C i) *ᵥ fun c ↦ q0 s c - q i s c) a := by
    ext s
    rw [relPosError_eq_synchronization]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, trackingError_def]
    have hsum_apply : ∀ (S : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin 3)),
        (∑ j ∈ S, f j) a = ∑ j ∈ S, f j a := fun S f ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simp [Finset.sum_insert hj, ih]
    rw [hsum_apply]
    simp only [PiLp.sub_apply]
    have hvec : (q0 s - q i s).ofLp = fun c ↦ (q0 s).ofLp c - (q i s).ofLp c := rfl
    rw [hvec]
    simp only [sub_eq_neg_add]
    have hneg :
        -∑ j ∈ G.neighborFinset i,
          (-(-(q i s).ofLp a + (q0 s).ofLp a) + (-(q j s).ofLp a + (q0 s).ofLp a)) =
          ∑ j ∈ G.neighborFinset i, (-(q i s).ofLp a + (q j s).ofLp a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hneg]
  rw [hrew]
  refine hcomb.congr_deriv ?_
  rw [relPosError_eq_synchronization]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, trackingError_def]
  have hsum_apply : ∀ (S : Finset (Fin N)) (f : Fin N → EuclideanSpace ℝ (Fin 3)),
      (∑ j ∈ S, f j) a = ∑ j ∈ S, f j a := fun S f ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simp [Finset.sum_insert hj, ih]
  rw [hsum_apply]
  simp only [PiLp.sub_apply]
  have hvec : (q0dot - qdot i).ofLp = fun c ↦ q0dot.ofLp c - (qdot i).ofLp c := rfl
  rw [hvec]
  simp only [sub_eq_neg_add]
  have hneg :
      -∑ j ∈ G.neighborFinset i,
        (-(-(qdot i).ofLp a + q0dot.ofLp a) + (-(qdot j).ofLp a + q0dot.ofLp a)) =
        ∑ j ∈ G.neighborFinset i, (-(qdot i).ofLp a + (qdot j).ofLp a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hneg]

/-- **Filtered tracking error ensemble identity (`eq:Hr`, line 708)**:
`\mathcal{H} r = \dot{\eta} + k_1 \eta`. -/
theorem interactionMatrix_stack3_filteredError {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (k1 : ℝ) (q0 q0dot : EuclideanSpace ℝ (Fin 3))
    (q qdot : Fin N → EuclideanSpace ℝ (Fin 3)) :
    let r : Fin N → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)
    (interactionMatrix G b C).toEuclideanLin (stack3 r) =
      stack3 (relPosError G b C q0dot qdot) + k1 • stack3 (relPosError G b C q0 q) := by
  dsimp only
  have hr_split :
      stack3 (fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)) =
        stack3 (fun i ↦ trackingError q0dot (qdot i)) +
          k1 • stack3 (fun i ↦ trackingError q0 (q i)) := by
    rw [← stack3_smul, ← stack3_add]
    rfl
  rw [hr_split, map_add, map_smul, stack3_relPosError_eq, stack3_relPosError_eq]

/-- **Ensemble adaptive controller identity (`eq:ensemble controller`, line 715)**:
`u = \mathbf{g}^{-1}(\Phi + k_2 \mathcal{H} r - k_2 \tilde{r})`. -/
theorem stack3_distributedController_eq {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (gInv : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin 3)) (k1 k2 k3 : ℝ)
    (q0 q0dot : EuclideanSpace ℝ (Fin 3)) (q qdot : Fin N → EuclideanSpace ℝ (Fin 3))
    (ηhat ζhat ρ : Fin N → EuclideanSpace ℝ (Fin 3)) :
    let η := relPosError G b C q0 q
    let ηdot := relPosError G b C q0dot qdot
    let ηtilde := fun i ↦ η i - ηhat i
    let r := fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i)
    let rtilde := fun i ↦ (ηdot i - ζhat i) + k3 • ηtilde i + ρ i
    stack3 (fun i ↦
        distributedController (gInv i) (Φ i) k1 k2 k3 (η i) (ζhat i) (ηtilde i) (ρ i)) =
      (blockDiag3 gInv).toEuclideanLin
        (stack3 Φ +
          k2 • ((interactionMatrix G b C).toEuclideanLin (stack3 r) - stack3 rtilde)) := by
  dsimp only
  have hinner :
      stack3 (fun i ↦
          k1 • relPosError G b C q0 q i + ζhat i -
            k3 • (relPosError G b C q0 q i - ηhat i) - ρ i) =
        (interactionMatrix G b C).toEuclideanLin
          (stack3 (fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i))) -
          stack3 (fun i ↦
            (relPosError G b C q0dot qdot i - ζhat i) +
              k3 • (relPosError G b C q0 q i - ηhat i) + ρ i) := by
    rw [interactionMatrix_stack3_filteredError]
    ext ⟨i, a⟩
    simp only [stack3_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have harg :
      stack3 (fun i ↦
          Φ i + k2 • (k1 • relPosError G b C q0 q i + ζhat i -
            k3 • (relPosError G b C q0 q i - ηhat i) - ρ i)) =
        stack3 Φ + k2 • ((interactionMatrix G b C).toEuclideanLin
          (stack3 (fun i ↦ (q0dot - qdot i) + k1 • trackingError q0 (q i))) -
          stack3 (fun i ↦
            (relPosError G b C q0dot qdot i - ζhat i) +
              k3 • (relPosError G b C q0 q i - ηhat i) + ρ i)) := by
    rw [stack3_add, stack3_smul, hinner]
  rw [← harg]
  ext ⟨i, a⟩
  simp_rw [distributedController_def]
  simp only [stack3_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    blockDiag3_mulVec_apply]

end EnsembleIdentities

/-! ### 3. Closed-Loop Error System Dynamics (`eq:rDot`–`eq:thetaTildeDot`, `eq:CLES`) -/

section ClosedLoopDynamics

/-- **Tracking error derivative**: `\dot{e} = r - k_1 e` (`eq:Filtered Tracking Error`). -/
theorem closedLoop_hasDerivAt_e {N : ℕ} (k1 : ℝ)
    {q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q qdot : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq0 : HasDerivAt q0 (q0dot t) t) (hq : ∀ i, HasDerivAt (q i) (qdot i t) t) :
    let e := fun i s ↦ trackingError (q0 s) (q i s)
    let r := fun i s ↦ (q0dot s - qdot i s) + k1 • e i s
    HasDerivAt (fun s ↦ stack3 (fun i ↦ e i s))
      (stack3 (fun i ↦ r i t) - k1 • stack3 (fun i ↦ e i t)) t := by
  dsimp only
  have h1 :
      HasDerivAt (fun s ↦ stack3 (fun i ↦ trackingError (q0 s) (q i s)))
        (stack3 (fun i ↦ q0dot t - qdot i t)) t :=
    (hasDerivAt_stack3_iff _ _ t).mpr fun i ↦ hq0.sub (hq i)
  refine h1.congr_deriv ?_
  rw [← stack3_smul, ← stack3_sub]
  congr 1
  ext i a
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Closed-loop filtered tracking error derivative (`eq:rDot`, line 740)**:
`\dot{r} = \nabla_{\hat{\theta}} \Phi \tilde{\theta} - k_2 \mathcal{H} r + k_2 \tilde{r}`
`+ k_1 r - k_1^2 e - \mathbf{w} + \tilde{f} + \Delta`. -/
theorem closedLoop_hasDerivAt_r {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (g : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (gInv : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_inv : ∀ i qv, g i qv * gInv i qv = 1)
    (ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (Φ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 3))
    (DΦ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin p) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (θstar : Fin N → EuclideanSpace ℝ (Fin p))
    (ε : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (R1 : Fin N → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (happrox : ∀ i κ θhat,
      f0 κ - f i κ =
        Φ i κ θhat + DΦ i κ θhat (θstar i - θhat) + R1 i (θstar i - θhat) κ + ε i κ)
    (k1 k2 k3 : ℝ)
    {q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)}
    {θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (htarg : TargetDynamics f0 q0 q0dot t)
    (hserv : ∀ i, ServicerDynamics (f i) (g i) ω (q i) (qdot i)
      (fun s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s)) (Φ i κs (θhat i s)) k1 k2 k3
          ηs (ζhat i s) ηtildes (ρ i s)) t) :
    let e := fun i s ↦ trackingError (q0 s) (q i s)
    let r := fun i s ↦ (q0dot s - qdot i s) + k1 • e i s
    let η := fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i
    let ηdot := fun i s ↦ relPosError G b C (q0dot s) (fun j ↦ qdot j s) i
    let ηtilde := fun i s ↦ η i s - ηhat i s
    let rtilde := fun i s ↦ (ηdot i s - ζhat i s) + k3 • ηtilde i s + ρ i s
    let κ := fun i s ↦ pack6 (η i s) (ζhat i s)
    let θtilde := fun i s ↦ θstar i - θhat i s
    let ftilde := fun i s ↦
      f0 (pack6 (q0 s) (q0dot s)) - f0 (κ i s) + f i (κ i s) - f i (pack6 (q i s) (qdot i s))
    let Δ := fun i s ↦ R1 i (θtilde i s) (κ i s) + ε i (κ i s)
    HasDerivAt (fun s ↦ stack3 (fun i ↦ r i s))
      (stack3 (fun i ↦ DΦ i (κ i t) (θhat i t) (θtilde i t)) -
        k2 • (interactionMatrix G b C).toEuclideanLin (stack3 (fun i ↦ r i t)) +
        k2 • stack3 (fun i ↦ rtilde i t) + k1 • stack3 (fun i ↦ r i t) -
        (k1 ^ 2) • stack3 (fun i ↦ e i t) - stack3 (fun _ ↦ ω t) +
        stack3 (fun i ↦ ftilde i t) + stack3 (fun i ↦ Δ i t)) t := by
  dsimp only
  have hcomp :
      ∀ i : Fin N,
        HasDerivAt
          (fun s ↦ (q0dot s - qdot i s) + k1 • trackingError (q0 s) (q i s))
          ((f0 (pack6 (q0 t) (q0dot t)) -
            (f i (pack6 (q i t) (qdot i t)) +
              (g i (q i t)).toEuclideanLin
                (distributedController (gInv i (q i t))
                  (Φ i (pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)) (θhat i t))
                  k1 k2 k3 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)
                  (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) (ρ i t)) +
              ω t)) +
            k1 • (q0dot t - qdot i t)) t := fun i ↦
    (htarg.2.sub (hserv i).2).add ((htarg.1.sub (hserv i).1).const_smul k1)
  have hstack := (hasDerivAt_stack3_iff _ _ t).mpr hcomp
  refine hstack.congr_deriv ?_
  have hgu :
      ∀ i : Fin N,
        (g i (q i t)).toEuclideanLin
          (distributedController (gInv i (q i t))
            (Φ i (pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)) (θhat i t))
            k1 k2 k3 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)
            (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) (ρ i t)) =
          Φ i (pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)) (θhat i t) +
            k2 • (k1 • relPosError G b C (q0 t) (fun j ↦ q j t) i + ζhat i t -
              k3 • (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) - ρ i t) := fun i ↦ by
    ext a
    rw [distributedController_def]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hg_inv]
  have hHr := interactionMatrix_stack3_filteredError G b C k1 (q0 t) (q0dot t)
    (fun j ↦ q j t) (fun j ↦ qdot j t)
  ext ⟨i, a⟩
  have hHr_ia := congrArg (fun v : EuclideanSpace ℝ (Fin N × Fin 3) ↦ v (i, a)) hHr
  have hapx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a)
    (happrox i (pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t)) (θhat i t))
  have hgu_ia := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a) (hgu i)
  simp only [stack3_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    trackingError_def] at hHr_ia hapx hgu_ia ⊢
  rw [hgu_ia, hHr_ia]
  linarith

/-- **Relative position estimation error derivative**:
`\dot{\tilde{\eta}} = \tilde{r} - k_3 \tilde{\eta} - \rho` (`eq:Filtered Estimation Error`). -/
theorem closedLoop_hasDerivAt_ηtilde {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (k3 : ℝ) {q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq0 : HasDerivAt q0 (q0dot t) t) (hq : ∀ i, HasDerivAt (q i) (qdot i t) t)
    (hηhat : ∀ i, HasDerivAt (ηhat i) (ζhat i t) t) :
    let η := fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i
    let ηdot := fun i s ↦ relPosError G b C (q0dot s) (fun j ↦ qdot j s) i
    let ηtilde := fun i s ↦ η i s - ηhat i s
    let rtilde := fun i s ↦ (ηdot i s - ζhat i s) + k3 • ηtilde i s + ρ i s
    HasDerivAt (fun s ↦ stack3 (fun i ↦ ηtilde i s))
      (stack3 (fun i ↦ rtilde i t) - k3 • stack3 (fun i ↦ ηtilde i t) -
        stack3 (fun i ↦ ρ i t)) t := by
  dsimp only
  have h1 :
      HasDerivAt (fun s ↦ stack3 (fun i ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i - ηhat i s))
        (stack3 (fun i ↦ relPosError G b C (q0dot t) (fun j ↦ qdot j t) i - ζhat i t)) t :=
    (hasDerivAt_stack3_iff _ _ t).mpr fun i ↦
      (hasDerivAt_relPosError G b C hq0 hq i).sub (hηhat i)
  refine h1.congr_deriv ?_
  ext ⟨i, a⟩
  simp only [stack3_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Closed-loop filtered estimation error derivative (`eq:rTildeDot`, line 754)**:
`\dot{\tilde{r}} = \mathcal{H}(h - \mathbf{w} + \tilde{f}) + (k_3 + k_4)\rho`
`- \tilde{\eta} - k_4 \tilde{r}`, where `\mathcal{H}\mathbf{g}u` cancels identically. -/
theorem closedLoop_hasDerivAt_rtilde {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (g : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (k3 k4 k5 : ℝ) {q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q qdot ηhat ζhat ρ u : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (htarg : TargetDynamics f0 q0 q0dot t)
    (hserv : ∀ i, ServicerDynamics (f i) (g i) ω (q i) (qdot i) (u i) t)
    (hobs : DistributedObserver G b C g k3 k4 k5 q
      (fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i) ηhat ζhat ρ u t)
    (hρ : ∀ i,
      let ηs := fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j
      let ηdots := fun j s ↦ relPosError G b C (q0dot s) (fun l ↦ qdot l s) j
      let ηtildes := fun j s ↦ ηs j s - ηhat j s
      let rtildes := fun j s ↦ (ηdots j s - ζhat j s) + k3 • ηtildes j s + ρ j s
      HasDerivAt (ρ i) (ηtildes i t - (k3 + k4) • rtildes i t - k5 • ρ i t) t) :
    let η := fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i
    let ηdot := fun i s ↦ relPosError G b C (q0dot s) (fun j ↦ qdot j s) i
    let ηtilde := fun i s ↦ η i s - ηhat i s
    let rtilde := fun i s ↦ (ηdot i s - ζhat i s) + k3 • ηtilde i s + ρ i s
    let κ := fun i s ↦ pack6 (η i s) (ζhat i s)
    let h := fun i κv ↦ f0 κv - f i κv
    let ftilde := fun i s ↦
      f0 (pack6 (q0 s) (q0dot s)) - f0 (κ i s) + f i (κ i s) - f i (pack6 (q i s) (qdot i s))
    HasDerivAt (fun s ↦ stack3 (fun i ↦ rtilde i s))
      ((interactionMatrix G b C).toEuclideanLin
          (stack3 (fun i ↦ h i (κ i t)) - stack3 (fun _ ↦ ω t) + stack3 (fun i ↦ ftilde i t)) +
        (k3 + k4) • stack3 (fun i ↦ ρ i t) - stack3 (fun i ↦ ηtilde i t) -
        k4 • stack3 (fun i ↦ rtilde i t)) t := by
  dsimp only
  have hηddot :
      ∀ i : Fin N,
        HasDerivAt (fun s ↦ relPosError G b C (q0dot s) (fun j ↦ qdot j s) i)
          (relPosError G b C (f0 (pack6 (q0 t) (q0dot t)))
            (fun j ↦ f j (pack6 (q j t) (qdot j t)) + (g j (q j t)).toEuclideanLin (u j t) + ω t)
            i) t := fun i ↦
    hasDerivAt_relPosError G b C htarg.2 (fun j ↦ (hserv j).2) i
  have hcomp :
      ∀ i : Fin N,
        HasDerivAt
          (fun s ↦
            (relPosError G b C (q0dot s) (fun j ↦ qdot j s) i - ζhat i s) +
              k3 • (relPosError G b C (q0 s) (fun j ↦ q j s) i - ηhat i s) + ρ i s)
          ((relPosError G b C (f0 (pack6 (q0 t) (q0dot t)))
              (fun j ↦ f j (pack6 (q j t) (qdot j t)) + (g j (q j t)).toEuclideanLin (u j t) + ω t)
              i -
            ((∑ j ∈ G.neighborFinset i,
                ((g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t))) -
              b i • (((C i)ᵀ * C i).toEuclideanLin ((g i (q i t)).toEuclideanLin (u i t))) -
              (k3 ^ 2 - 2) • (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) -
              (2 * k3 + k4 + k5) • ρ i t)) +
            k3 • (relPosError G b C (q0dot t) (fun j ↦ qdot j t) i - ζhat i t) +
            ((relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) -
              (k3 + k4) • ((relPosError G b C (q0dot t) (fun j ↦ qdot j t) i - ζhat i t) +
                k3 • (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) + ρ i t) -
              k5 • ρ i t)) t := fun i ↦
    ((hηddot i).sub (hobs i).2).add
      (((hasDerivAt_relPosError G b C htarg.1 (fun j ↦ (hserv j).1) i).sub (hobs i).1).const_smul
        k3) |>.add (hρ i)
  have hstack := (hasDerivAt_stack3_iff _ _ t).mpr hcomp
  refine hstack.congr_deriv ?_
  have hH_acc := stack3_relPosError_eq G b C (f0 (pack6 (q0 t) (q0dot t)))
    (fun j ↦ f j (pack6 (q j t) (qdot j t)) + (g j (q j t)).toEuclideanLin (u j t) + ω t)
  ext ⟨i, a⟩
  have hH_ia := congrArg (fun v : EuclideanSpace ℝ (Fin N × Fin 3) ↦ v (i, a)) hH_acc
  simp only [stack3_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, interactionMatrix_mulVec_apply,
    trackingError_def] at hH_ia ⊢
  rw [hH_ia]
  have hsum_apply : ∀ (s : Finset (Fin N)) (v : Fin N → EuclideanSpace ℝ (Fin 3)),
      (∑ j ∈ s, v j) a = ∑ j ∈ s, v j a := fun s v ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  rw [hsum_apply]
  have hsum_cancel :
      (∑ j ∈ G.neighborFinset i,
        ((f0 (pack6 (q0 t) (q0dot t)) a -
            (f i (pack6 (q i t) (qdot i t)) a +
              ((g i (q i t)).mulVec (u i t).ofLp) a + ω t a)) -
          (f0 (pack6 (q0 t) (q0dot t)) a -
            (f j (pack6 (q j t) (qdot j t)) a +
              ((g j (q j t)).mulVec (u j t).ofLp) a + ω t a)))) -
      (∑ j ∈ G.neighborFinset i,
        (((g j (q j t)).mulVec (u j t).ofLp) a - ((g i (q i t)).mulVec (u i t).ofLp) a)) =
      ∑ j ∈ G.neighborFinset i,
        ((f0 (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) i) (ζhat i t)) a -
            f i (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) i) (ζhat i t)) a - ω t a +
            (f0 (pack6 (q0 t) (q0dot t)) a -
              f0 (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) i) (ζhat i t)) a +
              f i (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) i) (ζhat i t)) a -
              f i (pack6 (q i t) (qdot i t)) a)) -
          (f0 (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) j) (ζhat j t)) a -
            f j (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) j) (ζhat j t)) a - ω t a +
            (f0 (pack6 (q0 t) (q0dot t)) a -
              f0 (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) j) (ζhat j t)) a +
              f j (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) j) (ζhat j t)) a -
              f j (pack6 (q j t) (qdot j t)) a))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmulVec_cancel :
      b i * (((C i)ᵀ * C i) *ᵥ fun c ↦
          (f0 (pack6 (q0 t) (q0dot t))).ofLp c -
            ((f i (pack6 (q i t) (qdot i t))).ofLp c +
              (g i (q i t) *ᵥ (u i t).ofLp) c + (ω t).ofLp c)) a +
        b i * (((C i)ᵀ * C i) *ᵥ (g i (q i t) *ᵥ (u i t).ofLp)) a =
      b i * (((C i)ᵀ * C i) *ᵥ fun c ↦
          (f0 (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) i) (ζhat i t))).ofLp c -
            (f i (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) i) (ζhat i t))).ofLp c -
            (ω t).ofLp c +
            ((f0 (pack6 (q0 t) (q0dot t))).ofLp c -
              (f0 (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) i) (ζhat i t))).ofLp c +
              (f i (pack6 (relPosError G b C (q0 t) (fun l ↦ q l t) i) (ζhat i t))).ofLp c -
              (f i (pack6 (q i t) (qdot i t))).ofLp c)) a := by
    rw [← mul_add, ← Pi.add_apply, ← Matrix.mulVec_add]
    congr 2
    ext c
    simp only [Pi.add_apply]
    ring
  simp only [PiLp.sub_apply]
  linarith [hsum_cancel, hmulVec_cancel]

/-- **Ensemble `\rho`-filter ODE (`eq:rho`, line 735)**:
`\dot{\rho} = \tilde{\eta} - (k_3 + k_4)\tilde{r} - k_5 \rho`. -/
theorem closedLoop_hasDerivAt_ρ {N : ℕ} (k3 k4 k5 : ℝ)
    {ηtilde rtilde ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hρ : ∀ i, HasDerivAt (ρ i) (ηtilde i t - (k3 + k4) • rtilde i t - k5 • ρ i t) t) :
    HasDerivAt (fun s ↦ stack3 (fun i ↦ ρ i s))
      (stack3 (fun i ↦ ηtilde i t) - (k3 + k4) • stack3 (fun i ↦ rtilde i t) -
        k5 • stack3 (fun i ↦ ρ i t)) t := by
  refine ((hasDerivAt_stack3_iff _ _ t).mpr hρ).congr_deriv ?_
  rw [← stack3_smul, ← stack3_smul, ← stack3_sub, ← stack3_sub]

/-- **Parameter estimation error derivative (`eq:thetaTildeDot`, line 767)**:
`\dot{\tilde{\theta}}_i = -\mathrm{proj}(\Theta_i, \hat{\theta}_i, \overline{\theta})`. -/
theorem closedLoop_hasDerivAt_θtilde {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (θbar eps : ℝ) (θstar : EuclideanSpace ℝ (Fin p))
    {τ θhat : ℝ → EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (hθhat : HasDerivAt θhat (krsticProj Γ θbar eps (τ t) (θhat t)) t) :
    HasDerivAt (fun s ↦ θstar - θhat s) (-krsticProj Γ θbar eps (τ t) (θhat t)) t := by
  rw [hasDerivAt_euclid_iff] at hθhat ⊢
  intro c
  exact ((hasDerivAt_const t (θstar c)).sub (hθhat c)).congr_deriv (by simp)

/-! ### 4. Concatenated Closed-Loop Error State (`eq:CLES`, line 800) -/

/-- Concatenated closed-loop error state
`z = [e^T, r^T, \tilde{\eta}^T, \tilde{r}^T, \rho^T, \tilde{\theta}^T]^T \in \mathbb{R}^{(15+p)N}`
(`eq:CLES`, line 800). -/
structure ClosedLoopState (N p : ℕ) where
  /-- Ensemble tracking error `e ∈ ℝ^{3N}`. -/
  e : EuclideanSpace ℝ (Fin N × Fin 3)
  /-- Ensemble filtered tracking error `r ∈ ℝ^{3N}`. -/
  r : EuclideanSpace ℝ (Fin N × Fin 3)
  /-- Ensemble relative position estimation error `\tilde{\eta} ∈ ℝ^{3N}`. -/
  ηtilde : EuclideanSpace ℝ (Fin N × Fin 3)
  /-- Ensemble filtered estimation error `\tilde{r} ∈ ℝ^{3N}`. -/
  rtilde : EuclideanSpace ℝ (Fin N × Fin 3)
  /-- Ensemble `\rho`-filter state `\rho ∈ ℝ^{3N}`. -/
  ρ : EuclideanSpace ℝ (Fin N × Fin 3)
  /-- Per-agent parameter estimation errors `\tilde{\theta}_i ∈ ℝ^p`. -/
  θtilde : Fin N → EuclideanSpace ℝ (Fin p)

namespace ClosedLoopState

/-- Squared Euclidean norm `\Vert z \Vert^2` on `\mathbb{R}^{(15+p)N}`. -/
noncomputable def normSq {N p : ℕ} (z : ClosedLoopState N p) : ℝ :=
  ‖z.e‖ ^ 2 + ‖z.r‖ ^ 2 + ‖z.ηtilde‖ ^ 2 + ‖z.rtilde‖ ^ 2 + ‖z.ρ‖ ^ 2 +
    ∑ i : Fin N, ‖z.θtilde i‖ ^ 2

lemma normSq_def {N p : ℕ} (z : ClosedLoopState N p) :
    z.normSq =
      ‖z.e‖ ^ 2 + ‖z.r‖ ^ 2 + ‖z.ηtilde‖ ^ 2 + ‖z.rtilde‖ ^ 2 + ‖z.ρ‖ ^ 2 +
        ∑ i : Fin N, ‖z.θtilde i‖ ^ 2 := rfl

/-- Euclidean norm `\Vert z \Vert = \sqrt{\Vert z \Vert^2}` on `\mathbb{R}^{(15+p)N}`. -/
noncomputable def norm {N p : ℕ} (z : ClosedLoopState N p) : ℝ :=
  Real.sqrt z.normSq

lemma norm_def {N p : ℕ} (z : ClosedLoopState N p) : z.norm = Real.sqrt z.normSq := rfl

lemma normSq_nonneg {N p : ℕ} (z : ClosedLoopState N p) : 0 ≤ z.normSq := by
  unfold normSq
  positivity

lemma norm_nonneg {N p : ℕ} (z : ClosedLoopState N p) : 0 ≤ z.norm :=
  Real.sqrt_nonneg _

@[simp]
lemma sq_norm {N p : ℕ} (z : ClosedLoopState N p) : z.norm ^ 2 = z.normSq :=
  Real.sq_sqrt z.normSq_nonneg

lemma norm_e_le {N p : ℕ} (z : ClosedLoopState N p) : ‖z.e‖ ≤ z.norm := by
  refine le_of_sq_le_sq ?_ z.norm_nonneg
  rw [z.sq_norm, normSq]
  have hsum : 0 ≤ ∑ i : Fin N, ‖z.θtilde i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg ‖z.r‖, sq_nonneg ‖z.ηtilde‖, sq_nonneg ‖z.rtilde‖, sq_nonneg ‖z.ρ‖]

lemma norm_r_le {N p : ℕ} (z : ClosedLoopState N p) : ‖z.r‖ ≤ z.norm := by
  refine le_of_sq_le_sq ?_ z.norm_nonneg
  rw [z.sq_norm, normSq]
  have hsum : 0 ≤ ∑ i : Fin N, ‖z.θtilde i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg ‖z.e‖, sq_nonneg ‖z.ηtilde‖, sq_nonneg ‖z.rtilde‖, sq_nonneg ‖z.ρ‖]

lemma norm_ηtilde_le {N p : ℕ} (z : ClosedLoopState N p) : ‖z.ηtilde‖ ≤ z.norm := by
  refine le_of_sq_le_sq ?_ z.norm_nonneg
  rw [z.sq_norm, normSq]
  have hsum : 0 ≤ ∑ i : Fin N, ‖z.θtilde i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg ‖z.e‖, sq_nonneg ‖z.r‖, sq_nonneg ‖z.rtilde‖, sq_nonneg ‖z.ρ‖]

lemma norm_rtilde_le {N p : ℕ} (z : ClosedLoopState N p) : ‖z.rtilde‖ ≤ z.norm := by
  refine le_of_sq_le_sq ?_ z.norm_nonneg
  rw [z.sq_norm, normSq]
  have hsum : 0 ≤ ∑ i : Fin N, ‖z.θtilde i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg ‖z.e‖, sq_nonneg ‖z.r‖, sq_nonneg ‖z.ηtilde‖, sq_nonneg ‖z.ρ‖]

lemma norm_ρ_le {N p : ℕ} (z : ClosedLoopState N p) : ‖z.ρ‖ ≤ z.norm := by
  refine le_of_sq_le_sq ?_ z.norm_nonneg
  rw [z.sq_norm, normSq]
  have hsum : 0 ≤ ∑ i : Fin N, ‖z.θtilde i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg ‖z.e‖, sq_nonneg ‖z.r‖, sq_nonneg ‖z.ηtilde‖, sq_nonneg ‖z.rtilde‖]

lemma norm_stackP_θtilde_le {N p : ℕ} (z : ClosedLoopState N p) :
    ‖stackP z.θtilde‖ ≤ z.norm := by
  refine le_of_sq_le_sq ?_ z.norm_nonneg
  rw [z.sq_norm, normSq, norm_sq_stackP]
  nlinarith [sq_nonneg ‖z.e‖, sq_nonneg ‖z.r‖, sq_nonneg ‖z.ηtilde‖, sq_nonneg ‖z.rtilde‖,
    sq_nonneg ‖z.ρ‖]

lemma norm_θtilde_le {N p : ℕ} (z : ClosedLoopState N p) (i : Fin N) :
    ‖z.θtilde i‖ ≤ z.norm := by
  have h1 : ‖z.θtilde i‖ ≤ ‖stackP z.θtilde‖ := by
    simpa using norm_unstackP_le (stackP z.θtilde) i
  exact h1.trans z.norm_stackP_θtilde_le

end ClosedLoopState

/-- Construct the concatenated closed-loop error state `z(t)` (`eq:CLES`) from the physical
target, servicer, observer, `\rho`-filter, and parameter trajectories at time `t`. -/
noncomputable def closedLoopStateOfTraj {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : ClosedLoopState N p where
  e := stack3 fun i ↦ trackingError (q0 t) (q i t)
  r := stack3 fun i ↦ (q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t)
  ηtilde := stack3 fun i ↦ relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t
  rtilde := stack3 fun i ↦
    (relPosError G b C (q0dot t) (fun j ↦ qdot j t) i - ζhat i t) +
      k3 • (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) + ρ i t
  ρ := stack3 fun i ↦ ρ i t
  θtilde := fun i ↦ θstar i - θhat i t

@[simp]
lemma closedLoopStateOfTraj_e {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t).e =
      stack3 fun i ↦ trackingError (q0 t) (q i t) := rfl

@[simp]
lemma closedLoopStateOfTraj_r {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t).r =
      stack3 fun i ↦ (q0dot t - qdot i t) + k1 • trackingError (q0 t) (q i t) := rfl

@[simp]
lemma closedLoopStateOfTraj_ηtilde {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t).ηtilde =
      stack3 fun i ↦ relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t := rfl

@[simp]
lemma closedLoopStateOfTraj_rtilde {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t).rtilde =
      stack3 fun i ↦
        (relPosError G b C (q0dot t) (fun j ↦ qdot j t) i - ζhat i t) +
          k3 • (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) + ρ i t := rfl

@[simp]
lemma closedLoopStateOfTraj_ρ {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t).ρ =
      stack3 fun i ↦ ρ i t := rfl

@[simp]
lemma closedLoopStateOfTraj_θtilde {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (θstar : Fin N → EuclideanSpace ℝ (Fin p)) (k1 k3 : ℝ)
    (q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
    (q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3))
    (θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    (closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat t).θtilde =
      fun i ↦ θstar i - θhat i t := rfl

end ClosedLoopDynamics

end Papers.arxiv_2501_04160
