module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00300.CauchyFeatureSpace
public import Papers.arxiv_2503_00300.MatrixConcentration
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Operator Learning Framework and Generalization Error Bounds

Formalizes Section 2 (Figure 1, Eq. (1)–(6)) and Section 4 (Lemmas 4.1–4.2 and Theorem 4.3) of
Chunyang Liao, Deanna Needell, and Hayden Schaeffer, *Cauchy Random Features for Operator Learning
in Sobolev Space* (`arXiv:2503.00300v2`). All results are proved under standard Lean axioms.

1. **Operator learning architecture (`Section 2`, `Figure 1`)**: defines `IsLipschitzOperator`,
   `IsComponentLipschitz`, the reduced finite-dimensional map
   `reducedOperatorMap G S_v R_u = S_v ∘ G ∘ R_u`, the random-feature surrogate
   `rfOperatorSurrogate R_v f_hat S_u = R_v ∘ f_hat ∘ S_u`, component-wise vector random feature
   models `vecRFModel`, min-norm interpolation coefficient matrices `hatCoeffMatrix` and
   `barCoeffMatrix`, and random feature recovery `rfRecovery` / `rfRecoveryLp`.
2. **Approximation error bound (`Lemma 4.1`, `operator_lemma1`)**:
   `norm_sub_rfOperatorSurrogate_reduced_le` decomposes `‖G u - R_v (f (S_u u))‖` into the encoder
   error `L_G * ‖u - R_u (S_u u)‖` and decoder error `‖v - R_v (S_v v)‖` for `v = G (R_u (S_u u))`.
3. **Estimation error bound (`Lemma 4.2`, `operator_lemma2`)**: defines
   `IsComponentLipschitzOnReal` and the fill-in distance `euclidFillInDistance`, proves the
   `L²(D_V)` stability bound for `rfRecovery` and the min-norm interpolation coefficient
   perturbation bound, and establishes both deterministic (`norm_rfOperator_reduced_sub_hat_sq_le`,
   `norm_rfOperator_reduced_sub_hat_le`) and high-probability
   (`probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event`,
   `probReal_norm_rfOperator_reduced_sub_hat_gt_le_on_event`) estimation error bounds.
4. **Non-vacuity witness**: constructs an explicit nonlinear Lipschitz operator
   `G w = (sin ‖w‖) • φ₀` on `L²([0, 1/4])` with Cauchy random features satisfying all hypotheses
   of Lemmas 4.1 and 4.2 jointly with good-Lipschitz event probability at least `1 / 2`. Theorem 4.3
   (`OL_error`, Eq. (21)–(22)) lives in `Papers.arxiv_2503_00300.OperatorLearningRateTheorem`, and
   its probabilistic nonlinear non-vacuity witness lives in
   `Papers.arxiv_2503_00300.OperatorLearningRateWitness`.

## Main declarations

- `Papers.arxiv_2503_00300.IsLipschitzOperator`,
  `Papers.arxiv_2503_00300.IsComponentLipschitz`,
  `Papers.arxiv_2503_00300.IsComponentLipschitzOnReal`,
  `Papers.arxiv_2503_00300.reducedOperatorMap`,
  `Papers.arxiv_2503_00300.rfOperatorSurrogate`,
  `Papers.arxiv_2503_00300.pointEvalSample`,
  `Papers.arxiv_2503_00300.complexFeatureMatrix`,
  `Papers.arxiv_2503_00300.vecRFModel`,
  `Papers.arxiv_2503_00300.hatCoeffMatrix`,
  `Papers.arxiv_2503_00300.barCoeffMatrix`,
  `Papers.arxiv_2503_00300.rfRecovery`,
  `Papers.arxiv_2503_00300.rfRecoveryLp`
- `Papers.arxiv_2503_00300.norm_sub_rfOperatorSurrogate_reduced_le`
- `Papers.arxiv_2503_00300.euclidFillInDistance`,
  `Papers.arxiv_2503_00300.exists_dist_le_euclidFillInDistance`,
  `Papers.arxiv_2503_00300.lintegral_norm_rfRecovery_sub_sq_le`,
  `Papers.arxiv_2503_00300.sum_norm_barCoeffMatrix_sub_hatCoeffMatrix_sq_le`,
  `Papers.arxiv_2503_00300.norm_rfOperator_reduced_sub_hat_sq_le`,
  `Papers.arxiv_2503_00300.norm_rfOperator_reduced_sub_hat_le`,
  `Papers.arxiv_2503_00300.probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event`,
  `Papers.arxiv_2503_00300.probReal_norm_rfOperator_reduced_sub_hat_gt_le_on_event`,
  `Papers.arxiv_2503_00300.exists_nondegenerate_operatorLearning_witness`

## Source correspondence

- `main.tex` (`arXiv:2503.00300v2`):
  - Section `\ref{Sec:framework}` and Figure `\ref{fig:diagram}` (Eq. (1)–(6)):
    `IsLipschitzOperator`, `IsComponentLipschitz`, `IsComponentLipschitzOnReal`,
    `reducedOperatorMap`, `rfOperatorSurrogate`, `pointEvalSample`, `complexFeatureMatrix`,
    `vecRFModel`, `hatCoeffMatrix`, `rfRecovery`, `rfRecoveryLp`.
  - Section `\ref{Sec:Operator}`, Lemma `\ref{operator_lemma1}`:
    `norm_sub_rfOperatorSurrogate_reduced_le`.
  - Section `\ref{Sec:Operator}`, Lemma `\ref{operator_lemma2}` (Eq. (15)–(20)):
    `barCoeffMatrix`, `euclidFillInDistance`, `lintegral_norm_rfRecovery_sub_sq_le`,
    `sum_norm_barCoeffMatrix_sub_hatCoeffMatrix_sq_le`, `norm_rfOperator_reduced_sub_hat_sq_le`,
    `norm_rfOperator_reduced_sub_hat_le`,
    `probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event`,
    `probReal_norm_rfOperator_reduced_sub_hat_gt_le_on_event`.
  - Section `\ref{Sec:Operator}`, Theorem `\ref{OL_error}` (Eq. (21)–(22)): formalized in
    `OperatorLearningRateTheorem.lean` (with non-vacuity witness in
    `OperatorLearningRateWitness.lean`).

## Formalization notes

- In Lemma `\ref{operator_lemma2}` (Eq. (18)–(20)) and Theorem `\ref{OL_error}` (Eq. (21)) of
  `arXiv:2503.00300v2`, the denominator from the pseudoinverse norm bound `‖A†‖₂²` is written as
  `1 - η`. By Theorem `\ref{Thm_concentration}`, `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η` (for `η ∈ (0, 1/2)`), so
  `λ_min(N⁻¹ A A*) ≥ 1 - 2 η` and `‖A†‖₂² ≤ (N (1 - 2 η))⁻¹`, giving denominator `1 - 2 η`. See
  `Papers/arxiv_2503_00300/README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2503_00300

/-! ### Operator learning framework (Section 2, Figure 1) -/

section Framework

/-- Lipschitz continuity of an operator `G : U → V` with constant `L_G`:
`‖G u₁ - G u₂‖ ≤ L_G * ‖u₁ - u₂‖` for all `u₁, u₂ : U` (Assumption `Assmps:Lipschitz_G`). -/
@[expose] def IsLipschitzOperator {U V : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup V] (L_G : ℝ) (G : U → V) : Prop :=
  ∀ u₁ u₂ : U, ‖G u₁ - G u₂‖ ≤ L_G * ‖u₁ - u₂‖

/-- Unapplied definitional expansion of `IsLipschitzOperator`. -/
theorem isLipschitzOperator_def {U V : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup V] (L_G : ℝ) :
    IsLipschitzOperator (U := U) (V := V) L_G =
      fun G ↦ ∀ u₁ u₂ : U, ‖G u₁ - G u₂‖ ≤ L_G * ‖u₁ - u₂‖ := rfl

/-- Characterization of `IsLipschitzOperator`. -/
@[simp, grind =]
theorem isLipschitzOperator_iff {U V : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup V] {L_G : ℝ} {G : U → V} :
    IsLipschitzOperator L_G G ↔ ∀ u₁ u₂ : U, ‖G u₁ - G u₂‖ ≤ L_G * ‖u₁ - u₂‖ := Iff.rfl

/-- Component-wise Euclidean Lipschitz condition on `f : EuclideanSpace ℂ (Fin n) →
EuclideanSpace ℂ (Fin m)` with component Lipschitz constants `L : Fin m → ℝ`
(Assumptions `Assmps:f` and `Assmps:Lipschitz_f_bar`). -/
@[expose] def IsComponentLipschitz {n m : ℕ} (L : Fin m → ℝ)
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)) : Prop :=
  ∀ (j : Fin m) (u₁ u₂ : EuclideanSpace ℂ (Fin n)),
    ‖(f u₁).ofLp j - (f u₂).ofLp j‖ ≤ L j * ‖u₁ - u₂‖

/-- Unapplied definitional expansion of `IsComponentLipschitz`. -/
theorem isComponentLipschitz_def {n m : ℕ} (L : Fin m → ℝ) :
    IsComponentLipschitz (n := n) (m := m) L =
      fun f ↦ ∀ (j : Fin m) (u₁ u₂ : EuclideanSpace ℂ (Fin n)),
        ‖(f u₁).ofLp j - (f u₂).ofLp j‖ ≤ L j * ‖u₁ - u₂‖ := rfl

/-- Characterization of `IsComponentLipschitz`. -/
@[simp, grind =]
theorem isComponentLipschitz_iff {n m : ℕ} {L : Fin m → ℝ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)} :
    IsComponentLipschitz L f ↔ ∀ (j : Fin m) (u₁ u₂ : EuclideanSpace ℂ (Fin n)),
      ‖(f u₁).ofLp j - (f u₂).ofLp j‖ ≤ L j * ‖u₁ - u₂‖ := Iff.rfl

/-- Component-wise Euclidean Lipschitz condition on the real subspace
`{u : EuclideanSpace ℂ (Fin n) | ∀ i, (u.ofLp i).im = 0}` with component Lipschitz constants
`L : Fin m → ℝ` (Assumptions `Assmps:f` and `Assmps:Lipschitz_f_bar` on `ℝ^n`). -/
@[expose] def IsComponentLipschitzOnReal {n m : ℕ} (L : Fin m → ℝ)
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)) : Prop :=
  ∀ (j : Fin m) (u₁ u₂ : EuclideanSpace ℂ (Fin n)),
    (∀ i : Fin n, (u₁.ofLp i).im = 0) → (∀ i : Fin n, (u₂.ofLp i).im = 0) →
    ‖(f u₁).ofLp j - (f u₂).ofLp j‖ ≤ L j * ‖u₁ - u₂‖

/-- Unapplied definitional expansion of `IsComponentLipschitzOnReal`. -/
theorem isComponentLipschitzOnReal_def {n m : ℕ} (L : Fin m → ℝ) :
    IsComponentLipschitzOnReal (n := n) (m := m) L =
      fun f ↦ ∀ (j : Fin m) (u₁ u₂ : EuclideanSpace ℂ (Fin n)),
        (∀ i : Fin n, (u₁.ofLp i).im = 0) → (∀ i : Fin n, (u₂.ofLp i).im = 0) →
        ‖(f u₁).ofLp j - (f u₂).ofLp j‖ ≤ L j * ‖u₁ - u₂‖ := rfl

/-- Characterization of `IsComponentLipschitzOnReal`. -/
@[simp, grind =]
theorem isComponentLipschitzOnReal_iff {n m : ℕ} {L : Fin m → ℝ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)} :
    IsComponentLipschitzOnReal L f ↔ ∀ (j : Fin m) (u₁ u₂ : EuclideanSpace ℂ (Fin n)),
      (∀ i : Fin n, (u₁.ofLp i).im = 0) → (∀ i : Fin n, (u₂.ofLp i).im = 0) →
      ‖(f u₁).ofLp j - (f u₂).ofLp j‖ ≤ L j * ‖u₁ - u₂‖ := Iff.rfl

/-- Global complex `IsComponentLipschitz` implies `IsComponentLipschitzOnReal`. -/
theorem IsComponentLipschitz.isComponentLipschitzOnReal {n m : ℕ} {L : Fin m → ℝ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    (hf : IsComponentLipschitz L f) : IsComponentLipschitzOnReal L f := fun j u₁ u₂ _ _ ↦ hf j u₁ u₂

/-- Reduced finite-dimensional map `f = S_v ∘ G ∘ R_u` (Eq. (1)). -/
@[expose] def reducedOperatorMap {U V : Type*} {n m : ℕ} (G : U → V)
    (S_v : V → EuclideanSpace ℂ (Fin m)) (R_u : EuclideanSpace ℂ (Fin n) → U) :
    EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m) := S_v ∘ G ∘ R_u

/-- Unapplied definitional expansion of `reducedOperatorMap`. -/
theorem reducedOperatorMap_def {U V : Type*} {n m : ℕ} (G : U → V)
    (S_v : V → EuclideanSpace ℂ (Fin m)) (R_u : EuclideanSpace ℂ (Fin n) → U) :
    reducedOperatorMap G S_v R_u = S_v ∘ G ∘ R_u := rfl

/-- Pointwise evaluation of `reducedOperatorMap`. -/
@[simp, grind =] theorem reducedOperatorMap_apply {U V : Type*} {n m : ℕ} (G : U → V)
    (S_v : V → EuclideanSpace ℂ (Fin m)) (R_u : EuclideanSpace ℂ (Fin n) → U)
    (u_vec : EuclideanSpace ℂ (Fin n)) :
    reducedOperatorMap G S_v R_u u_vec = S_v (G (R_u u_vec)) := rfl

/-- Random-feature operator surrogate `Ĝ = R_v ∘ f̂ ∘ S_u` (Eq. (2)). -/
@[expose] def rfOperatorSurrogate {U V : Type*} {n m : ℕ} (R_v : EuclideanSpace ℂ (Fin m) → V)
    (f_hat : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (S_u : U → EuclideanSpace ℂ (Fin n)) : U → V := R_v ∘ f_hat ∘ S_u

/-- Unapplied definitional expansion of `rfOperatorSurrogate`. -/
theorem rfOperatorSurrogate_def {U V : Type*} {n m : ℕ} (R_v : EuclideanSpace ℂ (Fin m) → V)
    (f_hat : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (S_u : U → EuclideanSpace ℂ (Fin n)) :
    rfOperatorSurrogate R_v f_hat S_u = R_v ∘ f_hat ∘ S_u := rfl

/-- Pointwise evaluation of `rfOperatorSurrogate`. -/
@[simp, grind =] theorem rfOperatorSurrogate_apply {U V : Type*} {n m : ℕ}
    (R_v : EuclideanSpace ℂ (Fin m) → V)
    (f_hat : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m))
    (S_u : U → EuclideanSpace ℂ (Fin n)) (u : U) :
    rfOperatorSurrogate R_v f_hat S_u u = R_v (f_hat (S_u u)) := rfl

/-- Commutative diagram exact-recovery identity (Figure 1): when `R_u ∘ S_u = id` and
`R_v ∘ S_v = id`, replacing `f̂` by `reducedOperatorMap G S_v R_u` recovers `G` identically. -/
theorem rfOperatorSurrogate_reducedOperatorMap_eq {U V : Type*} {n m : ℕ} (G : U → V)
    {S_u : U → EuclideanSpace ℂ (Fin n)} {S_v : V → EuclideanSpace ℂ (Fin m)}
    {R_u : EuclideanSpace ℂ (Fin n) → U} {R_v : EuclideanSpace ℂ (Fin m) → V}
    (hRu : ∀ u : U, R_u (S_u u) = u) (hRv : ∀ v : V, R_v (S_v v) = v) (u : U) :
    rfOperatorSurrogate R_v (reducedOperatorMap G S_v R_u) S_u u = G u := by
  rw [rfOperatorSurrogate_apply, reducedOperatorMap_apply, hRu, hRv]

/-- Point-evaluation sampling map `u ↦ [u(x_1), ..., u(x_n)]ᵀ ∈ ℂ^n` on collocation points
`xs : Fin n → Fin d → ℝ`. -/
@[expose] noncomputable def pointEvalSample {d n : ℕ} (xs : Fin n → Fin d → ℝ)
    (u : (Fin d → ℝ) → ℂ) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ u (xs j)

/-- Unapplied definitional expansion of `pointEvalSample`. -/
theorem pointEvalSample_def {d n : ℕ} (xs : Fin n → Fin d → ℝ) :
    pointEvalSample xs = fun u ↦ WithLp.toLp 2 fun j ↦ u (xs j) := rfl

/-- Coordinatewise evaluation of `pointEvalSample`. -/
@[simp, grind =] theorem pointEvalSample_ofLp_apply {d n : ℕ} (xs : Fin n → Fin d → ℝ)
    (u : (Fin d → ℝ) → ℂ) (j : Fin n) : (pointEvalSample xs u).ofLp j = u (xs j) := rfl

/-- Random feature matrix `A ∈ ℂ^{M × N}` evaluated on complex-valued sample vectors
`us : Fin M → Fin n → ℂ` with entries `A_{ℓ, k} = exp(i ∑_r ω_{k, r} u_{ℓ, r})`. -/
@[expose] noncomputable def complexFeatureMatrix {M N n : ℕ} (us : Fin M → Fin n → ℂ)
    (ωs : Fin N → Fin n → ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun ℓ k ↦ Complex.exp (Complex.I * ∑ r : Fin n, (ωs k r : ℂ) * us ℓ r)

/-- Unapplied definitional expansion of `complexFeatureMatrix`. -/
theorem complexFeatureMatrix_def {M N n : ℕ} (us : Fin M → Fin n → ℂ) (ωs : Fin N → Fin n → ℝ) :
    complexFeatureMatrix us ωs =
      Matrix.of fun ℓ k ↦ Complex.exp (Complex.I * ∑ r : Fin n, (ωs k r : ℂ) * us ℓ r) := rfl

/-- Entrywise evaluation of `complexFeatureMatrix`. -/
@[simp, grind =] theorem complexFeatureMatrix_apply {M N n : ℕ} (us : Fin M → Fin n → ℂ)
    (ωs : Fin N → Fin n → ℝ) (ℓ : Fin M) (k : Fin N) :
    complexFeatureMatrix us ωs ℓ k =
      Complex.exp (Complex.I * ∑ r : Fin n, (ωs k r : ℂ) * us ℓ r) := rfl

/-- When sample vectors are real-valued (`us ℓ r = (ur ℓ r : ℂ)`), `complexFeatureMatrix`
coincides with `randomFeatureMatrix`. -/
theorem complexFeatureMatrix_ofReal {M N n : ℕ} (ur : Fin M → Fin n → ℝ) (ωs : Fin N → Fin n → ℝ) :
    complexFeatureMatrix (fun ℓ r ↦ (ur ℓ r : ℂ)) ωs = randomFeatureMatrix ur ωs := by
  ext ℓ k; simp [complexFeatureMatrix_apply, randomFeatureMatrix_apply]

/-- Component-wise vector random feature model `f̂ : ℂ^n → ℂ^m` (Eq. (4)–(5)):
`(f̂(u))_j = ∑_{k=1}^N c_k^{(j)} exp(i ⟨ω_k, u⟩)`. -/
@[expose] noncomputable def vecRFModel {N n m : ℕ} (ωs : Fin N → Fin n → ℝ)
    (C : Fin m → Fin N → ℂ) (u_vec : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun j ↦
    ∑ k : Fin N, C j k * Complex.exp (Complex.I * ∑ i : Fin n, (ωs k i : ℂ) * u_vec.ofLp i)

/-- Unapplied definitional expansion of `vecRFModel`. -/
theorem vecRFModel_def {N n m : ℕ} (ωs : Fin N → Fin n → ℝ) (C : Fin m → Fin N → ℂ) :
    vecRFModel ωs C = fun u_vec ↦ WithLp.toLp 2 fun j ↦ ∑ k : Fin N,
      C j k * Complex.exp (Complex.I * ∑ i : Fin n, (ωs k i : ℂ) * u_vec.ofLp i) := rfl

/-- Coordinatewise evaluation of `vecRFModel`. -/
@[simp, grind =] theorem vecRFModel_ofLp_apply {N n m : ℕ} (ωs : Fin N → Fin n → ℝ)
    (C : Fin m → Fin N → ℂ) (u_vec : EuclideanSpace ℂ (Fin n)) (j : Fin m) :
    (vecRFModel ωs C u_vec).ofLp j = ∑ k : Fin N,
      C j k * Complex.exp (Complex.I * ∑ i : Fin n, (ωs k i : ℂ) * u_vec.ofLp i) := rfl

/-- Min-norm interpolation coefficient matrix `Ĉ` trained on observed output samples
`v_train : Fin M → V` (Eq. (6)): `ĉ^{(j)} = A† [S_v(v_1)_j, ..., S_v(v_M)_j]ᵀ`. -/
@[expose] noncomputable def hatCoeffMatrix {U V : Type*} {M N n m : ℕ}
    (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (u_train : Fin M → U) (v_train : Fin M → V) (ωs : Fin N → Fin n → ℝ) :
    Fin m → Fin N → ℂ := fun j ↦
  moorePenroseMatrix (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs) *ᵥ
    fun ℓ ↦ (S_v (v_train ℓ)).ofLp j

/-- Unapplied definitional expansion of `hatCoeffMatrix`. -/
theorem hatCoeffMatrix_def {U V : Type*} {M N n m : ℕ}
    (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (u_train : Fin M → U) (v_train : Fin M → V) (ωs : Fin N → Fin n → ℝ) :
    hatCoeffMatrix S_u S_v u_train v_train ωs = fun j ↦
      moorePenroseMatrix (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs) *ᵥ
        fun ℓ ↦ (S_v (v_train ℓ)).ofLp j := rfl

/-- Row evaluation of `hatCoeffMatrix`. -/
@[simp, grind =] theorem hatCoeffMatrix_apply {U V : Type*} {M N n m : ℕ}
    (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (u_train : Fin M → U) (v_train : Fin M → V) (ωs : Fin N → Fin n → ℝ) (j : Fin m) :
    hatCoeffMatrix S_u S_v u_train v_train ωs j =
      moorePenroseMatrix (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs) *ᵥ
        fun ℓ ↦ (S_v (v_train ℓ)).ofLp j := rfl

/-- Oracle min-norm interpolation coefficient matrix `C̄` trained on the reduced map
`f = S_v ∘ G ∘ R_u` evaluated at `S_u(u_ℓ)` (Eq. (17)):
`c̄^{(j)} = A† [f_j(S_u(u_1)), ..., f_j(S_u(u_M))]ᵀ`. -/
@[expose] noncomputable def barCoeffMatrix {U V : Type*} {M N n m : ℕ}
    (G : U → V) (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U) (ωs : Fin N → Fin n → ℝ) :
    Fin m → Fin N → ℂ := fun j ↦
  moorePenroseMatrix (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs) *ᵥ
    fun ℓ ↦ (reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j

/-- Unapplied definitional expansion of `barCoeffMatrix`. -/
theorem barCoeffMatrix_def {U V : Type*} {M N n m : ℕ}
    (G : U → V) (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U) (ωs : Fin N → Fin n → ℝ) :
    barCoeffMatrix G S_u S_v R_u u_train ωs = fun j ↦
      moorePenroseMatrix (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs) *ᵥ
        fun ℓ ↦ (reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j := rfl

/-- Row evaluation of `barCoeffMatrix`. -/
@[simp, grind =] theorem barCoeffMatrix_apply {U V : Type*} {M N n m : ℕ}
    (G : U → V) (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U) (ωs : Fin N → Fin n → ℝ)
    (j : Fin m) :
    barCoeffMatrix G S_u S_v R_u u_train ωs j =
      moorePenroseMatrix (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs) *ᵥ
        fun ℓ ↦ (reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j := rfl

/-- Right-inverse identity `A * A† = 1` whenever `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η < 1`. -/
theorem mul_moorePenroseMatrix_eq_one {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℂ} {η : ℝ}
    (hη1 : 2 * η < 1) (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η) :
    A * moorePenroseMatrix A = 1 := by
  have hdet : IsUnit (A * Aᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_conjTranspose_of_gram_close hη1 hgram)
  rw [moorePenroseMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

/-- When `A A*` is invertible, the oracle random-feature interpolant
`f̄ = vecRFModel ωs (barCoeffMatrix ...)` agrees with `f = reducedOperatorMap G S_v R_u` on all
training sample vectors `S_u (u_train ℓ)`. -/
theorem vecRFModel_barCoeffMatrix_apply_sample {U V : Type*} {M N n m : ℕ}
    (G : U → V) (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U) (ωs : Fin N → Fin n → ℝ)
    {η : ℝ} (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ •
      (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs *
        (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs)ᴴ) - 1) ≤ 2 * η)
    (ℓ : Fin M) :
    vecRFModel ωs (barCoeffMatrix G S_u S_v R_u u_train ωs) (S_u (u_train ℓ)) =
      reducedOperatorMap G S_v R_u (S_u (u_train ℓ)) := by
  set A := complexFeatureMatrix (fun ℓ' i ↦ (S_u (u_train ℓ')).ofLp i) ωs
  ext j; rw [vecRFModel_ofLp_apply, barCoeffMatrix_apply]
  rw [show (∑ k : Fin N, (moorePenroseMatrix A *ᵥ
        fun ℓ' ↦ (reducedOperatorMap G S_v R_u (S_u (u_train ℓ'))).ofLp j) k *
        Complex.exp (Complex.I * ∑ i : Fin n, (ωs k i : ℂ) * (S_u (u_train ℓ)).ofLp i)) =
      (A *ᵥ (moorePenroseMatrix A *ᵥ
        fun ℓ' ↦ (reducedOperatorMap G S_v R_u (S_u (u_train ℓ'))).ofLp j)) ℓ by
      simp only [Matrix.mulVec, dotProduct, A, complexFeatureMatrix_apply]
      exact sum_congr rfl fun k _ ↦ mul_comm _ _,
    Matrix.mulVec_mulVec, mul_moorePenroseMatrix_eq_one hη1 hgram, Matrix.one_mulVec]

/-- Pointwise random feature recovery operator `R_v : ℂ^m → ((Fin d_v → ℝ) → ℂ)` solving the
min-norm interpolation problem `c^♯ = A_y† z` on output collocation points `ys`. -/
@[expose] noncomputable def rfRecovery {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ)
    (ωs_y : Fin N → Fin d_v → ℝ) (z : EuclideanSpace ℂ (Fin m)) (y : Fin d_v → ℝ) : ℂ :=
  ∑ k : Fin N, (moorePenroseMatrix (randomFeatureMatrix ys ωs_y) *ᵥ z.ofLp) k *
    Complex.exp (Complex.I * ∑ i : Fin d_v, (ωs_y k i : ℂ) * (y i : ℂ))

/-- Unapplied definitional expansion of `rfRecovery`. -/
theorem rfRecovery_def {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ) (ωs_y : Fin N → Fin d_v → ℝ) :
    rfRecovery ys ωs_y = fun z y ↦ ∑ k : Fin N,
      (moorePenroseMatrix (randomFeatureMatrix ys ωs_y) *ᵥ z.ofLp) k *
        Complex.exp (Complex.I * ∑ i : Fin d_v, (ωs_y k i : ℂ) * (y i : ℂ)) := rfl

/-- Pointwise evaluation of `rfRecovery`. -/
@[simp, grind =] theorem rfRecovery_apply {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ)
    (ωs_y : Fin N → Fin d_v → ℝ) (z : EuclideanSpace ℂ (Fin m)) (y : Fin d_v → ℝ) :
    rfRecovery ys ωs_y z y = ∑ k : Fin N,
      (moorePenroseMatrix (randomFeatureMatrix ys ωs_y) *ᵥ z.ofLp) k *
        Complex.exp (Complex.I * ∑ i : Fin d_v, (ωs_y k i : ℂ) * (y i : ℂ)) := rfl

/-- Linearity in the data vector `z`: `rfRecovery ys ωs_y z y - rfRecovery ys ωs_y z_hat y =
rfRecovery ys ωs_y (z - z_hat) y`. -/
theorem rfRecovery_sub {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ) (ωs_y : Fin N → Fin d_v → ℝ)
    (z z_hat : EuclideanSpace ℂ (Fin m)) (y : Fin d_v → ℝ) :
    rfRecovery ys ωs_y z y - rfRecovery ys ωs_y z_hat y = rfRecovery ys ωs_y (z - z_hat) y := by
  simp only [rfRecovery_apply, ← sum_sub_distrib, ← sub_mul, WithLp.ofLp_sub, Matrix.mulVec_sub,
    Pi.sub_apply]

/-- Interpolation property at output collocation points: when `‖N⁻¹ A_y A_y* - I_m‖₂ ≤ 2 η < 1`,
`rfRecovery ys ωs_y z (ys j) = z.ofLp j`. -/
theorem rfRecovery_collocation_eq {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ)
    (ωs_y : Fin N → Fin d_v → ℝ) {η : ℝ} (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix ys ωs_y * (randomFeatureMatrix ys ωs_y)ᴴ) - 1) ≤ 2 * η)
    (z : EuclideanSpace ℂ (Fin m)) (j : Fin m) : rfRecovery ys ωs_y z (ys j) = z.ofLp j := by
  rw [rfRecovery_apply, show (∑ k : Fin N,
      (moorePenroseMatrix (randomFeatureMatrix ys ωs_y) *ᵥ z.ofLp) k *
        Complex.exp (Complex.I * ∑ i : Fin d_v, (ωs_y k i : ℂ) * (ys j i : ℂ))) =
      (randomFeatureMatrix ys ωs_y *ᵥ
        (moorePenroseMatrix (randomFeatureMatrix ys ωs_y) *ᵥ z.ofLp)) j by
      simp only [Matrix.mulVec, dotProduct, randomFeatureMatrix_apply]
      exact sum_congr rfl fun k _ ↦ mul_comm _ _,
    Matrix.mulVec_mulVec, mul_moorePenroseMatrix_eq_one hη1 hgram, Matrix.one_mulVec]

private lemma norm_exp_inner_eq_one_ol {d : ℕ} (ω x : Fin d → ℝ) :
    ‖Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ))‖ = 1 := by
  have hcast : (∑ j : Fin d, (ω j : ℂ) * (x j : ℂ)) = ((∑ j : Fin d, ω j * x j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_exp_I_mul_ofReal]

private lemma continuous_rfRecovery {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ)
    (ωs_y : Fin N → Fin d_v → ℝ) (z : EuclideanSpace ℂ (Fin m)) :
    Continuous (rfRecovery ys ωs_y z) := by
  rw [rfRecovery_def]; fun_prop

/-- `rfRecovery ys ωs_y z` belongs to `MemLp _ 2 (volume.restrict D_V)` whenever
`volume D_V ≠ ⊤`. -/
theorem memLp_rfRecovery {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ) (ωs_y : Fin N → Fin d_v → ℝ)
    {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤) (z : EuclideanSpace ℂ (Fin m)) :
    MemLp (rfRecovery ys ωs_y z) 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) := by
  have : IsFiniteMeasure ((volume : Measure (Fin d_v → ℝ)).restrict D_V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin.lt_top⟩
  refine MemLp.of_bound (continuous_rfRecovery ys ωs_y z).aestronglyMeasurable
    (∑ k : Fin N, ‖(moorePenroseMatrix (randomFeatureMatrix ys ωs_y) *ᵥ z.ofLp) k‖)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [rfRecovery_apply]
  exact (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ by
    rw [norm_mul, norm_exp_inner_eq_one_ol, mul_one])

/-- Random feature recovery operator `R_v : EuclideanSpace ℂ (Fin m) → Lp ℂ 2 (volume.restrict D_V)`
mapping `z` to the `L²(D_V)` equivalence class of `rfRecovery ys ωs_y z`. -/
noncomputable def rfRecoveryLp {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ)
    (ωs_y : Fin N → Fin d_v → ℝ) {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    (z : EuclideanSpace ℂ (Fin m)) : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) :=
  (memLp_rfRecovery ys ωs_y hD_fin z).toLp (rfRecovery ys ωs_y z)

/-- Almost-everywhere equality between `rfRecoveryLp` and `rfRecovery` on `D_V`. -/
theorem rfRecoveryLp_coeFn {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ) (ωs_y : Fin N → Fin d_v → ℝ)
    {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤) (z : EuclideanSpace ℂ (Fin m)) :
    rfRecoveryLp ys ωs_y hD_fin z =ᵐ[(volume : Measure (Fin d_v → ℝ)).restrict D_V]
      rfRecovery ys ωs_y z := (memLp_rfRecovery ys ωs_y hD_fin z).coeFn_toLp

/-- Squared `L²(D_V)` distance between `rfRecoveryLp` outputs equals the Lebesgue integral over
`D_V` of the squared pointwise difference. -/
theorem norm_rfRecoveryLp_sub_sq_eq {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ)
    (ωs_y : Fin N → Fin d_v → ℝ) {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    (z z_hat : EuclideanSpace ℂ (Fin m)) :
    ‖rfRecoveryLp ys ωs_y hD_fin z - rfRecoveryLp ys ωs_y hD_fin z_hat‖ ^ 2 =
      ∫ y in D_V, ‖rfRecovery ys ωs_y z y - rfRecovery ys ωs_y z_hat y‖ ^ 2 := by
  let μ : Measure (Fin d_v → ℝ) := (volume : Measure (Fin d_v → ℝ)).restrict D_V
  have h1 : ‖rfRecoveryLp ys ωs_y hD_fin z - rfRecoveryLp ys ωs_y hD_fin z_hat‖ ^ 2 =
      ∫ y, ‖(rfRecoveryLp ys ωs_y hD_fin z - rfRecoveryLp ys ωs_y hD_fin z_hat) y‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change Complex.re (∫ y, inner ℂ
      ((rfRecoveryLp ys ωs_y hD_fin z - rfRecoveryLp ys ωs_y hD_fin z_hat) y)
      ((rfRecoveryLp ys ωs_y hD_fin z - rfRecoveryLp ys ωs_y hD_fin z_hat) y) ∂μ) = _
    rw [← RCLike.re_to_complex, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, RCLike.re_to_complex, Complex.mul_re]
    simp only [Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  rw [h1]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (rfRecoveryLp ys ωs_y hD_fin z) (rfRecoveryLp ys ωs_y hD_fin z_hat),
    (memLp_rfRecovery ys ωs_y hD_fin z).coeFn_toLp,
    (memLp_rfRecovery ys ωs_y hD_fin z_hat).coeFn_toLp] with y hsub hz1 hz2
  rw [Pi.sub_apply] at hsub; rw [hsub]; dsimp only [rfRecoveryLp]; rw [hz1, hz2]

end Framework

/-! ### Lemma 4.1: Bound on Approximation Error (`operator_lemma1`) -/

section ApproximationErrorLemma

/-- **Lemma 4.1 (`operator_lemma1`, Bound on Approximation Error).**
For a Lipschitz operator `G : U → V` with constant `L_G`, `f = reducedOperatorMap G S_v R_u`, and
`v = G (R_u (S_u u))`, the approximation error satisfies
`‖G u - rfOperatorSurrogate R_v f S_u u‖ ≤ L_G * ‖u - R_u (S_u u)‖ + ‖v - R_v (S_v v)‖`. -/
theorem norm_sub_rfOperatorSurrogate_reduced_le {U V : Type*} [SeminormedAddCommGroup U]
    [SeminormedAddCommGroup V] {n m : ℕ} {L_G : ℝ} {G : U → V} (hG : IsLipschitzOperator L_G G)
    (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (R_v : EuclideanSpace ℂ (Fin m) → V) (u : U) :
    ‖G u - rfOperatorSurrogate R_v (reducedOperatorMap G S_v R_u) S_u u‖ ≤
      L_G * ‖u - R_u (S_u u)‖ + ‖G (R_u (S_u u)) - R_v (S_v (G (R_u (S_u u))))‖ := by
  have htri : ‖G u - rfOperatorSurrogate R_v (reducedOperatorMap G S_v R_u) S_u u‖ ≤
      ‖G u - G (R_u (S_u u))‖ + ‖G (R_u (S_u u)) - R_v (S_v (G (R_u (S_u u))))‖ := by
    rw [rfOperatorSurrogate_apply, reducedOperatorMap_apply]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact htri.trans (add_le_add_left (hG u (R_u (S_u u))) _)

end ApproximationErrorLemma

/-! ### Lemma 4.2: Bound on Estimation Error (`operator_lemma2`) -/

section EstimationErrorLemma

private lemma pointSetDist_nonneg {M : ℕ} (hM : 0 < M) {E : Type*} [PseudoMetricSpace E]
    (us : Fin M → E) (u' : E) : 0 ≤ ⨅ ℓ : Fin M, dist (us ℓ) u' := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; exact le_ciInf fun _ ↦ dist_nonneg

private lemma exists_dist_eq_pointSetDist {M : ℕ} (hM : 0 < M) {E : Type*} [PseudoMetricSpace E]
    (us : Fin M → E) (u' : E) :
    ∃ ℓ : Fin M, dist (us ℓ) u' = ⨅ ℓ' : Fin M, dist (us ℓ') u' := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; exact exists_eq_ciInf_of_finite

private lemma continuous_pointSetDist {M : ℕ} (hM : 0 < M) {E : Type*} [PseudoMetricSpace E]
    (us : Fin M → E) : Continuous (fun u' : E ↦ ⨅ ℓ : Fin M, dist (us ℓ) u') := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_dist_eq_pointSetDist hM us u₁
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_dist_eq_pointSetDist hM us u₂
  have h1 : (⨅ ℓ : Fin M, dist (us ℓ) u₁) ≤ (⨅ ℓ : Fin M, dist (us ℓ) u₂) + dist u₁ u₂ :=
    (ciInf_le (Finite.bddBelow_range _) ℓ₂).trans
      ((dist_triangle (us ℓ₂) u₂ u₁).trans_eq (by rw [hℓ₂, dist_comm]))
  have h2 : (⨅ ℓ : Fin M, dist (us ℓ) u₂) ≤ (⨅ ℓ : Fin M, dist (us ℓ) u₁) + dist u₁ u₂ :=
    (ciInf_le (Finite.bddBelow_range _) ℓ₁).trans
      ((dist_triangle (us ℓ₁) u₁ u₂).trans_eq (by rw [hℓ₁]))
  exact ⟨by linarith, by linarith⟩

/-- Fill-in distance `h_u = sup_{u' ∈ U_set} inf_{ℓ ∈ [M]} dist(u_ℓ, u')` of training sample
vectors `us : Fin M → E` in `U_set : Set E` (Section 4, Eq. (13)). -/
@[expose] noncomputable def euclidFillInDistance {M : ℕ} {E : Type*} [PseudoMetricSpace E]
    (U_set : Set E) (us : Fin M → E) : ℝ :=
  sSup ((fun u' ↦ ⨅ ℓ : Fin M, dist (us ℓ) u') '' U_set)

/-- Unapplied definitional expansion of `euclidFillInDistance`. -/
theorem euclidFillInDistance_def {M : ℕ} {E : Type*} [PseudoMetricSpace E]
    (U_set : Set E) (us : Fin M → E) :
    euclidFillInDistance U_set us = sSup ((fun u' ↦ ⨅ ℓ : Fin M, dist (us ℓ) u') '' U_set) := rfl

/-- Nonnegativity of `euclidFillInDistance` whenever `0 < M` and `U_set` is compact. -/
theorem euclidFillInDistance_nonneg {M : ℕ} (hM : 0 < M) {E : Type*} [PseudoMetricSpace E]
    {U_set : Set E} (hU : IsCompact U_set) (us : Fin M → E) :
    0 ≤ euclidFillInDistance U_set us := by
  rcases U_set.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp [euclidFillInDistance_def]
  · exact (pointSetDist_nonneg hM us u₀).trans (le_csSup
      (hU.image (continuous_pointSetDist hM us)).bddAbove (Set.mem_image_of_mem _ hu₀))

/-- For a compact set `U_set` and `0 < M`, every `u' ∈ U_set` lies within distance
`euclidFillInDistance U_set us` of at least one training sample `us ℓ`. -/
theorem exists_dist_le_euclidFillInDistance {M : ℕ} (hM : 0 < M) {E : Type*}
    [PseudoMetricSpace E] {U_set : Set E} (hU : IsCompact U_set) (us : Fin M → E)
    {u' : E} (hu' : u' ∈ U_set) : ∃ ℓ : Fin M, dist (us ℓ) u' ≤ euclidFillInDistance U_set us := by
  obtain ⟨ℓ, hℓ⟩ := exists_dist_eq_pointSetDist hM us u'
  exact ⟨ℓ, hℓ.trans_le (le_csSup (hU.image (continuous_pointSetDist hM us)).bddAbove
    (Set.mem_image_of_mem _ hu'))⟩

private lemma ciSup_fin_nonneg {m : ℕ} {g : Fin m → ℝ} (hg : ∀ j, 0 ≤ g j) :
    0 ≤ ⨆ j : Fin m, g j := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Real.iSup_of_isEmpty]
  · exact (hg ⟨0, hm⟩).trans (le_ciSup (Finite.bddAbove_range _) (⟨0, hm⟩ : Fin m))

/-- `L²(D_V)` stability bound for the random feature recovery operator `rfRecovery` (Eq. (15)):
`∫ y in D_V, ‖rfRecovery ys ωs_y z y - rfRecovery ys ωs_y z_hat y‖ ^ 2 ≤`
`N * volume.real D_V * matrixL2Norm (moorePenroseMatrix A_y) ^ 2 * ‖z - z_hat‖ ^ 2`. -/
theorem lintegral_norm_rfRecovery_sub_sq_le {d_v m N : ℕ} (ys : Fin m → Fin d_v → ℝ)
    (ωs_y : Fin N → Fin d_v → ℝ) {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    (z z_hat : EuclideanSpace ℂ (Fin m)) :
    ∫ y in D_V, ‖rfRecovery ys ωs_y z y - rfRecovery ys ωs_y z_hat y‖ ^ 2 ≤ (N : ℝ) *
      volume.real D_V * matrixL2Norm (moorePenroseMatrix (randomFeatureMatrix ys ωs_y)) ^ 2 *
      ‖z - z_hat‖ ^ 2 := by
  let μ : Measure (Fin d_v → ℝ) := (volume : Measure (Fin d_v → ℝ)).restrict D_V
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin.lt_top⟩
  have hμ_univ : μ.real Set.univ = volume.real D_V := by simp [μ, Measure.real]
  set A_y := randomFeatureMatrix ys ωs_y
  set B : ℝ := (N : ℝ) * matrixL2Norm (moorePenroseMatrix A_y) ^ 2 * ‖z - z_hat‖ ^ 2
  have hpt : ∀ y : Fin d_v → ℝ, ‖rfRecovery ys ωs_y z y - rfRecovery ys ωs_y z_hat y‖ ^ 2 ≤ B :=
    fun y ↦ by
      rw [rfRecovery_sub, rfRecovery_apply]
      have hnorm1 : ‖∑ k : Fin N, (moorePenroseMatrix A_y *ᵥ (z - z_hat).ofLp) k *
            Complex.exp (Complex.I * ∑ i : Fin d_v, (ωs_y k i : ℂ) * (y i : ℂ))‖ ≤
          ∑ k : Fin N, ‖(moorePenroseMatrix A_y *ᵥ (z - z_hat).ofLp) k‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ by
          rw [norm_mul, norm_exp_inner_eq_one_ol, mul_one])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ))
        (fun k ↦ ‖(moorePenroseMatrix A_y *ᵥ (z - z_hat).ofLp) k‖)
      simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hcs
      have hvec : ∑ k : Fin N, ‖(moorePenroseMatrix A_y *ᵥ (z - z_hat).ofLp) k‖ ^ 2 ≤
          matrixL2Norm (moorePenroseMatrix A_y) ^ 2 * ‖z - z_hat‖ ^ 2 := by
        rw [show ∑ k : Fin N, ‖(moorePenroseMatrix A_y *ᵥ (z - z_hat).ofLp) k‖ ^ 2 =
            ‖Matrix.toEuclideanLin (moorePenroseMatrix A_y) (z - z_hat)‖ ^ 2 by
          rw [EuclideanSpace.norm_sq_eq]; rfl]
        exact (pow_le_pow_left₀ (norm_nonneg _)
          (norm_toEuclideanLin_le_matrixL2Norm (moorePenroseMatrix A_y) (z - z_hat)) 2).trans_eq
          (mul_pow _ _ 2)
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm1 2).trans (hcs.trans (by
        dsimp only [B]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hvec (Nat.cast_nonneg N)))
  have hint : Integrable (fun y ↦ ‖rfRecovery ys ωs_y z y - rfRecovery ys ωs_y z_hat y‖ ^ 2) μ :=
    Integrable.of_bound (((continuous_rfRecovery ys ωs_y z).sub
      (continuous_rfRecovery ys ωs_y z_hat)).norm.pow 2).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
  refine (integral_mono hint (integrable_const B) hpt).trans_eq ?_
  rw [integral_const, smul_eq_mul, hμ_univ]; dsimp only [B]; ring

/-- Min-norm interpolation coefficient perturbation bound (Eq. (19)):
`∑ j, ∑ k, ‖C_bar j k - C_hat j k‖ ^ 2 ≤ matrixL2Norm (moorePenroseMatrix A) ^ 2 *`
`‖S_v‖ ^ 2 * L_G ^ 2 * ∑ ℓ, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖ ^ 2`. -/
theorem sum_norm_barCoeffMatrix_sub_hatCoeffMatrix_sq_le {U V : Type*}
    [SeminormedAddCommGroup U] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {M N n m : ℕ} {L_G : ℝ} {G : U → V} (hG : IsLipschitzOperator L_G G)
    (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V →L[ℝ] EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U) (v_train : Fin M → V)
    (hv_train : ∀ ℓ : Fin M, v_train ℓ = G (u_train ℓ)) (ωs : Fin N → Fin n → ℝ) :
    ∑ j : Fin m, ∑ k : Fin N,
      ‖barCoeffMatrix G S_u S_v R_u u_train ωs j k -
        hatCoeffMatrix S_u S_v u_train v_train ωs j k‖ ^ 2 ≤
      matrixL2Norm (moorePenroseMatrix
        (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs)) ^ 2 *
        ‖S_v‖ ^ 2 * L_G ^ 2 *
        ∑ ℓ : Fin M, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖ ^ 2 := by
  set A := complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs
  have hrow : ∀ j : Fin m,
      ∑ k : Fin N, ‖barCoeffMatrix G S_u S_v R_u u_train ωs j k -
          hatCoeffMatrix S_u S_v u_train v_train ωs j k‖ ^ 2 ≤
        matrixL2Norm (moorePenroseMatrix A) ^ 2 * ∑ ℓ : Fin M,
          ‖(reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j -
            (S_v (v_train ℓ)).ofLp j‖ ^ 2 := fun j ↦ by
    let d_j : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 fun ℓ ↦
      (reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j - (S_v (v_train ℓ)).ofLp j
    have hsq1 : ∑ k : Fin N, ‖barCoeffMatrix G S_u S_v R_u u_train ωs j k -
          hatCoeffMatrix S_u S_v u_train v_train ωs j k‖ ^ 2 =
        ‖Matrix.toEuclideanLin (moorePenroseMatrix A) d_j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine sum_congr rfl fun k _ ↦ ?_
      rw [barCoeffMatrix_apply, hatCoeffMatrix_apply]
      change ‖(moorePenroseMatrix A *ᵥ
          (fun ℓ ↦ (reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j) -
        moorePenroseMatrix A *ᵥ (fun ℓ ↦ (S_v (v_train ℓ)).ofLp j)) k‖ ^ 2 =
        ‖(Matrix.toEuclideanLin (moorePenroseMatrix A) d_j).ofLp k‖ ^ 2
      rw [← Matrix.mulVec_sub]; rfl
    rw [hsq1, ← EuclideanSpace.norm_sq_eq d_j]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le_matrixL2Norm (moorePenroseMatrix A) d_j) 2).trans_eq (mul_pow _ _ 2)
  have hsample : ∀ ℓ : Fin M,
      ‖reducedOperatorMap G S_v R_u (S_u (u_train ℓ)) - S_v (v_train ℓ)‖ ^ 2 ≤
        ‖S_v‖ ^ 2 * L_G ^ 2 * ‖u_train ℓ - R_u (S_u (u_train ℓ))‖ ^ 2 := fun ℓ ↦ by
    rw [reducedOperatorMap_apply, hv_train ℓ, ← map_sub]
    have h1 : ‖S_v (G (R_u (S_u (u_train ℓ))) - G (u_train ℓ))‖ ≤
        ‖S_v‖ * (L_G * ‖u_train ℓ - R_u (S_u (u_train ℓ))‖) :=
      (S_v.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (by rw [norm_sub_rev]; exact hG (u_train ℓ) (R_u (S_u (u_train ℓ)))) (norm_nonneg S_v))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
  refine (sum_le_sum fun j _ ↦ hrow j).trans ?_
  rw [← mul_sum, sum_comm, show ∑ ℓ : Fin M, ∑ j : Fin m,
      ‖(reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j - (S_v (v_train ℓ)).ofLp j‖ ^ 2 =
    ∑ ℓ : Fin M, ‖reducedOperatorMap G S_v R_u (S_u (u_train ℓ)) - S_v (v_train ℓ)‖ ^ 2 from
      sum_congr rfl fun ℓ _ ↦ (EuclideanSpace.norm_sq_eq
        (reducedOperatorMap G S_v R_u (S_u (u_train ℓ)) - S_v (v_train ℓ))).symm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun ℓ _ ↦ hsample ℓ) (sq_nonneg _)).trans_eq ?_
  rw [← mul_sum]; ring

private lemma pos_N_of_gram_close_ol {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℂ} {η : ℝ}
    (hm : 0 < m) (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η) : 0 < N := by
  by_contra hN0
  obtain rfl := Nat.eq_zero_of_not_pos hN0
  have heig := abs_eigenvalues_randomFeatureGram_sub_one_le hgram ⟨0, hm⟩
  have hzero : (isHermitian_scaledGram A).eigenvalues ⟨0, hm⟩ = 0 := by
    simp [Matrix.IsHermitian.eigenvalues_eq]
  rw [hzero] at heig; norm_num at heig; linarith

/-- **Lemma 4.2 (`operator_lemma2`, deterministic squared estimation error bound).**
Under `0 < M`, `S_u u ∈ U_set` (`IsCompact U_set`), component-wise Lipschitz bounds `L, L_bar`
for `f = reducedOperatorMap G S_v R_u` and `f_bar = vecRFModel ωs_u (barCoeffMatrix ...)`, and
Gram matrix spectral concentration `‖N⁻¹ A_y A_y* - I_m‖₂ ≤ 2 η` and `‖N⁻¹ A A* - I_M‖₂ ≤ 2 η`
with `2 * η < 1`, bounds `‖R_v (f (S_u u)) - R_v (f_hat (S_u u))‖_{L²(D_V)}²`. -/
theorem norm_rfOperator_reduced_sub_hat_sq_le {U : Type*} [SeminormedAddCommGroup U]
    {d_v M N n m : ℕ} {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    (ys : Fin m → Fin d_v → ℝ) (ωs_y : Fin N → Fin d_v → ℝ) {L_G η : ℝ} (hη1 : 2 * η < 1)
    {G : U → Lp ℂ 2 ((volume : Measure (Fin d_v →
      ℝ)).restrict D_V)} (hG : IsLipschitzOperator L_G G)
    (S_u : U → EuclideanSpace ℂ (Fin n))
    (S_v : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (hM : 0 < M) (u_train : Fin M → U)
    (v_train : Fin M → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V))
    (hv_train : ∀ ℓ : Fin M, v_train ℓ = G (u_train ℓ)) (ωs_u : Fin N → Fin n → ℝ)
    {U_set : Set (EuclideanSpace ℂ (Fin n))} (hU : IsCompact U_set) {u : U} (hu_mem : S_u u ∈ U_set)
    {L L_bar : Fin m → ℝ} (hL_nn : ∀ j, 0 ≤ L j) (hL_bar_nn : ∀ j, 0 ≤ L_bar j)
    (hf : IsComponentLipschitzOnReal L (reducedOperatorMap G S_v R_u))
    (hf_bar : IsComponentLipschitzOnReal L_bar
      (vecRFModel ωs_u (barCoeffMatrix G S_u S_v R_u u_train ωs_u)))
    (hu_real : ∀ i : Fin n, ((S_u u).ofLp i).im = 0)
    (hu_train_real : ∀ (ℓ : Fin M) (i : Fin n), ((S_u (u_train ℓ)).ofLp i).im = 0)
    (hgram_y : matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix ys ωs_y * (randomFeatureMatrix ys ωs_y)ᴴ) - 1) ≤ 2 * η)
    (hgram_u : matrixL2Norm ((N : ℂ)⁻¹ •
      (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u *
        (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u)ᴴ) - 1) ≤ 2 * η) :
    ‖rfOperatorSurrogate (rfRecoveryLp ys ωs_y hD_fin) (reducedOperatorMap G S_v R_u) S_u u -
      rfOperatorSurrogate (rfRecoveryLp ys ωs_y hD_fin)
        (vecRFModel ωs_u (hatCoeffMatrix S_u S_v u_train v_train ωs_u)) S_u u‖ ^ 2 ≤
      (volume.real D_V / (1 - 2 * η)) *
        (4 * (m : ℝ) * euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) ^ 2 *
          (⨆ j : Fin m, (L j + L_bar j)) ^ 2 + 2 * ‖S_v‖ ^ 2 * L_G ^ 2 * (M : ℝ) / (1 - 2 * η) *
          (⨆ ℓ : Fin M, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖) ^ 2) := by
  have hN : 0 < N := pos_N_of_gram_close_ol hM hη1 hgram_u
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1m2η_pos : 0 < 1 - 2 * η := by linarith
  set f := reducedOperatorMap G S_v R_u
  set f_bar := vecRFModel ωs_u (barCoeffMatrix G S_u S_v R_u u_train ωs_u)
  set f_hat := vecRFModel ωs_u (hatCoeffMatrix S_u S_v u_train v_train ωs_u)
  set z := f (S_u u); set z_bar := f_bar (S_u u); set z_hat := f_hat (S_u u)
  set h_u := euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ))
  set S_L := ⨆ j : Fin m, (L j + L_bar j)
  set E_u := ⨆ ℓ : Fin M, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖
  have hhu_nn : 0 ≤ h_u := euclidFillInDistance_nonneg hM hU _
  have hSL_nn : 0 ≤ S_L := ciSup_fin_nonneg fun j ↦ add_nonneg (hL_nn j) (hL_bar_nn j)
  have hEu_nn : 0 ≤ E_u := ciSup_fin_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_dist_le_euclidFillInDistance hM hU (fun ℓ ↦ S_u (u_train ℓ)) hu_mem
  have hdist_u : ‖S_u u - S_u (u_train ℓ₀)‖ ≤ h_u := by rwa [dist_eq_norm, norm_sub_rev] at hℓ₀
  have hinterp : f_bar (S_u (u_train ℓ₀)) = f (S_u (u_train ℓ₀)) :=
    vecRFModel_barCoeffMatrix_apply_sample G S_u S_v R_u u_train ωs_u hη1 hgram_u ℓ₀
  have hterm1 : ∑ j : Fin m, ‖z.ofLp j - z_bar.ofLp j‖ ^ 2 ≤ 2 * (m : ℝ) * h_u ^ 2 * S_L ^ 2 := by
    have hj_bd : ∀ j : Fin m, ‖z.ofLp j - z_bar.ofLp j‖ ^ 2 ≤ 2 * (h_u * S_L) ^ 2 := fun j ↦ by
      have h1 : ‖(f (S_u u)).ofLp j - (f_bar (S_u u)).ofLp j‖ ≤
          ‖(f (S_u u)).ofLp j - (f (S_u (u_train ℓ₀))).ofLp j‖ +
            ‖(f_bar (S_u (u_train ℓ₀))).ofLp j - (f_bar (S_u u)).ofLp j‖ := by
        rw [hinterp]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 := (hf j (S_u u) (S_u (u_train ℓ₀)) hu_real (hu_train_real ℓ₀)).trans
        (mul_le_mul_of_nonneg_left hdist_u (hL_nn j))
      have h3 := (hf_bar j (S_u u) (S_u (u_train ℓ₀)) hu_real (hu_train_real ℓ₀)).trans
        (mul_le_mul_of_nonneg_left hdist_u (hL_bar_nn j))
      rw [← norm_sub_rev (f_bar _ |>.ofLp j)] at h3
      have hle_S : (L j + L_bar j) * h_u ≤ h_u * S_L :=
        (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
          (le_ciSup (Finite.bddAbove_range (fun j ↦ L j + L_bar j)) j) hhu_nn)
      have htri : ‖z.ofLp j - z_bar.ofLp j‖ ≤ h_u * S_L := by dsimp only [z, z_bar]; linarith
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (h_u * S_L)]
    exact (sum_le_sum fun j _ ↦ hj_bd j).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  set A := complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u
  have hMP_u := matrixL2Norm_moorePenroseMatrix_sq_le hη1 hgram_u
  have hterm2 : ∑ j : Fin m, ‖z_bar.ofLp j - z_hat.ofLp j‖ ^ 2 ≤
      ‖S_v‖ ^ 2 * L_G ^ 2 * (M : ℝ) / (1 - 2 * η) * E_u ^ 2 := by
    have hj_cs : ∀ j : Fin m, ‖z_bar.ofLp j - z_hat.ofLp j‖ ^ 2 ≤
        (N : ℝ) * ∑ k : Fin N, ‖barCoeffMatrix G S_u S_v R_u u_train ωs_u j k -
          hatCoeffMatrix S_u S_v u_train v_train ωs_u j k‖ ^ 2 := fun j ↦ by
      dsimp only [z_bar, z_hat, f_bar, f_hat]
      rw [vecRFModel_ofLp_apply, vecRFModel_ofLp_apply, ← sum_sub_distrib]
      have hu_eq : ∀ i : Fin n, (S_u u).ofLp i = (((S_u u).ofLp i).re : ℂ) :=
        fun i ↦ Complex.ext rfl (by simp [hu_real i])
      have hnorm : ‖∑ k : Fin N, (barCoeffMatrix G S_u S_v R_u u_train ωs_u j k *
            Complex.exp (Complex.I * ∑ i : Fin n, (ωs_u k i : ℂ) * (S_u u).ofLp i) -
          hatCoeffMatrix S_u S_v u_train v_train ωs_u j k *
            Complex.exp (Complex.I * ∑ i : Fin n, (ωs_u k i : ℂ) * (S_u u).ofLp i))‖ ≤
          ∑ k : Fin N, ‖barCoeffMatrix G S_u S_v R_u u_train ωs_u j k -
            hatCoeffMatrix S_u S_v u_train v_train ωs_u j k‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ by
          rw [← sub_mul, norm_mul, show ‖Complex.exp (Complex.I *
              ∑ i : Fin n, (ωs_u k i : ℂ) * (S_u u).ofLp i)‖ = 1 by
            rw [show (∑ i : Fin n, (ωs_u k i : ℂ) * (S_u u).ofLp i) =
                ((∑ i : Fin n, ωs_u k i * ((S_u u).ofLp i).re : ℝ) : ℂ) by
              rw [Complex.ofReal_sum]
              exact sum_congr rfl fun i _ ↦ by rw [Complex.ofReal_mul, ← hu_eq i],
              Complex.norm_exp_I_mul_ofReal], mul_one])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ))
        (fun k ↦ ‖barCoeffMatrix G S_u S_v R_u u_train ωs_u j k -
          hatCoeffMatrix S_u S_v u_train v_train ωs_u j k‖)
      simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
    have hcoeff := sum_norm_barCoeffMatrix_sub_hatCoeffMatrix_sq_le hG S_u S_v R_u u_train
      v_train hv_train ωs_u
    have hsum_Eu : ∑ ℓ : Fin M, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖ ^ 2 ≤ (M : ℝ) * E_u ^ 2 :=
      (sum_le_sum fun ℓ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (le_ciSup
        (Finite.bddAbove_range (fun ℓ ↦ ‖u_train ℓ - R_u (S_u (u_train ℓ))‖)) ℓ) 2).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    refine ((sum_le_sum fun j _ ↦ hj_cs j).trans_eq (mul_sum _ _ _).symm).trans ?_
    refine (mul_le_mul_of_nonneg_left (hcoeff.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMP_u (sq_nonneg _)) (sq_nonneg _)) hsum_Eu
      (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))) hN_pos.le).trans_eq ?_
    field_simp [hN_pos.ne', h1m2η_pos.ne']
  have hz_sq : ‖z - z_hat‖ ^ 2 ≤ 4 * (m : ℝ) * h_u ^ 2 * S_L ^ 2 +
      2 * ‖S_v‖ ^ 2 * L_G ^ 2 * (M : ℝ) / (1 - 2 * η) * E_u ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : ∀ j : Fin m, ‖z.ofLp j - z_hat.ofLp j‖ ^ 2 ≤
        2 * ‖z.ofLp j - z_bar.ofLp j‖ ^ 2 + 2 * ‖z_bar.ofLp j - z_hat.ofLp j‖ ^ 2 := fun j ↦ by
      have htri := norm_sub_le_norm_sub_add_norm_sub (z.ofLp j) (z_bar.ofLp j) (z_hat.ofLp j)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg (‖z.ofLp j - z_bar.ofLp j‖ - ‖z_bar.ofLp j - z_hat.ofLp j‖)]
    have hsum := (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hsplit j).trans_eq
      (by rw [sum_add_distrib, ← mul_sum, ← mul_sum])
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    exact hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hterm1 zero_le_two)
      (mul_le_mul_of_nonneg_left hterm2 zero_le_two)).trans_eq (by ring))
  have hMP_y := matrixL2Norm_moorePenroseMatrix_sq_le hη1 hgram_y
  rw [rfOperatorSurrogate_apply, rfOperatorSurrogate_apply,
    norm_rfRecoveryLp_sub_sq_eq ys ωs_y hD_fin z z_hat]
  refine (lintegral_norm_rfRecovery_sub_sq_le ys ωs_y hD_fin z z_hat).trans (mul_le_mul ?_ hz_sq
    (sq_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left hMP_y (by positivity)).trans_eq (by
    field_simp [hN_pos.ne', h1m2η_pos.ne'])

/-- **Lemma 4.2 (`operator_lemma2`, unsquared deterministic estimation error bound, Eq. (18)).**
Takes square roots of `norm_rfOperator_reduced_sub_hat_sq_le`. -/
theorem norm_rfOperator_reduced_sub_hat_le {U : Type*} [SeminormedAddCommGroup U]
    {d_v M N n m : ℕ} {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    (ys : Fin m → Fin d_v → ℝ) (ωs_y : Fin N → Fin d_v → ℝ)
    {L_G η : ℝ} (hLG : 0 ≤ L_G) (hη1 : 2 * η < 1)
    {G : U → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V)}
    (hG : IsLipschitzOperator L_G G) (S_u : U → EuclideanSpace ℂ (Fin n))
    (S_v : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (hM : 0 < M) (u_train : Fin M → U)
    (v_train : Fin M → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V))
    (hv_train : ∀ ℓ : Fin M, v_train ℓ = G (u_train ℓ)) (ωs_u : Fin N → Fin n → ℝ)
    {U_set : Set (EuclideanSpace ℂ (Fin n))} (hU : IsCompact U_set) {u : U} (hu_mem : S_u u ∈ U_set)
    {L L_bar : Fin m → ℝ} (hL_nn : ∀ j, 0 ≤ L j) (hL_bar_nn : ∀ j, 0 ≤ L_bar j)
    (hf : IsComponentLipschitzOnReal L (reducedOperatorMap G S_v R_u))
    (hf_bar : IsComponentLipschitzOnReal L_bar
      (vecRFModel ωs_u (barCoeffMatrix G S_u S_v R_u u_train ωs_u)))
    (hu_real : ∀ i : Fin n, ((S_u u).ofLp i).im = 0)
    (hu_train_real : ∀ (ℓ : Fin M) (i : Fin n), ((S_u (u_train ℓ)).ofLp i).im = 0)
    (hgram_y : matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix ys ωs_y * (randomFeatureMatrix ys ωs_y)ᴴ) - 1) ≤ 2 * η)
    (hgram_u : matrixL2Norm ((N : ℂ)⁻¹ •
      (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u *
        (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u)ᴴ) - 1) ≤ 2 * η) :
    ‖rfOperatorSurrogate (rfRecoveryLp ys ωs_y hD_fin) (reducedOperatorMap G S_v R_u) S_u u -
      rfOperatorSurrogate (rfRecoveryLp ys ωs_y hD_fin)
        (vecRFModel ωs_u (hatCoeffMatrix S_u S_v u_train v_train ωs_u)) S_u u‖ ≤
      Real.sqrt (volume.real D_V / (1 - 2 * η)) *
        (2 * Real.sqrt m * euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) *
          (⨆ j : Fin m, (L j + L_bar j)) + Real.sqrt 2 * ‖S_v‖ * L_G * Real.sqrt M /
          Real.sqrt (1 - 2 * η) * (⨆ ℓ : Fin M, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖)) := by
  have h1m2η_pos : 0 < 1 - 2 * η := by linarith
  set h_u := euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ))
  set S_L := ⨆ j : Fin m, (L j + L_bar j)
  set E_u := ⨆ ℓ : Fin M, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖
  have hhu_nn : 0 ≤ h_u := euclidFillInDistance_nonneg hM hU _
  have hSL_nn : 0 ≤ S_L := ciSup_fin_nonneg fun j ↦ add_nonneg (hL_nn j) (hL_bar_nn j)
  have hEu_nn : 0 ≤ E_u := ciSup_fin_nonneg fun _ ↦ norm_nonneg _
  have hsq := norm_rfOperator_reduced_sub_hat_sq_le hD_fin ys ωs_y hη1 hG S_u S_v R_u
    hM u_train v_train hv_train ωs_u hU hu_mem hL_nn hL_bar_nn hf hf_bar hu_real hu_train_real
    hgram_y hgram_u
  refine ((Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_mul (by positivity) _)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  set a : ℝ := 2 * Real.sqrt m * h_u * S_L
  set b : ℝ := Real.sqrt 2 * ‖S_v‖ * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η) * E_u
  rw [show 4 * (m : ℝ) * h_u ^ 2 * S_L ^ 2 = a ^ 2 by
        dsimp only [a]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring,
      show 2 * ‖S_v‖ ^ 2 * L_G ^ 2 * (M : ℝ) / (1 - 2 * η) * E_u ^ 2 = b ^ 2 by
        dsimp only [b]; rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt h1m2η_pos.le]]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [mul_nonneg (by positivity : 0 ≤ a) (by positivity : 0 ≤ b)]⟩

/-- **Lemma 4.2 (`operator_lemma2`, high-probability estimation error bound on Lipschitz event).**
When the output collocation points `ys` and training input samples `ur` (`0 < M`) satisfy
`IsSeparatedPoints` and the sample size / scale conditions of Theorem 3.5 for independent Cauchy
random features `ωs_y` and `ωs_u`, the estimation error bound and component-wise real-subspace
Lipschitz conditions `IsComponentLipschitzOnReal` fail simultaneously with probability at most
`δ`. -/
theorem probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event {Ω U : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [SeminormedAddCommGroup U] {d_v M N n m : ℕ}
    {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    {K_y K_u δ η L_G : ℝ} {γ_y γ_u : ℝ≥0} (hM : 0 < M) (hN : 0 < N) (hKy : 0 < K_y)
    (hKu : 0 < K_u) (hγy : γ_y ≠ 0) (hγu : γ_u ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 < η) (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G)
    (ys : Fin m → Fin d_v → ℝ) (hsep_y : IsSeparatedPoints K_y ys)
    (hcondNy : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγy : K_y⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ_y : ℝ))
    {ωs_y : Fin N → Ω → Fin d_v → ℝ} (hind_y : iIndepFun ωs_y P)
    (hlaw_y : ∀ k : Fin N, HasLaw (ωs_y k) (tensorCauchyMeasure d_v γ_y) P)
    {G : U → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V)}
    (hG : IsLipschitzOperator L_G G) (S_u : U → EuclideanSpace ℂ (Fin n))
    (S_v : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (R_u : Ω → EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U)
    (v_train : Fin M → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V))
    (hv_train : ∀ ℓ : Fin M, v_train ℓ = G (u_train ℓ)) (ur : Fin M → Fin n → ℝ)
    (hur_eq : ∀ (ℓ : Fin M) (i : Fin n), (S_u (u_train ℓ)).ofLp i = (ur ℓ i : ℂ))
    (hsep_u : IsSeparatedPoints K_u ur)
    (hcondNu : 56 * η⁻¹ ^ 2 * (M : ℝ) * Real.log (2 * (M : ℝ) / δ) ≤ (N : ℝ))
    (hcondγu : K_u⁻¹ * Real.log ((M : ℝ) / η) ≤ (γ_u : ℝ))
    {ωs_u : Fin N → Ω → Fin n → ℝ} (hind_u : iIndepFun ωs_u P)
    (hlaw_u : ∀ k : Fin N, HasLaw (ωs_u k) (tensorCauchyMeasure n γ_u) P)
    {U_set : Set (EuclideanSpace ℂ (Fin n))} (hU : IsCompact U_set) {u : U} (hu_mem : S_u u ∈ U_set)
    (hu_real : ∀ i : Fin n, ((S_u u).ofLp i).im = 0)
    {L L_bar : Fin m → ℝ} (hL_nn : ∀ j, 0 ≤ L j) (hL_bar_nn : ∀ j, 0 ≤ L_bar j) :
    P.real {ω |
      Real.sqrt (volume.real D_V / (1 - 2 * η)) *
        (2 * Real.sqrt m * euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) *
          (⨆ j : Fin m, (L j + L_bar j)) + Real.sqrt 2 * ‖S_v‖ * L_G * Real.sqrt M /
          Real.sqrt (1 - 2 * η) * (⨆ ℓ : Fin M, ‖u_train ℓ - R_u ω (S_u (u_train ℓ))‖)) <
      ‖rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
          (reducedOperatorMap G S_v (R_u ω)) S_u u -
        rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖ ∧
      IsComponentLipschitzOnReal L (reducedOperatorMap G S_v (R_u ω)) ∧
      IsComponentLipschitzOnReal L_bar
        (vecRFModel (fun k ↦ ωs_u k ω)
          (barCoeffMatrix G S_u S_v (R_u ω) u_train (fun k ↦ ωs_u k ω)))} ≤ δ := by
  have : IsProbabilityMeasure P := (hlaw_y ⟨0, hN⟩).isProbabilityMeasure
  have hη_lt1 : η < 1 := by linarith
  let Ey : Set Ω := {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
    (randomFeatureMatrix ys (fun k ↦ ωs_y k ω) *
      (randomFeatureMatrix ys (fun k ↦ ωs_y k ω)).conjTranspose) - 1)}
  let Eu : Set Ω := {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
    (randomFeatureMatrix ur (fun k ↦ ωs_u k ω) *
      (randomFeatureMatrix ur (fun k ↦ ωs_u k ω)).conjTranspose) - 1)}
  have hA_eq : ∀ ω : Ω,
      complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) (fun k ↦ ωs_u k ω) =
        randomFeatureMatrix ur (fun k ↦ ωs_u k ω) := fun ω ↦ by
    rw [show (fun (ℓ : Fin M) (i : Fin n) ↦ (S_u (u_train ℓ)).ofLp i) =
        fun (ℓ : Fin M) (i : Fin n) ↦ (ur ℓ i : ℂ) from funext fun ℓ ↦ funext fun i ↦ hur_eq ℓ i,
      complexFeatureMatrix_ofReal]
  have hu_train_real : ∀ (ℓ : Fin M) (i : Fin n), ((S_u (u_train ℓ)).ofLp i).im = 0 :=
    fun ℓ i ↦ by rw [hur_eq]; simp
  have hPy : P.real Ey ≤ δ / 2 :=
    probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix hN hKy hγy hδ0 hδ1 hη0 hη_lt1
      hsep_y hcondNy hcondγy hind_y hlaw_y
  have hPu : P.real Eu ≤ δ / 2 :=
    probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix hN hKu hγu hδ0 hδ1 hη0 hη_lt1
      hsep_u hcondNu hcondγu hind_u hlaw_u
  refine (measureReal_mono (s₂ := Ey ∪ Eu) fun ω h ↦ ?_).trans
    ((measureReal_union_le Ey Eu).trans (by linarith))
  rcases h with ⟨hω, hf_ω, hf_bar_ω⟩
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have hgy : matrixL2Norm ((N : ℂ)⁻¹ • (randomFeatureMatrix ys (fun k ↦ ωs_y k ω) *
      (randomFeatureMatrix ys (fun k ↦ ωs_y k ω)).conjTranspose) - 1) ≤ 2 * η := le_of_not_gt hnot.1
  have hgu : matrixL2Norm ((N : ℂ)⁻¹ •
      (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) (fun k ↦ ωs_u k ω) *
        (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i)
          (fun k ↦ ωs_u k ω)).conjTranspose) - 1) ≤ 2 * η := by
    rw [hA_eq ω]; exact le_of_not_gt hnot.2
  exact not_le_of_gt hω (norm_rfOperator_reduced_sub_hat_le hD_fin ys (fun k ↦ ωs_y k ω) hLG hη1 hG
    S_u S_v (R_u ω) hM u_train v_train hv_train (fun k ↦ ωs_u k ω) hU hu_mem hL_nn hL_bar_nn hf_ω
    hf_bar_ω hu_real hu_train_real hgy hgu)

/-- **Lemma 4.2 (`operator_lemma2`, high-probability estimation error bound, deterministic
encoder).** Specialization of `probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event`
to a deterministic encoder `R_u : EuclideanSpace ℂ (Fin n) → U` satisfying `hf`, keeping the
random model Lipschitz condition `IsComponentLipschitzOnReal L_bar (vecRFModel ...)` inside the
event. -/
theorem probReal_norm_rfOperator_reduced_sub_hat_gt_le_on_event {Ω U : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SeminormedAddCommGroup U] {d_v M N n m : ℕ}
    {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    {K_y K_u δ η L_G : ℝ} {γ_y γ_u : ℝ≥0} (hM : 0 < M) (hN : 0 < N) (hKy : 0 < K_y)
    (hKu : 0 < K_u) (hγy : γ_y ≠ 0) (hγu : γ_u ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 < η) (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G)
    (ys : Fin m → Fin d_v → ℝ) (hsep_y : IsSeparatedPoints K_y ys)
    (hcondNy : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγy : K_y⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ_y : ℝ))
    {ωs_y : Fin N → Ω → Fin d_v → ℝ} (hind_y : iIndepFun ωs_y P)
    (hlaw_y : ∀ k : Fin N, HasLaw (ωs_y k) (tensorCauchyMeasure d_v γ_y) P)
    {G : U → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V)}
    (hG : IsLipschitzOperator L_G G) (S_u : U → EuclideanSpace ℂ (Fin n))
    (S_v : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U)
    (v_train : Fin M → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V))
    (hv_train : ∀ ℓ : Fin M, v_train ℓ = G (u_train ℓ)) (ur : Fin M → Fin n → ℝ)
    (hur_eq : ∀ (ℓ : Fin M) (i : Fin n), (S_u (u_train ℓ)).ofLp i = (ur ℓ i : ℂ))
    (hsep_u : IsSeparatedPoints K_u ur)
    (hcondNu : 56 * η⁻¹ ^ 2 * (M : ℝ) * Real.log (2 * (M : ℝ) / δ) ≤ (N : ℝ))
    (hcondγu : K_u⁻¹ * Real.log ((M : ℝ) / η) ≤ (γ_u : ℝ))
    {ωs_u : Fin N → Ω → Fin n → ℝ} (hind_u : iIndepFun ωs_u P)
    (hlaw_u : ∀ k : Fin N, HasLaw (ωs_u k) (tensorCauchyMeasure n γ_u) P)
    {U_set : Set (EuclideanSpace ℂ (Fin n))} (hU : IsCompact U_set) {u : U} (hu_mem : S_u u ∈ U_set)
    (hu_real : ∀ i : Fin n, ((S_u u).ofLp i).im = 0)
    {L L_bar : Fin m → ℝ} (hL_nn : ∀ j, 0 ≤ L j) (hL_bar_nn : ∀ j, 0 ≤ L_bar j)
    (hf : IsComponentLipschitzOnReal L (reducedOperatorMap G S_v R_u)) :
    P.real {ω |
      Real.sqrt (volume.real D_V / (1 - 2 * η)) *
        (2 * Real.sqrt m * euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) *
          (⨆ j : Fin m, (L j + L_bar j)) + Real.sqrt 2 * ‖S_v‖ * L_G * Real.sqrt M /
          Real.sqrt (1 - 2 * η) * (⨆ ℓ : Fin M, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖)) <
      ‖rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
          (reducedOperatorMap G S_v R_u) S_u u -
        rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖ ∧
      IsComponentLipschitzOnReal L_bar
        (vecRFModel (fun k ↦ ωs_u k ω)
          (barCoeffMatrix G S_u S_v R_u u_train (fun k ↦ ωs_u k ω)))} ≤ δ := by
  have : IsProbabilityMeasure P := (hlaw_y ⟨0, hN⟩).isProbabilityMeasure
  refine le_trans ?_
    (probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event hD_fin hM hN hKy hKu
      hγy hγu hδ0 hδ1 hη0 hη1 hLG ys hsep_y hcondNy hcondγy hind_y hlaw_y hG S_u S_v
      (fun _ ↦ R_u) u_train v_train hv_train ur hur_eq hsep_u hcondNu hcondγu hind_u hlaw_u
      hU hu_mem hu_real hL_nn hL_bar_nn)
  exact measureReal_mono fun ω ⟨hω, hf_bar⟩ ↦ ⟨hω, hf, hf_bar⟩

end EstimationErrorLemma

/-! ### Probabilistic nonlinear non-vacuity witness on `Lp ℂ 2 μ` -/

section NonVacuityWitness

private lemma probReal_abs_gt_cauchyMeasure_le_ol {γ : ℝ≥0} (hγ : γ ≠ 0) {R : ℝ} (hR : 0 < R) :
    (cauchyMeasure 0 γ).real {x : ℝ | R < |x|} ≤ (γ : ℝ) / R := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have harctan : Real.arctan ((γ : ℝ) / R) ≤ (γ : ℝ) / R := by
    have hmono : Monotone fun x : ℝ ↦ x - Real.arctan x :=
      monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arctan) fun x ↦ by
        change 0 ≤ deriv (id - Real.arctan) x
        rw [deriv_sub differentiableAt_id (Real.differentiableAt_arctan x), deriv_id x,
          Real.deriv_arctan]
        linarith [div_le_self zero_le_one (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)]
    have h0 := hmono (div_nonneg hγpos.le hR.le)
    simp only [Real.arctan_zero, sub_zero] at h0; linarith
  have hu_le : Real.pi / 2 - Real.arctan (R / (γ : ℝ)) ≤ (γ : ℝ) / R := by
    have hlt1 : -(Real.pi / 2) < Real.pi / 2 - Real.arctan (R / (γ : ℝ)) := by
      linarith [Real.arctan_lt_pi_div_two (R / (γ : ℝ)), Real.pi_pos]
    have hlt2 : Real.pi / 2 - Real.arctan (R / (γ : ℝ)) < Real.pi / 2 := by
      linarith [Real.arctan_pos.mpr (div_pos hR hγpos)]
    rw [← Real.arctan_tan hlt1 hlt2, Real.tan_pi_div_two_sub, Real.tan_arctan, inv_div]
    exact harctan
  have htail_pos : (cauchyMeasure 0 γ).real (Set.Iic R)ᶜ ≤ ((γ : ℝ) / R) / Real.pi := by
    rw [measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 hγ R, sub_zero,
      show 1 - (1 / 2 + Real.arctan (R / (γ : ℝ)) / Real.pi) =
        (Real.pi / 2 - Real.arctan (R / (γ : ℝ))) / Real.pi by field_simp [Real.pi_ne_zero]; ring]
    exact div_le_div_of_nonneg_right hu_le Real.pi_pos.le
  have htail_neg : (cauchyMeasure 0 γ).real (Set.Iic (-R)) ≤ ((γ : ℝ) / R) / Real.pi := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 hγ (-R), sub_zero,
      neg_div, Real.arctan_neg, show 1 / 2 + -Real.arctan (R / (γ : ℝ)) / Real.pi =
        (Real.pi / 2 - Real.arctan (R / (γ : ℝ))) / Real.pi by field_simp [Real.pi_ne_zero]; ring]
    exact div_le_div_of_nonneg_right hu_le Real.pi_pos.le
  have hsub : {x : ℝ | R < |x|} ⊆ (Set.Iic R)ᶜ ∪ Set.Iic (-R) := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_Iic, not_le] at hx ⊢
    rcases le_or_gt 0 x with h | h
    · left; rwa [abs_of_nonneg h] at hx
    · right; rw [abs_of_neg h] at hx; linarith
  refine ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add htail_pos htail_neg))).trans ?_
  rw [show ((γ : ℝ) / R) / Real.pi + ((γ : ℝ) / R) / Real.pi = ((γ : ℝ) / R) * (2 / Real.pi) by
    ring]
  exact (mul_le_mul_of_nonneg_left ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
    (by positivity)).trans_eq (mul_one _)

private lemma iIndepFun_comp_measurePreserving_ol {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {μ : Measure Ω'} {φ : Ω → Ω'}
    (hφ : MeasurePreserving φ P μ) {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω' → β i} (hf_meas : ∀ i, Measurable (f i)) (hf : iIndepFun f μ) :
    iIndepFun (fun i ω ↦ f i (φ ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have hm_sets : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) :=
    fun i hi ↦ (hsets i hi).preimage (hf_meas i)
  have hs_m : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet hm_sets
  rw [show (⋂ i ∈ S, (fun ω ↦ f i (φ ω)) ⁻¹' sets i) = φ ⁻¹' ⋂ i ∈ S, f i ⁻¹' sets i by
      ext ω; simp,
    hφ.measure_preimage hs_m.nullMeasurableSet, hf S hsets]
  exact Finset.prod_congr rfl fun i hi ↦ (hφ.measure_preimage (hm_sets i hi).nullMeasurableSet).symm

private lemma probReal_not_all_coords_le_le_ol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0) {R : ℝ} (hR : 0 < R)
    {ωs : Fin N → Ω → Fin d → ℝ} (hlaw : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | ¬ ∀ (k : Fin N) (i : Fin d), |ωs k ω i| ≤ R} ≤
      (N : ℝ) * (d : ℝ) * ((γ : ℝ) / R) := by
  have hsub : {ω | ¬ ∀ (k : Fin N) (i : Fin d), |ωs k ω i| ≤ R} ⊆
      ⋃ p : Fin N × Fin d, {ω | R < |ωs p.1 ω p.2|} := fun ω hω ↦ by
    simpa only [Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion, Prod.exists] using hω
  have hpt : ∀ p : Fin N × Fin d, P.real {ω | R < |ωs p.1 ω p.2|} ≤ (γ : ℝ) / R := fun ⟨k, i⟩ ↦ by
    have hl := (measurePreserving_eval (fun _ : Fin d ↦ cauchyMeasure 0 γ) i).hasLaw.comp (hlaw k)
    rw [show P.real {ω | R < |ωs k ω i|} = (cauchyMeasure 0 γ).real {x : ℝ | R < |x|} by
      rw [Measure.real, Measure.real, ← hl.map_eq, Measure.map_apply_of_aemeasurable
        hl.aemeasurable (measurableSet_lt measurable_const continuous_abs.measurable)]; rfl]
    exact probReal_abs_gt_cauchyMeasure_le_ol hγ hR
  exact (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun p _ ↦ hpt p).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul])))

open scoped Matrix.Norms.L2Operator in
private lemma measurableSet_gram_gt_ol {Ω : Type*} [MeasurableSpace Ω] {d m N : ℕ} {η : ℝ}
    (xs : Fin m → Fin d → ℝ) {ωs : Fin N → Ω → Fin d → ℝ} (hωs : ∀ k, Measurable (ωs k)) :
    MeasurableSet {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω))ᴴ) - 1)} := by
  have hmat : Measurable (fun ω ↦ randomFeatureMatrix xs (fun k ↦ ωs k ω)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ by
      simp_rw [randomFeatureMatrix_apply]
      exact Complex.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _
        fun r _ ↦ (Complex.measurable_ofReal.comp ((measurable_pi_apply r).comp (hωs k))).mul
          measurable_const))
  have hcont : Continuous fun M : Matrix (Fin m) (Fin N) ℂ ↦
      matrixL2Norm ((N : ℂ)⁻¹ • (M * Mᴴ) - 1) := by
    simp_rw [matrixL2Norm_eq_l2OpNorm]
    exact (((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).const_smul
      (N : ℂ)⁻¹).sub continuous_const).norm
  exact measurableSet_lt measurable_const (hcont.measurable.comp hmat)

private lemma isComponentLipschitzOnReal_vecRFModel_bar_of_bound_ol {U V : Type*} {M N n m : ℕ}
    (G : U → V) (S_u : U → EuclideanSpace ℂ (Fin n)) (S_v : V → EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U) (ωs_u : Fin N → Fin n → ℝ)
    {R η M_bd : ℝ} (hN : 0 < N) (hR : 0 ≤ R) (hη_le : 4 * η ≤ 1) (hM_bd : 0 ≤ M_bd)
    (hωs : ∀ (k : Fin N) (i : Fin n), |ωs_u k i| ≤ R)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ •
      (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u *
        (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u)ᴴ) - 1) ≤ 2 * η)
    (hbd : ∀ (ℓ : Fin M) (j : Fin m),
      ‖(reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j‖ ≤ M_bd) :
    IsComponentLipschitzOnReal (fun _ ↦ Real.sqrt 2 * Real.sqrt M * M_bd * Real.sqrt n * R)
      (vecRFModel ωs_u (barCoeffMatrix G S_u S_v R_u u_train ωs_u)) := by
  set A := complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη1 : 2 * η < 1 := by linarith
  have hmp2 : matrixL2Norm (moorePenroseMatrix A) ^ 2 ≤ 2 / (N : ℝ) := by
    refine (matrixL2Norm_moorePenroseMatrix_sq_le hη1 hgram).trans ?_
    rw [div_eq_mul_inv, mul_comm, mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_iff_one_le_mul₀ (sub_pos.mpr hη1)).mpr (by linarith)) (inv_nonneg.mpr hN_pos.le)
  intro j u₁ u₂ hu₁ hu₂
  let c := barCoeffMatrix G S_u S_v R_u u_train ωs_u j
  let y_vec : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 fun ℓ ↦
    (reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j
  have hy_sq : ‖y_vec‖ ^ 2 ≤ (M : ℝ) * M_bd ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun ℓ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbd ℓ j) 2).trans_eq
      (by simp)
  have hc_sq : ∑ k : Fin N, ‖c k‖ ^ 2 ≤ 2 / (N : ℝ) * (M : ℝ) * M_bd ^ 2 := by
    rw [show ∑ k : Fin N, ‖c k‖ ^ 2 = ‖Matrix.toEuclideanLin (moorePenroseMatrix A) y_vec‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; rfl]
    exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_matrixL2Norm _ _) 2).trans_eq
      (mul_pow _ _ 2)).trans ((mul_le_mul hmp2 hy_sq (sq_nonneg _) (by positivity)).trans_eq
      (by ring))
  have hc_sum : ∑ k : Fin N, ‖c k‖ ≤ Real.sqrt 2 * Real.sqrt M * M_bd := by
    have hcsN := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖c k‖)
    simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcsN
    refine (Real.le_sqrt_of_sq_le (hcsN.trans ((mul_le_mul_of_nonneg_left hc_sq
      hN_pos.le).trans_eq ?_))).trans_eq (Real.sqrt_sq (by positivity))
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg M)]
    field_simp [hN_pos.ne']
  have hexp_k : ∀ k : Fin N,
      ‖Complex.exp (Complex.I * ∑ i : Fin n, (ωs_u k i : ℂ) * u₁.ofLp i) -
        Complex.exp (Complex.I * ∑ i : Fin n, (ωs_u k i : ℂ) * u₂.ofLp i)‖ ≤
        Real.sqrt n * R * ‖u₁ - u₂‖ := fun k ↦ by
    let θ₁ : ℝ := ∑ i : Fin n, ωs_u k i * (u₁.ofLp i).re
    let θ₂ : ℝ := ∑ i : Fin n, ωs_u k i * (u₂.ofLp i).re
    have hr : ∀ (u : EuclideanSpace ℂ (Fin n)), (∀ i, (u.ofLp i).im = 0) →
        (∑ i : Fin n, (ωs_u k i : ℂ) * u.ofLp i) =
          ((∑ i : Fin n, ωs_u k i * (u.ofLp i).re : ℝ) : ℂ) := fun u hu ↦ by
      rw [Complex.ofReal_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [Complex.ofReal_mul]
      exact congrArg (fun z : ℂ ↦ (ωs_u k i : ℂ) * z) (Complex.ext rfl (by simp [hu i]))
    rw [hr u₁ hu₁, hr u₂ hu₂]
    have hn1 : ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤
        |θ₁ - θ₂| := by
      rw [show Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
          Complex.exp (Complex.I * (θ₂ : ℂ)) *
            (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) by
          rw [mul_sub, ← Complex.exp_add, Complex.ofReal_sub]; ring_nf,
        norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ₁ - θ₂)
    have hn2 : |θ₁ - θ₂| ≤ R * ∑ i : Fin n, ‖(u₁ - u₂).ofLp i‖ := by
      dsimp only [θ₁, θ₂]; rw [← sum_sub_distrib, Finset.mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [← mul_sub, abs_mul, ← Complex.sub_re, ← Pi.sub_apply, ← WithLp.ofLp_sub]
      exact mul_le_mul (hωs k i) (Complex.abs_re_le_norm _) (abs_nonneg _) hR
    have hn3 : ∑ i : Fin n, ‖(u₁ - u₂).ofLp i‖ ≤ Real.sqrt n * ‖u₁ - u₂‖ := by
      have hcsn := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖(u₁ - u₂).ofLp i‖)
      simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hcsn
      exact (Real.le_sqrt_of_sq_le (hcsn.trans_eq (by
        rw [← EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]))).trans_eq
        (Real.sqrt_sq (by positivity))
    exact hn1.trans (hn2.trans ((mul_le_mul_of_nonneg_left hn3 hR).trans_eq (by ring)))
  rw [vecRFModel_ofLp_apply, vecRFModel_ofLp_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g := fun k ↦ ‖c k‖ * (Real.sqrt n * R * ‖u₁ - u₂‖)) fun k _ ↦ ?_).trans ?_)
  · rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left (hexp_k k) (norm_nonneg _)
  · rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hc_sum (by positivity)).trans_eq (by dsimp only; ring)

/-- **Intended-domain nonlinear probabilistic non-vacuity witness for Lemmas 4.1 and 4.2.**
Constructs an explicit nonlinear Lipschitz operator `G w = (Real.sin ‖w‖ : ℂ) • φ₀` on
`L²([0, 1/4])`, bounded linear sampling maps `S_u, S_v`, nonzero encoder `R_u`, i.i.d. Cauchy
random features `ωs_y, ωs_u` with `N = 100000`, `m = M = n = 9`, `d_v = 1`, `δ = 1/1000`,
`η = 1/4`, `γ_y = 128`, `γ_u = 36`, `K_y = 1/32`, `K_u = 1/9`, and non-singleton compact `U_set`,
verifying strict nonlinearity, non-degeneracy (`0 < euclidFillInDistance U_set ...`, `R_u ≠ 0`),
every hypothesis of `probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event` and
`norm_sub_rfOperatorSurrogate_reduced_le`, and good-event probability at least `1 / 2`. -/
theorem exists_nondegenerate_operatorLearning_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (D : Set (Fin 1 → ℝ)) (hD_fin : volume D ≠ ⊤)
      (ys : Fin 9 → Fin 1 → ℝ) (ωs_y : Fin 100000 → Ω → Fin 1 → ℝ)
      (ωs_u : Fin 100000 → Ω → Fin 9 → ℝ)
      (G : Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D) →
        Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D))
      (S_u S_v : Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D) →L[ℝ]
        EuclideanSpace ℂ (Fin 9))
      (R_u : Ω → EuclideanSpace ℂ (Fin 9) → Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D))
      (u_train v_train : Fin 9 → Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D))
      (ur : Fin 9 → Fin 9 → ℝ) (U_set : Set (EuclideanSpace ℂ (Fin 9)))
      (u : Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D)) (L_G : ℝ) (L L_bar : Fin 9 → ℝ),
      0 < volume.real D ∧ volume.real D = 1 / 4 ∧
      0 ≤ L_G ∧ (∀ j, 0 ≤ L j) ∧ (∀ j, 0 ≤ L_bar j) ∧
      G u ≠ 0 ∧ (∃ w₁ w₂, G (w₁ + w₂) ≠ G w₁ + G w₂) ∧ S_u u ≠ 0 ∧ S_v (G u) ≠ 0 ∧
      0 < euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) ∧ R_u ≠ 0 ∧
      IsSeparatedPoints (1 / 32 : ℝ) ys ∧
      56 * (1 / 4 : ℝ)⁻¹ ^ 2 * (9 : ℝ) * Real.log (2 * (9 : ℝ) / (1 / 1000 : ℝ)) ≤
        (100000 : ℝ) ∧
      (1 / 32 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((128 : ℝ≥0) : ℝ) ∧
      iIndepFun ωs_y P ∧ (∀ k : Fin 100000, HasLaw (ωs_y k) (tensorCauchyMeasure 1 128) P) ∧
      IsLipschitzOperator L_G G ∧ (∀ ℓ : Fin 9, v_train ℓ = G (u_train ℓ)) ∧
      (∀ (ℓ : Fin 9) (i : Fin 9), (S_u (u_train ℓ)).ofLp i = (ur ℓ i : ℂ)) ∧
      IsSeparatedPoints (1 / 9 : ℝ) ur ∧
      (1 / 9 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((36 : ℝ≥0) : ℝ) ∧
      iIndepFun ωs_u P ∧ (∀ k : Fin 100000, HasLaw (ωs_u k) (tensorCauchyMeasure 9 36) P) ∧
      IsCompact U_set ∧ S_u u ∈ U_set ∧ (∀ i : Fin 9, ((S_u u).ofLp i).im = 0) ∧
      (∀ ω : Ω, ‖G u - rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
          (reducedOperatorMap G S_v (R_u ω)) S_u u‖ ≤ L_G * ‖u - R_u ω (S_u u)‖ +
          ‖G (R_u ω (S_u u)) -
            rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin (S_v (G (R_u ω (S_u u))))‖) ∧
      (1 / 2 : ℝ) ≤ P.real {ω |
        ‖rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
            (reducedOperatorMap G S_v (R_u ω)) S_u u -
          rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
            (vecRFModel (fun k ↦ ωs_u k ω)
              (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖ ≤
          Real.sqrt (volume.real D / (1 - 2 * (1 / 4 : ℝ))) *
            (2 * Real.sqrt (9 : ℕ) * euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) *
              (⨆ j : Fin 9, (L j + L_bar j)) + Real.sqrt 2 * ‖S_v‖ * L_G * Real.sqrt (9 : ℕ) /
              Real.sqrt (1 - 2 * (1 / 4 : ℝ)) *
              (⨆ ℓ : Fin 9, ‖u_train ℓ - R_u ω (S_u (u_train ℓ))‖)) ∧
        IsComponentLipschitzOnReal L (reducedOperatorMap G S_v (R_u ω)) ∧
        IsComponentLipschitzOnReal L_bar (vecRFModel (fun k ↦ ωs_u k ω)
          (barCoeffMatrix G S_u S_v (R_u ω) u_train (fun k ↦ ωs_u k ω)))} := by
  let Ω := (Fin 100000 → Fin 1 → ℝ) × (Fin 100000 → Fin 9 → ℝ)
  let P : Measure Ω := (Measure.pi fun _ ↦ tensorCauchyMeasure 1 128).prod
    (Measure.pi fun _ ↦ tensorCauchyMeasure 9 36)
  let D : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (1 / 4)
  have hD_vol : volume D = ENNReal.ofReal (1 / 4) := by
    change (Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))) D = ENNReal.ofReal (1 / 4)
    rw [Measure.pi_pi]; simp [Real.volume_Icc]
  have hD_fin : volume D ≠ ⊤ := by rw [hD_vol]; exact ENNReal.ofReal_ne_top
  have hD_real : volume.real D = 1 / 4 := by simp [Measure.real, hD_vol]
  let μD : Measure (Fin 1 → ℝ) := (volume : Measure (Fin 1 → ℝ)).restrict D
  have hμD_univ : μD Set.univ = ENNReal.ofReal (1 / 4) := by
    rw [Measure.restrict_apply_univ, hD_vol]
  have hμD_real : μD.real Set.univ = 1 / 4 := by
    rw [Measure.real, hμD_univ, ENNReal.toReal_ofReal (by norm_num)]
  have : IsFiniteMeasure μD := ⟨by rw [hμD_univ]; exact ENNReal.ofReal_lt_top⟩
  let φ₀ : Lp ℂ 2 μD :=
    indicatorConstLp 2 MeasurableSet.univ (by rw [hμD_univ]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
  have hφ₀_norm : ‖φ₀‖ = 1 / 2 := by
    rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, hμD_real,
      ENNReal.toReal_ofNat, norm_one, one_mul, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hφ₀_ne : φ₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hφ₀_int : (∫ x, φ₀ x ∂μD) = (1 / 4 : ℂ) := by
    rw [integral_congr_ae indicatorConstLp_coeFn, integral_indicator MeasurableSet.univ,
      Measure.restrict_univ, setIntegral_const, hD_real, Complex.real_smul, mul_one]; norm_num
  let ones : EuclideanSpace ℂ (Fin 9) := WithLp.toLp 2 fun _ : Fin 9 ↦ (1 : ℂ)
  have hones_norm : ‖ones‖ = 3 := by
    rw [EuclideanSpace.norm_eq]; simp [ones, show (9 : ℝ) = 3 ^ 2 by norm_num]
  let S_lin : Lp ℂ 2 μD →ₗ[ℝ] EuclideanSpace ℂ (Fin 9) :=
    { toFun := fun w ↦ (4 * Complex.re (∫ x, w x ∂μD)) • ones
      map_add' := fun w₁ w₂ ↦ by
        have hcoe : (w₁ + w₂ : Lp ℂ 2 μD) =ᵐ[μD] fun x ↦ w₁ x + w₂ x := Lp.coeFn_add w₁ w₂
        rw [integral_congr_ae hcoe, integral_add ((Lp.memLp w₁).integrable one_le_two)
          ((Lp.memLp w₂).integrable one_le_two), Complex.add_re, mul_add, add_smul]
      map_smul' := fun r w ↦ by
        have hcoe : (r • w : Lp ℂ 2 μD) =ᵐ[μD] fun x ↦ (r : ℂ) * w x := by
          filter_upwards [Lp.coeFn_smul r w] with x hx; rw [hx, Pi.smul_apply, Complex.real_smul]
        rw [RingHom.id_apply, integral_congr_ae hcoe, integral_const_mul, Complex.re_ofReal_mul,
          mul_left_comm 4 r, mul_smul] }
  let S_u : Lp ℂ 2 μD →L[ℝ] EuclideanSpace ℂ (Fin 9) := S_lin.mkContinuous 6 fun w ↦ by
    have hinner : @inner ℂ _ _ φ₀ w = ∫ x, w x ∂μD := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
        (hμs := by rw [hμD_univ]; exact ENNReal.ofReal_ne_top) (c := (1 : ℂ))] with x hx
      rw [hx, Set.indicator_of_mem (Set.mem_univ x), RCLike.inner_apply, map_one, mul_one]
    have h1 : |Complex.re (∫ x, w x ∂μD)| ≤ (1 / 2 : ℝ) * ‖w‖ :=
      (Complex.abs_re_le_norm _).trans (by rw [← hinner, ← hφ₀_norm]; exact norm_inner_le_norm φ₀ w)
    dsimp only [S_lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_smul, Real.norm_eq_abs, hones_norm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  let S_v := S_u
  have hS_smul : ∀ c : ℝ, S_u ((c : ℂ) • φ₀) = WithLp.toLp 2 fun _ : Fin 9 ↦ (c : ℂ) := fun c ↦ by
    have hcoe : ((c : ℂ) • φ₀ : Lp ℂ 2 μD) =ᵐ[μD] fun x ↦ (c : ℂ) * φ₀ x := by
      filter_upwards [Lp.coeFn_smul (c : ℂ) φ₀] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul]
    have hre : 4 * (∫ x, ((c : ℂ) • φ₀) x ∂μD).re = c := by
      rw [integral_congr_ae hcoe, integral_const_mul, hφ₀_int,
        show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    ext i; change ((4 * (∫ x, ((c : ℂ) • φ₀) x ∂μD).re) • ones).ofLp i = (c : ℂ)
    rw [hre, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp, Complex.real_smul, mul_one]
  let G : Lp ℂ 2 μD → Lp ℂ 2 μD := fun w ↦ (Real.sin ‖w‖ : ℂ) • φ₀
  let R_u : Ω → EuclideanSpace ℂ (Fin 9) → Lp ℂ 2 μD := fun _ z ↦ (z.ofLp 0) • φ₀
  let ys : Fin 9 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) / 32
  let ωs_y : Fin 100000 → Ω → Fin 1 → ℝ := fun k ω ↦ ω.1 k
  let ωs_u : Fin 100000 → Ω → Fin 9 → ℝ := fun k ω ↦ ω.2 k
  let u : Lp ℂ 2 μD := ((1 / 18 : ℝ) : ℂ) • φ₀
  let u_train : Fin 9 → Lp ℂ 2 μD := fun ℓ ↦ ((((ℓ : ℝ) + 1) / 9 : ℝ) : ℂ) • φ₀
  let v_train : Fin 9 → Lp ℂ 2 μD := fun ℓ ↦ G (u_train ℓ)
  let ur : Fin 9 → Fin 9 → ℝ := fun ℓ _ ↦ ((ℓ : ℝ) + 1) / 9
  let U_set : Set (EuclideanSpace ℂ (Fin 9)) := {S_u u} ∪ Set.range fun ℓ ↦ S_u (u_train ℓ)
  let L : Fin 9 → ℝ := fun _ ↦ 1 / 2
  let L_bar : Fin 9 → ℝ := fun _ ↦ Real.sqrt 2 * Real.sqrt 9 * 1 * Real.sqrt 9 * 1000000000
  have hu_norm : ‖u‖ = 1 / 36 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hφ₀_norm]; norm_num
  have hGu_ne : G u ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])).ne') hφ₀_ne
  have hG_nl : ∃ w₁ w₂, G (w₁ + w₂) ≠ G w₁ + G w₂ := ⟨φ₀, φ₀, fun h ↦ by
    have heq : (Real.sin (2 * ‖φ₀‖) : ℂ) • φ₀ = ((2 * Real.sin ‖φ₀‖ : ℝ) : ℂ) • φ₀ := by
      dsimp only [G] at h
      rwa [show φ₀ + φ₀ = (2 : ℝ) • φ₀ from (two_smul ℝ φ₀).symm, norm_smul, Real.norm_ofNat,
        ← add_smul, ← Complex.ofReal_add, ← two_mul] at h
    have hs := Complex.ofReal_injective (smul_left_injective ℂ hφ₀_ne heq)
    rw [Real.sin_two_mul] at hs
    have hsin : 0 < Real.sin ‖φ₀‖ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
    have hcos : Real.cos ‖φ₀‖ = 1 := by nlinarith
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith [Real.two_le_pi]⟩ (by linarith : (0 : ℝ) < ‖φ₀‖)
    rw [Real.cos_zero, hcos] at hlt; exact lt_irrefl 1 hlt⟩
  have hSu_eq : S_u u = WithLp.toLp 2 fun _ : Fin 9 ↦ ((1 / 18 : ℝ) : ℂ) := hS_smul (1 / 18)
  have hSu_ne : S_u u ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun z : EuclideanSpace ℂ (Fin 9) ↦ z.ofLp 0) h0
    rw [hSu_eq] at h0'; norm_num at h0'
  have hSvGu_ne : S_v (G u) ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun z : EuclideanSpace ℂ (Fin 9) ↦ z.ofLp 0) h0
    have hsv : S_v (G u) = WithLp.toLp 2 fun _ : Fin 9 ↦ (Real.sin (1 / 36) : ℂ) := by
      dsimp only [S_v, G]; rw [hu_norm]; exact hS_smul _
    rw [hsv, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at h0'
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne' h0'
  have hfill_pos : 0 < euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) := by
    have hbdd : BddAbove ((fun u' ↦ ⨅ ℓ : Fin 9, dist (S_u (u_train ℓ)) u') '' U_set) :=
      ((Set.finite_singleton (S_u u)).union (Set.finite_range _)).image _ |>.bddAbove
    have hinf : (1 / 18 : ℝ) ≤ ⨅ ℓ : Fin 9, dist (S_u (u_train ℓ)) (S_u u) := le_ciInf fun ℓ ↦ by
      rw [dist_eq_norm]; refine (PiLp.norm_apply_le (S_u (u_train ℓ) - S_u u) 0).trans' ?_
      rw [WithLp.ofLp_sub, Pi.sub_apply, hS_smul (((ℓ : ℝ) + 1) / 9), hSu_eq, WithLp.ofLp_toLp,
        WithLp.ofLp_toLp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      all_goals { have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _; linarith }
    exact lt_of_lt_of_le (by norm_num) (hinf.trans (le_csSup hbdd
      (Set.mem_image_of_mem _ (Set.mem_union_left _ rfl))))
  have hRu_ne : R_u ≠ 0 := fun h0 ↦ hφ₀_ne <| by
    have h1 := congr_fun (congr_fun h0 (0 : Ω)) ones; simpa [R_u, ones] using h1
  have hgrid : ∀ {a : ℝ} (j j' : Fin 9), j ≠ j' → 0 ≤ a → a ≤ |(j : ℝ) * a - (j' : ℝ) * a| :=
    fun j j' hne ha ↦ by
      rw [← sub_mul, abs_mul, abs_of_nonneg ha]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; nlinarith
      · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; nlinarith
  have hsep_y : IsSeparatedPoints (1 / 32 : ℝ) ys := by
    rw [isSeparatedPoints_iff]; intro j j' hj; rw [euclidVecNorm_def, euclidVecNormSq_def]
    simpa [ys, Real.sqrt_sq_eq_abs, div_eq_mul_inv] using hgrid j j' hj (by norm_num)
  have hsep_u : IsSeparatedPoints (1 / 9 : ℝ) ur := by
    rw [isSeparatedPoints_iff]; intro ℓ ℓ' hne
    refine (hgrid ℓ ℓ' hne (by norm_num)).trans ?_
    rw [euclidVecNorm_def, euclidVecNormSq_def]
    refine (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt ?_)
    have h0 : ur ℓ 0 - ur ℓ' 0 = (ℓ : ℝ) * (1 / 9) - (ℓ' : ℝ) * (1 / 9) := by dsimp [ur]; ring
    rw [← h0]; exact Finset.single_le_sum (f := fun j : Fin 9 ↦ (ur ℓ j - ur ℓ' j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  have hcondN : 56 * (1 / 4 : ℝ)⁻¹ ^ 2 * (9 : ℝ) * Real.log (2 * (9 : ℝ) / (1 / 1000 : ℝ)) ≤
      (100000 : ℝ) := by
    have hlog := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 18000)).mpr <| by
      have h2 : (2.7 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) := by
        gcongr; linarith [Real.exp_one_gt_d9]
      rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
    norm_num; nlinarith
  have hlog36 : Real.log 36 < 4 := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 36)).mpr <| by
    have h2 : (2.7 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) := by
      gcongr; linarith [Real.exp_one_gt_d9]
    rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
  have hcondγy : (1 / 32 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((128 : ℝ≥0) : ℝ) := by
    norm_num at hlog36 ⊢; linarith
  have hcondγu : (1 / 9 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((36 : ℝ≥0) : ℝ) := by
    norm_num at hlog36 ⊢; linarith
  have hind_y : iIndepFun ωs_y P := iIndepFun_comp_measurePreserving_ol measurePreserving_fst
    measurable_pi_apply (iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hlaw_y : ∀ k, HasLaw (ωs_y k) (tensorCauchyMeasure 1 128) P := fun k ↦
    ⟨((measurable_pi_apply k).comp measurable_fst).aemeasurable, by
      rw [show ωs_y k = (fun ξ : Fin 100000 → Fin 1 → ℝ ↦ ξ k) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_fst, measurePreserving_fst.map_eq,
        (measurePreserving_eval (fun _ ↦ tensorCauchyMeasure 1 128) k).map_eq]⟩
  have hind_u : iIndepFun ωs_u P := iIndepFun_comp_measurePreserving_ol measurePreserving_snd
    measurable_pi_apply (iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hlaw_u : ∀ k, HasLaw (ωs_u k) (tensorCauchyMeasure 9 36) P := fun k ↦
    ⟨((measurable_pi_apply k).comp measurable_snd).aemeasurable, by
      rw [show ωs_u k = (fun ξ : Fin 100000 → Fin 9 → ℝ ↦ ξ k) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_snd, measurePreserving_snd.map_eq,
        (measurePreserving_eval (fun _ ↦ tensorCauchyMeasure 9 36) k).map_eq]⟩
  have hG_lip : IsLipschitzOperator (1 / 2 : ℝ) G := fun w₁ w₂ ↦ by
    dsimp only [G]; rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, hφ₀_norm, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsin := Real.lipschitzWith_sin.dist_le_mul ‖w₁‖ ‖w₂‖
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hsin
    exact hsin.trans (abs_norm_sub_norm_le w₁ w₂)
  have hur_eq : ∀ (ℓ : Fin 9) (i : Fin 9), (S_u (u_train ℓ)).ofLp i = (ur ℓ i : ℂ) := fun ℓ i ↦ by
    rw [hS_smul (((ℓ : ℝ) + 1) / 9), WithLp.ofLp_toLp]
  have hU_comp : IsCompact U_set := isCompact_singleton.union (Set.finite_range _).isCompact
  have hu_mem : S_u u ∈ U_set := Set.mem_union_left _ rfl
  have h_im : ∀ i : Fin 9, ((S_u u).ofLp i).im = 0 := fun i ↦ by
    rw [hSu_eq, WithLp.ofLp_toLp]; simp
  let B_gu : Set Ω := {ω | 2 * (1 / 4 : ℝ) < matrixL2Norm ((100000 : ℂ)⁻¹ •
    (randomFeatureMatrix ur (fun k ↦ ωs_u k ω) *
      (randomFeatureMatrix ur (fun k ↦ ωs_u k ω))ᴴ) - 1)}
  let B_cu : Set Ω := {ω | ¬ ∀ (k : Fin 100000) (i : Fin 9), |ωs_u k ω i| ≤ 1000000000}
  let E_bad : Set Ω := B_gu ∪ B_cu
  have hωu_m : ∀ k, Measurable (ωs_u k) := fun k ↦ (measurable_pi_apply k).comp measurable_snd
  have hBcu_m : MeasurableSet B_cu := by
    rw [show B_cu = (⋂ k, ⋂ i, {ω | |ωs_u k ω i| ≤ (1000000000 : ℝ)})ᶜ by ext ω; simp [B_cu]]
    exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp (hωu_m k)))
      measurable_const).compl
  have hP_gu : P.real B_gu ≤ 1 / 1000 :=
    probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsep_u hcondN hcondγu hind_u hlaw_u
  have hP_cu : P.real B_cu ≤ (100000 : ℝ) * 9 * (36 / 1000000000) :=
    (probReal_not_all_coords_le_le_ol (γ := 36) (R := 1000000000)
      (by norm_num) (by norm_num) hlaw_u).trans_eq (by norm_num)
  have hE_bad_m : MeasurableSet E_bad := (measurableSet_gram_gt_ol ur hωu_m).union hBcu_m
  have hP_compl : 96 / 100 ≤ P.real E_badᶜ := by
    have hu : P.real E_bad ≤ P.real B_gu + P.real B_cu := measureReal_union_le (μ := P) B_gu B_cu
    rw [measureReal_compl hE_bad_m, probReal_univ]; linarith
  let err : Ω → ℝ := fun ω ↦ ‖rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
      (reducedOperatorMap G S_v (R_u ω)) S_u u - rfOperatorSurrogate
      (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin) (vecRFModel (fun k ↦ ωs_u k ω)
        (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖
  let bd : Ω → ℝ := fun ω ↦ Real.sqrt (volume.real D / (1 - 2 * (1 / 4 : ℝ))) *
    (2 * Real.sqrt (9 : ℕ) * euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) *
      (⨆ j : Fin 9, (L j + L_bar j)) + Real.sqrt 2 * ‖S_v‖ * (1 / 2 : ℝ) * Real.sqrt (9 : ℕ) /
      Real.sqrt (1 - 2 * (1 / 4 : ℝ)) * (⨆ ℓ : Fin 9, ‖u_train ℓ - R_u ω (S_u (u_train ℓ))‖))
  let S_good : Set Ω := {ω | err ω ≤ bd ω ∧
    IsComponentLipschitzOnReal L (reducedOperatorMap G S_v (R_u ω)) ∧
    IsComponentLipschitzOnReal L_bar (vecRFModel (fun k ↦ ωs_u k ω)
      (barCoeffMatrix G S_u S_v (R_u ω) u_train (fun k ↦ ωs_u k ω)))}
  let S_fail : Set Ω := {ω | bd ω < err ω ∧
    IsComponentLipschitzOnReal L (reducedOperatorMap G S_v (R_u ω)) ∧
    IsComponentLipschitzOnReal L_bar (vecRFModel (fun k ↦ ωs_u k ω)
      (barCoeffMatrix G S_u S_v (R_u ω) u_train (fun k ↦ ωs_u k ω)))}
  have hP_fail : P.real S_fail ≤ 1 / 1000 :=
    probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event hD_fin (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ys hsep_y hcondN hcondγy hind_y
      hlaw_y hG_lip S_u S_v R_u u_train v_train (fun _ ↦ rfl) ur hur_eq hsep_u hcondN hcondγu
      hind_u hlaw_u hU_comp hu_mem h_im (fun _ ↦ by norm_num) (fun _ ↦ by positivity)
  have hsub_compl : E_badᶜ ⊆ S_good ∪ S_fail := by
    intro ω hω
    simp only [Set.mem_compl_iff, E_bad, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt,
      not_not, B_gu, B_cu] at hω
    rcases hω with ⟨hgu, hcu⟩
    have hL1 : IsComponentLipschitzOnReal L (reducedOperatorMap G S_v (R_u ω)) :=
      fun j u₁ u₂ _ _ ↦ by
      have heq : ∀ z : EuclideanSpace ℂ (Fin 9), (reducedOperatorMap G S_v (R_u ω) z).ofLp j =
          (Real.sin ‖(z.ofLp 0) • φ₀‖ : ℂ) := fun z ↦ by
        rw [reducedOperatorMap_apply]; dsimp only [S_v, G, R_u]; rw [hS_smul, WithLp.ofLp_toLp]
      rw [heq u₁, heq u₂, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsin := Real.lipschitzWith_sin.dist_le_mul ‖u₁.ofLp 0 • φ₀‖ ‖u₂.ofLp 0 • φ₀‖
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hsin
      refine (hsin.trans (abs_norm_sub_norm_le _ _)).trans ?_
      rw [← sub_smul, norm_smul, hφ₀_norm, ← Pi.sub_apply, ← WithLp.ofLp_sub, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ 0) (by norm_num)
    have hL2 : IsComponentLipschitzOnReal L_bar (vecRFModel (fun k ↦ ωs_u k ω)
        (barCoeffMatrix G S_u S_v (R_u ω) u_train (fun k ↦ ωs_u k ω))) := by
      have hgu' : matrixL2Norm ((100000 : ℂ)⁻¹ • (complexFeatureMatrix
          (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) (fun k ↦ ωs_u k ω) *
          (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i)
            (fun k ↦ ωs_u k ω))ᴴ) - 1) ≤ 2 * (1 / 4 : ℝ) := by
        rw [show (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) = fun ℓ i ↦ (ur ℓ i : ℂ) from
          funext fun ℓ ↦ funext fun i ↦ hur_eq ℓ i, complexFeatureMatrix_ofReal]; exact hgu
      refine isComponentLipschitzOnReal_vecRFModel_bar_of_bound_ol G S_u S_v (R_u ω) u_train
        (fun k ↦ ωs_u k ω) (by norm_num) (by norm_num) (by norm_num) zero_le_one hcu hgu'
        fun ℓ j ↦ ?_
      rw [reducedOperatorMap_apply]; dsimp only [S_v, G, R_u]
      have hru : (S_u (u_train ℓ)).ofLp 0 • φ₀ = u_train ℓ := by rw [hur_eq ℓ 0]
      rw [hru, hS_smul, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    exact (le_or_gt (err ω) (bd ω)).imp (fun h ↦ ⟨h, hL1, hL2⟩) (fun h ↦ ⟨h, hL1, hL2⟩)
  have hP_good : (1 / 2 : ℝ) ≤ P.real S_good := by
    have h1 := measureReal_mono (μ := P) hsub_compl
    have h2 := measureReal_union_le (μ := P) S_good S_fail; linarith
  exact ⟨Ω, inferInstance, P, D, hD_fin, ys, ωs_y, ωs_u, G, S_u, S_v, R_u, u_train, v_train, ur,
    U_set, u, 1 / 2, L, L_bar, by linarith, hD_real, by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by positivity, hGu_ne, hG_nl, hSu_ne, hSvGu_ne, hfill_pos, hRu_ne, hsep_y, hcondN,
    hcondγy, hind_y, hlaw_y, hG_lip, fun _ ↦ rfl, hur_eq, hsep_u, hcondγu, hind_u, hlaw_u,
    hU_comp, hu_mem, h_im,
    fun ω ↦ norm_sub_rfOperatorSurrogate_reduced_le hG_lip S_u S_v (R_u ω) _ u, hP_good⟩

end NonVacuityWitness

end Papers.arxiv_2503_00300
