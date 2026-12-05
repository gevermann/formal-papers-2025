module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyu Li, Xiangru Zhong, Bin Hu, Huan Zhang,
"Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems",
arXiv:2504.17102 (v1), https://arxiv.org/abs/2504.17102. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.Matrix

/-!
# Preliminaries, Matrix-Induced Norms, and Contraction Metrics (`arXiv:2504.17102`)

Core definitions and basic analytic/algebraic properties for discrete-time nonlinear closed-loop
dynamical systems, positive (semi)definite matrix quadratic forms and norms, $\ell_\infty$ closed
balls, and contraction metrics from Haoyu Li, Xiangru Zhong, Bin Hu, and Huan Zhang,
*Neural Contraction Metrics with Formal Guarantees for Discrete-Time Nonlinear Dynamical Systems*
(`arXiv:2504.17102v1`, `sections/notations.tex`).

## Main declarations

- **Closed-loop systems and trajectories**: `Papers.arxiv_2504_17102.closedLoop`,
  `Papers.arxiv_2504_17102.closedLoop_def`, `Papers.arxiv_2504_17102.closedLoop_apply`,
  `Papers.arxiv_2504_17102.trajectory`, `Papers.arxiv_2504_17102.trajectory_def`,
  `Papers.arxiv_2504_17102.trajectory_zero`, `Papers.arxiv_2504_17102.trajectory_succ`,
  `Papers.arxiv_2504_17102.trajectory_eq_iterate`, `Papers.arxiv_2504_17102.trajectory_add`,
  `Papers.arxiv_2504_17102.trajectory_closedLoop_eq_stateRollout`,
  `Papers.arxiv_2504_17102.trajectory_mem`,
  `Papers.arxiv_2504_17102.isPositiveInvariantSet_univ_iff_mapsTo`.
- **Matrix quadratic forms and norms**: `Papers.arxiv_2504_17102.quadForm`,
  `Papers.arxiv_2504_17102.quadForm_def`,
  `Papers.arxiv_2504_17102.posDef_of_pos_of_posSemidef_sub`,
  `Papers.arxiv_2504_17102.abs_dotProduct_mulVec_le_sqrt`,
  `Papers.arxiv_2504_17102.matrixNorm`, `Papers.arxiv_2504_17102.matrixNorm_def`,
  `Papers.arxiv_2504_17102.matrixNorm_add_le`,
  `Papers.arxiv_2504_17102.continuousOn_matrixNorm_prod`,
  `Papers.arxiv_2504_17102.exists_delta_matrixNorm_le_mul_of_uniformContinuousOn`,
  `Papers.arxiv_2504_17102.matrixNorm_intervalIntegral_le`.
- **Infinity-norm closed balls**: `Papers.arxiv_2504_17102.infBall`,
  `Papers.arxiv_2504_17102.infBall_def`, `Papers.arxiv_2504_17102.mem_infBall_iff`,
  `Papers.arxiv_2504_17102.mem_infBall_iff_forall_abs_le`,
  `Papers.arxiv_2504_17102.closedBall_subset_infBall`,
  `Papers.arxiv_2504_17102.infBall_subset_closedBall`,
  `Papers.arxiv_2504_17102.infBall_mem_nhds`, `Papers.arxiv_2504_17102.isClosed_infBall`,
  `Papers.arxiv_2504_17102.isCompact_infBall`, `Papers.arxiv_2504_17102.convex_infBall`.
- **Metrics and contraction**: `Papers.arxiv_2504_17102.IsMetric`,
  `Papers.arxiv_2504_17102.IsMetric.toMetricSpace`,
  `Papers.arxiv_2504_17102.IsContractionMetric`,
  `Papers.arxiv_2504_17102.IsContractionMetric.dist_trajectory_le`,
  `Papers.arxiv_2504_17102.IsContractionMetric.tendsto_dist_trajectory_zero`,
  `Papers.arxiv_2504_17102.IsContractionMetric.eq_of_isFixedPt`,
  `Papers.arxiv_2504_17102.IsContractingOn`, `Papers.arxiv_2504_17102.euclideanSubDist`,
  `Papers.arxiv_2504_17102.isMetric_euclideanSubDist`,
  `Papers.arxiv_2504_17102.isContractionMetric_euclideanSubDist_of_lipschitz`.

## Source correspondence

In `sections/notations.tex` (`arXiv:2504.17102v1`, lines 1–22):
- Section 2, Equation (1) (lines 1–5): `Papers.arxiv_2504_17102.closedLoop`,
  `Papers.arxiv_2504_17102.trajectory`,
  `Papers.arxiv_2504_17102.trajectory_closedLoop_eq_stateRollout`,
  `Papers.arxiv_2504_17102.isPositiveInvariantSet_univ_iff_mapsTo`,
  `Papers.arxiv_2504_17102.quadForm`, `Papers.arxiv_2504_17102.matrixNorm`,
  `Papers.arxiv_2504_17102.infBall`, `Papers.arxiv_2504_17102.IsMetric`.
- Section 2, Definition 1 (lines 10–22): `Papers.arxiv_2504_17102.IsContractionMetric`,
  `Papers.arxiv_2504_17102.IsContractingOn`,
  `Papers.arxiv_2504_17102.IsContractionMetric.tendsto_dist_trajectory_zero`,
  `Papers.arxiv_2504_17102.euclideanSubDist`,
  `Papers.arxiv_2504_17102.isContractionMetric_euclideanSubDist_of_lipschitz`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_17102

/-! ### Closed-loop systems and trajectories -/

section ClosedLoopTrajectory

/-- Closed-loop discrete-time transition map `x ↦ g x (π x)` induced by open-loop dynamics `g`
and state-feedback policy `π`. -/
def closedLoop {n : ℕ} {U : Type*}
    (g : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → U)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  g x (π x)

/-- Curried definitional characterization of `Papers.arxiv_2504_17102.closedLoop`. -/
theorem closedLoop_def {n : ℕ} {U : Type*}
    (g : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → U) :
    closedLoop g π = fun x ↦ g x (π x) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2504_17102.closedLoop`. -/
@[simp, grind =]
lemma closedLoop_apply {n : ℕ} {U : Type*}
    (g : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → U)
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoop g π x = g x (π x) := rfl

/-- Discrete-time autonomous state trajectory `k ↦ trajectory f k x₀` starting at `x₀ : X`
under `f : X → X`. -/
def trajectory {X : Type*} (f : X → X) : ℕ → X → X
  | 0, x₀ => x₀
  | k + 1, x₀ => f (trajectory f k x₀)

/-- Definitional `Nat.rec` characterization of `Papers.arxiv_2504_17102.trajectory`. -/
theorem trajectory_def {X : Type*} (f : X → X) :
    trajectory f = fun k x₀ ↦ Nat.rec x₀ (fun _ xk ↦ f xk) k := by
  funext k x₀
  induction k with
  | zero => rfl
  | succ k ih => simp only [trajectory, ih]

/-- At step `0`, `Papers.arxiv_2504_17102.trajectory f 0 x₀` equals the initial state `x₀`. -/
@[simp, grind =]
lemma trajectory_zero {X : Type*} (f : X → X) (x₀ : X) :
    trajectory f 0 x₀ = x₀ := rfl

/-- One-step recurrence `trajectory f (k + 1) x₀ = f (trajectory f k x₀)`. -/
@[simp, grind =]
lemma trajectory_succ {X : Type*} (f : X → X) (k : ℕ) (x₀ : X) :
    trajectory f (k + 1) x₀ = f (trajectory f k x₀) := rfl

/-- Equivalence between `Papers.arxiv_2504_17102.trajectory f k x₀` and
`Function.iterate f k x₀`. -/
theorem trajectory_eq_iterate {X : Type*} (f : X → X) (k : ℕ) (x₀ : X) :
    trajectory f k x₀ = f^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trajectory_succ, Function.iterate_succ_apply', ih]

/-- Time-shift semigroup property `trajectory f (m + n) x₀ = trajectory f n (trajectory f m x₀)`. -/
theorem trajectory_add {X : Type*} (f : X → X) (m n : ℕ) (x₀ : X) :
    trajectory f (m + n) x₀ = trajectory f n (trajectory f m x₀) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, trajectory_succ, trajectory_succ, ih]

/-- Identification of the closed-loop trajectory `trajectory (closedLoop g π) k x₀` with
`Dynamics.stateRollout` using both dummy-input closed-loop rollout and open-loop rollout under the
evaluated control sequence `t ↦ π (trajectory (closedLoop g π) t x₀)`. -/
theorem trajectory_closedLoop_eq_stateRollout {n : ℕ} {U : Type*}
    (g : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) → U)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    trajectory (closedLoop g π) k x₀ =
        Dynamics.stateRollout (fun _ x _ ↦ closedLoop g π x) x₀ (fun _ ↦ ()) k ∧
      trajectory (closedLoop g π) k x₀ =
        Dynamics.stateRollout (fun _ x u ↦ g x u) x₀
          (fun t ↦ π (trajectory (closedLoop g π) t x₀)) k := by
  constructor <;>
  · induction k with
    | zero => rfl
    | succ k ih => simp [ih, closedLoop_apply]

/-- A forward-invariant set `𝒳` under `f` contains `trajectory f k x₀` for every `x₀ ∈ 𝒳` and
`k : ℕ`. -/
theorem trajectory_mem {X : Type*} {f : X → X} {𝒳 : Set X}
    (hf : Set.MapsTo f 𝒳 𝒳) {x₀ : X} (hx₀ : x₀ ∈ 𝒳) (k : ℕ) :
    trajectory f k x₀ ∈ 𝒳 := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact hf ih

/-- Without state constraints (`𝕏 = Set.univ`), `Dynamics.IsPositiveInvariantSet f Set.univ 𝒳` is
equivalent to `Set.MapsTo f 𝒳 𝒳`. -/
theorem isPositiveInvariantSet_univ_iff_mapsTo {X : Type*} (f : X → X) (𝒳 : Set X) :
    Dynamics.IsPositiveInvariantSet f Set.univ 𝒳 ↔ Set.MapsTo f 𝒳 𝒳 := by
  simp [Set.MapsTo]

end ClosedLoopTrajectory

/-! ### Matrix quadratic forms, matrix-induced norms, and infinity balls -/

section QuadForm

/-- Quadratic form `x ↦ xᵀ P x` on `EuclideanSpace ℝ (Fin n)`. -/
def quadForm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct x.ofLp (P *ᵥ x.ofLp)

/-- Definitional characterization of `Dynamics.quadForm`. -/
theorem quadForm_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P x = dotProduct x.ofLp (P *ᵥ x.ofLp) := rfl

/-- Evaluation of `Dynamics.quadForm` at `0`. -/
@[simp, grind =]
lemma quadForm_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadForm P 0 = 0 := by
  simp [quadForm_def]

/-- Symmetry of `Dynamics.quadForm` under vector negation. -/
@[simp, grind =]
lemma quadForm_neg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P (-x) = quadForm P x := by
  simp [quadForm_def, Matrix.mulVec_neg]

/-- Quadratic homogeneity of `Dynamics.quadForm` under scalar multiplication of the vector. -/
theorem quadForm_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P (c • x) = c ^ 2 * quadForm P x := by
  simp only [quadForm_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- `Dynamics.quadForm` of the identity matrix equals the squared Euclidean norm. -/
@[simp]
lemma quadForm_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadForm 1 x = ‖x‖ ^ 2 := by
  rw [quadForm_def, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

/-- Scalar linearity of `Dynamics.quadForm` in the matrix argument. -/
theorem quadForm_smul_matrix {n : ℕ} (c : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (c • P) x = c * quadForm P x := by
  simp [quadForm_def, Matrix.smul_mulVec]

/-- Additivity of `Dynamics.quadForm` in the matrix argument. -/
theorem quadForm_add_matrix {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (P + Q) x = quadForm P x + quadForm Q x := by
  simp [quadForm_def, Matrix.add_mulVec, dotProduct_add]

/-- Subtractivity of `Dynamics.quadForm` in the matrix argument. -/
theorem quadForm_sub_matrix {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (P - Q) x = quadForm P x - quadForm Q x := by
  simp [quadForm_def, Matrix.sub_mulVec, dotProduct_sub]

/-- Quadratic form of `Aᵀ * A` equals the squared Euclidean norm of `A *ᵥ x`. -/
theorem quadForm_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (Aᵀ * A) x =
      ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  rw [quadForm_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

/-- Nonnegativity of `Dynamics.quadForm` for a positive semidefinite matrix. -/
theorem quadForm_nonneg_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadForm P x := by
  simpa [quadForm_def] using hP.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `Dynamics.quadForm` on nonzero vectors for a positive definite matrix. -/
theorem quadForm_pos_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < quadForm P x := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa [quadForm_def] using hP.dotProduct_mulVec_pos hx'

/-- For a positive definite matrix `P`, `quadForm P x = 0` holds if and only if `x = 0`. -/
theorem quadForm_eq_zero_iff_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x : EuclideanSpace ℝ (Fin n)} :
    quadForm P x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quadForm_zero P⟩
  by_contra hx
  exact (quadForm_pos_of_posDef hP hx).ne' h

/-- Loewner monotonicity of `Dynamics.quadForm`. -/
theorem quadForm_le_quadForm_of_posSemidef_sub {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hQP : (Q - P).PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P x ≤ quadForm Q x := by
  rw [← sub_nonneg, ← quadForm_sub_matrix]
  exact quadForm_nonneg_of_posSemidef hQP x

/-- Uniform Loewner lower bound `μ I ⪯ P` implies `μ * ‖x‖ ^ 2 ≤ quadForm P x`. -/
theorem mul_norm_sq_le_quadForm_of_posSemidef_sub {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℝ} (hP : (P - μ • 1).PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    μ * ‖x‖ ^ 2 ≤ quadForm P x := by
  simpa [quadForm_smul_matrix, quadForm_one] using
    quadForm_le_quadForm_of_posSemidef_sub hP x

/-- Uniform Loewner upper bound `P ⪯ η I` implies `quadForm P x ≤ η * ‖x‖ ^ 2`. -/
theorem quadForm_le_mul_norm_sq_of_posSemidef_sub {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {η : ℝ} (hP : (η • 1 - P).PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P x ≤ η * ‖x‖ ^ 2 := by
  simpa [quadForm_smul_matrix, quadForm_one] using
    quadForm_le_quadForm_of_posSemidef_sub hP x

/-- A matrix `P` satisfying `μ I ⪯ P` with `0 < μ` is positive definite. -/
theorem posDef_of_pos_of_posSemidef_sub {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hP : (P - μ • 1).PosSemidef) :
    P.PosDef := by
  have hμI : (μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (IsSelfAdjoint.smul (IsSelfAdjoint.all μ) Matrix.isHermitian_one) fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsum : 0 < x ⬝ᵥ x :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos hμ hsum
  simpa using hμI.add_posSemidef hP

private lemma quadForm_add_smul {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    quadForm P (t • x + y) =
      t ^ 2 * quadForm P x + 2 * t * dotProduct x.ofLp (P *ᵥ y.ofLp) + quadForm P y := by
  have hsymm : Pᵀ = P := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hxy : dotProduct y.ofLp (P *ᵥ x.ofLp) = dotProduct x.ofLp (P *ᵥ y.ofLp) := by
    have h := Matrix.dotProduct_transpose_mulVec P y.ofLp x.ofLp
    rwa [hsymm] at h
  simp only [quadForm_def, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hxy]
  ring

/-- Cauchy–Schwarz inequality for the bilinear form induced by a positive semidefinite matrix. -/
theorem abs_dotProduct_mulVec_le_sqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    |dotProduct x.ofLp (P *ᵥ y.ofLp)| ≤ √(quadForm P x) * √(quadForm P y) := by
  set a := quadForm P x
  set b := dotProduct x.ofLp (P *ᵥ y.ofLp)
  set c := quadForm P y
  have ha : 0 ≤ a := quadForm_nonneg_of_posSemidef hP x
  have hc : 0 ≤ c := quadForm_nonneg_of_posSemidef hP y
  have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := fun t ↦ by
    have hq := quadForm_nonneg_of_posSemidef hP (t • x + y)
    rwa [quadForm_add_smul hP t x y] at hq
  have hsq : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hb0 : b = 0 := by
        by_contra hb
        have ht := hpoly (-(c + 1) / (2 * b))
        have hmul : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
          field_simp
        simp only [← ha0, mul_zero, zero_add, hmul] at ht
        linarith
      simp [hb0, ← ha0]
    · have ht := hpoly (-b / a)
      have hmul : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = c - b ^ 2 / a := by
        field_simp
        ring
      rw [hmul, sub_nonneg, div_le_iff₀ ha_pos] at ht
      linarith
  calc
    |b| = √(b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ √(a * c) := Real.sqrt_le_sqrt hsq
    _ = √a * √c := Real.sqrt_mul ha c

end QuadForm

section MatrixNorm

/-- Matrix-induced norm `‖x‖_P = √(xᵀ P x)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixNorm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(quadForm P x)

/-- Definitional characterization of `Dynamics.matrixNorm`. -/
theorem matrixNorm_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixNorm P x = √(quadForm P x) := rfl

/-- Nonnegativity of `Dynamics.matrixNorm`. -/
theorem matrixNorm_nonneg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ matrixNorm P x :=
  Real.sqrt_nonneg _

/-- `Dynamics.matrixNorm P 0 = 0`. -/
@[simp, grind =]
lemma matrixNorm_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    matrixNorm P 0 = 0 := by
  simp [matrixNorm_def]

/-- Symmetry of `Dynamics.matrixNorm` under vector negation. -/
@[simp, grind =]
lemma matrixNorm_neg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixNorm P (-x) = matrixNorm P x := by
  simp [matrixNorm_def]

/-- Absolute homogeneity of `Dynamics.matrixNorm` under scalar multiplication. -/
theorem matrixNorm_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixNorm P (c • x) = |c| * matrixNorm P x := by
  rw [matrixNorm_def, quadForm_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    matrixNorm_def]

/-- For a positive semidefinite matrix `P`, `matrixNorm P x ^ 2 = quadForm P x`. -/
theorem matrixNorm_sq_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    matrixNorm P x ^ 2 = quadForm P x :=
  Real.sq_sqrt (quadForm_nonneg_of_posSemidef hP x)

/-- `Dynamics.matrixNorm` of the identity matrix equals the Euclidean norm. -/
@[simp]
lemma matrixNorm_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matrixNorm 1 x = ‖x‖ := by
  rw [matrixNorm_def, quadForm_one, Real.sqrt_sq (norm_nonneg x)]

/-- Definiteness of `Dynamics.matrixNorm` for a positive definite matrix. -/
theorem matrixNorm_eq_zero_iff_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x : EuclideanSpace ℝ (Fin n)} :
    matrixNorm P x = 0 ↔ x = 0 := by
  rw [matrixNorm_def, Real.sqrt_eq_zero (quadForm_nonneg_of_posSemidef hP.posSemidef x),
    quadForm_eq_zero_iff_of_posDef hP]

/-- Strict positivity of `Dynamics.matrixNorm` on nonzero vectors for a positive definite matrix. -/
theorem matrixNorm_pos_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < matrixNorm P x :=
  Real.sqrt_pos.mpr (quadForm_pos_of_posDef hP hx)

/-- Triangle inequality for `Dynamics.matrixNorm` under a positive semidefinite matrix. -/
theorem matrixNorm_add_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    matrixNorm P (x + y) ≤ matrixNorm P x + matrixNorm P y := by
  rw [← sq_le_sq₀ (matrixNorm_nonneg P _)
    (add_nonneg (matrixNorm_nonneg P x) (matrixNorm_nonneg P y)),
    matrixNorm_sq_of_posSemidef hP]
  have hadd : quadForm P (x + y) =
      quadForm P x + 2 * dotProduct x.ofLp (P *ᵥ y.ofLp) + quadForm P y := by
    simpa only [one_smul, one_pow, mul_one, one_mul] using quadForm_add_smul hP 1 x y
  have hcs := (le_abs_self (dotProduct x.ofLp (P *ᵥ y.ofLp))).trans
    (abs_dotProduct_mulVec_le_sqrt hP x y)
  rw [← matrixNorm_def P x, ← matrixNorm_def P y] at hcs
  rw [hadd, ← matrixNorm_sq_of_posSemidef hP x, ← matrixNorm_sq_of_posSemidef hP y]
  nlinarith

/-- Triangle inequality for vector difference under `Dynamics.matrixNorm`. -/
theorem matrixNorm_sub_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    matrixNorm P (x - y) ≤ matrixNorm P x + matrixNorm P y := by
  simpa only [sub_eq_add_neg, matrixNorm_neg] using matrixNorm_add_le hP x (-y)

/-- Reverse triangle inequality for `Dynamics.matrixNorm`. -/
theorem abs_matrixNorm_sub_matrixNorm_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    |matrixNorm P x - matrixNorm P y| ≤ matrixNorm P (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := matrixNorm_add_le hP (x - y) y
    simpa only [sub_add_cancel] using sub_le_iff_le_add.mpr h
  · have h := matrixNorm_add_le hP (y - x) x
    have hsym : matrixNorm P (y - x) = matrixNorm P (x - y) := by
      rw [← neg_sub x y, matrixNorm_neg]
    rw [hsym, sub_add_cancel] at h
    exact sub_le_iff_le_add.mpr h

/-- Uniform Loewner lower bound `μ I ⪯ P` (`0 ≤ μ`) yields `√μ * ‖x‖ ≤ matrixNorm P x`. -/
theorem sqrt_mul_norm_le_matrixNorm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hP : (P - μ • 1).PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    √μ * ‖x‖ ≤ matrixNorm P x := by
  calc
    √μ * ‖x‖ = √μ * √(‖x‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg x)]
    _ = √(μ * ‖x‖ ^ 2) := (Real.sqrt_mul hμ (‖x‖ ^ 2)).symm
    _ ≤ √(quadForm P x) := Real.sqrt_le_sqrt (mul_norm_sq_le_quadForm_of_posSemidef_sub hP x)
    _ = matrixNorm P x := rfl

/-- Uniform Loewner upper bound `P ⪯ η I` yields `matrixNorm P x ≤ √η * ‖x‖`. -/
theorem matrixNorm_le_sqrt_mul_norm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hP : (η • 1 - P).PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    matrixNorm P x ≤ √η * ‖x‖ := by
  have hq := quadForm_le_mul_norm_sq_of_posSemidef_sub hP x
  rcases le_total 0 η with hη | hη
  · calc
      matrixNorm P x = √(quadForm P x) := rfl
      _ ≤ √(η * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hq
      _ = √η * √(‖x‖ ^ 2) := Real.sqrt_mul hη (‖x‖ ^ 2)
      _ = √η * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
  · have hq0 : quadForm P x ≤ 0 := hq.trans (mul_nonpos_of_nonpos_of_nonneg hη (sq_nonneg _))
    rw [matrixNorm_def, Real.sqrt_eq_zero_of_nonpos hq0, Real.sqrt_eq_zero_of_nonpos hη, zero_mul]

/-- Joint continuity of `(x, v) ↦ matrixNorm (M x) v` on `𝒳 ×ˢ Set.univ` when `M` is continuous
on `𝒳`. -/
theorem continuousOn_matrixNorm_prod {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M 𝒳) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      matrixNorm (M p.1) p.2) (𝒳 ×ˢ Set.univ) := by
  have hM1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      M p.1) (𝒳 ×ˢ Set.univ) :=
    hM.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hcoord : ∀ i : Fin n,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        p.2 i) (𝒳 ×ˢ Set.univ) := fun i ↦
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn
  have hmat : ∀ i j : Fin n,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        M p.1 i j) (𝒳 ×ˢ Set.univ) := fun i j ↦
    ((continuous_apply j).comp (continuous_apply i :
      Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i)).continuousOn.comp
      hM1 (fun _ _ ↦ Set.mem_univ _)
  have hsum : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      quadForm (M p.1) p.2) (𝒳 ×ˢ Set.univ) := by
    simp_rw [quadForm_def, dotProduct, Matrix.mulVec]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦
      (hcoord i).mul (continuousOn_finsetSum Finset.univ fun j _ ↦ (hmat i j).mul (hcoord j))
  exact hsum.sqrt

/-- Multiplicative comparison of `matrixNorm (M y)` against `matrixNorm (M x)` under uniform
continuity and uniform Loewner lower bound `μ I ⪯ M x` (`0 < μ`). -/
theorem exists_delta_matrixNorm_le_mul_of_uniformContinuousOn {n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : UniformContinuousOn M 𝒳)
    {μ : ℝ} (hμ : 0 < μ) (hlb : ∀ x ∈ 𝒳, (M x - μ • 1).PosSemidef)
    {c : ℝ} (hc : 1 < c) :
    ∃ δ > 0, ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖x - y‖ ≤ δ → ∀ v : EuclideanSpace ℝ (Fin n),
      matrixNorm (M y) v ≤ c * matrixNorm (M x) v := by
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  set ε : ℝ := (c ^ 2 - 1) * μ / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hentry : ∀ i j : Fin n,
      ∃ δ > 0, ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, dist x y < δ → dist (M x i j) (M y i j) < ε := by
    intro i j
    have hproj : UniformContinuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) :=
      (Pi.uniformContinuous_proj (fun _ : Fin n ↦ ℝ) j).comp
        (Pi.uniformContinuous_proj (fun _ : Fin n ↦ Fin n → ℝ) i)
    exact Metric.uniformContinuousOn_iff.mp (hproj.comp_uniformContinuousOn hM) ε hε
  choose δf hδf_pos hδf_spec using hentry
  let S : Finset ℝ := insert 1 (Finset.univ.image fun p : Fin n × Fin n ↦ δf p.1 p.2)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set δmin := S.min' hS_ne
  have hδmin_pos : 0 < δmin := by
    have hm : δmin ∈ S := Finset.min'_mem S hS_ne
    rcases Finset.mem_insert.mp hm with h1 | hm'
    · rw [h1]
      exact zero_lt_one
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm'
      rw [← hp]
      exact hδf_pos p.1 p.2
  refine ⟨δmin / 2, half_pos hδmin_pos, fun x hx y hy hxy v ↦ ?_⟩
  have hxy_lt : ∀ i j : Fin n, dist x y < δf i j := fun i j ↦ by
    have hle : δmin ≤ δf i j :=
      Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
    rw [dist_eq_norm]
    linarith
  have hentry_lt : ∀ i j : Fin n, |M y i j - M x i j| < ε := fun i j ↦ by
    simpa only [Real.dist_eq, abs_sub_comm] using hδf_spec i j x hx y hy (hxy_lt i j)
  have hsum_abs_sq : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    let oneVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let absVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |v i|)
    have hcs := real_inner_le_norm oneVec absVec
    have hinner : inner ℝ oneVec absVec = ∑ i : Fin n, |v i| := by
      simp [oneVec, absVec, PiLp.inner_apply]
    have hone_sq : ‖oneVec‖ ^ 2 = (n : ℝ) := by
      simp [oneVec, EuclideanSpace.real_norm_sq_eq]
    have habs_sq : ‖absVec‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [absVec, EuclideanSpace.real_norm_sq_eq]
    rw [hinner] at hcs
    calc
      (∑ i : Fin n, |v i|) ^ 2 ≤ (‖oneVec‖ * ‖absVec‖) ^ 2 :=
        sq_le_sq' (by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (v i))])
          hcs
      _ = ‖oneVec‖ ^ 2 * ‖absVec‖ ^ 2 := mul_pow _ _ 2
      _ = (n : ℝ) * ‖v‖ ^ 2 := by rw [hone_sq, habs_sq]
  have hdiff : quadForm (M y) v - quadForm (M x) v ≤ ε * (n : ℝ) * ‖v‖ ^ 2 := by
    calc
      quadForm (M y) v - quadForm (M x) v
        = dotProduct v.ofLp ((M y - M x) *ᵥ v.ofLp) := by
          rw [← quadForm_sub_matrix, quadForm_def]
      _ = ∑ i : Fin n, ∑ j : Fin n, v i * (M y i j - M x i j) * v j := by
          simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i| * ε * |v j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          calc
            v i * (M y i j - M x i j) * v j ≤ |v i * (M y i j - M x i j) * v j| := le_abs_self _
            _ = |v i| * |M y i j - M x i j| * |v j| := by simp [abs_mul]
            _ ≤ |v i| * ε * |v j| := by
              gcongr
              exact (hentry_lt i j).le
      _ = ε * (∑ i : Fin n, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ ε * ((n : ℝ) * ‖v‖ ^ 2) := by gcongr
      _ = ε * (n : ℝ) * ‖v‖ ^ 2 := by ring
  have hμv : μ * ‖v‖ ^ 2 ≤ quadForm (M x) v :=
    mul_norm_sq_le_quadForm_of_posSemidef_sub (hlb x hx) v
  have hqx_nonneg : 0 ≤ quadForm (M x) v :=
    (mul_nonneg hμ.le (sq_nonneg ‖v‖)).trans hμv
  have hratio : ε * (n : ℝ) ≤ (c ^ 2 - 1) * μ := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn : (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    calc
      ε * (n : ℝ) = (c ^ 2 - 1) * μ * ((n : ℝ) / ((n : ℝ) + 1)) := by
        simp only [ε]; ring
      _ ≤ (c ^ 2 - 1) * μ * 1 := by
        gcongr
        exact (div_le_one hn1).mpr hn
      _ = (c ^ 2 - 1) * μ := mul_one _
  have hquad_le : quadForm (M y) v ≤ c ^ 2 * quadForm (M x) v := by
    calc
      quadForm (M y) v = quadForm (M x) v + (quadForm (M y) v - quadForm (M x) v) := by ring
      _ ≤ quadForm (M x) v + ε * (n : ℝ) * ‖v‖ ^ 2 := by gcongr
      _ ≤ quadForm (M x) v + ((c ^ 2 - 1) * μ) * ‖v‖ ^ 2 := by gcongr
      _ = quadForm (M x) v + (c ^ 2 - 1) * (μ * ‖v‖ ^ 2) := by ring
      _ ≤ quadForm (M x) v + (c ^ 2 - 1) * quadForm (M x) v := by gcongr
      _ = c ^ 2 * quadForm (M x) v := by ring
  calc
    matrixNorm (M y) v = √(quadForm (M y) v) := rfl
    _ ≤ √(c ^ 2 * quadForm (M x) v) := Real.sqrt_le_sqrt hquad_le
    _ = √(c ^ 2) * √(quadForm (M x) v) := Real.sqrt_mul (sq_nonneg c) _
    _ = c * matrixNorm (M x) v := by rw [Real.sqrt_sq (by linarith), matrixNorm_def]

/-- Interval-integral Minkowski inequality for `Dynamics.matrixNorm` under a positive semidefinite
matrix `P`. -/
theorem matrixNorm_intervalIntegral_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg : ContinuousOn g (Set.Icc a b)) :
    matrixNorm P (∫ t in a..b, g t) ≤ ∫ t in a..b, matrixNorm P (g t) := by
  set w : EuclideanSpace ℝ (Fin n) := ∫ t in a..b, g t
  rcases eq_or_lt_of_le (matrixNorm_nonneg P w) with hw0 | hw_pos
  · rw [← hw0]
    exact intervalIntegral.integral_nonneg hab fun t _ ↦ matrixNorm_nonneg P (g t)
  · let L₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ dotProduct w.ofLp (P *ᵥ v.ofLp)
        map_add' := fun u v ↦ by simp [Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun c u ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
    have hL₀_cont : Continuous L₀ := by
      have hfn : (L₀ : EuclideanSpace ℝ (Fin n) → ℝ) =
          fun v ↦ ∑ i : Fin n, w i * ∑ j : Fin n, P i j * v j := by
        ext v
        simp [L₀, dotProduct, Matrix.mulVec]
      rw [hfn]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (PiLp.continuous_apply 2 _ j))
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ⟨L₀, hL₀_cont⟩
    have hg_int : IntervalIntegrable g MeasureTheory.volume a b :=
      hg.intervalIntegrable_of_Icc hab
    have hLw : L w = matrixNorm P w ^ 2 := by
      change dotProduct w.ofLp (P *ᵥ w.ofLp) = matrixNorm P w ^ 2
      rw [← quadForm_def, matrixNorm_sq_of_posSemidef hP]
    have hcomm : L w = ∫ t in a..b, L (g t) := (L.intervalIntegral_comp_comm hg_int).symm
    have hL_cont : ContinuousOn (fun t ↦ L (g t)) (Set.Icc a b) :=
      L.continuous.comp_continuousOn hg
    have hmn_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ matrixNorm P v) := by
      have hq : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ quadForm P v) := by
        simp_rw [quadForm_def, dotProduct, Matrix.mulVec]
        exact continuous_finsetSum Finset.univ fun i _ ↦
          (PiLp.continuous_apply 2 _ i).mul (continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (PiLp.continuous_apply 2 _ j))
      exact hq.sqrt
    have hrhs_cont : ContinuousOn (fun t ↦ matrixNorm P w * matrixNorm P (g t)) (Set.Icc a b) :=
      continuousOn_const.mul (hmn_cont.comp_continuousOn hg)
    have hmono : ∫ t in a..b, L (g t) ≤ ∫ t in a..b, matrixNorm P w * matrixNorm P (g t) := by
      refine intervalIntegral.integral_mono_on hab (hL_cont.intervalIntegrable_of_Icc hab)
        (hrhs_cont.intervalIntegrable_of_Icc hab) fun t _ ↦ ?_
      change dotProduct w.ofLp (P *ᵥ (g t).ofLp) ≤ matrixNorm P w * matrixNorm P (g t)
      exact (le_abs_self _).trans (abs_dotProduct_mulVec_le_sqrt hP w (g t))
    rw [← hcomm, hLw, intervalIntegral.integral_const_mul, sq] at hmono
    exact le_of_mul_le_mul_left hmono hw_pos

end MatrixNorm

section InfBall

/-- Closed $\ell_\infty$ ball `B(x; ε) = {y | ‖y.ofLp - x.ofLp‖ ≤ ε}` around `x` of radius `ε`. -/
def infBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ‖y.ofLp - x.ofLp‖ ≤ ε}

/-- Definitional characterization of `Dynamics.infBall`. -/
theorem infBall_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    infBall x ε = {y | ‖y.ofLp - x.ofLp‖ ≤ ε} := rfl

/-- Membership characterization for `Dynamics.infBall`. -/
@[simp, grind =]
lemma mem_infBall_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {ε : ℝ} :
    y ∈ infBall x ε ↔ ‖y.ofLp - x.ofLp‖ ≤ ε := Iff.rfl

/-- Coordinatewise characterization of `Dynamics.infBall` for `0 ≤ ε`. -/
theorem mem_infBall_iff_forall_abs_le {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : 0 ≤ ε) :
    y ∈ infBall x ε ↔ ∀ i : Fin n, |y i - x i| ≤ ε := by
  rw [mem_infBall_iff, pi_norm_le_iff_of_nonneg hε]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- Center membership in `Dynamics.infBall` when `0 ≤ ε`. -/
theorem self_mem_infBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    x ∈ infBall x ε := by
  simpa [mem_infBall_iff] using hε

/-- Symmetry of membership in `Dynamics.infBall`. -/
theorem mem_infBall_comm {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {ε : ℝ} :
    y ∈ infBall x ε ↔ x ∈ infBall y ε := by
  simp only [mem_infBall_iff, norm_sub_rev]

/-- Translation characterization of `Dynamics.infBall` by `x`. -/
theorem add_mem_infBall_iff_mem_infBall_zero {n : ℕ}
    {x δ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} :
    x + δ ∈ infBall x ε ↔ δ ∈ infBall 0 ε := by
  simp only [mem_infBall_iff, WithLp.ofLp_add, WithLp.ofLp_zero, add_sub_cancel_left, sub_zero]

/-- Difference characterization of `Dynamics.infBall`. -/
theorem sub_mem_infBall_zero_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {ε : ℝ} :
    y - x ∈ infBall 0 ε ↔ y ∈ infBall x ε := by
  simp only [mem_infBall_iff, WithLp.ofLp_sub, WithLp.ofLp_zero, sub_zero]

/-- The Euclidean closed ball is contained in the $\ell_\infty$ closed ball of the same radius. -/
theorem closedBall_subset_infBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    Metric.closedBall x ε ⊆ infBall x ε := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hle : ‖y.ofLp - x.ofLp‖ ≤ ‖y - x‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)).dist_le_mul y x
  exact hle.trans hy

/-- The $\ell_\infty$ closed ball of radius `ε ≥ 0` is contained in the Euclidean closed ball of
radius `√n * ε`. -/
theorem infBall_subset_closedBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    infBall x ε ⊆ Metric.closedBall x (√(n : ℝ) * ε) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hcoord := (mem_infBall_iff_forall_abs_le hε).mp hy
  have hsq : ‖y - x‖ ^ 2 ≤ (√(n : ℝ) * ε) ^ 2 := by
    calc
      ‖y - x‖ ^ 2 = ∑ i : Fin n, (y i - x i) ^ 2 := EuclideanSpace.real_norm_sq_eq (y - x)
      _ ≤ ∑ _i : Fin n, ε ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs (y i - x i)]
        exact sq_le_sq' (by linarith [abs_nonneg (y i - x i), hcoord i]) (hcoord i)
      _ = (n : ℝ) * ε ^ 2 := by simp
      _ = (√(n : ℝ) * ε) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hε)).mp hsq

/-- For `0 < ε`, `infBall x ε` is a neighborhood of `x`. -/
theorem infBall_mem_nhds {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    infBall x ε ∈ nhds x :=
  Filter.mem_of_superset (Metric.closedBall_mem_nhds x hε) (closedBall_subset_infBall x ε)

/-- `infBall x ε` is closed. -/
theorem isClosed_infBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    IsClosed (infBall x ε) :=
  isClosed_le ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).sub continuous_const).norm
    continuous_const

/-- `infBall x ε` is compact. -/
theorem isCompact_infBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    IsCompact (infBall x ε) := by
  rcases lt_or_ge ε 0 with hε | hε
  · have hemp : infBall x ε = ∅ := by
      ext y
      simp only [mem_infBall_iff, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε.trans_le (norm_nonneg _)
    rw [hemp]
    exact isCompact_empty
  · exact (isCompact_closedBall x (√(n : ℝ) * ε)).of_isClosed_subset
      (isClosed_infBall x ε) (infBall_subset_closedBall x hε)

/-- `infBall x ε` is convex. -/
theorem convex_infBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    Convex ℝ (infBall x ε) := by
  have heq : infBall x ε =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) ⁻¹' Metric.closedBall x.ofLp ε := by
    ext y
    simp [mem_infBall_iff, Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  exact (convex_closedBall x.ofLp ε).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

end InfBall

/-! ### Metric and contraction predicates -/

section ContractionMetrics

/-- Predicate asserting that `d : α → α → ℝ` is a metric on `α`: reflexivity, symmetry, triangle
inequality, and definiteness (`d x y = 0 → x = y`). -/
def IsMetric {α : Type*} (d : α → α → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧
  (∀ x y, d x y = 0 → x = y)

/-- Definitional equality for `Dynamics.IsMetric`. -/
theorem isMetric_def {α : Type*} (d : α → α → ℝ) :
    IsMetric d =
      ((∀ x, d x x = 0) ∧
      (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y, d x y = 0 → x = y)) := rfl

/-- Characterization of `Dynamics.IsMetric`. -/
@[simp, grind =]
lemma isMetric_iff {α : Type*} {d : α → α → ℝ} :
    IsMetric d ↔
      (∀ x, d x x = 0) ∧
      (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y, d x y = 0 → x = y) := Iff.rfl

/-- Reflexivity of a metric `IsMetric d`. -/
theorem IsMetric.self {α : Type*} {d : α → α → ℝ} (hd : IsMetric d) (x : α) :
    d x x = 0 :=
  hd.1 x

/-- Symmetry of a metric `IsMetric d`. -/
theorem IsMetric.symm {α : Type*} {d : α → α → ℝ} (hd : IsMetric d) (x y : α) :
    d x y = d y x :=
  hd.2.1 x y

/-- Triangle inequality for a metric `IsMetric d`. -/
theorem IsMetric.triangle {α : Type*} {d : α → α → ℝ} (hd : IsMetric d) (x y z : α) :
    d x z ≤ d x y + d y z :=
  hd.2.2.1 x y z

/-- Definiteness of a metric `IsMetric d`. -/
theorem IsMetric.eq_of_eq_zero {α : Type*} {d : α → α → ℝ} (hd : IsMetric d)
    {x y : α} (h : d x y = 0) :
    x = y :=
  hd.2.2.2 x y h

/-- Nonnegativity of a metric `IsMetric d`. -/
theorem IsMetric.nonneg {α : Type*} {d : α → α → ℝ} (hd : IsMetric d) (x y : α) :
    0 ≤ d x y := by
  have h := hd.triangle x y x
  rw [hd.self x, hd.symm y x] at h
  linarith

/-- Zero-distance characterization for `IsMetric d`. -/
theorem IsMetric.eq_zero_iff {α : Type*} {d : α → α → ℝ} (hd : IsMetric d) {x y : α} :
    d x y = 0 ↔ x = y :=
  ⟨hd.eq_of_eq_zero, fun h ↦ h ▸ hd.self x⟩

/-- Strict positivity of `d x y` for distinct points under `IsMetric d`. -/
theorem IsMetric.pos_of_ne {α : Type*} {d : α → α → ℝ} (hd : IsMetric d)
    {x y : α} (h : x ≠ y) :
    0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) fun h0 ↦ h (hd.eq_of_eq_zero h0.symm)

/-- Package `IsMetric d` into a `MetricSpace α` structure with `dist := d`. -/
@[instance_reducible]
def IsMetric.toMetricSpace {α : Type*} {d : α → α → ℝ} (hd : IsMetric d) : MetricSpace α where
  dist := d
  dist_self := hd.self
  dist_comm := hd.symm
  dist_triangle := hd.triangle
  eq_of_dist_eq_zero := hd.eq_of_eq_zero

/-- The distance induced by `IsMetric.toMetricSpace` evaluates to `d x y`. -/
@[simp]
lemma IsMetric.toMetricSpace_dist {α : Type*} {d : α → α → ℝ} (hd : IsMetric d) (x y : α) :
    @dist α hd.toMetricSpace.toPseudoMetricSpace.toDist x y = d x y := rfl

/-- `d : 𝒳 → 𝒳 → ℝ` is a contraction metric with rate `ρ ∈ (0, 1)` for `f` on `𝒳` if `𝒳` is
forward invariant under `f`, `d` is a metric on `𝒳`, `0 < ρ < 1`, and `f` contracts distances in
`d` by factor `ρ`. -/
def IsContractionMetric {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (d : 𝒳 → 𝒳 → ℝ) (ρ : ℝ) : Prop :=
  ∃ hinv : Set.MapsTo f 𝒳 𝒳, IsMetric d ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ x y : 𝒳, d ⟨f x, hinv x.2⟩ ⟨f y, hinv y.2⟩ ≤ ρ * d x y

/-- Definitional equality for `Dynamics.IsContractionMetric`. -/
theorem isContractionMetric_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (d : 𝒳 → 𝒳 → ℝ) (ρ : ℝ) :
    IsContractionMetric f 𝒳 d ρ =
      (∃ hinv : Set.MapsTo f 𝒳 𝒳, IsMetric d ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ x y : 𝒳, d ⟨f x, hinv x.2⟩ ⟨f y, hinv y.2⟩ ≤ ρ * d x y) := rfl

/-- Characterization of `Dynamics.IsContractionMetric`. -/
@[simp, grind =]
lemma isContractionMetric_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ} :
    IsContractionMetric f 𝒳 d ρ ↔
      ∃ hinv : Set.MapsTo f 𝒳 𝒳, IsMetric d ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ x y : 𝒳, d ⟨f x, hinv x.2⟩ ⟨f y, hinv y.2⟩ ≤ ρ * d x y := Iff.rfl

/-- Forward invariance of `𝒳` extracted from `IsContractionMetric f 𝒳 d ρ`. -/
theorem IsContractionMetric.mapsTo {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) :
    Set.MapsTo f 𝒳 𝒳 :=
  h.1

/-- Metric property extracted from `IsContractionMetric f 𝒳 d ρ`. -/
theorem IsContractionMetric.isMetric {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) :
    IsMetric d :=
  h.2.1

/-- Positivity of the contraction rate extracted from `IsContractionMetric f 𝒳 d ρ`. -/
theorem IsContractionMetric.rate_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) :
    0 < ρ :=
  h.2.2.1

/-- Strict upper bound `ρ < 1` extracted from `IsContractionMetric f 𝒳 d ρ`. -/
theorem IsContractionMetric.rate_lt_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) :
    ρ < 1 :=
  h.2.2.2.1

/-- One-step contraction inequality for `IsContractionMetric f 𝒳 d ρ`. -/
theorem IsContractionMetric.dist_map_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) (x y : 𝒳) :
    d ⟨f x, h.mapsTo x.2⟩ ⟨f y, h.mapsTo y.2⟩ ≤ ρ * d x y :=
  h.2.2.2.2 x y

/-- Monotonicity of `IsContractionMetric` with respect to increasing the rate `ρ ≤ ρ' < 1`. -/
theorem IsContractionMetric.mono_rate {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ ρ' : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) (hρ : ρ ≤ ρ') (hρ' : ρ' < 1) :
    IsContractionMetric f 𝒳 d ρ' :=
  ⟨h.mapsTo, h.isMetric, h.rate_pos.trans_le hρ, hρ', fun x y ↦
    (h.dist_map_le x y).trans (mul_le_mul_of_nonneg_right hρ (h.isMetric.nonneg x y))⟩

/-- Exponential contraction of trajectory distances `d(ϕ(k, x), ϕ(k, y)) ≤ ρ^k d(x, y)`. -/
theorem IsContractionMetric.dist_trajectory_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) (k : ℕ) (x y : 𝒳) :
    d ⟨trajectory f k x, trajectory_mem h.mapsTo x.2 k⟩
      ⟨trajectory f k y, trajectory_mem h.mapsTo y.2 k⟩ ≤ ρ ^ k * d x y := by
  induction k with
  | zero => simp [trajectory_zero]
  | succ k ih =>
    calc
      d ⟨trajectory f (k + 1) x, trajectory_mem h.mapsTo x.2 (k + 1)⟩
          ⟨trajectory f (k + 1) y, trajectory_mem h.mapsTo y.2 (k + 1)⟩
        = d ⟨f (trajectory f k x), h.mapsTo (trajectory_mem h.mapsTo x.2 k)⟩
            ⟨f (trajectory f k y), h.mapsTo (trajectory_mem h.mapsTo y.2 k)⟩ := rfl
      _ ≤ ρ * d ⟨trajectory f k x, trajectory_mem h.mapsTo x.2 k⟩
            ⟨trajectory f k y, trajectory_mem h.mapsTo y.2 k⟩ :=
          h.dist_map_le ⟨trajectory f k x, trajectory_mem h.mapsTo x.2 k⟩
            ⟨trajectory f k y, trajectory_mem h.mapsTo y.2 k⟩
      _ ≤ ρ * (ρ ^ k * d x y) := mul_le_mul_of_nonneg_left ih h.rate_pos.le
      _ = ρ ^ (k + 1) * d x y := by rw [pow_succ', mul_assoc]

/-- Asymptotic convergence `d(ϕ(k, x), ϕ(k, y)) → 0` as `k → ∞` under `IsContractionMetric`. -/
theorem IsContractionMetric.tendsto_dist_trajectory_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) (x y : 𝒳) :
    Filter.Tendsto
      (fun k ↦ d ⟨trajectory f k x, trajectory_mem h.mapsTo x.2 k⟩
        ⟨trajectory f k y, trajectory_mem h.mapsTo y.2 k⟩)
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * d x y) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_pos.le h.rate_lt_one).mul_const (d x y)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ h.isMetric.nonneg _ _) (fun k ↦ h.dist_trajectory_le k x y)

/-- Uniqueness of fixed points in `𝒳` under `IsContractionMetric`. -/
theorem IsContractionMetric.eq_of_isFixedPt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hfx : f x = x) (hfy : f y = y) :
    x = y := by
  let x' : 𝒳 := ⟨x, hx⟩
  let y' : 𝒳 := ⟨y, hy⟩
  have hle := h.dist_map_le x' y'
  have heqx : (⟨f x, h.mapsTo hx⟩ : 𝒳) = x' := Subtype.ext hfx
  have heqy : (⟨f y, h.mapsTo hy⟩ : 𝒳) = y' := Subtype.ext hfy
  rw [heqx, heqy] at hle
  have hmul : (1 - ρ) * d x' y' ≤ 0 := by linarith
  have hnonneg : 0 ≤ d x' y' := h.isMetric.nonneg x' y'
  have hzero : d x' y' = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hmul (sub_pos.mpr h.rate_lt_one)) hnonneg
  exact congrArg Subtype.val (h.isMetric.eq_of_eq_zero hzero)

/-- `f` is contracting on `𝒳` if it admits a contraction metric `d` with some rate `ρ ∈ (0, 1)`. -/
def IsContractingOn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (d : 𝒳 → 𝒳 → ℝ) (ρ : ℝ), IsContractionMetric f 𝒳 d ρ

/-- Definitional equality for `Dynamics.IsContractingOn`. -/
theorem isContractingOn_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) :
    IsContractingOn f 𝒳 = (∃ (d : 𝒳 → 𝒳 → ℝ) (ρ : ℝ), IsContractionMetric f 𝒳 d ρ) := rfl

/-- Characterization of `Dynamics.IsContractingOn`. -/
@[simp, grind =]
lemma isContractingOn_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} :
    IsContractingOn f 𝒳 ↔ ∃ (d : 𝒳 → 𝒳 → ℝ) (ρ : ℝ), IsContractionMetric f 𝒳 d ρ := Iff.rfl

/-- An explicit contraction metric witnesses `Dynamics.IsContractingOn`. -/
theorem IsContractionMetric.isContractingOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} {d : 𝒳 → 𝒳 → ℝ} {ρ : ℝ}
    (h : IsContractionMetric f 𝒳 d ρ) :
    IsContractingOn f 𝒳 :=
  ⟨d, ρ, h⟩

/-- Forward invariance of `𝒳` extracted from `IsContractingOn f 𝒳`. -/
theorem IsContractingOn.mapsTo {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (h : IsContractingOn f 𝒳) :
    Set.MapsTo f 𝒳 𝒳 :=
  let ⟨_, _, hd⟩ := h
  hd.mapsTo

/-- Uniqueness of fixed points in `𝒳` under `IsContractingOn`. -/
theorem IsContractingOn.eq_of_isFixedPt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (h : IsContractingOn f 𝒳)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳)
    (hfx : f x = x) (hfy : f y = y) :
    x = y :=
  let ⟨_, _, hd⟩ := h
  hd.eq_of_isFixedPt hx hy hfx hfy

/-- Restricted Euclidean distance `(x, y) ↦ ‖x - y‖` on a subset `𝒳` of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanSubDist {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (x y : 𝒳) : ℝ :=
  ‖(x : EuclideanSpace ℝ (Fin n)) - y‖

/-- Curried definitional equality for `Dynamics.euclideanSubDist`. -/
theorem euclideanSubDist_def {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanSubDist 𝒳 = fun x y : 𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := rfl

/-- Pointwise evaluation of `Dynamics.euclideanSubDist`. -/
@[simp, grind =]
lemma euclideanSubDist_apply {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (x y : 𝒳) :
    euclideanSubDist 𝒳 x y = ‖(x : EuclideanSpace ℝ (Fin n)) - y‖ := rfl

/-- `Dynamics.euclideanSubDist 𝒳` is a metric on `𝒳`. -/
theorem isMetric_euclideanSubDist {n : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin n))) :
    IsMetric (euclideanSubDist 𝒳) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_, fun x y h ↦ ?_⟩
  · simp [euclideanSubDist_apply]
  · simp [euclideanSubDist_apply, norm_sub_rev]
  · simpa only [euclideanSubDist_apply] using
      norm_sub_le_norm_sub_add_norm_sub (x : EuclideanSpace ℝ (Fin n)) y z
  · simp only [euclideanSubDist_apply, norm_eq_zero, sub_eq_zero] at h
    exact Subtype.ext h

/-- Lipschitz contraction with constant `ρ ∈ (0, 1)` on a forward-invariant set `𝒳` gives a
contraction metric in the Euclidean distance `euclideanSubDist 𝒳`. -/
theorem isContractionMetric_euclideanSubDist_of_lipschitz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (hinv : Set.MapsTo f 𝒳 𝒳)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlip : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖f x - f y‖ ≤ ρ * ‖x - y‖) :
    IsContractionMetric f 𝒳 (euclideanSubDist 𝒳) ρ :=
  ⟨hinv, isMetric_euclideanSubDist 𝒳, hρ₀, hρ₁, fun x y ↦ by
    simpa only [euclideanSubDist_apply] using hlip x x.2 y y.2⟩

end ContractionMetrics

end Papers.arxiv_2504_17102
