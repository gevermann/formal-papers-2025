module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Aritra Mitra, Lintao Ye,
   Vijay Gupta, "Power-Constrained Policy Gradient Methods for LQR", arXiv:2507.15806,
   https://arxiv.org/abs/2507.15806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_15806.LQRModel

import Mathlib.Analysis.Matrix.Order

/-!
# LQR Sublevel Sets, Closed-Loop Contraction, and Perturbed Stability

This module defines the quantitative LQR parameter hypotheses, the stabilizing policy sublevel set
$\mathcal{K}(\bar{J})$, and the landscape regularity constants $(\zeta, \xi, G, D, L, \mu)$, and
proves uniform closed-loop power contraction, policy Frobenius norm bounds, policy-gradient
Frobenius norm bounds, and Schur stability preservation within radius $D$ in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2507_15806.IsLQRParamBound`, `Papers.arxiv_2507_15806.lqrSublevelSet`,
  `Papers.arxiv_2507_15806.lqrZeta`, `Papers.arxiv_2507_15806.lqrXi`,
  `Papers.arxiv_2507_15806.lqrGradBound`, `Papers.arxiv_2507_15806.lqrSmoothRadius`,
  `Papers.arxiv_2507_15806.lqrSmoothConst`, `Papers.arxiv_2507_15806.lqrPLConst`:
  standing parameter bounds, stabilizing sublevel set, and explicit sublevel landscape constants.
- `Papers.arxiv_2507_15806.norm_closedLoopMatrix_pow_mulVec_le`,
  `Papers.arxiv_2507_15806.norm_closedLoopMatrix_pow_le`,
  `Papers.arxiv_2507_15806.norm_policy_le_lqrZeta`,
  `Papers.arxiv_2507_15806.norm_lqrGrad_le_lqrGradBound`,
  `Papers.arxiv_2507_15806.isSchurStable_of_norm_sub_le_lqrSmoothRadius`: closed-loop exponential
  contraction, policy norm bound, gradient norm bound, and local stability radius.

## Source correspondence

- `arXiv:2507.15806v1`, Section IV parameter bounds and Lemma 1(a)–(c): `IsLQRParamBound`,
  `lqrSublevelSet`, `lqrZeta`, `lqrXi`, `lqrGradBound`, `lqrSmoothRadius`, `lqrSmoothConst`,
  `lqrPLConst`, `norm_closedLoopMatrix_pow_mulVec_le`, `norm_closedLoopMatrix_pow_le`,
  `norm_policy_le_lqrZeta`, `norm_lqrGrad_le_lqrGradBound`,
  `isSchurStable_of_norm_sub_le_lqrSmoothRadius`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_15806

/-! ### Private matrix positivity and trace inequalities -/

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_quad_nonneg {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsSymm) (h : ∀ x : Fin k → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma quad_nonneg_of_posSemidef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (x : Fin k → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

/-- Congruence preservation $M^\top S M \succeq 0$ for $S \succeq 0$. -/
lemma posSemidef_transpose_mul_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_transpose_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {S : Matrix (Fin l) (Fin l) ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  simpa using posSemidef_transpose_mul_mul Mᵀ hS

/-- Symmetry of $M^\top S M$ for symmetric $S$. -/
lemma isSymm_transpose_mul_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    Matrix.mul_assoc]

/-- Identity $\mathrm{tr}(M^\top M) = \|M\|_F^2$. -/
lemma trace_transpose_mul_self_eq_norm_sq {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) :
    (Mᵀ * M).trace = ‖M‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin l, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Trace nonnegativity $\mathrm{tr}(P Q) \ge 0$ for positive semidefinite $P, Q$. -/
lemma trace_mul_nonneg_of_posSemidef {k : ℕ} {P Q : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  open scoped MatrixOrder in
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have htr : (star S * S * Q).trace = (S * Q * Sᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm (Sᴴ)]
  rw [htr]
  exact (hQ.mul_mul_conjTranspose_same S).trace_nonneg

/-- Left Loewner monotonicity of the matrix trace product against $Q \succeq 0$. -/
lemma trace_mul_mono_left {k : ℕ} {P₁ P₂ Q : Matrix (Fin k) (Fin k) ℝ}
    (h12 : (P₂ - P₁).PosSemidef) (hQ : Q.PosSemidef) :
    (P₁ * Q).trace ≤ (P₂ * Q).trace := by
  have h0 := trace_mul_nonneg_of_posSemidef h12 hQ
  rw [Matrix.sub_mul, Matrix.trace_sub] at h0
  linarith

/-- Right Loewner monotonicity of the matrix trace product against $P \succeq 0$. -/
lemma trace_mul_mono_right {k : ℕ} {P Q₁ Q₂ : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (h12 : (Q₂ - Q₁).PosSemidef) :
    (P * Q₁).trace ≤ (P * Q₂).trace := by
  rw [Matrix.trace_mul_comm P Q₁, Matrix.trace_mul_comm P Q₂]
  exact trace_mul_mono_left h12 hP


end PrivateHelpers

/-! ### Section 3: Sublevel regularity bounds, local smoothness, and PL gradient domination -/

section SublevelRegularity

variable {n m : ℕ}

/-- Standing quantitative LQR parameter bounds: controllability of $(A, B)$, positive constants
$\beta_0, \beta_1, \sigma_w, \bar{J} > 0$ with $\beta_1 \le 1$ and $\psi \ge 1$ such that
$\beta_0 I \preceq R \preceq \beta_1 I$, $\beta_0 I \preceq Q \preceq \beta_1 I$,
$\Sigma_w \succeq \sigma_w^2 I$, $\|B\|_F \le \psi$, and $J(K^\star) \le \bar{J} / 4$. -/
def IsLQRParamBound (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (β₀ β₁ σ_w ψ J_bar : ℝ) : Prop :=
  Matrix.IsControllable A B ∧
    0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ ≤ 1 ∧ 0 < σ_w ∧ 1 ≤ ψ ∧ 0 < J_bar ∧
    R.IsSymm ∧ (R - β₀ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
      (β₁ • (1 : Matrix (Fin m) (Fin m) ℝ) - R).PosSemidef ∧
    Q.IsSymm ∧ (Q - β₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (β₁ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q).PosSemidef ∧
    Sigma_w.IsSymm ∧ (Sigma_w - (σ_w ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    ‖B‖ ≤ ψ ∧ lqrOptValue A B Q R Sigma_w ≤ J_bar / 4

/-- Definitional characterization of `IsLQRParamBound`. -/
@[simp, grind =]
theorem isLQRParamBound_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (β₀ β₁ σ_w ψ J_bar : ℝ) :
    IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar ↔
      Matrix.IsControllable A B ∧
        0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ ≤ 1 ∧ 0 < σ_w ∧ 1 ≤ ψ ∧ 0 < J_bar ∧
        R.IsSymm ∧ (R - β₀ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
          (β₁ • (1 : Matrix (Fin m) (Fin m) ℝ) - R).PosSemidef ∧
        Q.IsSymm ∧ (Q - β₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
          (β₁ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q).PosSemidef ∧
        Sigma_w.IsSymm ∧ (Sigma_w - (σ_w ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        ‖B‖ ≤ ψ ∧ lqrOptValue A B Q R Sigma_w ≤ J_bar / 4 := Iff.rfl

/-- Stabilizing LQR sublevel set $\mathcal{K}(\bar{J}) = \{K : A + B K\text{ Schur stable and }
J(K) \le \bar{J}\}$. -/
def lqrSublevelSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (J_bar : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {K | (closedLoopMatrix A B K).IsSchurStable ∧ lqrCost A B Q R Sigma_w K ≤ J_bar}

/-- Definitional formula for `lqrSublevelSet`. -/
theorem lqrSublevelSet_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (J_bar : ℝ) :
    lqrSublevelSet A B Q R Sigma_w J_bar =
      {K | (closedLoopMatrix A B K).IsSchurStable ∧ lqrCost A B Q R Sigma_w K ≤ J_bar} := rfl

/-- Membership characterization for `lqrSublevelSet`. -/
@[simp, grind =]
lemma mem_lqrSublevelSet_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sigma_w : Matrix (Fin n) (Fin n) ℝ) (J_bar : ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    K ∈ lqrSublevelSet A B Q R Sigma_w J_bar ↔
      (closedLoopMatrix A B K).IsSchurStable ∧ lqrCost A B Q R Sigma_w K ≤ J_bar := Iff.rfl

/-- Dimensionless sublevel scale factor $\zeta = \sqrt{\bar{J} / (\beta_0 \sigma_w^2)}$. -/
noncomputable def lqrZeta (β₀ σ_w J_bar : ℝ) : ℝ :=
  Real.sqrt (J_bar / (β₀ * σ_w ^ 2))

/-- Definitional formula for `lqrZeta`. -/
theorem lqrZeta_def (β₀ σ_w J_bar : ℝ) :
    lqrZeta β₀ σ_w J_bar = Real.sqrt (J_bar / (β₀ * σ_w ^ 2)) := rfl

/-- Closed-loop contraction rate parameter $\xi = 1 / (2 \zeta^2)$. -/
noncomputable def lqrXi (β₀ σ_w J_bar : ℝ) : ℝ :=
  1 / (2 * lqrZeta β₀ σ_w J_bar ^ 2)

/-- Definitional formula for `lqrXi`. -/
theorem lqrXi_def (β₀ σ_w J_bar : ℝ) :
    lqrXi β₀ σ_w J_bar = 1 / (2 * lqrZeta β₀ σ_w J_bar ^ 2) := rfl

/-- Uniform Frobenius policy-gradient bound $G = \frac{2\bar{J}}{\beta_0 \sigma_w^2}
\sqrt{(\sigma_w^2 + \psi^2 \bar{J}) \bar{J}}$ over $\mathcal{K}(\bar{J})$. -/
noncomputable def lqrGradBound (β₀ σ_w ψ J_bar : ℝ) : ℝ :=
  (2 * J_bar / (β₀ * σ_w ^ 2)) * Real.sqrt ((σ_w ^ 2 + ψ ^ 2 * J_bar) * J_bar)

/-- Definitional formula for `lqrGradBound`. -/
theorem lqrGradBound_def (β₀ σ_w ψ J_bar : ℝ) :
    lqrGradBound β₀ σ_w ψ J_bar =
      (2 * J_bar / (β₀ * σ_w ^ 2)) * Real.sqrt ((σ_w ^ 2 + ψ ^ 2 * J_bar) * J_bar) := rfl

/-- Local smoothness radius $D = 1 / (\psi \zeta^3)$ around policies in $\mathcal{K}(\bar{J})$. -/
noncomputable def lqrSmoothRadius (β₀ σ_w ψ J_bar : ℝ) : ℝ :=
  1 / (ψ * lqrZeta β₀ σ_w J_bar ^ 3)

/-- Definitional formula for `lqrSmoothRadius`. -/
theorem lqrSmoothRadius_def (β₀ σ_w ψ J_bar : ℝ) :
    lqrSmoothRadius β₀ σ_w ψ J_bar = 1 / (ψ * lqrZeta β₀ σ_w J_bar ^ 3) := rfl

/-- Local gradient Lipschitz constant $L = 112 \sqrt{n}\,\bar{J} \psi^2 \zeta^8 / \beta_0$. -/
noncomputable def lqrSmoothConst (n : ℕ) (β₀ σ_w ψ J_bar : ℝ) : ℝ :=
  112 * Real.sqrt (n : ℝ) * J_bar * ψ ^ 2 * lqrZeta β₀ σ_w J_bar ^ 8 / β₀

/-- Definitional formula for `lqrSmoothConst`. -/
theorem lqrSmoothConst_def (n : ℕ) (β₀ σ_w ψ J_bar : ℝ) :
    lqrSmoothConst n β₀ σ_w ψ J_bar =
      112 * Real.sqrt (n : ℝ) * J_bar * ψ ^ 2 * lqrZeta β₀ σ_w J_bar ^ 8 / β₀ := rfl

/-- Polyak–Łojasiewicz gradient-domination constant $\mu = 2 \bar{J} / \zeta^4$. -/
noncomputable def lqrPLConst (β₀ σ_w J_bar : ℝ) : ℝ :=
  2 * J_bar / lqrZeta β₀ σ_w J_bar ^ 4

/-- Definitional formula for `lqrPLConst`. -/
theorem lqrPLConst_def (β₀ σ_w J_bar : ℝ) :
    lqrPLConst β₀ σ_w J_bar = 2 * J_bar / lqrZeta β₀ σ_w J_bar ^ 4 := rfl

/-! #### Private operator-norm, Loewner, and sublevel estimates -/

/-- Strict positive definiteness from $S - c I \succeq 0$ with $c > 0$. -/
lemma posDef_of_sub_smul_one_posSemidef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (hS : S.IsSymm) (hc : 0 < c) (hlo : (S - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef) :
    S.PosDef :=
  ⟨Matrix.isHermitian_iff_isSymm.mpr hS, by
    have heq : S = c • (1 : Matrix (Fin k) (Fin k) ℝ) + (S - c • (1 : Matrix (Fin k) (Fin k) ℝ)) :=
      (add_sub_cancel _ _).symm
    rw [heq]
    exact ((Matrix.PosDef.one.smul hc).add_posSemidef hlo).2⟩

/-- Positive semidefiniteness from $S - c I \succeq 0$ with $c > 0$. -/
lemma posSemidef_of_sub_smul_one_posSemidef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (hS : S.IsSymm) (hc : 0 < c) (hlo : (S - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef) :
    S.PosSemidef :=
  (posDef_of_sub_smul_one_posSemidef hS hc hlo).posSemidef

/-- Euclidean $\ell_2$ squared norm as a vector self-dot-product. -/
lemma dotProduct_self_eq_norm_sq {k : ℕ} (x : Fin k → ℝ) :
    x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]

/-- Equality of `dotProduct` and the `WithLp 2` real inner product. -/
lemma dotProduct_eq_inner_toLp {k : ℕ} (x y : Fin k → ℝ) :
    x ⬝ᵥ y = ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Quadratic identity $x^\top (M^\top P M) x = (M x)^\top P (M x)$. -/
lemma dotProduct_transpose_mul_mul_mulVec {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) (x : Fin l → ℝ) :
    x ⬝ᵥ ((Mᵀ * P * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x (Mᵀ), Matrix.vecMul_transpose]

private lemma isSymm_dotProduct_mulVec_comm {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsSymm) (a b : Fin k → ℝ) :
    a ⬝ᵥ (S *ᵥ b) = b ⬝ᵥ (S *ᵥ a) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hS.eq]

/-- Submultiplicativity $\|M v\|_2 \le \|M\|_F \|v\|_2$. -/
lemma norm_mulVec_le_frobenius {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
  have h1 : ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 ≤ (‖M‖ * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin p, ∑ j : Fin q, ‖M i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hnn, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v
    have hlhs : ‖(M *ᵥ v) i‖ ^ 2 = (∑ j : Fin q, M i j * v j) ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq]
    have hr1 : ∑ j : Fin q, ‖M i j‖ ^ (2 : ℝ) = ∑ j : Fin q, M i j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_two]; simp [Real.norm_eq_abs]
    have hr2 : ∑ j : Fin q, ‖v j‖ ^ 2 = ∑ j : Fin q, v j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
    rw [hlhs, hr1, hr2]; exact hcs
  exact le_of_sq_le_sq h1 (by positivity)

/-- Loewner upper bound $S \preceq \mathrm{tr}(S) I$ for positive semidefinite $S$. -/
lemma posSemidef_trace_smul_one_sub {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) : (S.trace • (1 : Matrix (Fin k) (Fin k) ℝ) - S).PosSemidef := by
  open scoped MatrixOrder in
  obtain ⟨U, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hS ⊢
  refine posSemidef_of_isSymm_of_quad_nonneg
    ((Matrix.isSymm_one.smul _).sub (hS.isHermitian.isSymm)) fun x ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, trace_transpose_mul_self_eq_norm_sq,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_self_eq_norm_sq, dotProduct_self_eq_norm_sq]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le_frobenius U x) 2
  rw [mul_pow] at h1; linarith

/-- Quadratic upper bound $x^\top S x \le c \|x\|_2^2$ from $c I - S \succeq 0$. -/
lemma quad_le_of_smul_one_sub_posSemidef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (h : (c • (1 : Matrix (Fin k) (Fin k) ℝ) - S).PosSemidef) (x : Fin k → ℝ) :
    x ⬝ᵥ (S *ᵥ x) ≤ c * ‖WithLp.toLp 2 x‖ ^ 2 := by
  have h0 := quad_nonneg_of_posSemidef h x
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq] at h0
  linarith

/-- Quadratic lower bound $c \|x\|_2^2 \le x^\top S x$ from $S - c I \succeq 0$. -/
lemma quad_ge_of_sub_smul_one_posSemidef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (h : (S - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef) (x : Fin k → ℝ) :
    c * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (S *ᵥ x) := by
  have h0 := quad_nonneg_of_posSemidef h x
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq] at h0
  linarith

/-- Loewner upper bound $c I - S \succeq 0$ from $x^\top S x \le c \|x\|_2^2$. -/
lemma smul_one_sub_posSemidef_of_quad_le {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (hS : S.IsSymm) (h : ∀ x : Fin k → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ c * ‖WithLp.toLp 2 x‖ ^ 2) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ) - S).PosSemidef := by
  refine posSemidef_of_isSymm_of_quad_nonneg ((Matrix.isSymm_one.smul c).sub hS) fun x ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
  linarith [h x]

private lemma sub_smul_one_posSemidef_of_quad_ge {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (hS : S.IsSymm) (h : ∀ x : Fin k → ℝ, c * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (S *ᵥ x)) :
    (S - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
  refine posSemidef_of_isSymm_of_quad_nonneg (hS.sub (Matrix.isSymm_one.smul c)) fun x ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
  linarith [h x]

private lemma norm_mulVec_sq_le_of_smul_one_sub_posSemidef {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hS : S.PosSemidef) (hc : 0 ≤ c)
    (h : (c • (1 : Matrix (Fin k) (Fin k) ℝ) - S).PosSemidef) (x : Fin k → ℝ) :
    ‖WithLp.toLp 2 (S *ᵥ x)‖ ^ 2 ≤ c * (x ⬝ᵥ (S *ᵥ x)) := by
  open scoped MatrixOrder in
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hU
  let y := S *ᵥ x
  by_cases hy : WithLp.toLp 2 y = 0
  · have hx0 := quad_nonneg_of_posSemidef hS x
    change ‖WithLp.toLp 2 y‖ ^ 2 ≤ c * (x ⬝ᵥ (S *ᵥ x))
    rw [hy, norm_zero]; nlinarith
  · have hy_pos : 0 < ‖WithLp.toLp 2 y‖ := norm_pos_iff.mpr hy
    have hUy : ‖WithLp.toLp 2 (U *ᵥ y)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 y‖ ^ 2 := by
      have h1 := quad_le_of_smul_one_sub_posSemidef h y
      have h2 : y ⬝ᵥ (S *ᵥ y) = ‖WithLp.toLp 2 (U *ᵥ y)‖ ^ 2 := by
        rw [hU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          dotProduct_self_eq_norm_sq]
      linarith
    have hUx : ‖WithLp.toLp 2 (U *ᵥ x)‖ ^ 2 = x ⬝ᵥ (S *ᵥ x) := by
      rw [hU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_self_eq_norm_sq]
    have hinner : ‖WithLp.toLp 2 y‖ ^ 2 ≤
        ‖WithLp.toLp 2 (U *ᵥ y)‖ * ‖WithLp.toLp 2 (U *ᵥ x)‖ := by
      have hid : ‖WithLp.toLp 2 y‖ ^ 2 = ⟪WithLp.toLp 2 (U *ᵥ y), WithLp.toLp 2 (U *ᵥ x)⟫_ℝ := by
        rw [← dotProduct_self_eq_norm_sq y, ← dotProduct_eq_inner_toLp]
        calc y ⬝ᵥ y = y ⬝ᵥ (S *ᵥ x) := rfl
          _ = (U *ᵥ y) ⬝ᵥ (U *ᵥ x) := by
              rw [hU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hid]; exact real_inner_le_norm _ _
    have h4 : (‖WithLp.toLp 2 y‖ ^ 2) ^ 2 ≤ (c * ‖WithLp.toLp 2 y‖ ^ 2) * (x ⬝ᵥ (S *ᵥ x)) := by
      calc (‖WithLp.toLp 2 y‖ ^ 2) ^ 2
          ≤ ‖WithLp.toLp 2 (U *ᵥ y)‖ ^ 2 * ‖WithLp.toLp 2 (U *ᵥ x)‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinner 2
        _ ≤ (c * ‖WithLp.toLp 2 y‖ ^ 2) * (x ⬝ᵥ (S *ᵥ x)) := by
            rw [hUx]; exact mul_le_mul_of_nonneg_right hUy (quad_nonneg_of_posSemidef hS x)
    have hy2_pos : 0 < ‖WithLp.toLp 2 y‖ ^ 2 := sq_pos_of_pos hy_pos
    change ‖WithLp.toLp 2 y‖ ^ 2 ≤ c * (x ⬝ᵥ (S *ᵥ x))
    nlinarith

/-- Operator norm bound $\|S x\|_2 \le c \|x\|_2$ for $0 \preceq S \preceq c I$. -/
lemma norm_mulVec_le_of_smul_one_sub_posSemidef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    {c : ℝ} (hS : S.PosSemidef) (hc : 0 ≤ c)
    (h : (c • (1 : Matrix (Fin k) (Fin k) ℝ) - S).PosSemidef) (x : Fin k → ℝ) :
    ‖WithLp.toLp 2 (S *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖ := by
  have h1 := norm_mulVec_sq_le_of_smul_one_sub_posSemidef hS hc h x
  have h2 := mul_le_mul_of_nonneg_left (quad_le_of_smul_one_sub_posSemidef h x) hc
  have hsq : ‖WithLp.toLp 2 (S *ᵥ x)‖ ^ 2 ≤ (c * ‖WithLp.toLp 2 x‖) ^ 2 := by
    calc ‖WithLp.toLp 2 (S *ᵥ x)‖ ^ 2 ≤ c * (c * ‖WithLp.toLp 2 x‖ ^ 2) := h1.trans h2
      _ = (c * ‖WithLp.toLp 2 x‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Symmetric operator norm bound $\|W v\|_2 \le c \|v\|_2$ from $-c I \preceq W \preceq c I$. -/
lemma norm_mulVec_le_of_abs_smul_one_posSemidef {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h_hi : (c • (1 : Matrix (Fin k) (Fin k) ℝ) - W).PosSemidef)
    (h_lo : (c • (1 : Matrix (Fin k) (Fin k) ℝ) + W).PosSemidef) (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 (W *ᵥ v)‖ ≤ c * ‖WithLp.toLp 2 v‖ := by
  let Splus := c • (1 : Matrix (Fin k) (Fin k) ℝ) + W
  have h2c : ((2 * c) • (1 : Matrix (Fin k) (Fin k) ℝ) - Splus).PosSemidef := by
    have heq : (2 * c) • (1 : Matrix (Fin k) (Fin k) ℝ) - Splus = c • 1 - W := by
      dsimp [Splus]; rw [two_mul, add_smul]; abel
    rwa [heq]
  have hS_sq := norm_mulVec_sq_le_of_smul_one_sub_posSemidef h_lo (by positivity) h2c v
  have hexp : ‖WithLp.toLp 2 (W *ᵥ v)‖ ^ 2 =
      ‖WithLp.toLp 2 (Splus *ᵥ v)‖ ^ 2 - 2 * c * (v ⬝ᵥ (Splus *ᵥ v)) +
        (c * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have hd : W *ᵥ v = Splus *ᵥ v - c • v := by
      dsimp [Splus]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        add_sub_cancel_left]
    rw [hd, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact le_of_sq_le_sq (by linarith) (by positivity)

/-- Frobenius-operator product inequality $\|X Y\|_F \le c \|X\|_F$ from
$\|Y^\top v\|_2 \le c \|v\|_2$. -/
lemma frobenius_norm_mul_right_le_of_opNorm {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℝ)
    (Y : Matrix (Fin q) (Fin r) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hY : ∀ v : Fin q → ℝ, ‖WithLp.toLp 2 (Yᵀ *ᵥ v)‖ ≤ c * ‖WithLp.toLp 2 v‖) :
    ‖X * Y‖ ≤ c * ‖X‖ := by
  have hXY : ‖X * Y‖ ^ 2 = ∑ i : Fin p, ‖WithLp.toLp 2 (Yᵀ *ᵥ X i)‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin p, ∑ j : Fin r, ‖(X * Y) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (X * Y) i j = (Yᵀ *ᵥ X i) j := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul, Real.rpow_two]
  have hX : ‖X‖ ^ 2 = ∑ i : Fin p, ‖WithLp.toLp 2 (X i)‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin p, ∑ j : Fin q, ‖X i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ Real.rpow_two _
  have hsq : ‖X * Y‖ ^ 2 ≤ (c * ‖X‖) ^ 2 := by
    rw [hXY, mul_pow, hX, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := pow_le_pow_left₀ (norm_nonneg _) (hY (X i)) 2
    rwa [mul_pow] at hi
  exact le_of_sq_le_sq hsq (by positivity)

/-- Operator-Frobenius product inequality $\|X Y\|_F \le c \|Y\|_F$ from
$\|X v\|_2 \le c \|v\|_2$. -/
lemma frobenius_norm_mul_left_le_of_opNorm {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℝ)
    (Y : Matrix (Fin q) (Fin r) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ v : Fin q → ℝ, ‖WithLp.toLp 2 (X *ᵥ v)‖ ≤ c * ‖WithLp.toLp 2 v‖) :
    ‖X * Y‖ ≤ c * ‖Y‖ := by
  rw [← Matrix.frobenius_norm_transpose (X * Y), Matrix.transpose_mul,
    ← Matrix.frobenius_norm_transpose Y]
  exact frobenius_norm_mul_right_le_of_opNorm (Yᵀ) (Xᵀ) hc fun v ↦ by
    simpa only [Matrix.transpose_transpose] using hX v

/-- Frobenius-to-trace inequality $\|W\|_F \le \mathrm{tr}(Y)$ when $-Y \preceq W \preceq Y$. -/
lemma frobenius_norm_le_trace_of_abs_loewner {k : ℕ} {W Y : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.IsSymm) (hY : Y.PosSemidef)
    (h_hi : (Y - W).PosSemidef) (h_lo : (Y + W).PosSemidef) :
    ‖W‖ ≤ Y.trace := by
  have hprod : 0 ≤ ((Y + W) * (Y - W)).trace := trace_mul_nonneg_of_posSemidef h_lo h_hi
  have hexp : ((Y + W) * (Y - W)).trace = (Y * Y).trace - (W * W).trace := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_add]
    linarith [Matrix.trace_mul_comm W Y]
  have hW_sq : ‖W‖ ^ 2 = (W * W).trace := by
    rw [← trace_transpose_mul_self_eq_norm_sq W, hW.eq]
  have hY_sq : (Y * Y).trace ≤ Y.trace ^ 2 := by
    have hle := trace_mul_mono_left (posSemidef_trace_smul_one_sub hY) hY
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at hle
    linarith [sq Y.trace]
  have hsq : ‖W‖ ^ 2 ≤ Y.trace ^ 2 := by linarith
  exact le_of_sq_le_sq hsq hY.trace_nonneg

/-- Squared formula $\zeta^2 = \bar{J} / (\beta_0 \sigma_w^2)$ under positive parameters. -/
lemma lqrZeta_sq_eq {β₀ σ_w J_bar : ℝ} (hβ₀ : 0 < β₀) (hσ : 0 < σ_w) (hJ : 0 < J_bar) :
    lqrZeta β₀ σ_w J_bar ^ 2 = J_bar / (β₀ * σ_w ^ 2) :=
  Real.sq_sqrt (by positivity)

/-- Lower bound $\zeta \ge 2$ on nonempty state spaces under `IsLQRParamBound`. -/
lemma two_le_lqrZeta_of_nonempty {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} (hn : 0 < n)
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar) :
    2 ≤ lqrZeta β₀ σ_w J_bar := by
  rcases hP with ⟨hctrl, hβ₀, _, _, hσ, _, hJ, hR_symm, hR_lo, _, hQ_symm, hQ_lo, _, hSw_symm,
    hSw_lo, _, hJstar⟩
  have hQ_pd : Q.PosDef := posDef_of_sub_smul_one_posSemidef hQ_symm hβ₀ hQ_lo
  have hR_pd : R.PosDef := posDef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  have hSw_pd : Sigma_w.PosDef :=
    posDef_of_sub_smul_one_posSemidef hSw_symm (sq_pos_of_pos hσ) hSw_lo
  let Kstar := lqrOptPolicy A B Q R
  have hKstar : (closedLoopMatrix A B Kstar).IsSchurStable :=
    isSchurStable_closedLoopMatrix_lqrOptPolicy hctrl hQ_pd hR_pd
  let SKstar := lqrStateCov A B Sigma_w Kstar
  have hSKstar_psd : SKstar.PosSemidef := hKstar.transpose.posSemidef_steinSeries hSw_pd.posSemidef
  have hSKstar_lo : (SKstar - (σ_w ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have hlyap := lqrStateCov_eq_add_mul_transpose Sigma_w hKstar
    have heq : SKstar - (σ_w ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (Sigma_w - (σ_w ^ 2) • 1) +
          closedLoopMatrix A B Kstar * SKstar * (closedLoopMatrix A B Kstar)ᵀ := by
      change lqrStateCov A B Sigma_w Kstar - _ = _
      nth_rw 1 [hlyap]; abel
    rw [heq]
    exact hSw_lo.add (posSemidef_mul_transpose_mul _ hSKstar_psd)
  have hQK_lo : ((Q + Kstarᵀ * R * Kstar) - β₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have heq : (Q + Kstarᵀ * R * Kstar) - β₀ • 1 = (Q - β₀ • 1) + Kstarᵀ * R * Kstar := by abel
    rw [heq]
    exact hQ_lo.add (posSemidef_transpose_mul_mul Kstar hR_pd.posSemidef)
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hJ_low : β₀ * σ_w ^ 2 ≤ lqrOptValue A B Q R Sigma_w := by
    rw [lqrOptValue_def, lqrCost_def]
    calc β₀ * σ_w ^ 2
        ≤ (n : ℝ) * (β₀ * σ_w ^ 2) := le_mul_of_one_le_left (by positivity) hn_real
      _ = (β₀ • (1 : Matrix (Fin n) (Fin n) ℝ) * ((σ_w ^ 2) • 1)).trace := by
          simp [Matrix.trace_one]; ring
      _ ≤ (β₀ • (1 : Matrix (Fin n) (Fin n) ℝ) * SKstar).trace :=
          trace_mul_mono_right (Matrix.PosSemidef.one.smul hβ₀.le) hSKstar_lo
      _ ≤ ((Q + Kstarᵀ * R * Kstar) * SKstar).trace :=
          trace_mul_mono_left hQK_lo hSKstar_psd
  have h4 : 4 ≤ lqrZeta β₀ σ_w J_bar ^ 2 := by
    rw [lqrZeta_sq_eq hβ₀ hσ hJ, le_div_iff₀ (by positivity)]
    linarith
  have hsq : (2 : ℝ) ^ 2 ≤ lqrZeta β₀ σ_w J_bar ^ 2 := by norm_num; exact h4
  exact le_of_sq_le_sq hsq (by unfold lqrZeta; positivity)

/-- Core Loewner and trace bounds on $P_K$ and $\Sigma_K$ over `lqrSublevelSet`. -/
lemma sublevel_core_bounds {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) :
    let PK := lqrPolicyCostMatrix A B Q R K
    let SK := lqrStateCov A B Sigma_w K
    PK.PosSemidef ∧
      (PK - β₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      PK.trace ≤ β₀ * lqrZeta β₀ σ_w J_bar ^ 2 ∧
      ((β₀ * lqrZeta β₀ σ_w J_bar ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - PK).PosSemidef ∧
      SK.PosSemidef ∧
      (SK - (σ_w ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      SK.trace ≤ J_bar / β₀ ∧
      ((J_bar / β₀) • (1 : Matrix (Fin n) (Fin n) ℝ) - SK).PosSemidef := by
  intro PK SK
  rcases hP with ⟨_, hβ₀, _, _, hσ, _, hJ, hR_symm, hR_lo, _, hQ_symm, hQ_lo, _, hSw_symm, hSw_lo,
    _, _⟩
  obtain ⟨hK_stab, hJK⟩ := hK
  have hQ_psd := posSemidef_of_sub_smul_one_posSemidef hQ_symm hβ₀ hQ_lo
  have hR_psd := posSemidef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  have hSw_psd := posSemidef_of_sub_smul_one_posSemidef hSw_symm (sq_pos_of_pos hσ) hSw_lo
  have hQK_psd : (Q + Kᵀ * R * K).PosSemidef :=
    hQ_psd.add (posSemidef_transpose_mul_mul K hR_psd)
  have hPK_psd : PK.PosSemidef := hK_stab.posSemidef_steinSeries hQK_psd
  have hSK_psd : SK.PosSemidef := hK_stab.transpose.posSemidef_steinSeries hSw_psd
  have hPK_lo : (PK - β₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have hlyap := lqrPolicyCostMatrix_eq_add_transpose_mul Q R hK_stab
    have heq : PK - β₀ • 1 =
        (Q - β₀ • 1) + Kᵀ * R * K + (closedLoopMatrix A B K)ᵀ * PK * closedLoopMatrix A B K := by
      change lqrPolicyCostMatrix A B Q R K - _ = _
      nth_rw 1 [hlyap]; abel
    rw [heq]
    exact (hQ_lo.add (posSemidef_transpose_mul_mul K hR_psd)).add
      (posSemidef_transpose_mul_mul _ hPK_psd)
  have hPK_tr : PK.trace ≤ β₀ * lqrZeta β₀ σ_w J_bar ^ 2 := by
    have h1 : σ_w ^ 2 * PK.trace ≤ (PK * Sigma_w).trace := by
      have hle := trace_mul_mono_right hPK_psd hSw_lo
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at hle
      exact hle
    have h2 : (PK * Sigma_w).trace ≤ J_bar := by
      rwa [← lqrCost_eq_trace_lqrPolicyCostMatrix Q R Sigma_w hK_stab]
    rw [lqrZeta_sq_eq hβ₀ hσ hJ]
    have h3 : σ_w ^ 2 * PK.trace ≤ J_bar := h1.trans h2
    have h4 : β₀ * (J_bar / (β₀ * σ_w ^ 2)) = J_bar / σ_w ^ 2 := by
      field_simp [hβ₀.ne', hσ.ne']
    rw [h4, le_div_iff₀ (sq_pos_of_pos hσ), mul_comm]
    exact h3
  have hPK_hi : ((β₀ * lqrZeta β₀ σ_w J_bar ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      PK).PosSemidef := by
    have heq : (β₀ * lqrZeta β₀ σ_w J_bar ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - PK =
        (β₀ * lqrZeta β₀ σ_w J_bar ^ 2 - PK.trace) • 1 + (PK.trace • 1 - PK) := by
      rw [sub_smul]; abel
    rw [heq]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hPK_tr)).add
      (posSemidef_trace_smul_one_sub hPK_psd)
  have hSK_lo : (SK - (σ_w ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have hlyap := lqrStateCov_eq_add_mul_transpose Sigma_w hK_stab
    have heq : SK - (σ_w ^ 2) • 1 =
        (Sigma_w - (σ_w ^ 2) • 1) +
          closedLoopMatrix A B K * SK * (closedLoopMatrix A B K)ᵀ := by
      change lqrStateCov A B Sigma_w K - _ = _
      nth_rw 1 [hlyap]; abel
    rw [heq]
    exact hSw_lo.add (posSemidef_mul_transpose_mul _ hSK_psd)
  have hSK_tr : SK.trace ≤ J_bar / β₀ := by
    have hQK_lo : ((Q + Kᵀ * R * K) - β₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      have heq : (Q + Kᵀ * R * K) - β₀ • 1 = (Q - β₀ • 1) + Kᵀ * R * K := by abel
      rw [heq]; exact hQ_lo.add (posSemidef_transpose_mul_mul K hR_psd)
    have hle := trace_mul_mono_left hQK_lo hSK_psd
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at hle
    rw [le_div_iff₀ hβ₀, mul_comm]
    exact hle.trans hJK
  have hSK_hi : ((J_bar / β₀) • (1 : Matrix (Fin n) (Fin n) ℝ) - SK).PosSemidef := by
    have heq : (J_bar / β₀) • (1 : Matrix (Fin n) (Fin n) ℝ) - SK =
        (J_bar / β₀ - SK.trace) • 1 + (SK.trace • 1 - SK) := by
      rw [sub_smul]; abel
    rw [heq]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hSK_tr)).add
      (posSemidef_trace_smul_one_sub hSK_psd)
  exact ⟨hPK_psd, hPK_lo, hPK_tr, hPK_hi, hSK_psd, hSK_lo, hSK_tr, hSK_hi⟩

private lemma closedLoop_PK_contraction {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) :
    let M := closedLoopMatrix A B K
    let PK := lqrPolicyCostMatrix A B Q R K
    let ζ := lqrZeta β₀ σ_w J_bar
    ∀ k : ℕ, ∀ x : Fin n → ℝ,
      ((M ^ k) *ᵥ x) ⬝ᵥ (PK *ᵥ ((M ^ k) *ᵥ x)) ≤ (1 - 1 / ζ ^ 2) ^ k * (x ⬝ᵥ (PK *ᵥ x)) := by
  intro M PK ζ
  have hζ2 : 2 ≤ ζ := two_le_lqrZeta_of_nonempty hn hP
  have h1_sub_nn : 0 ≤ 1 - 1 / ζ ^ 2 := by
    have : 4 ≤ ζ ^ 2 := by nlinarith
    have hdiv : 1 / ζ ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  obtain ⟨_, _, _, hPK_hi, _, _, _, _⟩ := sublevel_core_bounds hP hK
  rcases hP with ⟨_, hβ₀, _, _, _, _, _, hR_symm, hR_lo, _, _, hQ_lo, _, _, _, _, _⟩
  have hR_psd := posSemidef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  have hstep : ∀ v : Fin n → ℝ,
      (M *ᵥ v) ⬝ᵥ (PK *ᵥ (M *ᵥ v)) ≤ (1 - 1 / ζ ^ 2) * (v ⬝ᵥ (PK *ᵥ v)) := fun v ↦ by
    have hlyap := lqrPolicyCostMatrix_eq_add_transpose_mul Q R hK.1
    have hv_eq : v ⬝ᵥ (PK *ᵥ v) =
        v ⬝ᵥ (Q *ᵥ v) + v ⬝ᵥ ((Kᵀ * R * K) *ᵥ v) + (M *ᵥ v) ⬝ᵥ (PK *ᵥ (M *ᵥ v)) := by
      have h1 : PK *ᵥ v = ((Q + Kᵀ * R * K) + Mᵀ * PK * M) *ᵥ v := by
        change lqrPolicyCostMatrix A B Q R K *ᵥ v = _
        nth_rw 1 [hlyap]
      rw [h1, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
      congr 1; exact dotProduct_transpose_mul_mul_mulVec M PK v
    have hKRK_nn : 0 ≤ v ⬝ᵥ ((Kᵀ * R * K) *ᵥ v) :=
      quad_nonneg_of_posSemidef (posSemidef_transpose_mul_mul K hR_psd) v
    have hQv : β₀ * ‖WithLp.toLp 2 v‖ ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v) :=
      quad_ge_of_sub_smul_one_posSemidef hQ_lo v
    have hPKv : v ⬝ᵥ (PK *ᵥ v) ≤ (β₀ * ζ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 :=
      quad_le_of_smul_one_sub_posSemidef hPK_hi v
    have hζ_pos : 0 < ζ ^ 2 := by positivity
    have hPK_div : (1 / ζ ^ 2) * (v ⬝ᵥ (PK *ᵥ v)) ≤ β₀ * ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hζ_pos]; linarith
    have heq_mul : (M *ᵥ v) ⬝ᵥ (PK *ᵥ (M *ᵥ v)) = v ⬝ᵥ (PK *ᵥ v) -
        (v ⬝ᵥ (Q *ᵥ v) + v ⬝ᵥ ((Kᵀ * R * K) *ᵥ v)) := by linarith [hv_eq]
    rw [heq_mul]
    nlinarith [hPK_div]
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have hMk : (M ^ (k + 1)) *ᵥ x = M *ᵥ ((M ^ k) *ᵥ x) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hMk, pow_succ']
    calc (M *ᵥ ((M ^ k) *ᵥ x)) ⬝ᵥ (PK *ᵥ (M *ᵥ ((M ^ k) *ᵥ x)))
        ≤ (1 - 1 / ζ ^ 2) * (((M ^ k) *ᵥ x) ⬝ᵥ (PK *ᵥ ((M ^ k) *ᵥ x))) := hstep _
      _ ≤ (1 - 1 / ζ ^ 2) * ((1 - 1 / ζ ^ 2) ^ k * (x ⬝ᵥ (PK *ᵥ x))) :=
          mul_le_mul_of_nonneg_left (ih x) h1_sub_nn
      _ = ((1 - 1 / ζ ^ 2) * (1 - 1 / ζ ^ 2) ^ k) * (x ⬝ᵥ (PK *ᵥ x)) := by ring

private lemma one_sub_inv_sq_pow_le {ζ ξ : ℝ} (hζ : 2 ≤ ζ) (hξ : ξ = 1 / (2 * ζ ^ 2)) (k : ℕ) :
    (1 - 1 / ζ ^ 2) ^ k ≤ ((1 - ξ) ^ k) ^ 2 := by
  have h4 : 4 ≤ ζ ^ 2 := by nlinarith
  have h1_sub_nn : 0 ≤ 1 - 1 / ζ ^ 2 := by
    have : 1 / ζ ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have h1_sub_sq : 1 - 1 / ζ ^ 2 ≤ (1 - ξ) ^ 2 := by
    have hdiff : (1 - ξ) ^ 2 - (1 - 1 / ζ ^ 2) = ξ ^ 2 := by rw [hξ]; ring
    linarith [sq_nonneg ξ]
  calc (1 - 1 / ζ ^ 2) ^ k ≤ ((1 - ξ) ^ 2) ^ k := pow_le_pow_left₀ h1_sub_nn h1_sub_sq k
    _ = ((1 - ξ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]

private lemma one_sub_lqrXi_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} (hn : 0 < n)
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar) :
    0 ≤ 1 - lqrXi β₀ σ_w J_bar := by
  have hζ2 : 2 ≤ lqrZeta β₀ σ_w J_bar := two_le_lqrZeta_of_nonempty hn hP
  have h4 : 4 ≤ lqrZeta β₀ σ_w J_bar ^ 2 := by nlinarith
  have hxi : lqrXi β₀ σ_w J_bar ≤ 1 / 8 := by
    rw [lqrXi_def]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- **Closed-loop exponential contraction in Euclidean operator norm**: for every policy
$K \in \mathcal{K}(\bar{J})$, every $k \in \mathbb{N}$, and every vector $x \in \mathbb{R}^n$
(with $n > 0$), $\|(A + B K)^k x\|_2 \le \zeta (1 - \xi)^k \|x\|_2$. -/
theorem norm_closedLoopMatrix_pow_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) (k : ℕ) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((closedLoopMatrix A B K ^ k) *ᵥ x)‖ ≤
      lqrZeta β₀ σ_w J_bar * (1 - lqrXi β₀ σ_w J_bar) ^ k * ‖WithLp.toLp 2 x‖ := by
  let M := closedLoopMatrix A B K
  let PK := lqrPolicyCostMatrix A B Q R K
  let ζ := lqrZeta β₀ σ_w J_bar
  let ξ := lqrXi β₀ σ_w J_bar
  have hζ2 : 2 ≤ ζ := two_le_lqrZeta_of_nonempty hn hP
  have h1ξ : 0 ≤ 1 - ξ := one_sub_lqrXi_nonneg hn hP
  obtain ⟨hPK_psd, hPK_lo, _, hPK_hi, _, _, _, _⟩ := sublevel_core_bounds hP hK
  have hβ₀ : 0 < β₀ := hP.2.1
  have hpow_le := one_sub_inv_sq_pow_le hζ2 (lqrXi_def β₀ σ_w J_bar) k
  have hlo := quad_ge_of_sub_smul_one_posSemidef hPK_lo ((M ^ k) *ᵥ x)
  have hhi := quad_le_of_smul_one_sub_posSemidef hPK_hi x
  have hcontr := closedLoop_PK_contraction hn hP hK k x
  have hPKx_nn : 0 ≤ x ⬝ᵥ (PK *ᵥ x) := quad_nonneg_of_posSemidef hPK_psd x
  have hchain : β₀ * ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ^ 2 ≤
      β₀ * (ζ * (1 - ξ) ^ k * ‖WithLp.toLp 2 x‖) ^ 2 := by
    calc β₀ * ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ^ 2
        ≤ ((M ^ k) *ᵥ x) ⬝ᵥ (PK *ᵥ ((M ^ k) *ᵥ x)) := hlo
      _ ≤ (1 - 1 / ζ ^ 2) ^ k * (x ⬝ᵥ (PK *ᵥ x)) := hcontr
      _ ≤ ((1 - ξ) ^ k) ^ 2 * ((β₀ * ζ ^ 2) * ‖WithLp.toLp 2 x‖ ^ 2) :=
          mul_le_mul hpow_le hhi hPKx_nn (sq_nonneg _)
      _ = β₀ * (ζ * (1 - ξ) ^ k * ‖WithLp.toLp 2 x‖) ^ 2 := by ring
  have hsq : ‖WithLp.toLp 2 ((M ^ k) *ᵥ x)‖ ^ 2 ≤
      (ζ * (1 - ξ) ^ k * ‖WithLp.toLp 2 x‖) ^ 2 :=
    le_of_mul_le_mul_left hchain hβ₀
  have hrhs_nn : 0 ≤ ζ * (1 - ξ) ^ k * ‖WithLp.toLp 2 x‖ :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg h1ξ k)) (norm_nonneg _)
  exact le_of_sq_le_sq hsq hrhs_nn

/-- **Closed-loop exponential contraction in Frobenius norm**: for every policy
$K \in \mathcal{K}(\bar{J})$ and every $k \in \mathbb{N}$ (with $n > 0$),
$\|(A + B K)^k\|_F \le \zeta (1 - \xi)^k$. -/
theorem norm_closedLoopMatrix_pow_le {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) (k : ℕ) :
    ‖closedLoopMatrix A B K ^ k‖ ≤
      lqrZeta β₀ σ_w J_bar * (1 - lqrXi β₀ σ_w J_bar) ^ k := by
  let M := closedLoopMatrix A B K
  let PK := lqrPolicyCostMatrix A B Q R K
  let ζ := lqrZeta β₀ σ_w J_bar
  let ξ := lqrXi β₀ σ_w J_bar
  have hζ2 : 2 ≤ ζ := two_le_lqrZeta_of_nonempty hn hP
  have h1ξ : 0 ≤ 1 - ξ := one_sub_lqrXi_nonneg hn hP
  have hβ₀ : 0 < β₀ := hP.2.1
  obtain ⟨hPK_psd, hPK_lo, hPK_tr, _, _, _, _, _⟩ := sublevel_core_bounds hP hK
  have hpow_le := one_sub_inv_sq_pow_le hζ2 (lqrXi_def β₀ σ_w J_bar) k
  have hcol_sum : ∑ j : Fin n, ‖WithLp.toLp 2 ((M ^ k) *ᵥ Pi.single j 1)‖ ^ 2 = ‖M ^ k‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(M ^ k) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_single, Real.norm_eq_abs]
  have htr_sum : ∑ j : Fin n, (Pi.single j 1 : Fin n → ℝ) ⬝ᵥ (PK *ᵥ Pi.single j 1) =
      PK.trace := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mulVec_single, Matrix.diag_apply]
  have hsum_le : β₀ * ‖M ^ k‖ ^ 2 ≤ (1 - 1 / ζ ^ 2) ^ k * PK.trace := by
    rw [← hcol_sum, Finset.mul_sum, ← htr_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (quad_ge_of_sub_smul_one_posSemidef hPK_lo _).trans
      (closedLoop_PK_contraction hn hP hK k (Pi.single j 1))
  have hchain : β₀ * ‖M ^ k‖ ^ 2 ≤ β₀ * (ζ * (1 - ξ) ^ k) ^ 2 := by
    calc β₀ * ‖M ^ k‖ ^ 2
        ≤ (1 - 1 / ζ ^ 2) ^ k * PK.trace := hsum_le
      _ ≤ ((1 - ξ) ^ k) ^ 2 * (β₀ * ζ ^ 2) :=
          mul_le_mul hpow_le hPK_tr hPK_psd.trace_nonneg (sq_nonneg _)
      _ = β₀ * (ζ * (1 - ξ) ^ k) ^ 2 := by ring
  have hrhs_nn : 0 ≤ ζ * (1 - ξ) ^ k := mul_nonneg (by linarith) (pow_nonneg h1ξ k)
  exact le_of_sq_le_sq (le_of_mul_le_mul_left hchain hβ₀) hrhs_nn

/-- **Uniform policy norm bound over sublevel sets**: for every policy $K \in \mathcal{K}(\bar{J})$,
$\|K\|_F \le \zeta$. -/
theorem norm_policy_le_lqrZeta {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) :
    ‖K‖ ≤ lqrZeta β₀ σ_w J_bar := by
  obtain ⟨hPK_psd, _, _, _, hSK_psd, hSK_lo, _, _⟩ := sublevel_core_bounds hP hK
  rcases hP with ⟨_, hβ₀, _, _, hσ, _, hJ, _, hR_lo, _, hQ_symm, hQ_lo, _, _, _, _, _⟩
  have hQ_psd := posSemidef_of_sub_smul_one_posSemidef hQ_symm hβ₀ hQ_lo
  have h1 : (Kᵀ * R * K - β₀ • (Kᵀ * K)).PosSemidef := by
    have heq : Kᵀ * R * K - β₀ • (Kᵀ * K) = Kᵀ * (R - β₀ • 1) * K := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq]; exact posSemidef_transpose_mul_mul K hR_lo
  have h2 : β₀ * σ_w ^ 2 * ‖K‖ ^ 2 ≤ lqrCost A B Q R Sigma_w K := by
    rw [lqrCost_def, ← trace_transpose_mul_self_eq_norm_sq K]
    let SK := lqrStateCov A B Sigma_w K
    calc β₀ * σ_w ^ 2 * (Kᵀ * K).trace
        = (β₀ • (Kᵀ * K) * ((σ_w ^ 2) • 1)).trace := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
            Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
      _ ≤ (β₀ • (Kᵀ * K) * SK).trace := by
          have hK_psd : (β₀ • (Kᵀ * K)).PosSemidef := by
            simpa using (posSemidef_transpose_mul_mul K Matrix.PosSemidef.one).smul hβ₀.le
          exact trace_mul_mono_right hK_psd hSK_lo
      _ ≤ ((Kᵀ * R * K) * SK).trace := trace_mul_mono_left h1 hSK_psd
      _ ≤ ((Q + Kᵀ * R * K) * SK).trace := by
          have hQ_sub : ((Q + Kᵀ * R * K) - Kᵀ * R * K).PosSemidef := by simpa using hQ_psd
          exact trace_mul_mono_left hQ_sub hSK_psd
  have hsq : ‖K‖ ^ 2 ≤ lqrZeta β₀ σ_w J_bar ^ 2 := by
    rw [lqrZeta_sq_eq hβ₀ hσ hJ, le_div_iff₀ (by positivity), mul_comm]
    exact h2.trans hK.2
  exact le_of_sq_le_sq hsq (by unfold lqrZeta; positivity)

/-- Bellman quadratic Loewner bound $(1 / s_{\mathrm{op}}) E_K^\top E_K \preceq P_K - \beta_0 I$. -/
lemma lqrNaturalGrad_loewner_bound {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar s_op : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) (hs_pos : 0 < s_op)
    (hHK_hi : (s_op • (1 : Matrix (Fin m) (Fin m) ℝ) -
      Matrix.lqrControlHessian B R (lqrPolicyCostMatrix A B Q R K)).PosSemidef) :
    let PK := lqrPolicyCostMatrix A B Q R K
    let EK := lqrNaturalGrad A B Q R K
    ((PK - β₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) - (1 / s_op) • (EKᵀ * EK)).PosSemidef := by
  intro PK EK
  have hsub := sublevel_core_bounds hP hK
  rcases hP with ⟨_, hβ₀, _, _, _, _, _, hR_symm, hR_lo, _, hQ_symm, hQ_lo, _, _, _, _, _⟩
  have hR_psd := posSemidef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  have hPK_psd := hsub.1
  have hPK_symm : PK.IsSymm := hPK_psd.isHermitian.isSymm
  have hEE_symm : ((1 / s_op) • (EKᵀ * EK)).IsSymm := by
    have hid : EKᵀ * EK = EKᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * EK := by simp
    rw [hid]
    exact (isSymm_transpose_mul_mul EK Matrix.isSymm_one).smul _
  refine posSemidef_of_isSymm_of_quad_nonneg
    ((hPK_symm.sub (Matrix.isSymm_one.smul _)).sub hEE_symm) fun v ↦ ?_
  let M := closedLoopMatrix A B K
  let HK := Matrix.lqrControlHessian B R PK
  let u₀ := K *ᵥ v
  let y := EK *ᵥ v
  let t : ℝ := 1 / s_op
  let u := u₀ - t • y
  have hnn_u : β₀ * ‖WithLp.toLp 2 v‖ ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v) + u ⬝ᵥ (R *ᵥ u) +
      (A *ᵥ v + B *ᵥ u) ⬝ᵥ (PK *ᵥ (A *ᵥ v + B *ᵥ u)) := by
    have h1 := quad_ge_of_sub_smul_one_posSemidef hQ_lo v
    have h2 := quad_nonneg_of_posSemidef hR_psd u
    have h3 := quad_nonneg_of_posSemidef hPK_psd (A *ᵥ v + B *ᵥ u)
    linarith
  have hPK_v : v ⬝ᵥ (PK *ᵥ v) = v ⬝ᵥ (Q *ᵥ v) + u₀ ⬝ᵥ (R *ᵥ u₀) +
      (M *ᵥ v) ⬝ᵥ (PK *ᵥ (M *ᵥ v)) := by
    have hlyap := lqrPolicyCostMatrix_eq_add_transpose_mul Q R hK.1
    have h1 : PK *ᵥ v = ((Q + Kᵀ * R * K) + Mᵀ * PK * M) *ᵥ v := by
      change lqrPolicyCostMatrix A B Q R K *ᵥ v = _
      nth_rw 1 [hlyap]
    rw [h1, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec]
  have hAvBu : A *ᵥ v + B *ᵥ u = M *ᵥ v - t • (B *ᵥ y) := by
    dsimp [u, u₀, M]; rw [closedLoopMatrix_def, Matrix.add_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, add_sub_assoc]
  have hexpand : v ⬝ᵥ (Q *ᵥ v) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ v + B *ᵥ u) ⬝ᵥ (PK *ᵥ (A *ᵥ v + B *ᵥ u)) =
      v ⬝ᵥ (PK *ᵥ v) - 2 * t * (y ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ (HK *ᵥ y)) := by
    have hy_eq : y = R *ᵥ u₀ + Bᵀ *ᵥ (PK *ᵥ (M *ᵥ v)) := by
      dsimp [y, EK]; rw [lqrNaturalGrad_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hy_cross : y ⬝ᵥ (R *ᵥ u₀) + (B *ᵥ y) ⬝ᵥ (PK *ᵥ (M *ᵥ v)) = y ⬝ᵥ y := by
      have hB : (B *ᵥ y) ⬝ᵥ (PK *ᵥ (M *ᵥ v)) = y ⬝ᵥ (Bᵀ *ᵥ (PK *ᵥ (M *ᵥ v))) := by
        symm
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hB, ← dotProduct_add, ← hy_eq]
    have hHK_y : y ⬝ᵥ (HK *ᵥ y) = y ⬝ᵥ (R *ᵥ y) + (B *ᵥ y) ⬝ᵥ (PK *ᵥ (B *ᵥ y)) := by
      dsimp [HK]; rw [Matrix.lqrControlHessian_def, Matrix.add_mulVec, dotProduct_add,
        dotProduct_transpose_mul_mul_mulVec]
    rw [hAvBu]
    have heq_sub : v ⬝ᵥ (Q *ᵥ v) + (u₀ - t • y) ⬝ᵥ (R *ᵥ (u₀ - t • y)) +
          (M *ᵥ v - t • (B *ᵥ y)) ⬝ᵥ (PK *ᵥ (M *ᵥ v - t • (B *ᵥ y))) =
        v ⬝ᵥ (Q *ᵥ v) + (u₀ ⬝ᵥ (R *ᵥ u₀) - 2 * t * (y ⬝ᵥ (R *ᵥ u₀)) + t ^ 2 * (y ⬝ᵥ (R *ᵥ y))) +
          ((M *ᵥ v) ⬝ᵥ (PK *ᵥ (M *ᵥ v)) - 2 * t * ((B *ᵥ y) ⬝ᵥ (PK *ᵥ (M *ᵥ v))) +
            t ^ 2 * ((B *ᵥ y) ⬝ᵥ (PK *ᵥ (B *ᵥ y)))) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [isSymm_dotProduct_mulVec_comm hR_symm u₀ y,
        isSymm_dotProduct_mulVec_comm hPK_symm (M *ᵥ v) (B *ᵥ y)]
      ring
    rw [heq_sub, hPK_v, hHK_y]
    have hmul_cross : 2 * t * (y ⬝ᵥ (R *ᵥ u₀)) + 2 * t * ((B *ᵥ y) ⬝ᵥ (PK *ᵥ (M *ᵥ v))) =
        2 * t * (y ⬝ᵥ y) := by
      have := congr_arg (fun z ↦ 2 * t * z) hy_cross
      linarith
    linarith [hmul_cross]
  have hHK_le : y ⬝ᵥ (HK *ᵥ y) ≤ s_op * (y ⬝ᵥ y) := by
    have h1 := quad_le_of_smul_one_sub_posSemidef hHK_hi y
    rwa [← dotProduct_self_eq_norm_sq y] at h1
  have hquad_EK : v ⬝ᵥ ((EKᵀ * EK) *ᵥ v) = y ⬝ᵥ y := by
    dsimp [y]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq, hquad_EK]
  have ht_calc : -2 * t * (y ⬝ᵥ y) + t ^ 2 * (s_op * (y ⬝ᵥ y)) = -(1 / s_op) * (y ⬝ᵥ y) := by
    dsimp [t]; field_simp [hs_pos.ne']; ring
  have hle1 : v ⬝ᵥ (PK *ᵥ v) - 2 * t * (y ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ (HK *ᵥ y)) ≤
      v ⬝ᵥ (PK *ᵥ v) - (1 / s_op) * (y ⬝ᵥ y) := by
    have ht2 : t ^ 2 * (y ⬝ᵥ (HK *ᵥ y)) ≤ t ^ 2 * (s_op * (y ⬝ᵥ y)) :=
      mul_le_mul_of_nonneg_left hHK_le (sq_nonneg t)
    linarith [ht_calc]
  linarith [hexpand]

/-- **Uniform policy-gradient Frobenius bound over sublevel sets**: for every policy
$K \in \mathcal{K}(\bar{J})$, $\|\nabla J(K)\|_F \le G$. -/
theorem norm_lqrGrad_le_lqrGradBound {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) :
    ‖lqrGrad A B Q R Sigma_w K‖ ≤ lqrGradBound β₀ σ_w ψ J_bar := by
  obtain ⟨hPK_psd, _, hPK_tr, _, hSK_psd, _, _, hSK_hi⟩ := sublevel_core_bounds hP hK
  have hP_copy := hP
  rcases hP with ⟨_, hβ₀, _, _, hσ, _, hJ, hR_symm, _, hR_hi, _, _, _, _, _, hB_le, _⟩
  let PK := lqrPolicyCostMatrix A B Q R K
  let SK := lqrStateCov A B Sigma_w K
  let EK := lqrNaturalGrad A B Q R K
  let HK := Matrix.lqrControlHessian B R PK
  let s_op : ℝ := 1 + ψ ^ 2 * (J_bar / σ_w ^ 2)
  have hs_op_pos : 0 < s_op := by dsimp [s_op]; positivity
  have hPK_op_J : ((J_bar / σ_w ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - PK).PosSemidef := by
    have hcoeff : β₀ * lqrZeta β₀ σ_w J_bar ^ 2 = J_bar / σ_w ^ 2 := by
      rw [lqrZeta_sq_eq hβ₀ hσ hJ]; field_simp [hβ₀.ne', hσ.ne']
    rwa [← hcoeff]
  have hHK_symm : HK.IsSymm := hR_symm.add (isSymm_transpose_mul_mul B hPK_psd.isHermitian.isSymm)
  have hHK_hi : (s_op • (1 : Matrix (Fin m) (Fin m) ℝ) - HK).PosSemidef := by
    refine smul_one_sub_posSemidef_of_quad_le hHK_symm fun u ↦ ?_
    dsimp [HK]; rw [Matrix.lqrControlHessian_def, Matrix.add_mulVec, dotProduct_add]
    have hRu : u ⬝ᵥ (R *ᵥ u) ≤ 1 * ‖WithLp.toLp 2 u‖ ^ 2 := by
      have h1 := quad_le_of_smul_one_sub_posSemidef hR_hi u
      nlinarith [sq_nonneg ‖WithLp.toLp 2 u‖]
    have hBPB : u ⬝ᵥ ((Bᵀ * PK * B) *ᵥ u) ≤
        (J_bar / σ_w ^ 2) * ψ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [dotProduct_transpose_mul_mul_mulVec]
      have hp := quad_le_of_smul_one_sub_posSemidef hPK_op_J (B *ᵥ u)
      have hBu : ‖WithLp.toLp 2 (B *ᵥ u)‖ ^ 2 ≤ (ψ * ‖WithLp.toLp 2 u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_mulVec_le_frobenius B u).trans
          (mul_le_mul_of_nonneg_right hB_le (norm_nonneg _))) 2
      calc (B *ᵥ u) ⬝ᵥ (PK *ᵥ (B *ᵥ u))
          ≤ (J_bar / σ_w ^ 2) * ‖WithLp.toLp 2 (B *ᵥ u)‖ ^ 2 := hp
        _ ≤ (J_bar / σ_w ^ 2) * (ψ * ‖WithLp.toLp 2 u‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hBu (by positivity)
        _ = (J_bar / σ_w ^ 2) * ψ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
    dsimp [s_op]; linarith
  have hEK_loewner := lqrNaturalGrad_loewner_bound hP_copy hK hs_op_pos hHK_hi
  have hEK_norm_sq : ‖EK‖ ^ 2 ≤ s_op * (J_bar / σ_w ^ 2) := by
    have htr0 := hEK_loewner.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, trace_transpose_mul_self_eq_norm_sq] at htr0
    have hn_nn : 0 ≤ β₀ * (n : ℝ) := by positivity
    have hPK_J : PK.trace ≤ J_bar / σ_w ^ 2 := by
      have hcoeff : β₀ * lqrZeta β₀ σ_w J_bar ^ 2 = J_bar / σ_w ^ 2 := by
        rw [lqrZeta_sq_eq hβ₀ hσ hJ]; field_simp [hβ₀.ne', hσ.ne']
      exact hPK_tr.trans_eq hcoeff
    have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
    rw [hcard] at htr0
    have hdiv : (1 / s_op) * ‖EK‖ ^ 2 ≤ J_bar / σ_w ^ 2 := by
      have hPK_tr' : PK.trace - β₀ * (n : ℝ) ≤ J_bar / σ_w ^ 2 := by linarith [hPK_J, hn_nn]
      linarith [htr0, hPK_tr']
    rw [one_div_mul_eq_div, div_le_iff₀ hs_op_pos] at hdiv
    linarith
  have hSK_op : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (SK *ᵥ v)‖ ≤ (J_bar / β₀) * ‖WithLp.toLp 2 v‖ :=
    norm_mulVec_le_of_smul_one_sub_posSemidef hSK_psd (by positivity) hSK_hi
  have hgrad_le : ‖lqrGrad A B Q R Sigma_w K‖ ≤ 2 * (J_bar / β₀) * ‖EK‖ := by
    rw [lqrGrad_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : ‖EK * SK‖ ≤ (J_bar / β₀) * ‖EK‖ :=
      frobenius_norm_mul_right_le_of_opNorm EK SK (by positivity) fun v ↦ by
        rw [hSK_psd.isHermitian.isSymm.eq]; exact hSK_op v
    nlinarith
  have hs_op_id : s_op * (J_bar / σ_w ^ 2) =
      ((σ_w ^ 2 + ψ ^ 2 * J_bar) * J_bar) / (σ_w ^ 2) ^ 2 := by
    dsimp [s_op]; field_simp [hσ.ne']
  have hEK_bound : ‖EK‖ ≤ Real.sqrt ((σ_w ^ 2 + ψ ^ 2 * J_bar) * J_bar) / σ_w ^ 2 := by
    have hsq_rhs : (Real.sqrt ((σ_w ^ 2 + ψ ^ 2 * J_bar) * J_bar) / σ_w ^ 2) ^ 2 =
        s_op * (J_bar / σ_w ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by positivity), hs_op_id]
    exact le_of_sq_le_sq (hEK_norm_sq.trans_eq hsq_rhs.symm) (by positivity)
  calc ‖lqrGrad A B Q R Sigma_w K‖
      ≤ 2 * (J_bar / β₀) * (Real.sqrt ((σ_w ^ 2 + ψ ^ 2 * J_bar) * J_bar) / σ_w ^ 2) :=
        hgrad_le.trans (mul_le_mul_of_nonneg_left hEK_bound (by positivity))
    _ = lqrGradBound β₀ σ_w ψ J_bar := by
        rw [lqrGradBound_def]; field_simp [hβ₀.ne', hσ.ne']

/-! #### Perturbed Lyapunov contraction for $\|K' - K\|_F \le D$ -/

private lemma c_zeta_ge_inv_fourteen {z : ℝ} (hz : 2 ≤ z) :
    (1 / 14 : ℝ) ≤ 1 - 2 * Real.sqrt (z ^ 2 - 1) / z ^ 2 - 1 / z ^ 4 := by
  have hz_pos : 0 < z := by linarith
  have hz2_ge : 4 ≤ z ^ 2 := by nlinarith
  let w : ℝ := z ^ 2 - 4
  have hw_nn : 0 ≤ w := sub_nonneg.mpr hz2_ge
  have hpoly : (28 * z ^ 2) ^ 2 * (z ^ 2 - 1) ≤ (13 * z ^ 4 - 14) ^ 2 := by
    have hid : (13 * z ^ 4 - 14) ^ 2 - (28 * z ^ 2) ^ 2 * (z ^ 2 - 1) =
        4 + 8992 * w + 7236 * w ^ 2 + 1920 * w ^ 3 + 169 * w ^ 4 := by
      dsimp [w]; ring
    have hrhs_nn : 0 ≤ 4 + 8992 * w + 7236 * w ^ 2 + 1920 * w ^ 3 + 169 * w ^ 4 := by positivity
    linarith
  have h13_pos : 0 ≤ 13 * z ^ 4 - 14 := by nlinarith
  have hsq : (28 * z ^ 2 * Real.sqrt (z ^ 2 - 1)) ^ 2 ≤ (13 * z ^ 4 - 14) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by linarith)]
  have hmul := le_of_sq_le_sq hsq h13_pos
  have hdiv : (28 * z ^ 2 * Real.sqrt (z ^ 2 - 1)) / (14 * z ^ 4) ≤
      (13 * z ^ 4 - 14) / (14 * z ^ 4) :=
    div_le_div_of_nonneg_right hmul (by positivity)
  have hlhs : (28 * z ^ 2 * Real.sqrt (z ^ 2 - 1)) / (14 * z ^ 4) =
      2 * Real.sqrt (z ^ 2 - 1) / z ^ 2 := by field_simp [hz_pos.ne']; ring
  have hrhs : (13 * z ^ 4 - 14) / (14 * z ^ 4) = 13 / 14 - 1 / z ^ 4 := by
    field_simp [hz_pos.ne']
  linarith

/-- Perturbed Stein positivity
$P_K - (A + B K')^\top P_K (A + B K') \succeq \frac{1}{14} \beta_0 I$. -/
lemma perturbed_stein_PK_lower {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K K' : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar)
    (hdist : ‖K' - K‖ ≤ lqrSmoothRadius β₀ σ_w ψ J_bar) :
    let PK := lqrPolicyCostMatrix A B Q R K
    (Matrix.steinLinearMap (closedLoopMatrix A B K') PK -
      ((1 / 14 : ℝ) * β₀) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  intro PK
  let M := closedLoopMatrix A B K
  let M' := closedLoopMatrix A B K'
  let Δ := K' - K
  let ζ := lqrZeta β₀ σ_w J_bar
  have hζ2 : 2 ≤ ζ := two_le_lqrZeta_of_nonempty hn hP
  have hζ_pos : 0 < ζ := by linarith
  obtain ⟨hPK_psd, hPK_lo, _, hPK_hi, _, _, _, _⟩ := sublevel_core_bounds hP hK
  rcases hP with ⟨_, hβ₀, _, _, _, hψ, _, hR_symm, hR_lo, _, _, hQ_lo, _, _, _, hB_le, _⟩
  have hR_psd := posSemidef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  have hPK_symm : PK.IsSymm := hPK_psd.isHermitian.isSymm
  have hstein_symm : (Matrix.steinLinearMap M' PK).IsSymm := by
    rw [Matrix.steinLinearMap_apply]
    exact hPK_symm.sub (isSymm_transpose_mul_mul M' hPK_symm)
  refine sub_smul_one_posSemidef_of_quad_ge hstein_symm fun x ↦ ?_
  have hMx_PK : (M *ᵥ x) ⬝ᵥ (PK *ᵥ (M *ᵥ x)) ≤
      β₀ * (ζ ^ 2 - 1) * ‖WithLp.toLp 2 x‖ ^ 2 := by
    have hlyap := lqrPolicyCostMatrix_eq_add_transpose_mul Q R hK.1
    have hx_eq : x ⬝ᵥ (PK *ᵥ x) =
        x ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) + (M *ᵥ x) ⬝ᵥ (PK *ᵥ (M *ᵥ x)) := by
      have h1 : PK *ᵥ x = ((Q + Kᵀ * R * K) + Mᵀ * PK * M) *ᵥ x := by
        change lqrPolicyCostMatrix A B Q R K *ᵥ x = _
        nth_rw 1 [hlyap]
      rw [h1, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
      congr 1; exact dotProduct_transpose_mul_mul_mulVec M PK x
    have hQx := quad_ge_of_sub_smul_one_posSemidef hQ_lo x
    have hPKx := quad_le_of_smul_one_sub_posSemidef hPK_hi x
    have hKRK := quad_nonneg_of_posSemidef (posSemidef_transpose_mul_mul K hR_psd) x
    have heq_mul : (M *ᵥ x) ⬝ᵥ (PK *ᵥ (M *ᵥ x)) = x ⬝ᵥ (PK *ᵥ x) -
        (x ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x)) := by linarith [hx_eq]
    rw [heq_mul]
    linarith [hQx, hPKx, hKRK]
  have hBD_norm : ‖WithLp.toLp 2 ((B * Δ) *ᵥ x)‖ ≤ (1 / ζ ^ 3) * ‖WithLp.toLp 2 x‖ := by
    have hBD_F : ‖B * Δ‖ ≤ 1 / ζ ^ 3 := by
      calc ‖B * Δ‖ ≤ ‖B‖ * ‖Δ‖ := Matrix.frobenius_norm_mul B Δ
        _ ≤ ψ * (1 / (ψ * ζ ^ 3)) := mul_le_mul hB_le hdist (norm_nonneg _) (by positivity)
        _ = 1 / ζ ^ 3 := by field_simp [hζ_pos.ne']
    exact (norm_mulVec_le_frobenius (B * Δ) x).trans
      (mul_le_mul_of_nonneg_right hBD_F (norm_nonneg _))
  let y := M *ᵥ x
  let z := (B * Δ) *ᵥ x
  have hM'x : M' *ᵥ x = y + z := by
    dsimp [M', M, Δ, y, z]
    rw [closedLoopMatrix_def, closedLoopMatrix_def]
    have hK' : K' = K + (K' - K) := (add_sub_cancel K K').symm
    nth_rw 1 [hK']
    rw [Matrix.mul_add, ← add_assoc, Matrix.add_mulVec]
  have hz_PK : z ⬝ᵥ (PK *ᵥ z) ≤ (β₀ * ζ ^ 2) * ‖WithLp.toLp 2 z‖ ^ 2 :=
    quad_le_of_smul_one_sub_posSemidef hPK_hi z
  have hPK_diff : β₀ * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (PK *ᵥ x) - y ⬝ᵥ (PK *ᵥ y) := by
    have hlyap := lqrPolicyCostMatrix_eq_add_transpose_mul Q R hK.1
    have hx_eq : x ⬝ᵥ (PK *ᵥ x) =
        x ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) + y ⬝ᵥ (PK *ᵥ y) := by
      have h1 : PK *ᵥ x = ((Q + Kᵀ * R * K) + Mᵀ * PK * M) *ᵥ x := by
        change lqrPolicyCostMatrix A B Q R K *ᵥ x = _
        nth_rw 1 [hlyap]
      rw [h1, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
      congr 1; exact dotProduct_transpose_mul_mul_mulVec M PK x
    have hQx := quad_ge_of_sub_smul_one_posSemidef hQ_lo x
    have hKRK := quad_nonneg_of_posSemidef (posSemidef_transpose_mul_mul K hR_psd) x
    linarith
  have hstein_x : x ⬝ᵥ (Matrix.steinLinearMap M' PK *ᵥ x) =
      (x ⬝ᵥ (PK *ᵥ x) - y ⬝ᵥ (PK *ᵥ y)) - 2 * (y ⬝ᵥ (PK *ᵥ z)) - z ⬝ᵥ (PK *ᵥ z) := by
    rw [Matrix.steinLinearMap_apply, Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x (M'ᵀ),
      Matrix.vecMul_transpose, hM'x]
    have hsym : z ⬝ᵥ (PK *ᵥ y) = y ⬝ᵥ (PK *ᵥ z) := isSymm_dotProduct_mulVec_comm hPK_symm z y
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]
    ring
  have hcross_bound : 2 * (y ⬝ᵥ (PK *ᵥ z)) ≤
      (2 * Real.sqrt (ζ ^ 2 - 1) / ζ ^ 2) * β₀ * ‖WithLp.toLp 2 x‖ ^ 2 := by
    open scoped MatrixOrder in
    obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hPK_psd.nonneg
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hU
    change PK = Uᵀ * U at hU
    have hUy_eq : ‖WithLp.toLp 2 (U *ᵥ y)‖ ^ 2 = y ⬝ᵥ (PK *ᵥ y) := by
      rw [hU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_self_eq_norm_sq]
    have hUz_eq : ‖WithLp.toLp 2 (U *ᵥ z)‖ ^ 2 = z ⬝ᵥ (PK *ᵥ z) := by
      rw [hU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_self_eq_norm_sq]
    have hyz_U : y ⬝ᵥ (PK *ᵥ z) ≤ ‖WithLp.toLp 2 (U *ᵥ y)‖ * ‖WithLp.toLp 2 (U *ᵥ z)‖ := by
      have hid : y ⬝ᵥ (PK *ᵥ z) = ⟪WithLp.toLp 2 (U *ᵥ y), WithLp.toLp 2 (U *ᵥ z)⟫_ℝ := by
        rw [hU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          dotProduct_eq_inner_toLp]
      rw [hid]; exact real_inner_le_norm _ _
    have hUy : ‖WithLp.toLp 2 (U *ᵥ y)‖ ≤
        Real.sqrt (β₀ * (ζ ^ 2 - 1)) * ‖WithLp.toLp 2 x‖ := by
      have hsq : ‖WithLp.toLp 2 (U *ᵥ y)‖ ^ 2 ≤
          (Real.sqrt (β₀ * (ζ ^ 2 - 1)) * ‖WithLp.toLp 2 x‖) ^ 2 := by
        have hpos_z : 0 ≤ β₀ * (ζ ^ 2 - 1) := by
          have : 0 ≤ ζ ^ 2 - 1 := by nlinarith
          positivity
        rw [hUy_eq, mul_pow, Real.sq_sqrt hpos_z]; exact hMx_PK
      exact le_of_sq_le_sq hsq (by positivity)
    have hUz : ‖WithLp.toLp 2 (U *ᵥ z)‖ ≤ (Real.sqrt β₀ / ζ ^ 2) * ‖WithLp.toLp 2 x‖ := by
      have hsq : ‖WithLp.toLp 2 (U *ᵥ z)‖ ^ 2 ≤
          ((Real.sqrt β₀ / ζ ^ 2) * ‖WithLp.toLp 2 x‖) ^ 2 := by
        have hz2 : ‖WithLp.toLp 2 z‖ ^ 2 ≤ ((1 / ζ ^ 3) * ‖WithLp.toLp 2 x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hBD_norm 2
        calc ‖WithLp.toLp 2 (U *ᵥ z)‖ ^ 2
            ≤ (β₀ * ζ ^ 2) * ‖WithLp.toLp 2 z‖ ^ 2 := by rw [hUz_eq]; exact hz_PK
          _ ≤ (β₀ * ζ ^ 2) * ((1 / ζ ^ 3) * ‖WithLp.toLp 2 x‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hz2 (by positivity)
          _ = ((Real.sqrt β₀ / ζ ^ 2) * ‖WithLp.toLp 2 x‖) ^ 2 := by
              rw [mul_pow, mul_pow, div_pow, one_pow, div_pow]
              have hsb : Real.sqrt β₀ ^ 2 = β₀ := Real.sq_sqrt hβ₀.le
              rw [hsb]; field_simp [hζ_pos.ne']
      exact le_of_sq_le_sq hsq (by positivity)
    have hmul := mul_le_mul hUy hUz (norm_nonneg _) (by positivity)
    calc 2 * (y ⬝ᵥ (PK *ᵥ z))
        ≤ 2 * (‖WithLp.toLp 2 (U *ᵥ y)‖ * ‖WithLp.toLp 2 (U *ᵥ z)‖) :=
          mul_le_mul_of_nonneg_left hyz_U (by norm_num)
      _ ≤ 2 * ((Real.sqrt (β₀ * (ζ ^ 2 - 1)) * ‖WithLp.toLp 2 x‖) *
            ((Real.sqrt β₀ / ζ ^ 2) * ‖WithLp.toLp 2 x‖)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (2 * Real.sqrt (ζ ^ 2 - 1) / ζ ^ 2) * β₀ * ‖WithLp.toLp 2 x‖ ^ 2 := by
          rw [Real.sqrt_mul hβ₀.le]
          have hsqb : Real.sqrt β₀ * Real.sqrt β₀ = β₀ := Real.mul_self_sqrt hβ₀.le
          calc 2 * ((Real.sqrt β₀ * Real.sqrt (ζ ^ 2 - 1) * ‖WithLp.toLp 2 x‖) *
                (Real.sqrt β₀ / ζ ^ 2 * ‖WithLp.toLp 2 x‖))
              = (2 * Real.sqrt (ζ ^ 2 - 1) / ζ ^ 2) * (Real.sqrt β₀ * Real.sqrt β₀) *
                  ‖WithLp.toLp 2 x‖ ^ 2 := by ring
            _ = (2 * Real.sqrt (ζ ^ 2 - 1) / ζ ^ 2) * β₀ * ‖WithLp.toLp 2 x‖ ^ 2 := by rw [hsqb]
  have hquad_z : z ⬝ᵥ (PK *ᵥ z) ≤ (1 / ζ ^ 4) * β₀ * ‖WithLp.toLp 2 x‖ ^ 2 := by
    have hz2 : ‖WithLp.toLp 2 z‖ ^ 2 ≤ ((1 / ζ ^ 3) * ‖WithLp.toLp 2 x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hBD_norm 2
    calc z ⬝ᵥ (PK *ᵥ z)
        ≤ (β₀ * ζ ^ 2) * ((1 / ζ ^ 3) * ‖WithLp.toLp 2 x‖) ^ 2 :=
          hz_PK.trans (mul_le_mul_of_nonneg_left hz2 (by positivity))
      _ = (1 / ζ ^ 4) * β₀ * ‖WithLp.toLp 2 x‖ ^ 2 := by field_simp [hζ_pos.ne']
  have hc14 := c_zeta_ge_inv_fourteen hζ2
  have hc_mul : ((1 / 14 : ℝ) * β₀) * ‖WithLp.toLp 2 x‖ ^ 2 ≤
      (1 - 2 * Real.sqrt (ζ ^ 2 - 1) / ζ ^ 2 - 1 / ζ ^ 4) * β₀ * ‖WithLp.toLp 2 x‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc14 hβ₀.le) (sq_nonneg _)
  linarith [hstein_x, hPK_diff, hcross_bound, hquad_z, hc_mul]

/-- **Stability preservation within the local smoothness radius**: for every policy
$K \in \mathcal{K}(\bar{J})$ and every $K' \in \mathbb{R}^{m \times n}$ satisfying
$\|K' - K\|_F \le D$, the perturbed closed-loop matrix `closedLoopMatrix A B K'` remains Schur
stable. -/
theorem isSchurStable_of_norm_sub_le_lqrSmoothRadius {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K K' : Matrix (Fin m) (Fin n) ℝ}
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar)
    (hdist : ‖K' - K‖ ≤ lqrSmoothRadius β₀ σ_w ψ J_bar) :
    (closedLoopMatrix A B K').IsSchurStable := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Matrix.isSchurStable_of_isEmpty _
  · let PK := lqrPolicyCostMatrix A B Q R K
    let M' := closedLoopMatrix A B K'
    have hβ₀ : 0 < β₀ := hP.2.1
    have hPK_pd : PK.PosDef :=
      posDef_of_sub_smul_one_posSemidef (sublevel_core_bounds hP hK).1.isHermitian.isSymm hβ₀
        (sublevel_core_bounds hP hK).2.1
    have hstein_lo := perturbed_stein_PK_lower hn hP hK hdist
    have hstein_symm : (Matrix.steinLinearMap M' PK).IsSymm := by
      rw [Matrix.steinLinearMap_apply]
      exact hPK_pd.isHermitian.isSymm.sub (isSymm_transpose_mul_mul M' hPK_pd.isHermitian.isSymm)
    have hstein_pd : (Matrix.steinLinearMap M' PK).PosDef :=
      posDef_of_sub_smul_one_posSemidef hstein_symm (by positivity) hstein_lo
    exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨PK, Matrix.steinLinearMap M' PK, hPK_pd, hstein_pd, rfl⟩


end SublevelRegularity

end Papers.arxiv_2507_15806
