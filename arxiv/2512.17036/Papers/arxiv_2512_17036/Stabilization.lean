module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan-Hung Kuan, Jr-Shin Li, "EBIF: Exact
   Bilinearization Iterative Form for Control-Affine Nonlinear Systems", arXiv:2512.17036v1,
   https://arxiv.org/abs/2512.17036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17036.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lyapunov-Based Stabilizing Control for Bilinear Systems

This module formalizes the Lyapunov-based stabilizing feedback design of Section V.B and
Appendix Lemma `lemma:stable` of Kuan and Li (`arXiv:2512.17036`).

## Main declarations

- `controlMatrix`, `lyapunovFun`, `stabilizingFeedback`, `closedLoopField`, `lyapunovDeriv`:
  quadratic Lyapunov function $V(z) = z^\top P z$, bilinear feedback control
  $u(z) = -K S(z)^\top P z$, closed-loop vector field, and exact Lyapunov derivative $\dot{V}(z)$.
- `hasDerivAt_lyapunovFun` and `lyapunovDeriv_eq_of_sqrt`: exact directional derivative identity
  $\dot{V} = z^\top (A^\top P + P A) z - 2 \| \sqrt{K} S(z)^\top P z \|_2^2$.
- `augmentedBarMatrix`: the augmented block matrix $\bar{P}_i$ of Appendix Lemma `lemma:stable`.
- `lemma_stable_counterexample` and `lemma_stable_intermediate_inequality_counterexample`:
  explicit 1D counterexample to Appendix Lemma `lemma:stable` and to its intermediate rational
  inequality.
- `lyapunovDeriv_neg_of_Q_negDef` and `exp_decay_of_Q_negDef`: strict negative definiteness and
  exponential Lyapunov decay under $Q = A^\top P + P A \prec 0$ and $K \succeq 0$.
- `lyapunovDeriv_neg_of_lowerBound`: sharp repaired stabilization criterion using a uniform
  Euclidean lower bound $\|S(z)^\top P z\|_2 \ge c \|z\|_2$ and spectral gap
  $\lambda_{\min}(K) > \lambda_{\max}(Q) / (2 c^2)$.
-/

@[expose] public section

namespace Papers.arxiv_2512_17036

open scoped Matrix
open Set

/-! ### Euclidean $L^2$ norm and Rayleigh quotient helpers -/

/-- The squared Euclidean $L^2$ norm of `WithLp.toLp 2 v` equals the dot product `v ⬝ᵥ v`. -/
theorem sq_norm_toLp_two {r : ℕ} (v : Fin r → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_eq]
  have hnonneg : 0 ≤ ∑ i : Fin r, ‖v i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnonneg]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- A real matrix `M` is Hermitian if and only if it is symmetric. -/
private theorem isHermitian_iff_isSymm_real {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) :
    M.IsHermitian ↔ M.IsSymm := by
  simp [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Symmetry of $A^\top P + P A$ whenever $P$ is symmetric. -/
theorem isHermitian_lyapunovMatrix {r : ℕ} (A P : Matrix (Fin r) (Fin r) ℝ) (hP : P.IsSymm) :
    (Aᵀ * P + P * A).IsHermitian := by
  rw [isHermitian_iff_isSymm_real, Matrix.IsSymm]
  simp [Matrix.transpose_add, Matrix.transpose_mul, hP.eq, add_comm]

/-- Spectral diagonalization identity for a real symmetric quadratic form:
`x ⬝ᵥ (M *ᵥ x) = ∑ i, λ_i * (y i)^2` with `y ⬝ᵥ y = x ⬝ᵥ x`. -/
private theorem quadratic_eq_sum_eigenvalues {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.IsHermitian) (x : Fin r → ℝ) :
    let y : Fin r → ℝ := (star (hM.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)).mulVec x
    dotProduct x (M.mulVec x) = ∑ i : Fin r, hM.eigenvalues i * (y i) ^ 2 ∧
      dotProduct y y = dotProduct x x := by
  set U : Matrix (Fin r) (Fin r) ℝ := (hM.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  set y : Fin r → ℝ := (star U).mulVec x
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
  constructor
  · calc
      dotProduct x (M.mulVec x)
          = dotProduct x ((U * Matrix.diagonal hM.eigenvalues * star U).mulVec x) := by
            conv_lhs => rw [hspec]
      _ = dotProduct x (U.mulVec ((Matrix.diagonal hM.eigenvalues).mulVec y)) := by
            simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (Uᵀ.mulVec x) ((Matrix.diagonal hM.eigenvalues).mulVec y) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct y ((Matrix.diagonal hM.eigenvalues).mulVec y) := by
            rw [← hstar]
      _ = ∑ i : Fin r, hM.eigenvalues i * (y i) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  · calc
      dotProduct y y = dotProduct ((star U).mulVec x) ((star U).mulVec x) := rfl
      _ = dotProduct (Uᵀ.mulVec x) ((star U).mulVec x) := by rw [hstar]
      _ = dotProduct x (U.mulVec ((star U).mulVec x)) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ = dotProduct x ((U * star U).mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct x x := by rw [hUU, Matrix.one_mulVec]

/-- Lower Rayleigh quotient bound for a real Hermitian matrix:
$\lambda_{\min}(M) \|x\|_2^2 \le x^\top M x$. -/
theorem rayleigh_ge_minEigenvalue {r : ℕ} (hr : 0 < r) {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.IsHermitian) (x : Fin r → ℝ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) hM.eigenvalues * dotProduct x x ≤
      dotProduct x (M.mulVec x) := by
  obtain ⟨hquad, hnorm⟩ := quadratic_eq_sum_eigenvalues hM x
  set y : Fin r → ℝ := (star (hM.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)).mulVec x
  rw [hquad, ← hnorm]
  have hy : dotProduct y y = ∑ i : Fin r, (y i) ^ 2 := by
    simp [dotProduct, sq]
  rw [hy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

/-- Upper Rayleigh quotient bound for a real Hermitian matrix:
$x^\top M x \le \lambda_{\max}(M) \|x\|_2^2$. -/
theorem rayleigh_le_maxEigenvalue {r : ℕ} (hr : 0 < r) {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.IsHermitian) (x : Fin r → ℝ) :
    dotProduct x (M.mulVec x) ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) hM.eigenvalues *
        dotProduct x x := by
  obtain ⟨hquad, hnorm⟩ := quadratic_eq_sum_eigenvalues hM x
  set y : Fin r → ℝ := (star (hM.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)).mulVec x
  rw [hquad, ← hnorm]
  have hy : dotProduct y y = ∑ i : Fin r, (y i) ^ 2 := by
    simp [dotProduct, sq]
  rw [hy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

/-! ### Setup and Exact Lyapunov Derivative Identity (Section V.B) -/

/-- The state-dependent control matrix
$S(z) = [B_1 z + D_1, \dots, B_m z + D_m] \in \mathbb{R}^{r \times m}$ of the bilinear system
$\dot{z} = A z + \sum_{i=1}^m u_i (B_i z + D_i)$. -/
def controlMatrix {r m : ℕ} (B : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (D : Fin m → Fin r → ℝ) (z : Fin r → ℝ) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun k i ↦ (B i).mulVec z k + D i k

@[simp]
theorem controlMatrix_apply {r m : ℕ} (B : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (D : Fin m → Fin r → ℝ) (z : Fin r → ℝ) (k : Fin r) (i : Fin m) :
    controlMatrix B D z k i = (B i).mulVec z k + D i k :=
  rfl

/-- Applying `controlMatrix B D z` to a control input $u$ yields
$\sum_{i=1}^m u_i (B_i z + D_i)$. -/
theorem controlMatrix_mulVec {r m : ℕ} (B : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (D : Fin m → Fin r → ℝ) (z : Fin r → ℝ) (u : Fin m → ℝ) :
    (controlMatrix B D z).mulVec u = ∑ i : Fin m, u i • ((B i).mulVec z + D i) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, controlMatrix, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- The quadratic Lyapunov function $V(z) = z^\top P z$. -/
def lyapunovFun {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ) (z : Fin r → ℝ) : ℝ :=
  dotProduct z (P.mulVec z)

@[simp]
theorem lyapunovFun_apply {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ) (z : Fin r → ℝ) :
    lyapunovFun P z = dotProduct z (P.mulVec z) :=
  rfl

/-- The Lyapunov stabilizing feedback control law $u(z) = -K S(z)^\top P z$. -/
def stabilizingFeedback {r m : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (D : Fin m → Fin r → ℝ) (z : Fin r → ℝ) : Fin m → ℝ :=
  -(K.mulVec ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z)))

@[simp]
theorem stabilizingFeedback_apply {r m : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (B : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (D : Fin m → Fin r → ℝ) (z : Fin r → ℝ) :
    stabilizingFeedback P K B D z =
      -(K.mulVec ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z))) :=
  rfl

/-- The closed-loop vector field $\dot{z} = A z + S(z) u(z) = A z - S(z) K S(z)^\top P z$. -/
def closedLoopField {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Fin m → Matrix (Fin r) (Fin r) ℝ) (D : Fin m → Fin r → ℝ)
    (P : Matrix (Fin r) (Fin r) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin r → ℝ) : Fin r → ℝ :=
  A.mulVec z + (controlMatrix B D z).mulVec (stabilizingFeedback P K B D z)

@[simp]
theorem closedLoopField_apply {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Fin m → Matrix (Fin r) (Fin r) ℝ) (D : Fin m → Fin r → ℝ)
    (P : Matrix (Fin r) (Fin r) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin r → ℝ) :
    closedLoopField A B D P K z =
      A.mulVec z + (controlMatrix B D z).mulVec (stabilizingFeedback P K B D z) :=
  rfl

/-- The directional derivative of $V(z) = z^\top P z$ along the closed-loop dynamics:
$\dot{V}(z) = z^\top (A^\top P + P A) z - 2 (S(z)^\top P z)^\top K (S(z)^\top P z)$. -/
def lyapunovDeriv {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Fin m → Matrix (Fin r) (Fin r) ℝ) (D : Fin m → Fin r → ℝ)
    (P : Matrix (Fin r) (Fin r) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin r → ℝ) : ℝ :=
  dotProduct z ((Aᵀ * P + P * A).mulVec z) -
    2 * dotProduct ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z))
      (K.mulVec ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z)))

@[simp]
theorem lyapunovDeriv_apply {r m : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Fin m → Matrix (Fin r) (Fin r) ℝ) (D : Fin m → Fin r → ℝ)
    (P : Matrix (Fin r) (Fin r) ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin r → ℝ) :
    lyapunovDeriv A B D P K z =
      dotProduct z ((Aᵀ * P + P * A).mulVec z) -
        2 * dotProduct ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z))
          (K.mulVec ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z))) :=
  rfl

/-- Derivative of a quadratic form $t \mapsto z(t)^\top P z(t)$ along a differentiable curve
$z$ with derivative $v$ at $t$. -/
private theorem hasDerivAt_quadForm {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ)
    {z : ℝ → Fin r → ℝ} {v : Fin r → ℝ} {t : ℝ} (hz : HasDerivAt z v t) :
    HasDerivAt (fun s ↦ lyapunovFun P (z s))
      (dotProduct v (P.mulVec (z t)) + dotProduct (z t) (P.mulVec v)) t := by
  have hcoord : ∀ i : Fin r, HasDerivAt (fun s ↦ z s i) (v i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hz
  have hsum :
      HasDerivAt (fun s ↦ ∑ i : Fin r, z s i * ∑ j : Fin r, P i j * z s j)
        (∑ i : Fin r, (v i * (∑ j : Fin r, P i j * z t j) +
          z t i * (∑ j : Fin r, P i j * v j))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hinner :
        HasDerivAt (fun s ↦ ∑ j : Fin r, P i j * z s j) (∑ j : Fin r, P i j * v j) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (P i j)
    exact (hcoord i).mul hinner
  have hfun : (fun s ↦ ∑ i : Fin r, z s i * ∑ j : Fin r, P i j * z s j) =
      fun s ↦ lyapunovFun P (z s) := by
    funext s
    simp [lyapunovFun, dotProduct, Matrix.mulVec]
  have hval :
      (∑ i : Fin r, (v i * (∑ j : Fin r, P i j * z t j) +
          z t i * (∑ j : Fin r, P i j * v j))) =
        dotProduct v (P.mulVec (z t)) + dotProduct (z t) (P.mulVec v) := by
    rw [Finset.sum_add_distrib]
    simp [dotProduct, Matrix.mulVec]
  rw [hfun, hval] at hsum
  exact hsum

/-- **Exact Lyapunov derivative identity (Section V.B)**: Along any closed-loop trajectory
$\dot{z}(t) = A z(t) - S(z(t)) K S(z(t))^\top P z(t)$ with symmetric $P$, the time derivative
of $V(z(t)) = z(t)^\top P z(t)$ equals `lyapunovDeriv A B D P K (z t)`. -/
theorem hasDerivAt_lyapunovFun {r m : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    {B : Fin m → Matrix (Fin r) (Fin r) ℝ} {D : Fin m → Fin r → ℝ}
    {P : Matrix (Fin r) (Fin r) ℝ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsSymm) {z : ℝ → Fin r → ℝ} {t : ℝ}
    (hz : HasDerivAt z (closedLoopField A B D P K (z t)) t) :
    HasDerivAt (fun s ↦ lyapunovFun P (z s)) (lyapunovDeriv A B D P K (z t)) t := by
  have hd := hasDerivAt_quadForm P hz
  set zt := z t
  set S := controlMatrix B D zt
  set w := Sᵀ.mulVec (P.mulVec zt)
  have hsym : ∀ u : Fin r → ℝ, dotProduct zt (P.mulVec u) = dotProduct u (P.mulVec zt) := by
    intro u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  have hterm1 :
      dotProduct (A.mulVec zt) (P.mulVec zt) + dotProduct zt (P.mulVec (A.mulVec zt)) =
        dotProduct zt ((Aᵀ * P + P * A).mulVec zt) := by
    have h1 : dotProduct (A.mulVec zt) (P.mulVec zt) = dotProduct zt ((Aᵀ * P).mulVec zt) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm, Matrix.mulVec_mulVec]
    have h2 : dotProduct zt (P.mulVec (A.mulVec zt)) = dotProduct zt ((P * A).mulVec zt) := by
      rw [Matrix.mulVec_mulVec]
    rw [h1, h2, Matrix.add_mulVec, dotProduct_add]
  have hterm2 :
      dotProduct (S.mulVec (-(K.mulVec w))) (P.mulVec zt) = -dotProduct w (K.mulVec w) := by
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hval :
      dotProduct (closedLoopField A B D P K zt) (P.mulVec zt) +
        dotProduct zt (P.mulVec (closedLoopField A B D P K zt)) =
      lyapunovDeriv A B D P K zt := by
    simp only [closedLoopField, stabilizingFeedback, lyapunovDeriv, add_dotProduct,
      Matrix.mulVec_add, dotProduct_add]
    have hs1 : dotProduct zt (P.mulVec (S.mulVec (-(K.mulVec w)))) =
        dotProduct (S.mulVec (-(K.mulVec w))) (P.mulVec zt) := hsym _
    change dotProduct (A.mulVec zt) (P.mulVec zt) +
        dotProduct (S.mulVec (-(K.mulVec w))) (P.mulVec zt) +
        (dotProduct zt (P.mulVec (A.mulVec zt)) +
          dotProduct zt (P.mulVec (S.mulVec (-(K.mulVec w))))) =
      dotProduct zt ((Aᵀ * P + P * A).mulVec zt) - 2 * dotProduct w (K.mulVec w)
    rw [hs1, hterm2]
    linarith [hterm1]
  rwa [hval] at hd

/-- **Factored Lyapunov derivative formula (Section V.B)**: When $K = \sqrt{K}^\top \sqrt{K}$,
$\dot{V}(z) = z^\top (A^\top P + P A) z - 2 \|\sqrt{K} S(z)^\top P z\|_2^2$. -/
theorem lyapunovDeriv_eq_of_sqrt {r m : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    {B : Fin m → Matrix (Fin r) (Fin r) ℝ} {D : Fin m → Fin r → ℝ}
    {P : Matrix (Fin r) (Fin r) ℝ} {K Ksqrt : Matrix (Fin m) (Fin m) ℝ}
    (hK : K = Ksqrtᵀ * Ksqrt) (z : Fin r → ℝ) :
    lyapunovDeriv A B D P K z =
      dotProduct z ((Aᵀ * P + P * A).mulVec z) -
        2 * ‖WithLp.toLp 2
          (Ksqrt.mulVec ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z)))‖ ^ 2 := by
  set w := (controlMatrix B D z)ᵀ.mulVec (P.mulVec z)
  rw [lyapunovDeriv_apply, hK, sq_norm_toLp_two]
  congr 2
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

/-! ### Counterexamples to Appendix Lemma `lemma:stable` -/

/-- The augmented $(r+1) \times (r+1)$ block matrix
$\bar{P}_i = \begin{pmatrix} P B_i & \tfrac{1}{2} P D_i \\
\tfrac{1}{2} D_i^\top P^\top & 1 \end{pmatrix}$ used in Appendix Lemma `lemma:stable`. -/
noncomputable def augmentedBarMatrix {r : ℕ} (P B_i : Matrix (Fin r) (Fin r) ℝ)
    (D_i : Fin r → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun a b ↦
    Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun j' ↦ (1 / 2 : ℝ) * P.mulVec D_i j') b)
      (fun i' ↦ Fin.lastCases ((1 / 2 : ℝ) * P.mulVec D_i i') (fun j' ↦ (P * B_i) i' j') b)
      a

/-- The quadratic identity $\bar{z}^\top \bar{P}_i \bar{z} - 1 = z^\top P (B_i z + D_i)$
for $\bar{z} = (z, 1)$. -/
theorem dotProduct_augmentedBarMatrix_sub_one {r : ℕ} (P B_i : Matrix (Fin r) (Fin r) ℝ)
    (D_i z : Fin r → ℝ) :
    let zbar : Fin (r + 1) → ℝ := Fin.snoc z (1 : ℝ)
    dotProduct zbar ((augmentedBarMatrix P B_i D_i).mulVec zbar) - 1 =
      dotProduct z (P.mulVec (B_i.mulVec z + D_i)) := by
  intro zbar
  have hmul_cast : ∀ i' : Fin r,
      (augmentedBarMatrix P B_i D_i).mulVec zbar i'.castSucc =
        (P * B_i).mulVec z i' + (1 / 2 : ℝ) * P.mulVec D_i i' := by
    intro i'
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, augmentedBarMatrix, zbar,
      Fin.snoc_castSucc, Fin.snoc_last]
  have hmul_last :
      (augmentedBarMatrix P B_i D_i).mulVec zbar (Fin.last r) =
        (1 / 2 : ℝ) * dotProduct z (P.mulVec D_i) + 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [augmentedBarMatrix, zbar, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    congr 1
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ by ring
  have hdot :
      dotProduct zbar ((augmentedBarMatrix P B_i D_i).mulVec zbar) =
        dotProduct z ((P * B_i).mulVec z) + dotProduct z (P.mulVec D_i) + 1 := by
    simp only [dotProduct, Fin.sum_univ_castSucc, zbar, Fin.snoc_castSucc, Fin.snoc_last,
      one_mul, hmul_cast, hmul_last]
    have hsplit :
        ∑ i' : Fin r, z i' * ((P * B_i).mulVec z i' + (1 / 2 : ℝ) * P.mulVec D_i i') =
          (∑ i' : Fin r, z i' * (P * B_i).mulVec z i') +
            (1 / 2 : ℝ) * ∑ i' : Fin r, z i' * P.mulVec D_i i' := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' _ ↦ by ring
    rw [hsplit]
    ring
  rw [hdot, Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]
  ring

/-- Drift matrix $A = [1]$ of the 1D counterexample bilinear system. -/
def counterexA : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Control matrix $B_0 = [1/2]$ of the 1D counterexample bilinear system. -/
noncomputable def counterexB : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

/-- Control offset $D_0 = [0]$ of the 1D counterexample bilinear system. -/
def counterexD : Fin 1 → Fin 1 → ℝ :=
  fun _ _ ↦ (0 : ℝ)

/-- Lyapunov matrix $P = [1]$ of the 1D counterexample bilinear system. -/
def counterexP : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Helper: positive definiteness of a $1 \times 1$ real matrix with positive entry. -/
private theorem posDef_fin1 {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose]
  · intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      exact h0
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply]
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith

/-- Helper: operator norm of the $1 \times 1$ Euclidean linear map scaled by $c \ge 0$. -/
private theorem opNorm_toEuclideanLin_fin1 {c : ℝ} (hc : 0 ≤ c) :
    ‖(Matrix.of fun _ _ : Fin 1 ↦ c).toEuclideanLin.toContinuousLinearMap‖ = c := by
  set M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  set L := M.toEuclideanLin.toContinuousLinearMap
  have hLx : ∀ x : EuclideanSpace ℝ (Fin 1), ‖L x‖ = c * ‖x‖ := by
    intro x
    have hsq : ‖L x‖ ^ 2 = (c * ‖x‖) ^ 2 := by
      have h1 : ‖L x‖ ^ 2 = dotProduct (M.mulVec x.ofLp) (M.mulVec x.ofLp) := by
        simpa [L, M, Matrix.toLpLin_apply] using sq_norm_toLp_two (M.mulVec x.ofLp)
      have h2 : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
        simpa using sq_norm_toLp_two x.ofLp
      rw [h1, mul_pow, h2]
      simp [M, dotProduct, Matrix.mulVec]
      ring
    have hcx : 0 ≤ c * ‖x‖ := mul_nonneg hc (norm_nonneg x)
    nlinarith [norm_nonneg (L x)]
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound L hc fun x ↦ (hLx x).le
  · let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have he : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by
        rw [sq_norm_toLp_two]
        simp [dotProduct]
      nlinarith [norm_nonneg e]
    simpa [hLx e, he] using L.le_opNorm e

/-- **Counterexample to Appendix Lemma `lemma:stable`**:
For the 1D bilinear system $\dot{z} = z + \tfrac{1}{2} u z$ ($A = [1], B_0 = [1/2], D_0 = [0]$)
with $P = [1] \succ 0$:
1. $P \succ 0$;
2. $Q = A^\top P + P A = [2]$ is symmetric with minimum eigenvalue $2$;
3. $\bar{P}_0 = \mathrm{diag}(1/2, 1)$ is symmetric with maximum eigenvalue $1$;
4. $S(z)^\top P z \ne 0$ for all $z \ne 0$;
5. For every $\varepsilon > 0$, choosing $K = [2/\varepsilon^2]$ with
   $\sqrt{K} = [\sqrt{2}/\varepsilon]$ strictly satisfies the bound
   $\|\sqrt{K}\| > \sqrt{\lambda_{\min}(Q) / (2 m \lambda_{\max}(\bar{P}_0)^2 \varepsilon^2)}$,
   yet at $z = [\varepsilon]$ (with $\|z\|_2 = \varepsilon$), $\dot{V}(z) = \varepsilon^2 > 0$;
6. In fact, for every $1 \times 1$ positive definite $K \succ 0$, there exists $z \ne 0$ with
   $\dot{V}(z) > 0$, so no $K \succ 0$ stabilizes the origin. -/
theorem lemma_stable_counterexample :
    counterexP.PosDef ∧
      (∃ hQ : (counterexAᵀ * counterexP + counterexP * counterexA).IsHermitian,
        Finset.univ.inf' Finset.univ_nonempty hQ.eigenvalues = 2) ∧
      (∃ hPbar : (augmentedBarMatrix counterexP (counterexB 0) (counterexD 0)).IsHermitian,
        Finset.univ.sup' Finset.univ_nonempty hPbar.eigenvalues = 1) ∧
      (∀ z : Fin 1 → ℝ, z ≠ 0 →
        (controlMatrix counterexB counterexD z)ᵀ.mulVec (counterexP.mulVec z) ≠ 0) ∧
      (∀ ε : ℝ, 0 < ε →
        let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2 / ε ^ 2
        let Ksqrt : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Real.sqrt 2 / ε
        let z : Fin 1 → ℝ := fun _ ↦ ε
        K.PosDef ∧
          Ksqrtᵀ * Ksqrt = K ∧
          ‖Ksqrt.toEuclideanLin.toContinuousLinearMap‖ = Real.sqrt 2 / ε ∧
          Real.sqrt (2 / (2 * 1 * 1 ^ 2 * ε ^ 2)) <
            ‖Ksqrt.toEuclideanLin.toContinuousLinearMap‖ ∧
          ‖WithLp.toLp 2 z‖ = ε ∧
          lyapunovDeriv counterexA counterexB counterexD counterexP K z = ε ^ 2 ∧
          0 < lyapunovDeriv counterexA counterexB counterexD counterexP K z) ∧
      (∀ K : Matrix (Fin 1) (Fin 1) ℝ, K.PosDef →
        ∃ z : Fin 1 → ℝ, z ≠ 0 ∧
          0 < lyapunovDeriv counterexA counterexB counterexD counterexP K z) := by
  have hP_pos : counterexP.PosDef := posDef_fin1 one_pos
  have hQ_herm : (counterexAᵀ * counterexP + counterexP * counterexA).IsHermitian :=
    isHermitian_lyapunovMatrix counterexA counterexP (by
      ext i j; simp [counterexP])
  have hQ_min : Finset.univ.inf' Finset.univ_nonempty hQ_herm.eigenvalues = 2 := by
    have htr := hQ_herm.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one] at htr
    have hQ00 : (counterexAᵀ * counterexP + counterexP * counterexA) 0 0 = 2 := by
      simp [counterexA, counterexP, Matrix.mul_apply]
      norm_num
    have heig0 : hQ_herm.eigenvalues 0 = 2 := by
      rw [hQ00] at htr
      exact htr.symm
    simp [heig0]
  set Pbar := augmentedBarMatrix counterexP (counterexB 0) (counterexD 0)
  have hPbar_00 : Pbar 0 0 = 1 / 2 := by
    change augmentedBarMatrix counterexP (counterexB 0) (counterexD 0)
      (Fin.castSucc 0) (Fin.castSucc 0) = 1 / 2
    simp only [augmentedBarMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
    simp [counterexP, counterexB, Matrix.mul_apply]
  have hPbar_01 : Pbar 0 1 = 0 := by
    change augmentedBarMatrix counterexP (counterexB 0) (counterexD 0)
      (Fin.castSucc 0) (Fin.last 1) = 0
    simp only [augmentedBarMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    simp [counterexD, Matrix.mulVec, dotProduct]
  have hPbar_10 : Pbar 1 0 = 0 := by
    change augmentedBarMatrix counterexP (counterexB 0) (counterexD 0)
      (Fin.last 1) (Fin.castSucc 0) = 0
    simp only [augmentedBarMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    simp [counterexD, Matrix.mulVec, dotProduct]
  have hPbar_11 : Pbar 1 1 = 1 := by
    change augmentedBarMatrix counterexP (counterexB 0) (counterexD 0)
      (Fin.last 1) (Fin.last 1) = 1
    simp only [augmentedBarMatrix, Matrix.of_apply, Fin.lastCases_last]
  have hPbar_herm : Pbar.IsHermitian := by
    rw [isHermitian_iff_isSymm_real, Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hPbar_00, hPbar_01, hPbar_10, hPbar_11]
  have hPbar_max : Finset.univ.sup' Finset.univ_nonempty hPbar_herm.eigenvalues = 1 := by
    set l0 := hPbar_herm.eigenvalues 0
    set l1 := hPbar_herm.eigenvalues 1
    have htr_lhs : Pbar.trace = 3 / 2 := by
      rw [Matrix.trace, Fin.sum_univ_castSucc, Fin.sum_univ_one]
      change Pbar 0 0 + Pbar 1 1 = 3 / 2
      rw [hPbar_00, hPbar_11]
      norm_num
    have htr_rhs : ∑ i : Fin (1 + 1), hPbar_herm.eigenvalues i = l0 + l1 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
      rfl
    have hdet_lhs : Pbar.det = 1 / 2 := by
      rw [Matrix.det_fin_two]
      change Pbar 0 0 * Pbar 1 1 - Pbar 0 1 * Pbar 1 0 = 1 / 2
      rw [hPbar_00, hPbar_01, hPbar_10, hPbar_11]
      norm_num
    have hdet_rhs : ∏ i : Fin (1 + 1), hPbar_herm.eigenvalues i = l0 * l1 := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_one]
      rfl
    have hsum : l0 + l1 = 3 / 2 := by
      have htr := hPbar_herm.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
      rw [htr_lhs, htr_rhs] at htr
      exact htr.symm
    have hprod : l0 * l1 = 1 / 2 := by
      have hdet := hPbar_herm.det_eq_prod_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
      rw [hdet_lhs, hdet_rhs] at hdet
      exact hdet.symm
    have hfac : (l0 - 1 / 2) * (l0 - 1) = 0 := by
      linear_combination l0 * hsum - hprod
    have hpair : (l0 = 1 / 2 ∧ l1 = 1) ∨ (l0 = 1 ∧ l1 = 1 / 2) := by
      rcases mul_eq_zero.mp hfac with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    have hsup : Finset.univ.sup' Finset.univ_nonempty hPbar_herm.eigenvalues = max l0 l1 := by
      have huniv : (Finset.univ : Finset (Fin (1 + 1))) = {0, 1} := by
        ext i; fin_cases i <;> simp
      simp [huniv, l0, l1]
    rw [hsup]
    rcases hpair with ⟨hl0, hl1⟩ | ⟨hl0, hl1⟩ <;> rw [hl0, hl1] <;> norm_num
  have hnondeg : ∀ z : Fin 1 → ℝ, z ≠ 0 →
      (controlMatrix counterexB counterexD z)ᵀ.mulVec (counterexP.mulVec z) ≠ 0 := by
    intro z hz hzero
    have hz0 : z 0 ≠ 0 := by
      intro h0
      apply hz
      ext i; fin_cases i; exact h0
    have h0 := congrFun hzero 0
    simp only [Matrix.mulVec, dotProduct, controlMatrix, counterexB, counterexD, counterexP,
      Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply,
      add_zero, one_mul] at h0
    have : z 0 * z 0 = 0 := by linarith
    exact hz0 (mul_self_eq_zero.mp this)
  have hlyap_formula : ∀ (K : Matrix (Fin 1) (Fin 1) ℝ) (z : Fin 1 → ℝ),
      lyapunovDeriv counterexA counterexB counterexD counterexP K z =
        2 * (z 0) ^ 2 - (K 0 0 / 2) * (z 0) ^ 4 := by
    intro K z
    simp only [lyapunovDeriv, controlMatrix, counterexA, counterexB, counterexD, counterexP,
      dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one]
    ring
  refine ⟨hP_pos, ⟨hQ_herm, hQ_min⟩, ⟨hPbar_herm, hPbar_max⟩, hnondeg, ?_, ?_⟩
  · intro ε hε
    dsimp only
    set K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2 / ε ^ 2
    set Ksqrt : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Real.sqrt 2 / ε
    set z : Fin 1 → ℝ := fun _ ↦ ε
    have hK_pos : K.PosDef := posDef_fin1 (by positivity)
    have hK_eq : Ksqrtᵀ * Ksqrt = K := by
      ext i j
      simp only [K, Ksqrt, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_one]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        Real.sqrt 2 / ε * (Real.sqrt 2 / ε) = (Real.sqrt 2 * Real.sqrt 2) / ε ^ 2 := by ring
        _ = 2 / ε ^ 2 := by rw [hsq]
    have hnormK : ‖Ksqrt.toEuclideanLin.toContinuousLinearMap‖ = Real.sqrt 2 / ε :=
      opNorm_toEuclideanLin_fin1 (by positivity)
    have hbound : Real.sqrt (2 / (2 * 1 * 1 ^ 2 * ε ^ 2)) <
        ‖Ksqrt.toEuclideanLin.toContinuousLinearMap‖ := by
      rw [hnormK]
      have hsimp : (2 : ℝ) / (2 * 1 * 1 ^ 2 * ε ^ 2) = (1 / ε) ^ 2 := by
        field_simp
      rw [hsimp, Real.sqrt_sq (by positivity)]
      have hlt : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt zero_le_one]
        norm_num
      exact div_lt_div_of_pos_right hlt hε
    have hnormz : ‖WithLp.toLp 2 z‖ = ε := by
      have hsq : ‖WithLp.toLp 2 z‖ ^ 2 = ε ^ 2 := by
        rw [sq_norm_toLp_two]
        simp [z, dotProduct, sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 z)]
    have hderiv : lyapunovDeriv counterexA counterexB counterexD counterexP K z = ε ^ 2 := by
      rw [hlyap_formula]
      simp only [K, z, Matrix.of_apply]
      field_simp
      ring
    refine ⟨hK_pos, hK_eq, hnormK, hbound, hnormz, hderiv, ?_⟩
    rw [hderiv]
    positivity
  · intro K hK
    have hk_pos : 0 < K 0 0 := by
      have h1 := hK.dotProduct_mulVec_pos (x := fun _ : Fin 1 ↦ (1 : ℝ)) (by
        intro h
        have := congrFun h 0
        norm_num at this)
      simpa [dotProduct, Matrix.mulVec] using h1
    set x : ℝ := min (1 / (2 * Real.sqrt (K 0 0))) 1
    have hx_pos : 0 < x := lt_min (by positivity) one_pos
    have hx_le : x ≤ 1 / (2 * Real.sqrt (K 0 0)) := min_le_left _ _
    have hx_sq : x ^ 2 ≤ 1 / (4 * K 0 0) := by
      have h1 : x ^ 2 ≤ (1 / (2 * Real.sqrt (K 0 0))) ^ 2 := by
        nlinarith
      have h2 : (1 / (2 * Real.sqrt (K 0 0))) ^ 2 = 1 / (4 * K 0 0) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]
        ring
      linarith
    refine ⟨fun _ ↦ x, ?_, ?_⟩
    · intro h
      have h0 : x = 0 := congrFun h 0
      linarith
    · rw [hlyap_formula]
      have hkx : (K 0 0 / 2) * x ^ 2 ≤ 1 / 8 := by
        have hmul := mul_le_mul_of_nonneg_left hx_sq (show 0 ≤ K 0 0 / 2 by positivity)
        have hcalc : K 0 0 / 2 * (1 / (4 * K 0 0)) = 1 / 8 := by
          field_simp
          ring
        linarith
      have hfact : 2 * x ^ 2 - (K 0 0 / 2) * x ^ 4 = x ^ 2 * (2 - (K 0 0 / 2) * x ^ 2) := by
        ring
      rw [hfact]
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      nlinarith

/-- **Counterexample to the intermediate rational inequality of Appendix Lemma `lemma:stable`**:
For $\bar{P} = \mathrm{diag}(-1, 1)$, $z = [1]$, and $\bar{z} = [1, 1]$,
$(\bar{z}^\top \bar{P} \bar{z} - 1)^2 / (z^\top z) = 1 > 0 =
(\bar{z}^\top \bar{P} \bar{z})^2 / (\bar{z}^\top \bar{z})$. -/
theorem lemma_stable_intermediate_inequality_counterexample :
    let Pbar : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0
    let zbar : Fin 2 → ℝ := ![1, 1]
    let z : Fin 1 → ℝ := ![1]
    (dotProduct zbar (Pbar.mulVec zbar) - 1) ^ 2 / dotProduct z z = 1 ∧
      (dotProduct zbar (Pbar.mulVec zbar)) ^ 2 / dotProduct zbar zbar = 0 ∧
      (dotProduct zbar (Pbar.mulVec zbar)) ^ 2 / dotProduct zbar zbar <
        (dotProduct zbar (Pbar.mulVec zbar) - 1) ^ 2 / dotProduct z z := by
  dsimp only
  have h1 : dotProduct (![1, 1] : Fin 2 → ℝ)
      ((Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0).mulVec ![1, 1]) = 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have h2 : dotProduct (![1] : Fin 1 → ℝ) ![1] = 1 := by
    simp [dotProduct]
  have h3 : dotProduct (![1, 1] : Fin 2 → ℝ) ![1, 1] = 2 := by
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  rw [h1, h2, h3]
  norm_num

/-! ### Sharp Repaired Stabilization Theorems -/

/-- **Theorem A (Part 1, negative definite $Q$)**: If $Q = A^\top P + P A \prec 0$
(i.e. $-Q \succ 0$) and $K \succeq 0$, then $\dot{V}(z) < 0$ for every $z \ne 0$. -/
theorem lyapunovDeriv_neg_of_Q_negDef {r m : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    {B : Fin m → Matrix (Fin r) (Fin r) ℝ} {D : Fin m → Fin r → ℝ}
    {P : Matrix (Fin r) (Fin r) ℝ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hQ : (-(Aᵀ * P + P * A)).PosDef) (hK : K.PosSemidef)
    {z : Fin r → ℝ} (hz : z ≠ 0) :
    lyapunovDeriv A B D P K z < 0 := by
  have h1 : 0 < dotProduct z ((-(Aᵀ * P + P * A)).mulVec z) := by
    simpa using hQ.dotProduct_mulVec_pos hz
  have hQ_neg : dotProduct z ((Aᵀ * P + P * A).mulVec z) < 0 := by
    rw [Matrix.neg_mulVec, dotProduct_neg] at h1
    linarith
  have h2 : 0 ≤ dotProduct ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z))
      (K.mulVec ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z))) := by
    simpa using hK.dotProduct_mulVec_nonneg ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z))
  rw [lyapunovDeriv_apply]
  linarith

/-- **Theorem A (Part 2, explicit exponential decay rate)**: For $r > 0$, if $P \succ 0$,
$-(A^\top P + P A) \succ 0$, and $K \succeq 0$, then along any closed-loop trajectory on
$[0, \infty)$, $V(z(t)) \le V(z(0)) e^{-\alpha t}$ with
$\alpha = \lambda_{\min}(-Q) / \lambda_{\max}(P) > 0$. -/
theorem exp_decay_of_Q_negDef_rate {r m : ℕ} (hr : 0 < r) {A : Matrix (Fin r) (Fin r) ℝ}
    {B : Fin m → Matrix (Fin r) (Fin r) ℝ} {D : Fin m → Fin r → ℝ}
    {P : Matrix (Fin r) (Fin r) ℝ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosDef) (hQ : (-(Aᵀ * P + P * A)).PosDef) (hK : K.PosSemidef)
    {z : ℝ → Fin r → ℝ}
    (hz : ∀ t ≥ 0, HasDerivAt z (closedLoopField A B D P K (z t)) t) :
    let hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
    let α : ℝ :=
      Finset.univ.inf' hne hQ.isHermitian.eigenvalues /
        Finset.univ.sup' hne hP.isHermitian.eigenvalues
    0 < α ∧ ∀ t ≥ 0, lyapunovFun P (z t) ≤ lyapunovFun P (z 0) * Real.exp (-α * t) := by
  set hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  set lminQ : ℝ := Finset.univ.inf' hne hQ.isHermitian.eigenvalues
  set lmaxP : ℝ := Finset.univ.sup' hne hP.isHermitian.eigenvalues
  set α : ℝ := lminQ / lmaxP
  have hlminQ_pos : 0 < lminQ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hQ.eigenvalues_pos i
  have hlmaxP_pos : 0 < lmaxP := by
    have h0 : 0 < hP.isHermitian.eigenvalues ⟨0, hr⟩ := hP.eigenvalues_pos ⟨0, hr⟩
    exact lt_of_lt_of_le h0 (Finset.le_sup' hP.isHermitian.eigenvalues (Finset.mem_univ _))
  have hα_pos : 0 < α := div_pos hlminQ_pos hlmaxP_pos
  have hP_symm : P.IsSymm := (isHermitian_iff_isSymm_real P).mp hP.isHermitian
  set g : ℝ → ℝ := fun s ↦ Real.exp (α * s) * lyapunovFun P (z s)
  have hg_deriv : ∀ s ≥ 0,
      HasDerivAt g (Real.exp (α * s) *
        (α * lyapunovFun P (z s) + lyapunovDeriv A B D P K (z s))) s := by
    intro s hs
    have hexp : HasDerivAt (fun τ ↦ Real.exp (α * τ)) (Real.exp (α * s) * α) s := by
      have hlin : HasDerivAt (fun τ ↦ α * τ) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      simpa [mul_comm] using hlin.exp
    have hV : HasDerivAt (fun τ ↦ lyapunovFun P (z τ)) (lyapunovDeriv A B D P K (z s)) s :=
      hasDerivAt_lyapunovFun hP_symm (hz s hs)
    have hmul := hexp.mul hV
    have hval : Real.exp (α * s) * α * lyapunovFun P (z s) +
        Real.exp (α * s) * lyapunovDeriv A B D P K (z s) =
      Real.exp (α * s) * (α * lyapunovFun P (z s) + lyapunovDeriv A B D P K (z s)) := by
      ring
    rwa [hval] at hmul
  have hg_nonpos : ∀ s ≥ 0,
      α * lyapunovFun P (z s) + lyapunovDeriv A B D P K (z s) ≤ 0 := by
    intro s _
    have hV_le : lyapunovFun P (z s) ≤ lmaxP * dotProduct (z s) (z s) :=
      rayleigh_le_maxEigenvalue hr hP.isHermitian (z s)
    have hQ_ge : lminQ * dotProduct (z s) (z s) ≤
        dotProduct (z s) ((-(Aᵀ * P + P * A)).mulVec (z s)) :=
      rayleigh_ge_minEigenvalue hr hQ.isHermitian (z s)
    rw [Matrix.neg_mulVec, dotProduct_neg] at hQ_ge
    have hK_nonneg : 0 ≤ dotProduct ((controlMatrix B D (z s))ᵀ.mulVec (P.mulVec (z s)))
        (K.mulVec ((controlMatrix B D (z s))ᵀ.mulVec (P.mulVec (z s)))) := by
      simpa using hK.dotProduct_mulVec_nonneg ((controlMatrix B D (z s))ᵀ.mulVec (P.mulVec (z s)))
    have hαV : α * lyapunovFun P (z s) ≤ lminQ * dotProduct (z s) (z s) := by
      have hmul := mul_le_mul_of_nonneg_left hV_le hα_pos.le
      have hcancel : α * (lmaxP * dotProduct (z s) (z s)) =
          lminQ * dotProduct (z s) (z s) := by
        dsimp only [α]
        field_simp [hlmaxP_pos.ne']
      linarith
    rw [lyapunovDeriv_apply]
    linarith
  have hg_anti : AntitoneOn g (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · intro s hs
      exact (hg_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : s ≥ 0 := interior_subset hs
      rw [(hg_deriv s hs0).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hg_nonpos s hs0)
  refine ⟨hα_pos, fun t ht ↦ ?_⟩
  have hgt : g t ≤ g 0 := hg_anti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hgt
  have hexp_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hgt hexp_pos.le
  have hcancel : Real.exp (α * t) * lyapunovFun P (z t) * Real.exp (-α * t) =
      lyapunovFun P (z t) := by
    calc
      Real.exp (α * t) * lyapunovFun P (z t) * Real.exp (-α * t)
          = (Real.exp (α * t) * Real.exp (-(α * t))) * lyapunovFun P (z t) := by ring_nf
      _ = Real.exp (α * t + -(α * t)) * lyapunovFun P (z t) := by rw [← Real.exp_add]
      _ = lyapunovFun P (z t) := by simp
  linarith

/-- **Theorem A (exponential stabilization for any dimension $r$)**: If $P \succ 0$,
$-(A^\top P + P A) \succ 0$, and $K \succeq 0$, then there exists $\alpha > 0$ such that
every closed-loop trajectory on $[0, \infty)$ satisfies
$V(z(t)) \le V(z(0)) e^{-\alpha t}$ for all $t \ge 0$. -/
theorem exp_decay_of_Q_negDef {r m : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    {B : Fin m → Matrix (Fin r) (Fin r) ℝ} {D : Fin m → Fin r → ℝ}
    {P : Matrix (Fin r) (Fin r) ℝ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosDef) (hQ : (-(Aᵀ * P + P * A)).PosDef) (hK : K.PosSemidef) :
    ∃ α > 0, ∀ (z : ℝ → Fin r → ℝ),
      (∀ t ≥ 0, HasDerivAt z (closedLoopField A B D P K (z t)) t) →
      ∀ t ≥ 0, lyapunovFun P (z t) ≤ lyapunovFun P (z 0) * Real.exp (-α * t) := by
  by_cases hr : 0 < r
  · set hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
    let α : ℝ :=
      Finset.univ.inf' hne hQ.isHermitian.eigenvalues /
        Finset.univ.sup' hne hP.isHermitian.eigenvalues
    refine ⟨α, ?_, fun z hz ↦ (exp_decay_of_Q_negDef_rate hr hP hQ hK hz).2⟩
    have hlminQ_pos : 0 < Finset.univ.inf' hne hQ.isHermitian.eigenvalues := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hQ.eigenvalues_pos i
    have hlmaxP_pos : 0 < Finset.univ.sup' hne hP.isHermitian.eigenvalues :=
      lt_of_lt_of_le (hP.eigenvalues_pos ⟨0, hr⟩)
        (Finset.le_sup' hP.isHermitian.eigenvalues (Finset.mem_univ _))
    exact div_pos hlminQ_pos hlmaxP_pos
  · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
    subst hr0
    refine ⟨1, one_pos, fun z _ t _ ↦ ?_⟩
    simp [lyapunovFun, dotProduct]

/-- **Theorem B (sharp repaired stabilization criterion)**:
Suppose $r > 0$, $m > 0$, $P$ is symmetric, $K \succeq 0$ (hence Hermitian with
$\lambda_{\min}(K) \ge 0$), and $Q = A^\top P + P A$. If on a subset $E \subseteq \mathbb{R}^r$
the control vector satisfies a uniform Euclidean lower bound
$\|S(z)^\top P z\|_2 \ge c \|z\|_2$ with $c > 0$, and the gain matrix satisfies
$\lambda_{\min}(K) > \lambda_{\max}(Q) / (2 c^2)$, then $\dot{V}(z) < 0$ for every
$z \in E \setminus \{0\}$. -/
theorem lyapunovDeriv_neg_of_lowerBound {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {A : Matrix (Fin r) (Fin r) ℝ} {B : Fin m → Matrix (Fin r) (Fin r) ℝ}
    {D : Fin m → Fin r → ℝ} {P : Matrix (Fin r) (Fin r) ℝ}
    {K : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsSymm) (hK : K.PosSemidef)
    {E : Set (Fin r → ℝ)} {c : ℝ} (hc : 0 < c)
    (hlower : ∀ z ∈ E,
      c * ‖WithLp.toLp 2 z‖ ≤
        ‖WithLp.toLp 2 ((controlMatrix B D z)ᵀ.mulVec (P.mulVec z))‖)
    (hgain :
      let hQ := isHermitian_lyapunovMatrix A P hP
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) hQ.eigenvalues / (2 * c ^ 2) <
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) hK.isHermitian.eigenvalues) :
    ∀ z ∈ E, z ≠ 0 → lyapunovDeriv A B D P K z < 0 := by
  set hQ := isHermitian_lyapunovMatrix A P hP
  set lmaxQ : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) hQ.eigenvalues
  set lminK : ℝ :=
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) hK.isHermitian.eigenvalues
  have hlminK_nonneg : 0 ≤ lminK := by
    rw [Finset.le_inf'_iff]
    intro i _
    exact hK.eigenvalues_nonneg i
  have hgap : lmaxQ < 2 * c ^ 2 * lminK := by
    have h2c : 0 < 2 * c ^ 2 := by positivity
    have hlt := (div_lt_iff₀ h2c).mp hgain
    linarith
  intro z hzE hz0
  set w := (controlMatrix B D z)ᵀ.mulVec (P.mulVec z)
  have hzz_pos : 0 < dotProduct z z := by
    have hne : WithLp.toLp 2 z ≠ 0 := by
      intro h
      exact hz0 (congrArg WithLp.ofLp h)
    rw [← sq_norm_toLp_two]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hQ_le : dotProduct z ((Aᵀ * P + P * A).mulVec z) ≤ lmaxQ * dotProduct z z :=
    rayleigh_le_maxEigenvalue hr hQ z
  have hK_ge : lminK * dotProduct w w ≤ dotProduct w (K.mulVec w) :=
    rayleigh_ge_minEigenvalue hm hK.isHermitian w
  have hw_ge : c ^ 2 * dotProduct z z ≤ dotProduct w w := by
    have hlow := hlower z hzE
    have hsq : (c * ‖WithLp.toLp 2 z‖) ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) hlow 2
    rw [mul_pow, sq_norm_toLp_two, sq_norm_toLp_two] at hsq
    exact hsq
  have hKw : lminK * (c ^ 2 * dotProduct z z) ≤ dotProduct w (K.mulVec w) :=
    le_trans (mul_le_mul_of_nonneg_left hw_ge hlminK_nonneg) hK_ge
  have hstrict : lmaxQ * dotProduct z z < (2 * c ^ 2 * lminK) * dotProduct z z :=
    mul_lt_mul_of_pos_right hgap hzz_pos
  rw [lyapunovDeriv_apply]
  linarith

end Papers.arxiv_2512_17036
