module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avneet Kaur, Ruikun Zhou, Jun Liu, Kirsten
   Morris, "Stability of Jordan Recurrent Neural Network Estimator", arXiv:2502.04551,
   https://arxiv.org/abs/2502.04551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04551.CascadeStability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.Star.Real

/-!
# Linear JRN Estimator Error Dynamics and Quadratic ISS-Lyapunov Stability

This module formalizes the linear discrete-time JRN state estimator error analysis from Section 3
("Linear Systems", Eqs. (12)–(16)) and the mass-spring-damper Lyapunov matrix verification from
Section 5 of Kaur, Zhou, Liu, and Morris (`arXiv:2502.04551`):

1. **Linear error dynamics (Eqs. (12)–(14))**: `linearErrStateMat` ($\mathcal{A} = W_{xa} W_{ax}$),
   `linearErrInputMat` ($\mathcal{B} = A - W_{xa} W_{ay} H A - W_{xa} W_{ax}$), and
   `linear_jrnErrorMap_eq` proving $e^{(t+1)} = \mathcal{A} e^{(t)} + \mathcal{B} x^{(t)}$ for
   linear systems with identity activation.
2. **Rayleigh eigenvalue bounds & quadratic ISS-Lyapunov inequality (Eqs. (15)–(16))**:
   `quadLyapunov` ($V(e) = e^\top P e$), `symmMinEig`, `symmMaxEig`, `quadLyapunov_bounds`, and
   `linear_quadLyapunov_iss_step` proving the ISS dissipation inequality when
   $\mathcal{A}^\top P \mathcal{A} - P + Q = 0$.
3. **Schur stability to ISS and cascade GAS**: `linear_jrn_isISSLyapunov`,
   `linear_jrn_isDiscreteISS`, and `linear_jrn_cascade_isOriginGAS` using `Matrix.steinSeries`
   from `PaperLib.Optimization.Control.DiscreteLyapunov.Stein`.
4. **Mass-spring-damper Lyapunov matrix witness (Section 5)**: `massSpringDamperP` and
   `massSpringDamperP_posDef`.

## Main declarations

- `linearErrStateMat`, `linearErrInputMat`, `linear_jrnErrorMap_eq`.
- `quadLyapunov`, `symmMinEig`, `symmMaxEig`, `symmMinEig_pos_of_posDef`, `quadLyapunov_bounds`,
  `toEuclideanCLM`, `linear_quadLyapunov_iss_step`.
- `linear_jrn_isISSLyapunov`, `linear_jrn_isDiscreteISS`, `linear_jrn_cascade_isOriginGAS`.
- `massSpringDamperP`, `massSpringDamperP_posDef`.

## Source correspondence

In `root.tex` (`arXiv:2502.04551`):
- Section 3, "Linear Systems" (lines 211–241):
  - Eqs. (12)–(14): `linearErrStateMat`, `linearErrInputMat`, `linear_jrnErrorMap_eq`.
  - Eqs. (15)–(16) and line 240: `quadLyapunov`, `quadLyapunov_bounds`,
    `linear_quadLyapunov_iss_step`, `linear_jrn_isISSLyapunov`, `linear_jrn_isDiscreteISS`,
    `linear_jrn_cascade_isOriginGAS`.
- Section 5, Mass-Spring-Damper example (lines 446–450): `massSpringDamperP`,
  `massSpringDamperP_posDef`.

## Formalization Notes

1. In Eq. (16) (line 238), the discrete Lyapunov equation is printed as
   $\mathcal{A}^T P \mathcal{A} - \mathcal{A} + Q = 0$ instead of
   $\mathcal{A}^T P \mathcal{A} - P + Q = 0$ (`Matrix.steinLinearMap 𝒜 P = Q`).
2. In line 240, the input gain is printed with a squared norm $|\mathcal{B}^T P \mathcal{B}|^2$
   instead of $\|\mathcal{B}^T P \mathcal{B}\|$ (`‖toEuclideanCLM (ℬᵀ * P * ℬ)‖`). Both are
   repaired in `linear_quadLyapunov_iss_step` and disproved by counterexamples in
   `NonlinearNeuralLyapunov.lean`.
-/

@[expose] public section

open Filter Dynamics Matrix
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2502_04551

/-! ### 1. Linear error system matrices and algebraic reduction (Eqs. (12)–(14)) -/

section LinearErrorSystem

variable {n m p : ℕ}

/-- Closed-loop error state matrix $\mathcal{A} = W_{xa} W_{ax}$ for a linear JRN estimator. -/
def linearErrStateMat (W_ax : Matrix (Fin p) (Fin n) ℝ) (W_xa : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  W_xa * W_ax

/-- Definitional characterization of `linearErrStateMat`. -/
theorem linearErrStateMat_def (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ) :
    linearErrStateMat W_ax W_xa = W_xa * W_ax := rfl

/-- Closed-loop error input matrix $\mathcal{B} = A - W_{xa} W_{ay} H A - W_{xa} W_{ax}$ for a
linear JRN estimator. -/
def linearErrInputMat (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A - W_xa * W_ay * H * A - W_xa * W_ax

/-- Definitional characterization of `linearErrInputMat`. -/
theorem linearErrInputMat_def (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ) :
    linearErrInputMat A H W_ay W_ax W_xa = A - W_xa * W_ay * H * A - W_xa * W_ax := rfl

/-- Exact algebraic reduction of the nonlinear error map `jrnErrorMap` to
$g(e, x) = \mathcal{A} e + \mathcal{B} x$ when $f(x) = A x$, $h(x) = H x$, and
$\sigma = \mathrm{id}$ (Eqs. (12)–(14)). -/
theorem linear_jrnErrorMap_eq (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (e x : EuclideanSpace ℝ (Fin n)) :
    jrnErrorMap (fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))
      (fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)) W_ay W_ax W_xa id e x =
    WithLp.toLp 2
      (linearErrStateMat W_ax W_xa *ᵥ e.ofLp + linearErrInputMat A H W_ay W_ax W_xa *ᵥ x.ofLp) := by
  ext i
  rw [jrnErrorMap_def]
  simp only [id_eq, linearErrStateMat, linearErrInputMat, WithLp.ofLp_sub]
  have h1 : W_xa *ᵥ (W_ay *ᵥ (H *ᵥ (A *ᵥ x.ofLp)) + W_ax *ᵥ x.ofLp - W_ax *ᵥ e.ofLp) =
      (W_xa * W_ay * H * A) *ᵥ x.ofLp + (W_xa * W_ax) *ᵥ x.ofLp - (W_xa * W_ax) *ᵥ e.ofLp := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h2 : (A - W_xa * W_ay * H * A - W_xa * W_ax) *ᵥ x.ofLp =
      A *ᵥ x.ofLp - (W_xa * W_ay * H * A) *ᵥ x.ofLp - (W_xa * W_ax) *ᵥ x.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec]
  rw [h1, h2]
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end LinearErrorSystem

/-! ### 2. Quadratic Lyapunov functions and Rayleigh eigenvalue bounds -/

section QuadraticLyapunov

variable {n : ℕ}

/-- Quadratic Lyapunov candidate $V(e) = e^\top P e$ on `EuclideanSpace ℝ (Fin n)`. -/
def quadLyapunov (P : Matrix (Fin n) (Fin n) ℝ) (e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  e.ofLp ⬝ᵥ (P *ᵥ e.ofLp)

/-- Definitional characterization of `quadLyapunov`. -/
theorem quadLyapunov_def (P : Matrix (Fin n) (Fin n) ℝ) :
    quadLyapunov P = fun e ↦ e.ofLp ⬝ᵥ (P *ᵥ e.ofLp) := rfl

@[simp]
lemma quadLyapunov_zero (P : Matrix (Fin n) (Fin n) ℝ) : quadLyapunov P 0 = 0 := by
  simp [quadLyapunov]

/-- Bounded linear operator on `EuclideanSpace ℝ (Fin n)` induced by
`M : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def toEuclideanCLM (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
      (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap))

@[simp]
lemma toEuclideanCLM_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLM M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl

/-- `quadLyapunov P` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_quadLyapunov (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadLyapunov P) := by
  have heq : quadLyapunov P = fun e ↦ inner ℝ e (toEuclideanCLM P e) := by
    funext e
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [heq]
  exact Continuous.inner continuous_id (toEuclideanCLM P).continuous

/-- Minimum eigenvalue $\lambda_{\min}(P)$ of a real symmetric matrix $P \in M_n(\mathbb{R})$ for
$n \ge 1$. -/
noncomputable def symmMinEig {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) [NeZero n] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues

/-- Definitional characterization of `symmMinEig`. -/
theorem symmMinEig_def {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) [NeZero n] :
    symmMinEig hP =
      Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues :=
  rfl

/-- Maximum eigenvalue $\lambda_{\max}(P)$ of a real symmetric matrix $P \in M_n(\mathbb{R})$ for
$n \ge 1$. -/
noncomputable def symmMaxEig {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) [NeZero n] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues

/-- Definitional characterization of `symmMaxEig`. -/
theorem symmMaxEig_def {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) [NeZero n] :
    symmMaxEig hP =
      Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues :=
  rfl

/-- For a symmetric positive definite matrix $P \succ 0$, $\lambda_{\min}(P) > 0$. -/
theorem symmMinEig_pos_of_posDef {P : Matrix (Fin n) (Fin n) ℝ} (hPos : P.PosDef) [NeZero n] :
    0 < symmMinEig (Matrix.isHermitian_iff_isSymm.mp hPos.1) := by
  rw [symmMinEig, Finset.lt_inf'_iff]
  intro i _
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isHermitian_iff_isSymm.mp hPos.1)
  rw [hHerm.eigenvalues_eq i, RCLike.re_to_real]
  have hne : (⇑(hHerm.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
    intro h0
    have hnorm := hHerm.eigenvectorBasis.orthonormal.1 i
    have hb0 : hHerm.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun h0 j
    rw [hb0, norm_zero] at hnorm
    norm_num at hnorm
  simpa using hPos.dotProduct_mulVec_pos hne

/-- For any symmetric matrix $P$ ($n \ge 1$), $\lambda_{\min}(P) \le \lambda_{\max}(P)$. -/
theorem symmMinEig_le_symmMaxEig {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) [NeZero n] :
    symmMinEig hP ≤ symmMaxEig hP := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.le_sup' _ (Finset.mem_univ i))

private lemma quadLyapunov_eq_sum_eigenvalues {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (e : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P e =
      ∑ i : Fin n,
        (Matrix.isHermitian_iff_isSymm.mpr hP).eigenvalues i *
          ((Matrix.isHermitian_iff_isSymm.mpr hP).eigenvectorBasis.repr e i) ^ 2 := by
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hP
  let b := hHerm.eigenvectorBasis
  let c : Fin n → ℝ := fun i ↦ b.repr e i
  have he : e = ∑ i, c i • b i := (b.sum_repr e).symm
  have hPe : WithLp.toLp 2 (P *ᵥ e.ofLp) = ∑ i, (c i * hHerm.eigenvalues i) • b i := by
    have h1 : e.ofLp = ∑ i, c i • (b i).ofLp := by
      simpa using congrArg WithLp.ofLp he
    rw [h1, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    have h2 : ∀ i : Fin n,
        WithLp.toLp 2 (c i • (P *ᵥ (b i).ofLp)) = (c i * hHerm.eigenvalues i) • b i := fun i ↦ by
      have heig : P *ᵥ (b i).ofLp = hHerm.eigenvalues i • (b i).ofLp :=
        hHerm.mulVec_eigenvectorBasis i
      rw [heig, smul_smul]
      rfl
    have hsum_ofLp : (WithLp.toLp 2 (∑ i, c i • (P *ᵥ (b i).ofLp))) =
        ∑ i, WithLp.toLp 2 (c i • (P *ᵥ (b i).ofLp)) := by
      ext j
      simp
    rw [hsum_ofLp]
    exact Finset.sum_congr rfl fun i _ ↦ h2 i
  have hinner : quadLyapunov P e = inner ℝ e (WithLp.toLp 2 (P *ᵥ e.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner, hPe]
  conv_lhs => rw [he]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm]
    ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Rayleigh quotient eigenvalue bounds**: for any real symmetric matrix $P \in M_n(\mathbb{R})$
($n \ge 1$) and $e \in \mathbb{R}^n$,
$\lambda_{\min}(P) \|e\|^2 \le e^\top P e \le \lambda_{\max}(P) \|e\|^2$. -/
theorem quadLyapunov_bounds {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) [NeZero n]
    (e : EuclideanSpace ℝ (Fin n)) :
    symmMinEig hP * ‖e‖ ^ 2 ≤ quadLyapunov P e ∧
      quadLyapunov P e ≤ symmMaxEig hP * ‖e‖ ^ 2 := by
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hP
  let b := hHerm.eigenvectorBasis
  have hnorm_sq : ‖e‖ ^ 2 = ∑ i : Fin n, (b.repr e i) ^ 2 := by
    rw [← b.repr.norm_map e, EuclideanSpace.real_norm_sq_eq]
  rw [quadLyapunov_eq_sum_eigenvalues hP e, hnorm_sq, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)

private lemma abs_dotProduct_mulVec_le (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    |u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ ‖toEuclideanCLM M‖ * ‖u‖ * ‖v‖ := by
  have hinner : u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = inner ℝ u (toEuclideanCLM M v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner]
  calc |inner ℝ u (toEuclideanCLM M v)|
      ≤ ‖u‖ * ‖toEuclideanCLM M v‖ := abs_real_inner_le_norm u (toEuclideanCLM M v)
    _ ≤ ‖u‖ * (‖toEuclideanCLM M‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg u)
    _ = ‖toEuclideanCLM M‖ * ‖u‖ * ‖v‖ := by ring

private lemma quadLyapunov_linear_diff {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (𝒜 ℬ : Matrix (Fin n) (Fin n) ℝ) (e x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P (WithLp.toLp 2 (𝒜 *ᵥ e.ofLp + ℬ *ᵥ x.ofLp)) - quadLyapunov P e =
      -(e.ofLp ⬝ᵥ (steinLinearMap 𝒜 P *ᵥ e.ofLp)) +
        2 * (e.ofLp ⬝ᵥ ((𝒜ᵀ * P * ℬ) *ᵥ x.ofLp)) +
        x.ofLp ⬝ᵥ ((ℬᵀ * P * ℬ) *ᵥ x.ofLp) := by
  simp only [quadLyapunov]
  have hexpand : (𝒜 *ᵥ e.ofLp + ℬ *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ (𝒜 *ᵥ e.ofLp + ℬ *ᵥ x.ofLp)) =
      (𝒜 *ᵥ e.ofLp) ⬝ᵥ (P *ᵥ (𝒜 *ᵥ e.ofLp)) +
        (𝒜 *ᵥ e.ofLp) ⬝ᵥ (P *ᵥ (ℬ *ᵥ x.ofLp)) +
        (ℬ *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ (𝒜 *ᵥ e.ofLp)) +
        (ℬ *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ (ℬ *ᵥ x.ofLp)) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  have hstein := dotProduct_steinLinearMap_mulVec 𝒜 P e.ofLp
  have hcross1 : (𝒜 *ᵥ e.ofLp) ⬝ᵥ (P *ᵥ (ℬ *ᵥ x.ofLp)) =
      e.ofLp ⬝ᵥ ((𝒜ᵀ * P * ℬ) *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_mulVec]
  have hcross2 : (ℬ *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ (𝒜 *ᵥ e.ofLp)) =
      e.ofLp ⬝ᵥ ((𝒜ᵀ * P * ℬ) *ᵥ x.ofLp) := by
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hP.eq, hcross1]
  have hquadx : (ℬ *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ (ℬ *ᵥ x.ofLp)) =
      x.ofLp ⬝ᵥ ((ℬᵀ * P * ℬ) *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_mulVec]
  linarith

/-- **Quadratic ISS-Lyapunov dissipation inequality (Section 3, Eq. (10) & repaired line 240)**:
if $P, Q \in M_n(\mathbb{R})$ ($n \ge 1$) are symmetric positive definite solving the discrete
Lyapunov equation $\mathcal{A}^\top P \mathcal{A} - P + Q = 0$ (`steinLinearMap 𝒜 P = Q`), then
$V(\mathcal{A} e + \mathcal{B} x) - V(e) \le
-\frac{1}{2}\lambda_{\min}(Q)\|e\|^2 +
\left(\frac{2\|\mathcal{A}^\top P \mathcal{B}\|^2}{\lambda_{\min}(Q)} +
\|\mathcal{B}^\top P \mathcal{B}\|\right)\|x\|^2$. -/
theorem linear_quadLyapunov_iss_step {𝒜 ℬ P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) [NeZero n]
    (hStein : steinLinearMap 𝒜 P = Q)
    (e x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P (WithLp.toLp 2 (𝒜 *ᵥ e.ofLp + ℬ *ᵥ x.ofLp)) - quadLyapunov P e ≤
      -(symmMinEig (Matrix.isHermitian_iff_isSymm.mp hQ.1) / 2) * ‖e‖ ^ 2 +
        (2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 /
          symmMinEig (Matrix.isHermitian_iff_isSymm.mp hQ.1) +
          ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖) * ‖x‖ ^ 2 := by
  let μ : ℝ := symmMinEig (Matrix.isHermitian_iff_isSymm.mp hQ.1)
  have hμ_pos : 0 < μ := symmMinEig_pos_of_posDef hQ
  have hdiff := quadLyapunov_linear_diff (Matrix.isHermitian_iff_isSymm.mp hP.1) 𝒜 ℬ e x
  rw [hStein] at hdiff
  have hQ_lb : μ * ‖e‖ ^ 2 ≤ e.ofLp ⬝ᵥ (Q *ᵥ e.ofLp) :=
    (quadLyapunov_bounds (Matrix.isHermitian_iff_isSymm.mp hQ.1) e).1
  have hcross_le : e.ofLp ⬝ᵥ ((𝒜ᵀ * P * ℬ) *ᵥ x.ofLp) ≤
      ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ * ‖e‖ * ‖x‖ :=
    (le_abs_self _).trans (abs_dotProduct_mulVec_le (𝒜ᵀ * P * ℬ) e x)
  have hyoung : 2 * (‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ * ‖e‖ * ‖x‖) ≤
      (μ / 2) * ‖e‖ ^ 2 + (2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 / μ) * ‖x‖ ^ 2 := by
    have hsq : 0 ≤ (μ * ‖e‖ - 2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ * ‖x‖) ^ 2 := sq_nonneg _
    have hscaled : 0 ≤ (2 * μ)⁻¹ * (μ * ‖e‖ - 2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ * ‖x‖) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) hsq
    have hid : (2 * μ)⁻¹ * (μ * ‖e‖ - 2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ * ‖x‖) ^ 2 =
        (μ / 2) * ‖e‖ ^ 2 + (2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 / μ) * ‖x‖ ^ 2 -
          2 * (‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ * ‖e‖ * ‖x‖) := by
      field_simp [hμ_pos.ne']
      ring
    linarith
  have hquadx_le : x.ofLp ⬝ᵥ ((ℬᵀ * P * ℬ) *ᵥ x.ofLp) ≤
      ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖ * ‖x‖ ^ 2 := by
    have h := (le_abs_self _).trans (abs_dotProduct_mulVec_le (ℬᵀ * P * ℬ) x x)
    linarith [show ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖ * ‖x‖ * ‖x‖ =
      ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖ * ‖x‖ ^ 2 by ring]
  linarith

end QuadraticLyapunov

/-! ### 3. Schur stability implies ISS-Lyapunov, discrete ISS, and cascade GAS -/

section LinearJRNStability

variable {n m p : ℕ}

/-- **Linear JRN ISS-Lyapunov Existence Theorem**: whenever $\mathcal{A} = W_{xa} W_{ax}$ is
Schur stable (`(W_xa * W_ax).IsSchurStable`) and $Q \in M_n(\mathbb{R})$ ($n \ge 1$) is symmetric
positive definite, $P = \text{steinSeries } \mathcal{A}\, Q \succ 0$ defines a quadratic
ISS-Lyapunov function `quadLyapunov P` for the linear JRN error dynamics. -/
theorem linear_jrn_isISSLyapunov [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (hSchur : (linearErrStateMat W_ax W_xa).IsSchurStable)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    IsISSLyapunov
      (jrnErrorMap (fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))
        (fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)) W_ay W_ax W_xa id)
      (quadLyapunov (steinSeries (linearErrStateMat W_ax W_xa) Q)) := by
  let 𝒜 := linearErrStateMat W_ax W_xa
  let ℬ := linearErrInputMat A H W_ay W_ax W_xa
  let P := steinSeries 𝒜 Q
  have hP : P.PosDef := hSchur.posDef_steinSeries hQ
  have hStein : steinLinearMap 𝒜 P = Q := hSchur.steinLinearMap_steinSeries Q
  let cγ : ℝ := 2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 /
    symmMinEig (Matrix.isHermitian_iff_isSymm.mp hQ.1) + ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖ + 1
  have hcγ_pos : 0 < cγ := by
    have hμ := symmMinEig_pos_of_posDef hQ
    positivity
  refine ⟨continuous_quadLyapunov P,
    fun r ↦ symmMinEig (Matrix.isHermitian_iff_isSymm.mp hP.1) * r ^ 2,
    fun r ↦ symmMaxEig (Matrix.isHermitian_iff_isSymm.mp hP.1) * r ^ 2,
    fun r ↦ (symmMinEig (Matrix.isHermitian_iff_isSymm.mp hQ.1) / 2) * r ^ 2,
    fun r ↦ cγ * r ^ 2,
    isClassKInf_const_mul_sq (symmMinEig_pos_of_posDef hP),
    isClassKInf_const_mul_sq ((symmMinEig_pos_of_posDef hP).trans_le
      (symmMinEig_le_symmMaxEig (Matrix.isHermitian_iff_isSymm.mp hP.1))),
    isClassKInf_const_mul_sq (half_pos (symmMinEig_pos_of_posDef hQ)),
    (isClassKInf_const_mul_sq hcγ_pos).1,
    fun e ↦ quadLyapunov_bounds (Matrix.isHermitian_iff_isSymm.mp hP.1) e,
    fun e x ↦ ?_⟩
  rw [linear_jrnErrorMap_eq]
  have hstep := linear_quadLyapunov_iss_step (ℬ := ℬ) hP hQ hStein e x
  have hle : (2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 /
      symmMinEig (Matrix.isHermitian_iff_isSymm.mp hQ.1) +
      ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖) * ‖x‖ ^ 2 ≤ cγ * ‖x‖ ^ 2 := by
    dsimp only [cγ]
    nlinarith [sq_nonneg ‖x‖]
  linarith

private lemma isClassKL_exp_decay {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    IsClassKL (fun r t ↦ M * r * Real.exp (-κ * t)) := by
  have hexp_cont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-κ * p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  refine ⟨(continuousOn_const.mul continuousOn_fst).mul hexp_cont.continuousOn,
    fun t _ ↦ ?_, fun r hr t₁ _ t₂ _ ht ↦ ?_, fun r _ ↦ ?_⟩
  · have hpos : 0 < M * Real.exp (-κ * t) := mul_pos hM (Real.exp_pos _)
    refine ⟨(continuousOn_const.mul continuousOn_id).mul continuousOn_const, ?_, by simp⟩
    intro a _ b _ hab
    have := mul_lt_mul_of_pos_left hab hpos
    linarith
  · have hexp_le : Real.exp (-κ * t₂) ≤ Real.exp (-κ * t₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hM.le hr)
  · have htend_bot : Tendsto (fun t : ℝ ↦ -κ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have htend : Tendsto (fun t : ℝ ↦ Real.exp (-κ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp htend_bot
    simpa using htend.const_mul (M * r)

/-- **Linear JRN Discrete-Time ISS Theorem**: whenever $\mathcal{A} = W_{xa} W_{ax}$ is Schur
stable (`(W_xa * W_ax).IsSchurStable`), the linear JRN error system is discrete-time ISS
(`IsDiscreteISS`). -/
theorem linear_jrn_isDiscreteISS [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (hSchur : (linearErrStateMat W_ax W_xa).IsSchurStable) :
    IsDiscreteISS
      (jrnErrorMap (fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))
        (fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)) W_ay W_ax W_xa id) := by
  let 𝒜 := linearErrStateMat W_ax W_xa
  let ℬ := linearErrInputMat A H W_ay W_ax W_xa
  let Q : Matrix (Fin n) (Fin n) ℝ := 1
  have hQ : Q.PosDef := Matrix.PosDef.one
  let P := steinSeries 𝒜 Q
  have hP : P.PosDef := hSchur.posDef_steinSeries hQ
  have hStein : steinLinearMap 𝒜 P = Q := hSchur.steinLinearMap_steinSeries Q
  let lamMinP := symmMinEig (Matrix.isHermitian_iff_isSymm.mp hP.1)
  let lamMaxP := symmMaxEig (Matrix.isHermitian_iff_isSymm.mp hP.1)
  let lamMinQ := symmMinEig (Matrix.isHermitian_iff_isSymm.mp hQ.1)
  have hlamMinP_pos : 0 < lamMinP := symmMinEig_pos_of_posDef hP
  have hlamMaxP_pos : 0 < lamMaxP :=
    hlamMinP_pos.trans_le (symmMinEig_le_symmMaxEig (Matrix.isHermitian_iff_isSymm.mp hP.1))
  have hlamMinQ_pos : 0 < lamMinQ := symmMinEig_pos_of_posDef hQ
  have hlamMinQ_le_lamMaxP : lamMinQ ≤ lamMaxP := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n))
    let b := hQ.1.eigenvectorBasis
    let v : EuclideanSpace ℝ (Fin n) := b i₀
    have hv_norm : ‖v‖ = 1 := b.orthonormal.1 i₀
    have hQv : quadLyapunov Q v = lamMinQ := by
      have h1 : quadLyapunov Q v = v.ofLp ⬝ᵥ (1 *ᵥ v.ofLp) := rfl
      rw [Matrix.one_mulVec] at h1
      have h2 : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      rw [h1, h2, hv_norm, one_pow]
      have hQ1 : ∀ i, hQ.1.eigenvalues i = 1 := fun i ↦ by
        rw [hQ.1.eigenvalues_eq i, RCLike.re_to_real]
        have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
        have hbi2 : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
          have := EuclideanSpace.real_norm_sq_eq (b i)
          rw [hbi, one_pow] at this
          simpa [dotProduct, sq] using this.symm
        simpa [Q, Matrix.one_mulVec] using hbi2
      simp [lamMinQ, symmMinEig, hQ1]
    have hPv_nonneg : 0 ≤ quadLyapunov P (WithLp.toLp 2 (𝒜 *ᵥ v.ofLp)) :=
      hP.posSemidef.dotProduct_mulVec_nonneg (𝒜 *ᵥ v.ofLp)
    have hdiff := quadLyapunov_linear_diff (Matrix.isHermitian_iff_isSymm.mp hP.1) 𝒜 ℬ v 0
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero, dotProduct_zero,
      hStein] at hdiff
    have hPv_le : quadLyapunov P v ≤ lamMaxP * ‖v‖ ^ 2 :=
      (quadLyapunov_bounds (Matrix.isHermitian_iff_isSymm.mp hP.1) v).2
    rw [hv_norm, one_pow, mul_one] at hPv_le
    change v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = lamMinQ at hQv
    linarith
  let ρ : ℝ := lamMinQ / (2 * lamMaxP)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_half : ρ ≤ 1 / 2 := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hρ_lt_one : ρ < 1 := hρ_le_half.trans_lt (by norm_num)
  have hbase_pos : 0 < 1 - ρ := by linarith
  let κ : ℝ := -Real.log (1 - ρ) / 2
  have hκ_pos : 0 < κ := by
    have hlog_neg : Real.log (1 - ρ) < 0 := Real.log_neg hbase_pos (by linarith)
    dsimp only [κ]; linarith
  let c : ℝ := 2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 / lamMinQ +
    ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖ + 1
  have hc_pos : 0 < c := by positivity
  let M : ℝ := Real.sqrt (lamMaxP / lamMinP)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (div_pos hlamMaxP_pos hlamMinP_pos)
  let K : ℝ := Real.sqrt (c / (ρ * lamMinP))
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (div_pos hc_pos (mul_pos hρ_pos hlamMinP_pos))
  refine ⟨fun r t ↦ M * r * Real.exp (-κ * t), fun r ↦ K * r,
    isClassKL_exp_decay hM_pos hκ_pos,
    (isClassKInf_const_mul_id hK_pos).1,
    fun η u t ↦ ?_⟩
  let g := jrnErrorMap (fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))
    (fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)) W_ay W_ax W_xa id
  have hV_step : ∀ (e x : EuclideanSpace ℝ (Fin n)),
      quadLyapunov P (g e x) ≤ (1 - ρ) * quadLyapunov P e + c * ‖x‖ ^ 2 := by
    intro e x
    dsimp only [g]
    rw [linear_jrnErrorMap_eq]
    have h1 := linear_quadLyapunov_iss_step (ℬ := ℬ) hP hQ hStein e x
    have h2 : (2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 / lamMinQ +
        ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖) * ‖x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
      dsimp only [c]; nlinarith [sq_nonneg ‖x‖]
    have h3 : (lamMinQ / 2) * ‖e‖ ^ 2 ≥ ρ * quadLyapunov P e := by
      have hPe := (quadLyapunov_bounds (Matrix.isHermitian_iff_isSymm.mp hP.1) e).2
      have hmul := mul_le_mul_of_nonneg_left hPe hρ_pos.le
      have hcancel : ρ * (lamMaxP * ‖e‖ ^ 2) = (lamMinQ / 2) * ‖e‖ ^ 2 := by
        dsimp only [ρ]; field_simp [hlamMaxP_pos.ne']
      linarith
    linarith
  have hV_traj : ∀ k ≤ t,
      quadLyapunov P (stateRollout (fun _ e v ↦ g e v) η u k) ≤
        (1 - ρ) ^ k * quadLyapunov P η + (c / ρ) * (prefixSupNorm u t) ^ 2 := by
    intro k hk
    induction k with
    | zero =>
      simp only [stateRollout_zero, pow_zero, one_mul]
      have hnn : 0 ≤ (c / ρ) * (prefixSupNorm u t) ^ 2 := by
        have := prefixSupNorm_nonneg u t
        positivity
      linarith
    | succ k ih =>
      rw [stateRollout_succ]
      have hk_lt : k < t := Nat.lt_of_succ_le hk
      have h1 := hV_step (stateRollout (fun _ e v ↦ g e v) η u k) (u k)
      have h2 := ih hk_lt.le
      have huk : ‖u k‖ ^ 2 ≤ (prefixSupNorm u t) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_prefixSupNorm hk_lt) 2
      calc quadLyapunov P (g (stateRollout (fun _ e v ↦ g e v) η u k) (u k))
          ≤ (1 - ρ) * quadLyapunov P (stateRollout (fun _ e v ↦ g e v) η u k) + c * ‖u k‖ ^ 2 := h1
        _ ≤ (1 - ρ) * ((1 - ρ) ^ k * quadLyapunov P η + (c / ρ) * (prefixSupNorm u t) ^ 2) +
              c * (prefixSupNorm u t) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left h2 hbase_pos.le)
              (mul_le_mul_of_nonneg_left huk hc_pos.le)
        _ = (1 - ρ) ^ (k + 1) * quadLyapunov P η +
              ((1 - ρ) * (c / ρ) + c) * (prefixSupNorm u t) ^ 2 := by
            rw [pow_succ']; ring
        _ = (1 - ρ) ^ (k + 1) * quadLyapunov P η + (c / ρ) * (prefixSupNorm u t) ^ 2 := by
            have hid : (1 - ρ) * (c / ρ) + c = c / ρ := by field_simp [hρ_pos.ne']; ring
            rw [hid]
  let et := stateRollout (fun _ e v ↦ g e v) η u t
  have hVt := hV_traj t le_rfl
  have hlb : lamMinP * ‖et‖ ^ 2 ≤ quadLyapunov P et :=
    (quadLyapunov_bounds (Matrix.isHermitian_iff_isSymm.mp hP.1) et).1
  have hub : quadLyapunov P η ≤ lamMaxP * ‖η‖ ^ 2 :=
    (quadLyapunov_bounds (Matrix.isHermitian_iff_isSymm.mp hP.1) η).2
  have hpow_exp : (1 - ρ) ^ t = (Real.exp (-κ * (t : ℝ))) ^ 2 := by
    have h1 : 1 - ρ = (Real.exp (-κ)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (-κ) = Real.log (1 - ρ) := by
        dsimp only [κ]; push_cast; ring
      rw [harg, Real.exp_log hbase_pos]
    calc (1 - ρ) ^ t
        = ((Real.exp (-κ)) ^ 2) ^ t := by rw [h1]
      _ = ((Real.exp (-κ)) ^ t) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (Real.exp (-κ * (t : ℝ))) ^ 2 := by
          rw [← Real.exp_nat_mul, mul_comm (t : ℝ) (-κ)]
  have hsq_bound : ‖et‖ ^ 2 ≤
      (M * ‖η‖ * Real.exp (-κ * t)) ^ 2 + (K * prefixSupNorm u t) ^ 2 := by
    have hdiv : ‖et‖ ^ 2 ≤
        (lamMaxP / lamMinP) * ‖η‖ ^ 2 * (1 - ρ) ^ t +
          (c / (ρ * lamMinP)) * (prefixSupNorm u t) ^ 2 := by
      have hcomb : lamMinP * ‖et‖ ^ 2 ≤
          (1 - ρ) ^ t * (lamMaxP * ‖η‖ ^ 2) + (c / ρ) * (prefixSupNorm u t) ^ 2 :=
        hlb.trans (hVt.trans (add_le_add
          (mul_le_mul_of_nonneg_left hub (pow_nonneg hbase_pos.le t)) le_rfl))
      have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hlamMinP_pos.le)
      have hleft : lamMinP⁻¹ * (lamMinP * ‖et‖ ^ 2) = ‖et‖ ^ 2 := by field_simp [hlamMinP_pos.ne']
      have hright : lamMinP⁻¹ * ((1 - ρ) ^ t * (lamMaxP * ‖η‖ ^ 2) +
          (c / ρ) * (prefixSupNorm u t) ^ 2) =
          (lamMaxP / lamMinP) * ‖η‖ ^ 2 * (1 - ρ) ^ t +
            (c / (ρ * lamMinP)) * (prefixSupNorm u t) ^ 2 := by
        field_simp [hlamMinP_pos.ne', hρ_pos.ne']
      rwa [hleft, hright] at hmul
    have hMsq : M ^ 2 = lamMaxP / lamMinP :=
      Real.sq_sqrt (div_nonneg hlamMaxP_pos.le hlamMinP_pos.le)
    have hKsq : K ^ 2 = c / (ρ * lamMinP) :=
      Real.sq_sqrt (div_nonneg hc_pos.le (mul_nonneg hρ_pos.le hlamMinP_pos.le))
    have hterm1 : (lamMaxP / lamMinP) * ‖η‖ ^ 2 * (1 - ρ) ^ t =
        (M * ‖η‖ * Real.exp (-κ * t)) ^ 2 := by
      rw [← hMsq, hpow_exp]; ring
    have hterm2 : (c / (ρ * lamMinP)) * (prefixSupNorm u t) ^ 2 =
        (K * prefixSupNorm u t) ^ 2 := by
      rw [← hKsq]; ring
    linarith
  have hrhs_nn : 0 ≤ M * ‖η‖ * Real.exp (-κ * t) + K * prefixSupNorm u t := by
    have := prefixSupNorm_nonneg u t
    positivity
  have hsq_le_sum_sq :
      ‖et‖ ^ 2 ≤ (M * ‖η‖ * Real.exp (-κ * t) + K * prefixSupNorm u t) ^ 2 := by
    have h2ab : 0 ≤ 2 * (M * ‖η‖ * Real.exp (-κ * t)) * (K * prefixSupNorm u t) := by
      have := prefixSupNorm_nonneg u t
      positivity
    nlinarith
  nlinarith [norm_nonneg et]

private lemma isOriginGAS_linear_of_isSchurStable (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_schur : A.IsSchurStable) :
    IsOriginGAS (fun v : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
  obtain ⟨M, hM, γ, hγ, hbound⟩ :=
    isSchurStable_iff_exists_mulVec_norm_bound.mp hA_schur
  let κ : ℝ := -Real.log γ
  have hκ : 0 < κ := by
    have := Real.log_neg hγ.1 hγ.2
    dsimp only [κ]; linarith
  refine isOriginGAS_of_classKL_bound (isClassKL_exp_decay hM hκ) fun ξ t ↦ ?_
  have hiter : stateRollout (fun _ x _ ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) ξ (fun _ ↦ ()) t =
      WithLp.toLp 2 ((A ^ t) *ᵥ ξ.ofLp) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [stateRollout_succ, ih, pow_succ', Matrix.mulVec_mulVec]
  have hexp_pow : Real.exp (-κ * (t : ℝ)) = γ ^ t := by
    have harg : -κ * (t : ℝ) = Real.log (γ ^ t) := by
      rw [Real.log_pow]; dsimp only [κ]; ring
    rw [harg, Real.exp_log (pow_pos hγ.1 t)]
  have hb := hbound t ξ.ofLp
  rw [WithLp.toLp_ofLp] at hb
  rw [hiter, hexp_pow]
  exact hb.trans_eq (by ring)

/-- **Linear JRN Cascade Stability Corollary**: if both the linear plant matrix $A$ and the
closed-loop error matrix $\mathcal{A} = W_{xa} W_{ax}$ are Schur stable, then the origin of the
full linear JRN state-estimator cascade is globally asymptotically stable and the estimated state
converges to the true state from every initial condition. -/
theorem linear_jrn_cascade_isOriginGAS [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (W_ay : Matrix (Fin p) (Fin m) ℝ) (W_ax : Matrix (Fin p) (Fin n) ℝ)
    (W_xa : Matrix (Fin n) (Fin p) ℝ)
    (hA_schur : A.IsSchurStable)
    (hErr_schur : (linearErrStateMat W_ax W_xa).IsSchurStable) :
    IsOriginGAS
      (fun s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (WithLp.toLp 2 (A *ᵥ s.1.ofLp),
          jrnErrorMap (fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))
            (fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)) W_ay W_ax W_xa id s.2 s.1)) :=
  cascade_isOriginGAS_of_isDiscreteISS
    (f := fun v : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))
    (g := jrnErrorMap (fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))
      (fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)) W_ay W_ax W_xa id)
    (isOriginGAS_linear_of_isSchurStable A hA_schur)
    (linear_jrn_isDiscreteISS A H W_ay W_ax W_xa hErr_schur)

end LinearJRNStability

/-! ### 4. Mass-spring-damper positive definite Lyapunov matrix witness (Section 5) -/

section MassSpringDamperWitness

/-- Symmetric Lyapunov matrix
$P = \begin{bmatrix} 45.504 & -3.5737 \\ -3.5737 & 1.4461 \end{bmatrix}$ computed for the
mass-spring-damper system in Section 5 (line 447). -/
def massSpringDamperP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 45.504
    | 0, 1 => -3.5737
    | 1, 0 => -3.5737
    | 1, 1 => 1.4461

/-- `massSpringDamperP` is symmetric and positive definite (`massSpringDamperP.PosDef`),
establishing a concrete quadratic ISS-Lyapunov function `quadLyapunov massSpringDamperP` on
$\mathbb{R}^2$. -/
theorem massSpringDamperP_posDef : massSpringDamperP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [massSpringDamperP]
  · have hquad : star x ⬝ᵥ (massSpringDamperP *ᵥ x) =
        45.504 * (x 0 + (-3.5737 / 45.504) * x 1) ^ 2 +
          (1.4461 - (-3.5737) ^ 2 / 45.504) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, massSpringDamperP, Fin.sum_univ_two]
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1]
      rw [hx1]
      have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
      have : 0 ≤ (x 0 + (-3.5737 / 45.504) * x 1) ^ 2 := sq_nonneg _
      nlinarith

end MassSpringDamperWitness

end Papers.arxiv_2502_04551
