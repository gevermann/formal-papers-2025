module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagmur Kati, Ralf Toenjes, Benjamin
   Lindner, "Effects of inertia on the asynchronous state of a disordered Kuramoto model",
   arXiv:2503.08572 (v1), https://arxiv.org/abs/2503.08572. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08572.Dynamics
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Lyapunov Exponents, Kolmogorov–Sinai Entropy, and Tracer Chaos

Formalization of the Lyapunov exponent analysis, intensive Kolmogorov–Sinai entropy per
oscillator, linearized $2N$-dimensional tangent dynamics, QR local Lyapunov sum rule, and
single-oscillator driven tangent and tracer dynamics from Section 4.3 and Appendix A of
Yagmur Kati, Ralf Toenjes, and Benjamin Lindner, *Effects of inertia on the asynchronous state
of a disordered Kuramoto model* (`arXiv:2503.08572v1`).

## Main declarations

- `Papers.«arxiv-2503.08572».intensiveKSEntropy`: intensive Kolmogorov–Sinai entropy per
  oscillator $h_{\mathrm{KS}} = \frac{1}{N} \sum_{\lambda_n > 0} \lambda_n$, with nonnegativity,
  monotonicity, and $(k / \gamma)$ time-rescaling invariance.
- `Papers.«arxiv-2503.08572».IsInertialKuramotoTangentSolution`: linearized $2N$-dimensional
  tangent dynamics along a reference trajectory $\vartheta(t)$, trigonometric Jacobian identity,
  rotational zero-mode invariance, and constant trace $-N / m$ of the $2N \times 2N$ Jacobian.
- `Papers.«arxiv-2503.08572».IsQRTangentStep`: orthogonal QR evolution step $M Q_0 = Q_1 R$,
  diagonal determinant identity $|M| = \prod_n |R_{nn}|$, and local Lyapunov sum rule.
- `Papers.«arxiv-2503.08572».IsSingleOscillatorTangentSolution` and
  `Papers.«arxiv-2503.08572».IsForcedTracerSolution`: $2 \times 2$ single-oscillator tangent
  dynamics with negative lower Lyapunov exponent $\tilde{\lambda}_{\mathrm{low}} \le -(2m)^{-1}$,
  forced tracer dynamics, and exact derivative identity confirming linearization.

## Source correspondence

- `Kuramoto_Model_Inertia.tex`, Section 4.3 (Eqs. (21)–(26),
  lines 276–339) and Appendix A (`app:rescaling`, line 386).
-/

public section

namespace Papers.arxiv_2503_08572

section KSEntropy

/-- Intensive Kolmogorov–Sinai entropy per oscillator (Eq. (21)):
$$h_{\mathrm{KS}} = \frac{1}{N} \sum_{n=1,\, \lambda_n > 0}^d \lambda_n.$$ -/
noncomputable def intensiveKSEntropy {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin d, if 0 < lam n then lam n else 0

/-- Unfolding lemma for `intensiveKSEntropy`. -/
theorem intensiveKSEntropy_def {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) :
    intensiveKSEntropy N lam = (N : ℝ)⁻¹ * ∑ n : Fin d, if 0 < lam n then lam n else 0 := by
  unfold intensiveKSEntropy
  rfl

/-- Nonnegativity of the intensive Kolmogorov–Sinai entropy per oscillator. -/
theorem intensiveKSEntropy_nonneg {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) :
    0 ≤ intensiveKSEntropy N lam := by
  rw [intensiveKSEntropy_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  refine Finset.sum_nonneg fun n _ ↦ ?_
  split_ifs with h
  · exact le_of_lt h
  · exact le_rfl

/-- Vanishing of the intensive Kolmogorov–Sinai entropy when all Lyapunov exponents are
nonpositive. -/
theorem intensiveKSEntropy_eq_zero_of_nonpos {d : ℕ} (N : ℕ) (lam : Fin d → ℝ)
    (h : ∀ n : Fin d, lam n ≤ 0) :
    intensiveKSEntropy N lam = 0 := by
  rw [intensiveKSEntropy_def]
  have hzero : ∀ n : Fin d, (if 0 < lam n then lam n else 0) = 0 := by
    intro n
    exact ite_eq_right_iff.mpr fun hlt ↦ False.elim ((not_lt.mpr (h n)) hlt)
  simp [hzero]

/-- Componentwise monotonicity of the intensive Kolmogorov–Sinai entropy with respect to the
Lyapunov spectrum. -/
theorem intensiveKSEntropy_le_of_le {d : ℕ} (N : ℕ) {lam₁ lam₂ : Fin d → ℝ}
    (h : ∀ n : Fin d, lam₁ n ≤ lam₂ n) :
    intensiveKSEntropy N lam₁ ≤ intensiveKSEntropy N lam₂ := by
  rw [intensiveKSEntropy_def, intensiveKSEntropy_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hn := h n
  split_ifs <;> linarith

/-- Time-rescaling relation (Appendix A, line 386): under $\tau = \gamma / k$ with $\gamma > 0$
and $k > 0$, Lyapunov exponents rescale as $\lambda_n = (k / \gamma) \bar{\lambda}_n$, so the
intensive Kolmogorov–Sinai entropy scales by the same factor $k / \gamma$. -/
theorem intensiveKSEntropy_rescale {d : ℕ} (N : ℕ) {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (lamBar : Fin d → ℝ) :
    intensiveKSEntropy N (fun n ↦ (k / γ) * lamBar n) =
      (k / γ) * intensiveKSEntropy N lamBar := by
  rw [intensiveKSEntropy_def, intensiveKSEntropy_def]
  have hc : 0 < k / γ := div_pos hk hγ
  have hterm :
      ∀ n : Fin d,
        (if 0 < (k / γ) * lamBar n then (k / γ) * lamBar n else 0) =
          (k / γ) * (if 0 < lamBar n then lamBar n else 0) := by
    intro n
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      exact h2 ((mul_pos_iff_of_pos_left hc).mp h1)
    · exfalso
      exact h1 (mul_pos hc h2)
    · ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

end KSEntropy

section FullTangentDynamics

/-- Coupling Jacobian entry in the linearized $2N$-dimensional dynamics (Eq. (22)):
$$J_{nj}(\phi) = \mathrm{Re}\left[e^{-i\phi_n}\left(K_{nj} e^{i\phi_j} -
  \delta_{nj} \zeta_n(\phi)\right)\right].$$ -/
noncomputable def tangentCouplingCoeff {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) (n j : Fin N) : ℝ :=
  (Complex.exp (-(Complex.I * (ϕ n : ℂ))) *
    ((K n j : ℂ) * Complex.exp (Complex.I * (ϕ j : ℂ)) -
      (if n = j then complexLocalMeanField K ϕ n else 0))).re

/-- Unfolding lemma for `tangentCouplingCoeff`. -/
theorem tangentCouplingCoeff_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) (n j : Fin N) :
    tangentCouplingCoeff K ϕ n j =
      (Complex.exp (-(Complex.I * (ϕ n : ℂ))) *
        ((K n j : ℂ) * Complex.exp (Complex.I * (ϕ j : ℂ)) -
          (if n = j then complexLocalMeanField K ϕ n else 0))).re := by
  unfold tangentCouplingCoeff
  rfl

private lemma re_ofReal_mul_exp_I_sub (a x y : ℝ) :
    ((a : ℂ) * Complex.exp (Complex.I * ((y - x : ℝ) : ℂ))).re = a * Real.cos (y - x) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.I_re, Complex.I_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  ring

private lemma re_exp_neg_mul_ofReal_mul_exp (a x y : ℝ) :
    (Complex.exp (-(Complex.I * (x : ℂ))) *
      ((a : ℂ) * Complex.exp (Complex.I * (y : ℂ)))).re = a * Real.cos (y - x) := by
  have hexp :
      Complex.exp (-(Complex.I * (x : ℂ))) * ((a : ℂ) * Complex.exp (Complex.I * (y : ℂ))) =
        (a : ℂ) * Complex.exp (Complex.I * ((y - x : ℝ) : ℂ)) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hexp, re_ofReal_mul_exp_I_sub]

/-- Trigonometric form of the linearized coupling Jacobian entry:
$$J_{nj}(\phi) = K_{nj} \cos(\phi_j - \phi_n) -
  \delta_{nj} \sum_{r=1}^N K_{nr} \cos(\phi_r - \phi_n).$$ -/
theorem tangentCouplingCoeff_eq {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) (n j : Fin N) :
    tangentCouplingCoeff K ϕ n j =
      K n j * Real.cos (ϕ j - ϕ n) -
        (if n = j then ∑ r : Fin N, K n r * Real.cos (ϕ r - ϕ n) else 0) := by
  rw [tangentCouplingCoeff_def, mul_sub, Complex.sub_re, re_exp_neg_mul_ofReal_mul_exp]
  congr 1
  split_ifs with hnj
  · rw [complexLocalMeanField_def, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact re_exp_neg_mul_ofReal_mul_exp (K n r) (ϕ n) (ϕ r)
  · simp

/-- Action of the tangent coupling matrix on a perturbation vector $h$:
$$\sum_{j=1}^N J_{nj}(\phi) h_j = \sum_{j=1}^N K_{nj} \cos(\phi_j - \phi_n) (h_j - h_n).$$ -/
theorem sum_tangentCouplingCoeff_mul {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ h : Fin N → ℝ) (n : Fin N) :
    ∑ j : Fin N, tangentCouplingCoeff K ϕ n j * h j =
      ∑ j : Fin N, K n j * Real.cos (ϕ j - ϕ n) * (h j - h n) := by
  simp_rw [tangentCouplingCoeff_eq, sub_mul, Finset.sum_sub_distrib]
  have hdiag :
      (∑ j : Fin N, (if n = j then ∑ r : Fin N, K n r * Real.cos (ϕ r - ϕ n) else 0) * h j) =
        ∑ j : Fin N, K n j * Real.cos (ϕ j - ϕ n) * h n := by
    rw [Finset.sum_eq_single n]
    · simp [Finset.sum_mul]
    · intro j _ hjn
      rw [ite_eq_right_iff.mpr fun hnj ↦ False.elim (hjn hnj.symm), zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ n))
  rw [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Linearized $2N$-dimensional tangent equations of motion (Eq. (22)) along a reference
trajectory $\vartheta(t)$:
$$\dot{h}_n = v_n, \qquad
  m \dot{v}_n = -v_n + \sum_{j=1}^N \mathrm{Re}\left[e^{-i\vartheta_n}
    (K_{nj} e^{i\vartheta_j} - \delta_{nj} \zeta_n(t))\right] h_j.$$ -/
def IsInertialKuramotoTangentSolution {N : ℕ} (m : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (ϑ h v : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (n : Fin N),
    DifferentiableAt ℝ (fun s ↦ h s n) t ∧
    DifferentiableAt ℝ (fun s ↦ v s n) t ∧
    deriv (fun s ↦ h s n) t = v t n ∧
    m * deriv (fun s ↦ v s n) t =
      -(v t n) + ∑ j : Fin N, tangentCouplingCoeff K (ϑ t) n j * h t j

/-- Unfolding lemma for `IsInertialKuramotoTangentSolution`. -/
theorem isInertialKuramotoTangentSolution_def {N : ℕ} (m : ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (ϑ h v : ℝ → Fin N → ℝ) :
    IsInertialKuramotoTangentSolution m K ϑ h v ↔
      ∀ (t : ℝ) (n : Fin N),
        DifferentiableAt ℝ (fun s ↦ h s n) t ∧
        DifferentiableAt ℝ (fun s ↦ v s n) t ∧
        deriv (fun s ↦ h s n) t = v t n ∧
        m * deriv (fun s ↦ v s n) t =
          -(v t n) + ∑ j : Fin N, tangentCouplingCoeff K (ϑ t) n j * h t j := by
  unfold IsInertialKuramotoTangentSolution
  rfl

/-- Equivalence between `IsInertialKuramotoTangentSolution` and the explicit cosine
first-variation ODE $m \dot{v}_n = -v_n + \sum_j K_{nj} \cos(\vartheta_j - \vartheta_n)
(h_j - h_n)$. -/
theorem isInertialKuramotoTangentSolution_iff_cos {N : ℕ} (m : ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (ϑ h v : ℝ → Fin N → ℝ) :
    IsInertialKuramotoTangentSolution m K ϑ h v ↔
      ∀ (t : ℝ) (n : Fin N),
        DifferentiableAt ℝ (fun s ↦ h s n) t ∧
        DifferentiableAt ℝ (fun s ↦ v s n) t ∧
        deriv (fun s ↦ h s n) t = v t n ∧
        m * deriv (fun s ↦ v s n) t =
          -(v t n) + ∑ j : Fin N, K n j * Real.cos (ϑ t j - ϑ t n) * (h t j - h t n) := by
  simp_rw [isInertialKuramotoTangentSolution_def, sum_tangentCouplingCoeff_mul]

/-- Rotational zero-mode invariance: any uniform phase shift $h_n(t) \equiv c$, $v_n(t) \equiv 0$
is an exact solution of the linearized tangent equations along any reference trajectory
$\vartheta(t)$. -/
theorem isInertialKuramotoTangentSolution_const_shift {N : ℕ} (m : ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (ϑ : ℝ → Fin N → ℝ) (c : ℝ) :
    IsInertialKuramotoTangentSolution m K ϑ (fun _ _ ↦ c) (fun _ _ ↦ 0) := by
  rw [isInertialKuramotoTangentSolution_iff_cos]
  intro t n
  refine ⟨differentiableAt_const c, differentiableAt_const (0 : ℝ), ?_, ?_⟩
  · simp
  · simp

/-- $2N \times 2N$ block tangent Jacobian matrix for the first-order system
$(\dot{h}, \dot{v}) = A(m, K, \phi) (h, v)$ with blocks
$$A(m, K, \phi) = \begin{pmatrix} 0 & I_N \\ m^{-1} J(\phi) & -m^{-1} I_N \end{pmatrix}.$$ -/
noncomputable def fullTangentJacobian {N : ℕ} (m : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks
    (0 : Matrix (Fin N) (Fin N) ℝ)
    (1 : Matrix (Fin N) (Fin N) ℝ)
    (m⁻¹ • Matrix.of fun n j ↦ tangentCouplingCoeff K ϕ n j)
    ((-m⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ))

/-- Unfolding lemma for `fullTangentJacobian`. -/
theorem fullTangentJacobian_def {N : ℕ} (m : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) :
    fullTangentJacobian m K ϕ =
      Matrix.fromBlocks
        (0 : Matrix (Fin N) (Fin N) ℝ)
        (1 : Matrix (Fin N) (Fin N) ℝ)
        (m⁻¹ • Matrix.of fun n j ↦ tangentCouplingCoeff K ϕ n j)
        ((-m⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  unfold fullTangentJacobian
  rfl

@[simp]
theorem fullTangentJacobian_apply_inl_inl {N : ℕ} (m : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) (n j : Fin N) :
    fullTangentJacobian m K ϕ (Sum.inl n) (Sum.inl j) = 0 := by
  rw [fullTangentJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]

@[simp]
theorem fullTangentJacobian_apply_inl_inr {N : ℕ} (m : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) (n j : Fin N) :
    fullTangentJacobian m K ϕ (Sum.inl n) (Sum.inr j) = (1 : Matrix (Fin N) (Fin N) ℝ) n j := by
  rw [fullTangentJacobian_def, Matrix.fromBlocks_apply₁₂]

@[simp]
theorem fullTangentJacobian_apply_inr_inl {N : ℕ} (m : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) (n j : Fin N) :
    fullTangentJacobian m K ϕ (Sum.inr n) (Sum.inl j) =
      m⁻¹ * tangentCouplingCoeff K ϕ n j := by
  rw [fullTangentJacobian_def, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]

@[simp]
theorem fullTangentJacobian_apply_inr_inr {N : ℕ} (m : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) (n j : Fin N) :
    fullTangentJacobian m K ϕ (Sum.inr n) (Sum.inr j) =
      (-m⁻¹) * (1 : Matrix (Fin N) (Fin N) ℝ) n j := by
  rw [fullTangentJacobian_def, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]

/-- Phase-space divergence identity: the trace of the $2N \times 2N$ tangent Jacobian equals
$-N / m$, independent of the coupling matrix $K$ and the state $\phi$. -/
theorem trace_fullTangentJacobian {N : ℕ} (m : ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) :
    Matrix.trace (fullTangentJacobian m K ϕ) = -((N : ℝ) / m) := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, fullTangentJacobian_apply_inl_inl,
    fullTangentJacobian_apply_inr_inr, Matrix.one_apply_eq, mul_one,
    Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end FullTangentDynamics

section QRLyapunovSumRule

/-- One orthogonal QR evolution step $M Q_0 = Q_1 R$ (Section 4.3, line 293), where $Q_0, Q_1$
are orthogonal matrices and $R$ is upper triangular. -/
def IsQRTangentStep {d : ℕ} (M Q₀ Q₁ R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M * Q₀ = Q₁ * R ∧
  Q₀.transpose * Q₀ = 1 ∧
  Q₁.transpose * Q₁ = 1 ∧
  R.BlockTriangular id

/-- Unfolding lemma for `IsQRTangentStep`. -/
theorem isQRTangentStep_def {d : ℕ} (M Q₀ Q₁ R : Matrix (Fin d) (Fin d) ℝ) :
    IsQRTangentStep M Q₀ Q₁ R ↔
      M * Q₀ = Q₁ * R ∧
      Q₀.transpose * Q₀ = 1 ∧
      Q₁.transpose * Q₁ = 1 ∧
      R.BlockTriangular id := by
  unfold IsQRTangentStep
  rfl

private lemma abs_det_eq_one_of_transpose_mul_self_eq_one {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.transpose * Q = 1) :
    |Q.det| = 1 := by
  have hdet : (Q.transpose * Q).det = (1 : Matrix (Fin d) (Fin d) ℝ).det :=
    congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have habs : |Q.det| * |Q.det| = 1 := by
    rw [← abs_mul, hdet, abs_one]
  nlinarith [abs_nonneg Q.det]

/-- Determinant modulus identity for a QR tangent step:
$$|\det M| = \prod_{n=1}^d |R_{nn}|.$$ -/
theorem abs_det_eq_prod_diag_of_isQRTangentStep {d : ℕ}
    {M Q₀ Q₁ R : Matrix (Fin d) (Fin d) ℝ} (hstep : IsQRTangentStep M Q₀ Q₁ R) :
    |M.det| = ∏ n : Fin d, |R n n| := by
  rcases (isQRTangentStep_def M Q₀ Q₁ R).mp hstep with ⟨hMQ, hQ₀, hQ₁, hR⟩
  have hdet : |(M * Q₀).det| = |(Q₁ * R).det| := congrArg (fun X ↦ |X.det|) hMQ
  rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul,
    abs_det_eq_one_of_transpose_mul_self_eq_one hQ₀,
    abs_det_eq_one_of_transpose_mul_self_eq_one hQ₁,
    mul_one, one_mul, hR.det_eq_prod_diag Function.injective_id, Finset.abs_prod] at hdet
  exact hdet

/-- Exact local Lyapunov exponent sum rule (Eq. (24)): if $R_{nn} > 0$ and
$\prod_{n=1}^d R_{nn} = e^{\mathrm{tr} \cdot \Delta t}$ with $\Delta t \ne 0$, then
$$\sum_{n=1}^d \frac{1}{\Delta t} \log R_{nn} = \mathrm{tr}.$$ -/
theorem sum_localLyapunov_eq_of_det_exp {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    {tr Δt : ℝ} (hΔt : Δt ≠ 0) (hpos : ∀ n : Fin d, 0 < R n n)
    (hdet : ∏ n : Fin d, R n n = Real.exp (tr * Δt)) :
    ∑ n : Fin d, Δt⁻¹ * Real.log (R n n) = tr := by
  rw [← Finset.mul_sum, ← Real.log_prod (fun n _ ↦ ne_of_gt (hpos n)), hdet, Real.log_exp]
  field_simp [hΔt]

/-- Local Lyapunov exponent from QR diagonal entry $R_{nn}$ over step $\Delta t$:
$$\lambda_n(t) = \lim_{\Delta t \to 0} \frac{1}{\Delta t} \log |R_{nn}(t, \Delta t)|$$
(Section 4.3, Eq. (23)). -/
noncomputable def localLyapunovExponent (R_diag : ℝ → ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) ({0}ᶜ)) (fun Δt : ℝ ↦ Δt⁻¹ * Real.log |R_diag Δt|)

/-- Unfolding lemma for `localLyapunovExponent`. -/
theorem localLyapunovExponent_def (R_diag : ℝ → ℝ) :
    localLyapunovExponent R_diag =
      Filter.limUnder (nhdsWithin (0 : ℝ) ({0}ᶜ)) (fun Δt : ℝ ↦ Δt⁻¹ * Real.log |R_diag Δt|) := by
  unfold localLyapunovExponent
  rfl

/-- Asymptotic Lyapunov exponent obtained by time-averaging the local Lyapunov exponent after
transient $t_0$:
$$\lambda_n = \lim_{T \to \infty} \frac{1}{T} \int_{t_0}^{t_0 + T} \lambda_n(t)\,dt$$
(Section 4.3, Eq. (24)). -/
noncomputable def lyapunovExponent (t₀ : ℝ) (lamLoc : ℝ → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun T : ℝ ↦ T⁻¹ * ∫ t in t₀..(t₀ + T), lamLoc t)

/-- Unfolding lemma for `lyapunovExponent`. -/
theorem lyapunovExponent_def (t₀ : ℝ) (lamLoc : ℝ → ℝ) :
    lyapunovExponent t₀ lamLoc =
      Filter.limUnder Filter.atTop (fun T : ℝ ↦ T⁻¹ * ∫ t in t₀..(t₀ + T), lamLoc t) := by
  unfold lyapunovExponent
  rfl

/-- Time-rescaling of local and asymptotic Lyapunov exponents (Appendix A, line 386):
if $\bar{\lambda}_{\mathrm{loc}}(\bar{t})$ converges in time average to $\bar{\lambda}$, then
rescaling $\lambda_{\mathrm{loc}}(t) = \tau^{-1} \bar{\lambda}_{\mathrm{loc}}(t / \tau)$ with
$\tau = \gamma / k > 0$ yields $\lambda = (k / \gamma) \bar{\lambda}$. -/
theorem lyapunovExponent_rescale_of_tendsto {t₀ lamBar : ℝ} {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (lamLocBar : ℝ → ℝ)
    (htend : Filter.Tendsto
      (fun U : ℝ ↦ U⁻¹ * ∫ u in (t₀ / (γ / k))..(t₀ / (γ / k) + U), lamLocBar u)
      Filter.atTop (nhds lamBar)) :
    lyapunovExponent t₀ (fun t ↦ (k / γ) * lamLocBar (t / (γ / k))) = (k / γ) * lamBar := by
  set τ : ℝ := γ / k
  have hτ : 0 < τ := div_pos hγ hk
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hcomp : Filter.Tendsto (fun T : ℝ ↦ T / τ) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.atTop_mul_const (inv_pos.mpr hτ) Filter.tendsto_id
  have hfn :
      (fun T : ℝ ↦ T⁻¹ * ∫ t in t₀..(t₀ + T), (k / γ) * lamLocBar (t / τ)) =
        fun T : ℝ ↦ (k / γ) * ((T / τ)⁻¹ * ∫ u in (t₀ / τ)..(t₀ / τ + T / τ), lamLocBar u) := by
    ext T
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (f := lamLocBar) hτne]
    simp only [smul_eq_mul]
    have hadd : (t₀ + T) / τ = t₀ / τ + T / τ := add_div t₀ T τ
    rw [hadd]
    have hτeq : τ = γ / k := rfl
    rw [hτeq]
    by_cases hT : T = 0
    · simp [hT]
    · field_simp [hT, ne_of_gt hγ, ne_of_gt hk]
  rw [lyapunovExponent_def]
  have htend_scaled : Filter.Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t in t₀..(t₀ + T), (k / γ) * lamLocBar (t / τ))
      Filter.atTop (nhds ((k / γ) * lamBar)) := by
    rw [hfn]
    exact (htend.comp hcomp).const_mul (k / γ)
  exact htend_scaled.limUnder_eq

/-- Liouville sum rule along a QR tangent step when $|\det M| = e^{-(N / m)\Delta t}$ and
$R_{nn} > 0$:
$$\sum_{n=1}^{2N} \frac{1}{\Delta t} \log R_{nn} = -\frac{N}{m}.$$ -/
theorem sum_localLyapunov_eq_of_isQRTangentStep {N : ℕ}
    {M Q₀ Q₁ R : Matrix (Fin (N + N)) (Fin (N + N)) ℝ}
    (hstep : IsQRTangentStep M Q₀ Q₁ R) (hpos : ∀ n : Fin (N + N), 0 < R n n)
    {m Δt : ℝ} (hΔt : Δt ≠ 0) (hdetM : |M.det| = Real.exp (-((N : ℝ) / m) * Δt)) :
    ∑ n : Fin (N + N), Δt⁻¹ * Real.log (R n n) = -((N : ℝ) / m) := by
  have hprod : ∏ n : Fin (N + N), R n n = Real.exp (-((N : ℝ) / m) * Δt) := by
    have habs_prod : ∏ n : Fin (N + N), |R n n| = ∏ n : Fin (N + N), R n n :=
      Finset.prod_congr rfl fun n _ ↦ abs_of_pos (hpos n)
    rw [← habs_prod, ← abs_det_eq_prod_diag_of_isQRTangentStep hstep, hdetM]
  exact sum_localLyapunov_eq_of_det_exp R hΔt hpos hprod

end QRLyapunovSumRule

section SingleOscillatorAndTracer

/-- Single-oscillator driven tangent equations of motion (Eq. (25), lines 330–331):
$$\dot{h}(t) = v(t), \qquad
  m \dot{v}(t) = -v(t) - \mathrm{Re}\left[e^{-i\vartheta(t)} \zeta(t)\right] h(t).$$ -/
def IsSingleOscillatorTangentSolution (m : ℝ) (ϑ : ℝ → ℝ) (ζ : ℝ → ℂ)
    (h v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    DifferentiableAt ℝ h t ∧
    DifferentiableAt ℝ v t ∧
    deriv h t = v t ∧
    m * deriv v t =
      -(v t) - (Complex.exp (-(Complex.I * (ϑ t : ℂ))) * ζ t).re * h t

/-- Unfolding lemma for `IsSingleOscillatorTangentSolution`. -/
theorem isSingleOscillatorTangentSolution_def (m : ℝ) (ϑ : ℝ → ℝ) (ζ : ℝ → ℂ)
    (h v : ℝ → ℝ) :
    IsSingleOscillatorTangentSolution m ϑ ζ h v ↔
      ∀ t : ℝ,
        DifferentiableAt ℝ h t ∧
        DifferentiableAt ℝ v t ∧
        deriv h t = v t ∧
        m * deriv v t =
          -(v t) - (Complex.exp (-(Complex.I * (ϑ t : ℂ))) * ζ t).re * h t := by
  unfold IsSingleOscillatorTangentSolution
  rfl

/-- $2 \times 2$ single-oscillator tangent Jacobian matrix:
$$A_1(m, \vartheta, \zeta) = \begin{pmatrix}
  0 & 1 \\
  -m^{-1} \mathrm{Re}(e^{-i\vartheta} \zeta) & -m^{-1}
\end{pmatrix}.$$ -/
noncomputable def singleOscillatorJacobian (m ϑ : ℝ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -m⁻¹ * (Complex.exp (-(Complex.I * (ϑ : ℂ))) * ζ).re
    | 1, 1 => -m⁻¹

/-- Unfolding lemma for `singleOscillatorJacobian`. -/
theorem singleOscillatorJacobian_def (m ϑ : ℝ) (ζ : ℂ) :
    singleOscillatorJacobian m ϑ ζ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -m⁻¹ * (Complex.exp (-(Complex.I * (ϑ : ℂ))) * ζ).re
        | 1, 1 => -m⁻¹ := by
  unfold singleOscillatorJacobian
  rfl

/-- Equivalence between `IsSingleOscillatorTangentSolution` and the $2 \times 2$ matrix ODE
$(\dot{h}, \dot{v}) = A_1(m, \vartheta(t), \zeta(t)) (h, v)$ for any nonzero mass $m \ne 0$. -/
theorem isSingleOscillatorTangentSolution_iff_jacobian {m : ℝ} (hm : m ≠ 0)
    (ϑ : ℝ → ℝ) (ζ : ℝ → ℂ) (h v : ℝ → ℝ) :
    IsSingleOscillatorTangentSolution m ϑ ζ h v ↔
      ∀ t : ℝ,
        DifferentiableAt ℝ h t ∧
        DifferentiableAt ℝ v t ∧
        deriv h t = Matrix.mulVec (singleOscillatorJacobian m (ϑ t) (ζ t)) ![h t, v t] 0 ∧
        deriv v t = Matrix.mulVec (singleOscillatorJacobian m (ϑ t) (ζ t)) ![h t, v t] 1 := by
  have hmul0 : ∀ t, Matrix.mulVec (singleOscillatorJacobian m (ϑ t) (ζ t)) ![h t, v t] 0 = v t := by
    intro t
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, singleOscillatorJacobian_def]
    simp
  have hmul1 : ∀ t, Matrix.mulVec (singleOscillatorJacobian m (ϑ t) (ζ t)) ![h t, v t] 1 =
      m⁻¹ * (-(v t) - (Complex.exp (-(Complex.I * (ϑ t : ℂ))) * ζ t).re * h t) := by
    intro t
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, singleOscillatorJacobian_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [isSingleOscillatorTangentSolution_def, hmul0, hmul1]
  constructor
  · intro hsol t
    rcases hsol t with ⟨hdh, hdv, h1, h2⟩
    refine ⟨hdh, hdv, h1, ?_⟩
    rw [← h2, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  · intro hmat t
    rcases hmat t with ⟨hdh, hdv, h1, h2⟩
    refine ⟨hdh, hdv, h1, ?_⟩
    rw [h2, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

/-- Trace of the $2 \times 2$ single-oscillator tangent Jacobian equals $-m^{-1}$, independent of
the phase $\vartheta$ and driving field $\zeta$. -/
theorem trace_singleOscillatorJacobian (m ϑ : ℝ) (ζ : ℂ) :
    Matrix.trace (singleOscillatorJacobian m ϑ ζ) = -m⁻¹ := by
  rw [singleOscillatorJacobian_def]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Dissipation bound for the lower single-oscillator Lyapunov exponent (Section 4.3, line 333):
when $m > 0$, $\tilde{\lambda}_{\mathrm{low}} \le \tilde{\lambda}_{\mathrm{max}}$, and
$\tilde{\lambda}_{\mathrm{low}} + \tilde{\lambda}_{\mathrm{max}} = -m^{-1}$, the lower
Lyapunov exponent satisfies $\tilde{\lambda}_{\mathrm{low}} \le -(2m)^{-1} < 0$. -/
theorem singleOscillator_lower_lyapunov_neg {m lamLow lamMax : ℝ} (hm : 0 < m)
    (hle : lamLow ≤ lamMax) (hsum : lamLow + lamMax = -m⁻¹) :
    lamLow ≤ -(2 * m)⁻¹ ∧ -(2 * m)⁻¹ < 0 := by
  have h2m : 0 < 2 * m := by linarith
  have hinv_pos : 0 < (2 * m)⁻¹ := inv_pos.mpr h2m
  have hhalf : 2 * (2 * m)⁻¹ = m⁻¹ := by
    field_simp [ne_of_gt hm]
  refine ⟨?_, neg_lt_zero.mpr hinv_pos⟩
  linarith

/-- Forced tracer oscillator equation of motion (Eq. (26), line 335):
$$m \ddot{\varphi}(t) = \omega_n - \dot{\varphi}(t) +
  \mathrm{Im}\left[e^{-i\varphi(t)} \zeta_n(t)\right].$$ -/
def IsForcedTracerSolution (m ω_n : ℝ) (ζ_n : ℝ → ℂ) (φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    DifferentiableAt ℝ φ t ∧
    DifferentiableAt ℝ (deriv φ) t ∧
    m * deriv (deriv φ) t =
      ω_n - deriv φ t + (Complex.exp (-(Complex.I * (φ t : ℂ))) * ζ_n t).im

/-- Unfolding lemma for `IsForcedTracerSolution`. -/
theorem isForcedTracerSolution_def (m ω_n : ℝ) (ζ_n : ℝ → ℂ) (φ : ℝ → ℝ) :
    IsForcedTracerSolution m ω_n ζ_n φ ↔
      ∀ t : ℝ,
        DifferentiableAt ℝ φ t ∧
        DifferentiableAt ℝ (deriv φ) t ∧
        m * deriv (deriv φ) t =
          ω_n - deriv φ t + (Complex.exp (-(Complex.I * (φ t : ℂ))) * ζ_n t).im := by
  unfold IsForcedTracerSolution
  rfl

/-- Every coordinate trajectory $t \mapsto \theta_n(t)$ of the unit-damping inertial Kuramoto
system is an exact solution of the forced tracer equation (Eq. (26)) driven by its own complex
local mean field $\zeta_n(t) = \sum_j K_{nj} e^{i\theta_j(t)}$. -/
theorem reference_isForcedTracerSolution {N : ℕ} (m : ℝ) (ω : Fin N → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ)
    (hsol : IsInertialKuramotoSolution m 1 ω K θ) (n : Fin N) :
    IsForcedTracerSolution m (ω n) (fun t ↦ complexLocalMeanField K (θ t) n)
      (fun t ↦ θ t n) := by
  rw [isInertialKuramotoSolution_unitDamping_iff_localMeanField] at hsol
  intro t
  rcases hsol t n with ⟨hd1, hd2, heq⟩
  refine ⟨hd1, hd2, ?_⟩
  linarith

private lemma exp_neg_I_mul_eq (x : ℝ) :
    Complex.exp (-(Complex.I * (x : ℂ))) = Complex.cos x - Complex.sin x * Complex.I := by
  have harg : -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma im_exp_neg_I_mul_eq (ζ : ℂ) (x : ℝ) :
    (Complex.exp (-(Complex.I * (x : ℂ))) * ζ).im =
      Real.cos x * ζ.im - Real.sin x * ζ.re := by
  rw [exp_neg_I_mul_eq]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma re_exp_neg_I_mul_eq (ζ : ℂ) (x : ℝ) :
    (Complex.exp (-(Complex.I * (x : ℂ))) * ζ).re =
      Real.cos x * ζ.re + Real.sin x * ζ.im := by
  rw [exp_neg_I_mul_eq]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Exact phase derivative of the tracer forcing term:
$$\frac{d}{d\varphi} \mathrm{Im}\left(e^{-i\varphi} \zeta\right) =
  -\mathrm{Re}\left(e^{-i\varphi} \zeta\right),$$
confirming that Eq. (25) is the linearization of Eq. (26) around the reference trajectory
$\vartheta_n(t)$. -/
theorem hasDerivAt_tracerForcing (ζ : ℂ) (φ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Complex.exp (-(Complex.I * (x : ℂ))) * ζ).im)
      (-(Complex.exp (-(Complex.I * (φ : ℂ))) * ζ).re) φ := by
  simp_rw [im_exp_neg_I_mul_eq, re_exp_neg_I_mul_eq]
  convert ((Real.hasDerivAt_cos φ).mul_const ζ.im).sub
    ((Real.hasDerivAt_sin φ).mul_const ζ.re) using 1
  ring

end SingleOscillatorAndTracer

section NonVacuity

/-- Nontrivial coupled witness inhabiting `IsInertialKuramotoSolution`,
`IsInertialKuramotoTangentSolution` (non-zero velocity mode via $h_n(t) = e^{-t}$),
`IsQRTangentStep` on $2N \times 2N$, and `IsForcedTracerSolution` on the $N = 2$ system. -/
theorem exists_nontrivial_tangent_and_tracer_witness :
    ∃ (θ : ℝ → Fin 2 → ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (h v : ℝ → Fin 2 → ℝ)
      (M Q₀ Q₁ R : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ t ℓ, h t ℓ ≠ 0 ∧ v t ℓ ≠ 0) ∧
      IsInertialKuramotoSolution 1 1 (fun _ ↦ 0) (randomCouplingMatrix 0 0 G) θ ∧
      IsInertialKuramotoTangentSolution 1 (randomCouplingMatrix 0 0 G) θ h v ∧
      IsQRTangentStep M Q₀ Q₁ R ∧
      (∀ n : Fin 4, 0 < R n n) ∧
      IsForcedTracerSolution 1 0
        (fun t ↦ complexLocalMeanField (randomCouplingMatrix 0 0 G) (θ t) 0)
        (fun t ↦ θ t 0) := by
  let θ : ℝ → Fin 2 → ℝ := fun _ ℓ ↦ if ℓ = 0 then 0 else Real.pi
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 0
  let h : ℝ → Fin 2 → ℝ := fun t _ ↦ Real.exp (-t)
  let v : ℝ → Fin 2 → ℝ := fun t _ ↦ -Real.exp (-t)
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (fun _ ↦ (1 : ℝ))
  refine ⟨θ, G, h, v, D, 1, 1, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨(Real.exp_pos (-t)).ne', neg_ne_zero.mpr (Real.exp_pos (-t)).ne'⟩
  · rw [isInertialKuramotoSolution_def]
    intro t ℓ
    have hconst : (fun s : ℝ ↦ θ s ℓ) = fun _ ↦ θ 0 ℓ := by ext s; rfl
    refine ⟨by rw [hconst]; exact differentiableAt_const _, ?_, ?_⟩
    · rw [hconst]; simp [differentiableAt_const]
    · rw [hconst]
      simp [randomCouplingMatrix_apply, θ, deriv_const]
  · rw [isInertialKuramotoTangentSolution_iff_cos]
    intro t n
    have hhfn : (fun s : ℝ ↦ h s n) = fun s ↦ Real.exp (-s) := by ext s; rfl
    have hvfn : (fun s : ℝ ↦ v s n) = fun s ↦ -Real.exp (-s) := by ext s; rfl
    have hdh : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hdv : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      have hdv' := hdh.neg
      rw [neg_neg] at hdv'
      exact hdv'
    refine ⟨by rw [hhfn]; exact hdh.differentiableAt,
      by rw [hvfn]; exact hdv.differentiableAt, ?_, ?_⟩
    · rw [hhfn, hdh.deriv]
    · rw [hvfn, hdv.deriv]
      simp [randomCouplingMatrix_apply, v]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [D]
    · simp
    · simp
    · intro i j hij
      exact Matrix.diagonal_apply_ne _ (ne_of_lt hij).symm
  · intro n
    simp [D]
  · refine reference_isForcedTracerSolution 1 (fun _ ↦ 0) (randomCouplingMatrix 0 0 G) θ ?_ 0
    rw [isInertialKuramotoSolution_def]
    intro t ℓ
    have hconst : (fun s : ℝ ↦ θ s ℓ) = fun _ ↦ θ 0 ℓ := by ext s; rfl
    refine ⟨by rw [hconst]; exact differentiableAt_const _, ?_, ?_⟩
    · rw [hconst]; simp [differentiableAt_const]
    · rw [hconst]; simp [randomCouplingMatrix_apply, θ, deriv_const]

end NonVacuity

end Papers.arxiv_2503_08572
