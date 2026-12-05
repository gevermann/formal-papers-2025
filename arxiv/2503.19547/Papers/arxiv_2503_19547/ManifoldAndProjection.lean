module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Mohammad Soleymani,
   Eduard Jorswieck, Jesus Gutierrez, "Interference Minimization in Beyond-Diagonal RIS-assisted
   MIMO Interference Channels", arXiv:2503.19547 (v1), https://arxiv.org/abs/2503.19547.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AutonneTakagi
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2503_19547.Defs

/-!
# Manifold Optimization and Relax-then-Project BD-RIS Algorithms

This module formalizes Subsections III-B and III-C of Santamaria et al. (`arXiv:2503.19547v1`):
- **Autonne--Takagi Parameterization of Passive Lossless Reciprocal BD-RIS (Subsection III-B,
  Equation (6))**:
  - `isPassiveLosslessBDRIS_iff_exists_unitaryGroup`: every passive lossless reciprocal scattering
    matrix $\boldsymbol{\Theta}$ ($\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$ and
    $\boldsymbol{\Theta}^H\boldsymbol{\Theta} = \mathbf{I}_M$) admits a unitary factorization
    $\boldsymbol{\Theta} = \mathbf{Q}\mathbf{Q}^T$ with $\mathbf{Q} \in \mathcal{U}(M)$.
- **Wirtinger Gradient, Riemannian Tangent Projection & Geodesic Step (Equations (7)–(9),
  Algorithm 1 `\label{alg:BDRISopt}`)**:
  - `wirtingerGradPaper` records the literal expression in Equation (7), while `wirtingerGrad`
    gives the exact symmetrized Wirtinger gradient with respect to $\mathbf{Q}^*$ accounting for
    both $\mathbf{Q}$ and $\mathbf{Q}^T$ in
    $\boldsymbol{\Theta}(\mathbf{Q}) = \mathbf{Q}\mathbf{Q}^T$.
    `hasFDerivAt_unitaryIlCost` proves the exact Fréchet derivative identity for `wirtingerGrad`,
    and `exists_wirtingerGradPaper_fderiv_ne` documents why the unsymmetrized Equation (7) formula
    fails when the unconstrained $\boldsymbol{\Theta}$-gradient is not symmetric.
  - `skewTangentDir` (Equation (8)), `skewTangentDir_isSkewHermitian`, `riemannian_inner_eq`,
    `skewTangentDir_eq_zero_iff_stationary`, `geodesicStep` (Equation (9)),
    `isPassiveLosslessBDRIS_geodesicStep_bdris`, and
    `exists_geodesicStep_lt_of_skewTangentDir_ne_zero` (strict descent along the Riemannian
    geodesic for sufficiently small $\mu > 0$ at any non-stationary point).
- **Commutation Matrix, Relaxed QCQP & Optimal Unitary Projection (Subsection III-C,
  Equations (10)–(14), Remark 2, Algorithm 2 `\label{alg:BDRISrelaxed}`)**:
  - `commutationMatrix` $\mathbf{P}$ (Equation (11)) with `commutationMatrix_mulVec_matVec`,
    `commutationMatrix_sq`, `commutationMatrix_isHermitian`, and
    `isSymm_iff_one_sub_commutationMatrix_mulVec_eq_zero`.
  - Canonical orthonormal upper-triangular basis `symmBasisMatrix` $\mathbf{N}$ for
    $\ker(\mathbf{I}_{M^2} - \mathbf{P})$ of dimension $M(M+1)/2$, closed-form regularized
    solution `regularizedSymmSol` (Equation (14)), and global optimality `regularizedSymmSol_isMin`.
  - Autonne--Takagi unitary projection `unitarySymmProj` (Remark 2) and global Frobenius-norm
    optimality `sqFrobeniusNorm_sub_unitarySymmProj_le` over $\mathcal{U}(M)$.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2503_19547

/-! ### 1. Autonne--Takagi Parameterization of Passive Lossless Reciprocal BD-RIS -/

/-- A complex $M \times M$ matrix is a passive lossless reciprocal BD-RIS scattering matrix
(`Θ ∈ U(M)` and `Θᵀ = Θ`) if and only if `Θ = Q * Qᵀ` for some unitary `Q ∈ U(M)`
(Section III-B, Equation (6)). -/
theorem isPassiveLosslessBDRIS_iff_exists_unitaryGroup {M : ℕ}
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    IsPassiveLosslessBDRIS Θ ↔
      ∃ Q : Matrix.unitaryGroup (Fin M) ℂ,
        Θ = (Q : Matrix (Fin M) (Fin M) ℂ) * (Q : Matrix (Fin M) (Fin M) ℂ)ᵀ := by
  constructor
  · intro hΘ
    rw [isPassiveLosslessBDRIS_def] at hΘ
    obtain ⟨hU, hSymm⟩ := hΘ
    obtain ⟨Q, d, hd_nonneg, hΘ⟩ := hSymm.exists_unitaryGroup_mul_diagonal_mul_transpose
    let Qm : Matrix (Fin M) (Fin M) ℂ := Q
    let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
    have hQm_mul : Qmᴴ * Qm = 1 := Q.2.1
    have hQm_mul' : Qm * Qmᴴ = 1 := Q.2.2
    have hQm_conj_t : (Qmᴴ)ᵀ = (Qmᵀ)ᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hQt_mul : Qmᵀ * (Qmᵀ)ᴴ = 1 := by
      have h1 : (Qmᴴ * Qm)ᵀ = (1 : Matrix (Fin M) (Fin M) ℂ)ᵀ := congrArg Matrix.transpose hQm_mul
      simpa [Matrix.transpose_mul, hQm_conj_t] using h1
    have hQt_mul' : (Qmᵀ)ᴴ * Qmᵀ = 1 := by
      have h1 : (Qm * Qmᴴ)ᵀ = (1 : Matrix (Fin M) (Fin M) ℂ)ᵀ := congrArg Matrix.transpose hQm_mul'
      simpa [Matrix.transpose_mul, hQm_conj_t] using h1
    have hD_conj : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hΘ_unit : Θᴴ * Θ = 1 := hU.1
    have hD_sq : D * D = 1 := by
      have h1 : (Qmᵀ)ᴴ * (D * D) * Qmᵀ = 1 := by
        calc
          (Qmᵀ)ᴴ * (D * D) * Qmᵀ
            = (Qmᵀ)ᴴ * (D * (Qmᴴ * Qm) * D) * Qmᵀ := by rw [hQm_mul, Matrix.mul_one]
          _ = (Qm * D * Qmᵀ)ᴴ * (Qm * D * Qmᵀ) := by
              simp only [Matrix.conjTranspose_mul, hD_conj, Matrix.mul_assoc]
          _ = Θᴴ * Θ := by rw [← hΘ]
          _ = 1 := hΘ_unit
      calc
        D * D = (Qmᵀ * (Qmᵀ)ᴴ) * (D * D) * (Qmᵀ * (Qmᵀ)ᴴ) := by
            rw [hQt_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Qmᵀ * ((Qmᵀ)ᴴ * (D * D) * Qmᵀ) * (Qmᵀ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = Qmᵀ * 1 * (Qmᵀ)ᴴ := by rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hQt_mul]
    have hD_one : D = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hdiag := congrFun (congrFun hD_sq i) i
        have h1 : (D * D) i i = (d i : ℂ) * (d i : ℂ) := by
          simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [h1, Matrix.one_apply_eq] at hdiag
        have hre : d i * d i = 1 := by
          have h2 := congrArg Complex.re hdiag
          simpa using h2
        have hd_one : d i = 1 := by
          have h0 := hd_nonneg i
          nlinarith
        simp [D, hd_one]
      · simp [D, hij]
    refine ⟨Q, ?_⟩
    rw [hΘ]
    change Qm * D * Qmᵀ = Qm * Qmᵀ
    rw [hD_one, Matrix.mul_one]
  · rintro ⟨Q, rfl⟩
    exact isPassiveLosslessBDRIS_mul_transpose Q

/-- Interference leakage objective parameterized over `Q` via `Θ = Q * Qᵀ` (Equation (6)). -/
def unitaryIlCost {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ch.ilCost (Q * Qᵀ)

theorem unitaryIlCost_def {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    unitaryIlCost ch Q = ch.ilCost (Q * Qᵀ) := by
  unfold unitaryIlCost; rfl

@[simp]
theorem unitaryIlCost_nonneg {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    0 ≤ unitaryIlCost ch Q :=
  ch.ilCost_nonneg _

/-- Every passive lossless reciprocal BD-RIS achieves the same interference leakage as some
unitary factor `Q ∈ U(M)`. -/
theorem exists_unitaryGroup_ilCost_eq {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) {Θ : Matrix (Fin M) (Fin M) ℂ}
    (hΘ : IsPassiveLosslessBDRIS Θ) :
    ∃ Q : Matrix.unitaryGroup (Fin M) ℂ,
      ch.ilCost Θ = unitaryIlCost ch Q := by
  obtain ⟨Q, rfl⟩ := (isPassiveLosslessBDRIS_iff_exists_unitaryGroup Θ).mp hΘ
  exact ⟨Q, rfl⟩

/-! ### 2. Wirtinger Gradient, Tangent Projection & Geodesic Optimization -/

/-- Unconstrained Euclidean gradient of `IL(Θ)` with respect to `Θ*`:
`G(Θ) = ∑_{k} ∑_{l ≠ k} F_kᴴ * (F_k * Θ * G_lᴴ + H_{lk}) * G_l`. -/
def euclideanThetaGrad {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Θ : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
    (ch.F k)ᴴ * (ch.F k * Θ * (ch.G l)ᴴ + ch.H l k) * ch.G l

theorem euclideanThetaGrad_def {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    euclideanThetaGrad ch Θ =
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
        (ch.F k)ᴴ * (ch.F k * Θ * (ch.G l)ᴴ + ch.H l k) * ch.G l := by
  unfold euclideanThetaGrad; rfl

/-- Literal expression printed in Equation (7) of `arXiv:2503.19547v1` (line 322), which omits
the transpose term from differentiating the second factor `Qᵀ` in `Θ = Q * Qᵀ`. -/
def wirtingerGradPaper {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
    (ch.F k)ᴴ * (ch.F k * Q * Qᵀ * (ch.G l)ᴴ + ch.H l k) * ch.G l * Q.map star

theorem wirtingerGradPaper_def {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    wirtingerGradPaper ch Q =
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
        (ch.F k)ᴴ * (ch.F k * Q * Qᵀ * (ch.G l)ᴴ + ch.H l k) * ch.G l * Q.map star := by
  unfold wirtingerGradPaper; rfl

/-- Exact complex Wirtinger gradient of `J(Q) = IL(Q * Qᵀ)` with respect to `Q*`, obtained by
differentiating both factors in `Θ(Q) = Q * Qᵀ`:
`∇_{Q*} J = (G(Q * Qᵀ) + G(Q * Qᵀ)ᵀ) * Q*`. -/
def wirtingerGrad {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (euclideanThetaGrad ch (Q * Qᵀ) + (euclideanThetaGrad ch (Q * Qᵀ))ᵀ) * Q.map star

theorem wirtingerGrad_def {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    wirtingerGrad ch Q =
      (euclideanThetaGrad ch (Q * Qᵀ) + (euclideanThetaGrad ch (Q * Qᵀ))ᵀ) * Q.map star := by
  unfold wirtingerGrad; rfl

private lemma trace_transpose_mul_conj_eq {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) :
    Complex.re (Aᵀ * B).trace = Complex.re (Aᴴ * B.map star).trace := by
  have h1 : (Aᵀ * B).trace = (Bᵀ * A).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h2 : Complex.re (Bᵀ * A).trace = Complex.re ((Bᵀ * A)ᴴ).trace := by
    rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
  have h3 : (Bᵀ * A)ᴴ = Aᴴ * (Bᵀ)ᴴ := Matrix.conjTranspose_mul Bᵀ A
  have h4 : (Bᵀ)ᴴ = B.map star := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [h1, h2, h3, h4]

private lemma re_trace_effChannel_linear_term {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Q ΔQ : Matrix (Fin M) (Fin M) ℂ) (k l : Fin K) :
    Complex.re
      ((ch.effChannel (Q * Qᵀ) l k)ᴴ *
        (ch.F k * (ΔQ * Qᵀ + Q * ΔQᵀ) * (ch.G l)ᴴ)).trace =
      Complex.re
        (ΔQᴴ * (((ch.F k)ᴴ * (ch.F k * Q * Qᵀ * (ch.G l)ᴴ + ch.H l k) * ch.G l +
          ((ch.F k)ᴴ * (ch.F k * Q * Qᵀ * (ch.G l)ᴴ + ch.H l k) * ch.G l)ᵀ) *
            Q.map star)).trace := by
  let E := ch.F k * Q * Qᵀ * (ch.G l)ᴴ + ch.H l k
  have hE : ch.effChannel (Q * Qᵀ) l k = E := by
    simp only [BDRISChannel.effChannel_def, E, Matrix.mul_assoc]
    abel
  let G := (ch.F k)ᴴ * E * ch.G l
  have hsplit :
      (ch.effChannel (Q * Qᵀ) l k)ᴴ * (ch.F k * (ΔQ * Qᵀ + Q * ΔQᵀ) * (ch.G l)ᴴ) =
        Eᴴ * ch.F k * ΔQ * Qᵀ * (ch.G l)ᴴ + Eᴴ * ch.F k * Q * ΔQᵀ * (ch.G l)ᴴ := by
    rw [hE]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have ht1 :
      Complex.re (Eᴴ * ch.F k * ΔQ * Qᵀ * (ch.G l)ᴴ).trace =
        Complex.re (ΔQᴴ * (G * Q.map star)).trace := by
    have hcyc :
        (Eᴴ * ch.F k * ΔQ * Qᵀ * (ch.G l)ᴴ).trace =
          ((Qᵀ * (ch.G l)ᴴ * Eᴴ * ch.F k) * ΔQ).trace := by
      calc
        (Eᴴ * ch.F k * ΔQ * Qᵀ * (ch.G l)ᴴ).trace
          = ((Eᴴ * ch.F k * ΔQ * Qᵀ) * (ch.G l)ᴴ).trace := rfl
        _ = ((ch.G l)ᴴ * (Eᴴ * ch.F k * ΔQ * Qᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (((ch.G l)ᴴ * Eᴴ * ch.F k * ΔQ) * Qᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Qᵀ * ((ch.G l)ᴴ * Eᴴ * ch.F k * ΔQ)).trace := Matrix.trace_mul_comm _ _
        _ = ((Qᵀ * (ch.G l)ᴴ * Eᴴ * ch.F k) * ΔQ).trace := by simp only [Matrix.mul_assoc]
    have hconj :
        Complex.re (((Qᵀ * (ch.G l)ᴴ * Eᴴ * ch.F k) * ΔQ).trace) =
          Complex.re ((((Qᵀ * (ch.G l)ᴴ * Eᴴ * ch.F k) * ΔQ)ᴴ).trace) := by
      rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
    have hadj :
        ((Qᵀ * (ch.G l)ᴴ * Eᴴ * ch.F k) * ΔQ)ᴴ = ΔQᴴ * (G * Q.map star) := by
      have hQt : (Qᵀ)ᴴ = Q.map star := by
        ext i j
        simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQt,
        Matrix.mul_assoc]
    rw [hcyc, hconj, hadj]
  have ht2 :
      Complex.re (Eᴴ * ch.F k * Q * ΔQᵀ * (ch.G l)ᴴ).trace =
        Complex.re (ΔQᴴ * (Gᵀ * Q.map star)).trace := by
    have hcyc :
        (Eᴴ * ch.F k * Q * ΔQᵀ * (ch.G l)ᴴ).trace =
          (ΔQᵀ * ((ch.G l)ᴴ * Eᴴ * ch.F k * Q)).trace := by
      calc
        (Eᴴ * ch.F k * Q * ΔQᵀ * (ch.G l)ᴴ).trace
          = ((ch.G l)ᴴ * (Eᴴ * ch.F k * Q * ΔQᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (((ch.G l)ᴴ * Eᴴ * ch.F k * Q) * ΔQᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (ΔQᵀ * ((ch.G l)ᴴ * Eᴴ * ch.F k * Q)).trace := Matrix.trace_mul_comm _ _
    rw [hcyc, trace_transpose_mul_conj_eq]
    have hmap_mul : ∀ {m n p : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin p) ℂ),
        (X * Y).map star = X.map star * Y.map star := by
      intro m n p X Y
      ext i j
      simp [Matrix.mul_apply]
    have hmap : (((ch.G l)ᴴ * Eᴴ * ch.F k * Q).map star) = Gᵀ * Q.map star := by
      have hG_t : Gᵀ = (ch.G l)ᵀ * Eᵀ * ((ch.F k)ᴴ)ᵀ := by
        simp only [G, Matrix.transpose_mul, Matrix.mul_assoc]
      have h1 : ((ch.G l)ᴴ).map star = (ch.G l)ᵀ := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      have h2 : (Eᴴ).map star = Eᵀ := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      have h3 : (ch.F k).map star = ((ch.F k)ᴴ)ᵀ := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hG_t, hmap_mul, hmap_mul, hmap_mul, h1, h2, h3]
    rw [hmap]
  rw [hsplit, Matrix.trace_add, Complex.add_re, ht1, ht2]
  simp only [G, E, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

/-- The real Fréchet derivative of `unitaryIlCost ch` at `Q`, mapping `ΔQ` to
`2 * Re tr(ΔQᴴ * wirtingerGrad ch Q)`. -/
def unitaryIlCostFDeriv {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ΔQ ↦ 2 * Complex.re (ΔQᴴ * wirtingerGrad ch Q).trace
      map_add' := fun A B ↦ by
        simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
        ring
      map_smul' := fun r A ↦ by
        have hsmul : (r • A)ᴴ = (r : ℂ) • Aᴴ := by
          ext i j
          simp [Complex.real_smul]
        simp only [hsmul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          RingHom.id_apply]
        ring }

@[simp]
theorem unitaryIlCostFDeriv_apply {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Q ΔQ : Matrix (Fin M) (Fin M) ℂ) :
    unitaryIlCostFDeriv ch Q ΔQ = 2 * Complex.re (ΔQᴴ * wirtingerGrad ch Q).trace := by
  simp [unitaryIlCostFDeriv]

private lemma hasFDerivAt_matrix_mul_rect {m n p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → Matrix (Fin m) (Fin n) ℂ} {g : E → Matrix (Fin n) (Fin p) ℂ}
    {f' : E →L[ℝ] Matrix (Fin m) (Fin n) ℂ} {g' : E →L[ℝ] Matrix (Fin n) (Fin p) ℂ}
    {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ f x * g' v + f' v * g x
          map_add' := fun u v ↦ by
            simp only [map_add, Matrix.mul_add, Matrix.add_mul]
            abel
          map_smul' := fun (r : ℝ) u ↦ by
            simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add] })
      x := by
  let bil : IsBoundedBilinearMap ℝ
      (fun q : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin n) (Fin p) ℂ ↦ q.1 * q.2) :=
    { add_left := fun A₁ A₂ B ↦ Matrix.add_mul A₁ A₂ B
      smul_left := fun r A B ↦ Matrix.smul_mul r A B
      add_right := fun A B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
      smul_right := fun r A B ↦ Matrix.mul_smul A r B
      bound := ⟨1, zero_lt_one, fun A B ↦ by
        simpa using Matrix.linfty_opNorm_mul A B⟩ }
  refine ((bil.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply]
  rfl

/-- Fréchet differentiability of `unitaryIlCost ch` on `Matrix (Fin M) (Fin M) ℂ` over `ℝ`
(Equation (7)). -/
theorem hasFDerivAt_unitaryIlCost {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Q : Matrix (Fin M) (Fin M) ℂ) :
    HasFDerivAt (unitaryIlCost ch) (unitaryIlCostFDeriv ch Q) Q := by
  let transCLM : Matrix (Fin M) (Fin M) ℂ →L[ℝ] Matrix (Fin M) (Fin M) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun r A ↦ by ext i j; simp }
  let quadCLM : Matrix (Fin M) (Fin M) ℂ →L[ℝ] Matrix (Fin M) (Fin M) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ΔQ ↦ Q * ΔQᵀ + ΔQ * Qᵀ
        map_add' := fun A B ↦ by
          simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
          abel
        map_smul' := fun r A ↦ by
          have htr : (r • A)ᵀ = r • Aᵀ := by ext i j; simp
          simp only [htr, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add] }
  have hquad : HasFDerivAt (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X * Xᵀ) quadCLM Q := by
    have hid : HasFDerivAt (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X)
        (ContinuousLinearMap.id ℝ (Matrix (Fin M) (Fin M) ℂ)) Q :=
      (ContinuousLinearMap.id ℝ (Matrix (Fin M) (Fin M) ℂ)).hasFDerivAt
    refine (hasFDerivAt_matrix_mul_rect hid transCLM.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ΔQ ↦ ?_
    rfl
  have hterm : ∀ k : Fin K, ∀ l : Fin K,
      ∃ f' : Matrix (Fin M) (Fin M) ℂ →L[ℝ] ℝ,
        HasFDerivAt (fun X ↦ sqFrobeniusNorm (ch.effChannel (X * Xᵀ) l k)) f' Q ∧
        ∀ ΔQ, f' ΔQ = 2 * Complex.re
          ((ch.effChannel (Q * Qᵀ) l k)ᴴ *
            (ch.F k * (ΔQ * Qᵀ + Q * ΔQᵀ) * (ch.G l)ᴴ)).trace := by
    intro k l
    let liftL : Matrix (Fin M) (Fin M) ℂ →L[ℝ] Matrix (Fin (N_R k)) (Fin (N_T l)) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun Y ↦ ch.F k * Y * (ch.G l)ᴴ
          map_add' := fun A B ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun r A ↦ by
            simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    have heff : HasFDerivAt (fun X ↦ ch.effChannel (X * Xᵀ) l k) (liftL.comp quadCLM) Q := by
      have h1 : HasFDerivAt (fun X ↦ ch.F k * (X * Xᵀ) * (ch.G l)ᴴ) (liftL.comp quadCLM) Q :=
        liftL.hasFDerivAt.comp Q hquad
      have heq : (fun X ↦ ch.effChannel (X * Xᵀ) l k) =
          fun X ↦ ch.F k * (X * Xᵀ) * (ch.G l)ᴴ + ch.H l k := by
        ext X i j
        simp [BDRISChannel.effChannel_def, add_comm]
      rw [heq]
      exact h1.add_const (ch.H l k)
    let conjCLM : Matrix (Fin (N_R k)) (Fin (N_T l)) ℂ →L[ℝ]
        Matrix (Fin (N_T l)) (Fin (N_R k)) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.conjTranspose
          map_add' := Matrix.conjTranspose_add
          map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
    let trReCLM : Matrix (Fin (N_T l)) (Fin (N_T l)) ℂ →L[ℝ] ℝ :=
      Complex.reCLM.comp
        (LinearMap.toContinuousLinearMap
          { toFun := Matrix.trace
            map_add' := Matrix.trace_add
            map_smul' := fun r A ↦ by simp })
    let E0 := ch.effChannel (Q * Qᵀ) l k
    let E' := liftL.comp quadCLM
    have hconj : HasFDerivAt (fun X ↦ (ch.effChannel (X * Xᵀ) l k)ᴴ) (conjCLM.comp E') Q :=
      conjCLM.hasFDerivAt.comp Q heff
    let prodCLM : Matrix (Fin M) (Fin M) ℂ →L[ℝ] Matrix (Fin (N_T l)) (Fin (N_T l)) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun ΔQ ↦ E0ᴴ * E' ΔQ + (E' ΔQ)ᴴ * E0
          map_add' := fun A B ↦ by
            simp only [map_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
            abel
          map_smul' := fun (r : ℝ) A ↦ by
            ext i j
            simp [Complex.real_smul] }
    have hprod : HasFDerivAt
        (fun X ↦ (ch.effChannel (X * Xᵀ) l k)ᴴ * ch.effChannel (X * Xᵀ) l k)
        prodCLM Q := by
      refine (hasFDerivAt_matrix_mul_rect hconj heff).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ΔQ ↦ ?_
      rfl
    refine ⟨trReCLM.comp prodCLM, ?_, ?_⟩
    · have hfn :
          (fun X ↦ sqFrobeniusNorm (ch.effChannel (X * Xᵀ) l k)) =
            (trReCLM ∘ fun X ↦ (ch.effChannel (X * Xᵀ) l k)ᴴ * ch.effChannel (X * Xᵀ) l k) := by
        funext X
        simp [sqFrobeniusNorm_def, trReCLM, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
      rw [hfn]
      exact trReCLM.hasFDerivAt.comp Q hprod
    · intro ΔQ
      have hE' : E' ΔQ = ch.F k * (ΔQ * Qᵀ + Q * ΔQᵀ) * (ch.G l)ᴴ := by
        simp [E', liftL, quadCLM, add_comm]
      have hconj_tr :
          Complex.re ((E' ΔQ)ᴴ * E0).trace = Complex.re (E0ᴴ * E' ΔQ).trace := by
        have hc : ((E' ΔQ)ᴴ * E0).trace = star (E0ᴴ * E' ΔQ).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
        rw [hc, RCLike.star_def, Complex.conj_re]
      simp only [ContinuousLinearMap.comp_apply, prodCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, trReCLM,
        Complex.reCLM_apply, Matrix.trace_add, Complex.add_re]
      rw [hconj_tr, hE']
      ring
  choose f' hf'_deriv hf'_eval using hterm
  have hsum : HasFDerivAt (unitaryIlCost ch)
      (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, f' k l) Q := by
    have hfn : unitaryIlCost ch =
        ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
          fun X ↦ sqFrobeniusNorm (ch.effChannel (X * Xᵀ) l k) := by
      ext X
      simp [unitaryIlCost_def, BDRISChannel.ilCost_def]
    rw [hfn]
    exact HasFDerivAt.sum fun k _ ↦ HasFDerivAt.sum fun l _ ↦ hf'_deriv k l
  have hclm_eq :
      (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, f' k l) = unitaryIlCostFDeriv ch Q := by
    ext ΔQ
    simp only [FunLike.coe_sum, Finset.sum_apply, hf'_eval, unitaryIlCostFDeriv_apply,
      re_trace_effChannel_linear_term, wirtingerGrad_def, euclideanThetaGrad_def]
    simp_rw [← Finset.mul_sum, Matrix.transpose_sum, ← Finset.sum_add_distrib,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_assoc]
  rwa [hclm_eq] at hsum

/-- Erratum witness for Equation (7) of `arXiv:2503.19547v1` (line 322): on a 2-user SISO
channel with $M = 2$ BD-RIS elements, the unsymmetrized expression `wirtingerGradPaper`
disagrees with the true directional derivative of `unitaryIlCost` at `Q = 1`. -/
theorem exists_wirtingerGradPaper_fderiv_ne :
    ∃ (ch : BDRISChannel 2 2 (fun _ ↦ 1) (fun _ ↦ 1))
      (Q ΔQ : Matrix (Fin 2) (Fin 2) ℂ),
      unitaryIlCostFDeriv ch Q ΔQ ≠
        2 * Complex.re (ΔQᴴ * wirtingerGradPaper ch Q).trace := by
  let ch : BDRISChannel 2 2 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { H := fun l k ↦ if l = 1 ∧ k = 0 then 1 else 0
      G := fun l ↦ if l = 1 then !![0, 1] else 0
      F := fun k ↦ if k = 0 then !![1, 0] else 0 }
  let ΔQ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  refine ⟨ch, 1, ΔQ, ?_⟩
  have htrue : unitaryIlCostFDeriv ch 1 ΔQ = 2 := by
    simp [unitaryIlCostFDeriv_apply, wirtingerGrad_def, euclideanThetaGrad_def,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.trace, Matrix.diag_apply, ch, ΔQ]
  have hpaper : 2 * Complex.re (ΔQᴴ * wirtingerGradPaper ch 1).trace = 0 := by
    simp [wirtingerGradPaper_def, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Matrix.trace, Matrix.diag_apply, ch, ΔQ]
  rw [htrue, hpaper]
  norm_num

/-- Riemannian projection of the unconstrained Wirtinger gradient onto the Lie algebra
$\mathfrak{u}(M)$ of skew-Hermitian matrices at $\mathbf{Q}$ (Equation (8)):
`B_skew = (1 / 2) • ((∇_{Q*} J)ᴴ * Q - Qᴴ * (∇_{Q*} J))`. -/
def skewTangentDir {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ((1 / 2 : ℂ)) • ((wirtingerGrad ch Q)ᴴ * Q - Qᴴ * wirtingerGrad ch Q)

theorem skewTangentDir_def {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (Q : Matrix (Fin M) (Fin M) ℂ) :
    skewTangentDir ch Q =
      ((1 / 2 : ℂ)) • ((wirtingerGrad ch Q)ᴴ * Q - Qᴴ * wirtingerGrad ch Q) := by
  unfold skewTangentDir; rfl

/-- `skewTangentDir ch Q` is always skew-Hermitian (`Bᴴ = -B`). -/
theorem skewTangentDir_isSkewHermitian {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Q : Matrix (Fin M) (Fin M) ℂ) :
    (skewTangentDir ch Q)ᴴ = -skewTangentDir ch Q := by
  simp only [skewTangentDir_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf, ← smul_neg, neg_sub]

/-- Compatibility of `skewTangentDir` with the canonical Riemannian metric
`⟨Δ₁, Δ₂⟩ = 2 Re tr(Δ₁ᴴ Δ₂)` on `U(M)`: for `Q ∈ U(M)` and `Bᴴ = -B`,
`2 Re tr((Q * B)ᴴ * ∇_{Q*} J) = -2 Re tr(Bᴴ * B_skew)`. -/
theorem riemannian_inner_eq {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Q : Matrix.unitaryGroup (Fin M) ℂ)
    {B : Matrix (Fin M) (Fin M) ℂ} (hB : Bᴴ = -B) :
    2 * Complex.re (((Q : Matrix (Fin M) (Fin M) ℂ) * B)ᴴ * wirtingerGrad ch Q).trace =
      -2 * Complex.re (Bᴴ * skewTangentDir ch Q).trace := by
  let Qm : Matrix (Fin M) (Fin M) ℂ := Q
  let G := wirtingerGrad ch Qm
  have h1 : (Qm * B)ᴴ * G = (-B) * (Qmᴴ * G) := by
    rw [Matrix.conjTranspose_mul, hB, Matrix.mul_assoc]
  have h2 : Complex.re (B * (Gᴴ * Qm)).trace = -Complex.re (B * (Qmᴴ * G)).trace := by
    have hconj :
        (B * (Gᴴ * Qm)).trace = star ((B * (Gᴴ * Qm))ᴴ).trace := by
      rw [Matrix.trace_conjTranspose, star_star]
    have hadj : (B * (Gᴴ * Qm))ᴴ = (Qmᴴ * G) * (-B) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB,
        Matrix.mul_assoc]
    rw [hconj, hadj, RCLike.star_def, Complex.conj_re, Matrix.trace_mul_comm,
      Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have h3 :
      Bᴴ * skewTangentDir ch Qm =
        ((1 / 2 : ℂ)) • ((-B) * (Gᴴ * Qm) - (-B) * (Qmᴴ * G)) := by
    simp only [skewTangentDir_def, G, Qm, hB, Matrix.mul_smul, Matrix.mul_sub]
  rw [h3, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  norm_num [Matrix.trace_sub, Complex.sub_re, h1, h2, hB, Matrix.neg_mul,
    Matrix.trace_neg, Complex.neg_re]
  dsimp only [Qm, G]
  rw [Matrix.mul_assoc]
  ring

/-- Vanishing of `skewTangentDir ch Q` characterizes Riemannian stationarity on `U(M)`. -/
theorem skewTangentDir_eq_zero_iff_stationary {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Q : Matrix.unitaryGroup (Fin M) ℂ) :
    skewTangentDir ch Q = 0 ↔
      ∀ B : Matrix (Fin M) (Fin M) ℂ, Bᴴ = -B →
        unitaryIlCostFDeriv ch Q ((Q : Matrix (Fin M) (Fin M) ℂ) * B) = 0 := by
  constructor
  · intro h0 B hB
    rw [unitaryIlCostFDeriv_apply, riemannian_inner_eq ch Q hB, h0]
    simp
  · intro hstat
    have h := hstat (skewTangentDir ch Q) (skewTangentDir_isSkewHermitian ch Q)
    rw [unitaryIlCostFDeriv_apply, riemannian_inner_eq ch Q (skewTangentDir_isSkewHermitian ch Q),
      ← sqFrobeniusNorm_def] at h
    have hnorm : sqFrobeniusNorm (skewTangentDir ch Q) = 0 := by linarith
    exact (sqFrobeniusNorm_eq_zero_iff _).mp hnorm

/-- The matrix exponential of a real multiple of a skew-Hermitian matrix is unitary. -/
theorem exp_smul_mem_unitaryGroup {M : ℕ} (μ : ℝ) {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : Bᴴ = -B) :
    NormedSpace.exp ((μ : ℂ) • B) ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  let X : Matrix (Fin M) (Fin M) ℂ := (μ : ℂ) • B
  have hX : Xᴴ = -X := by
    simp [X, Matrix.conjTranspose_smul, hB, smul_neg]
  have hcomm : Commute X (-X) := Commute.neg_right (Commute.refl X)
  rw [Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hX, ← Matrix.exp_add_of_commute X (-X) hcomm,
    add_neg_cancel, NormedSpace.exp_zero]

/-- Riemannian geodesic update on `U(M)` (Equation (9), Algorithm 1 `\label{alg:BDRISopt}`):
`Q_next = Q * exp(μ • B_skew)`. -/
def geodesicStep {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (μ : ℝ) (Q : Matrix.unitaryGroup (Fin M) ℂ) : Matrix.unitaryGroup (Fin M) ℂ :=
  Q * ⟨NormedSpace.exp ((μ : ℂ) • skewTangentDir ch Q),
    exp_smul_mem_unitaryGroup μ (skewTangentDir_isSkewHermitian ch Q)⟩

theorem geodesicStep_val {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R)
    (μ : ℝ) (Q : Matrix.unitaryGroup (Fin M) ℂ) :
    (geodesicStep ch μ Q : Matrix (Fin M) (Fin M) ℂ) =
      (Q : Matrix (Fin M) (Fin M) ℂ) * NormedSpace.exp ((μ : ℂ) • skewTangentDir ch Q) := by
  unfold geodesicStep; rfl

/-- Every geodesic iterate produces a passive lossless reciprocal BD-RIS scattering matrix. -/
theorem isPassiveLosslessBDRIS_geodesicStep_bdris {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (μ : ℝ) (Q : Matrix.unitaryGroup (Fin M) ℂ) :
    IsPassiveLosslessBDRIS
      ((geodesicStep ch μ Q : Matrix (Fin M) (Fin M) ℂ) *
        (geodesicStep ch μ Q : Matrix (Fin M) (Fin M) ℂ)ᵀ) :=
  isPassiveLosslessBDRIS_mul_transpose (geodesicStep ch μ Q)

/-- Along the Riemannian geodesic `μ ↦ Q * exp(μ • B_skew)`, the initial slope at `μ = 0` is
`-2 * ‖B_skew‖_F^2`. -/
theorem hasDerivAt_unitaryIlCost_geodesicStep_zero {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Q : Matrix.unitaryGroup (Fin M) ℂ) :
    HasDerivAt (fun μ : ℝ ↦ unitaryIlCost ch (geodesicStep ch μ Q))
      (-2 * sqFrobeniusNorm (skewTangentDir ch Q)) 0 := by
  let B := skewTangentDir ch Q
  have hexp : HasFDerivAt (fun μ : ℝ ↦ NormedSpace.exp ((μ : ℂ) • B))
      ((1 : ℝ →L[ℝ] ℝ).smulRight B) 0 := by
    have h0 := hasFDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_smul] at h0
    have hfn : (fun μ : ℝ ↦ NormedSpace.exp (μ • B)) =
        fun μ : ℝ ↦ NormedSpace.exp ((μ : ℂ) • B) := by
      funext μ
      congr 1
    exact hfn ▸ h0
  let leftMulCLM : Matrix (Fin M) (Fin M) ℂ →L[ℝ] Matrix (Fin M) (Fin M) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (Q : Matrix (Fin M) (Fin M) ℂ) * X
        map_add' := fun A B ↦ Matrix.mul_add _ A B
        map_smul' := fun r A ↦ Matrix.mul_smul _ r A }
  have hcurve : HasFDerivAt (fun μ : ℝ ↦ (geodesicStep ch μ Q : Matrix (Fin M) (Fin M) ℂ))
      (leftMulCLM.comp ((1 : ℝ →L[ℝ] ℝ).smulRight B)) 0 := by
    have h1 := leftMulCLM.hasFDerivAt.comp (0 : ℝ) hexp
    have hfn : (leftMulCLM ∘ fun μ : ℝ ↦ NormedSpace.exp ((μ : ℂ) • B)) =
        fun μ : ℝ ↦ (geodesicStep ch μ Q : Matrix (Fin M) (Fin M) ℂ) := by
      funext μ
      simp [geodesicStep_val, leftMulCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, B]
    rwa [hfn] at h1
  have hstep0 : (geodesicStep ch 0 Q : Matrix (Fin M) (Fin M) ℂ) = Q := by
    simp [geodesicStep_val]
  have hf0 : HasFDerivAt (unitaryIlCost ch) (unitaryIlCostFDeriv ch Q) (geodesicStep ch 0 Q) := by
    rw [hstep0]
    exact hasFDerivAt_unitaryIlCost ch Q
  have hcomp := hf0.comp (0 : ℝ) hcurve
  have hval :
      ((unitaryIlCostFDeriv ch Q).comp (leftMulCLM.comp ((1 : ℝ →L[ℝ] ℝ).smulRight B))) 1 =
        -2 * sqFrobeniusNorm (skewTangentDir ch Q) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, leftMulCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, unitaryIlCostFDeriv_apply]
    dsimp only [B]
    rw [riemannian_inner_eq ch Q (skewTangentDir_isSkewHermitian ch Q), ← sqFrobeniusNorm_def]
  exact hval ▸ hcomp.hasDerivAt

/-- Strict descent guarantee for Algorithm 1: at any non-stationary
`Q ∈ U(M)` (`skewTangentDir ch Q ≠ 0`), there exists a step size `μ > 0` strictly decreasing
the interference leakage. -/
theorem exists_geodesicStep_lt_of_skewTangentDir_ne_zero {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Q : Matrix.unitaryGroup (Fin M) ℂ)
    (hne : skewTangentDir ch Q ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧
      unitaryIlCost ch (geodesicStep ch μ Q) < unitaryIlCost ch Q := by
  let B := skewTangentDir ch Q
  have hpos : 0 < sqFrobeniusNorm B :=
    lt_of_le_of_ne (sqFrobeniusNorm_nonneg B)
      (Ne.symm ((sqFrobeniusNorm_eq_zero_iff B).not.mpr hne))
  have hderiv := hasDerivAt_unitaryIlCost_geodesicStep_zero ch Q
  rw [hasDerivAt_iff_hasFDerivAt] at hderiv
  have ho := hderiv.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  have hev := ho hpos
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have hdist := hball (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have h0 : geodesicStep ch 0 Q = Q := by
    ext i j
    simp [geodesicStep_val]
  simp only [h0, sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hdist
  have habs := (abs_le.mp hdist).2
  have hprod_neg : -sqFrobeniusNorm B * (δ / 2) < 0 := by nlinarith [half_pos hδ]
  linarith

/-! ### 3. Commutation Matrix, Relaxed QCQP & Optimal Unitary Projection -/

/-- Vectorization `vec(Θ)` stacking entries `(i, j)` of an `M × M` matrix. -/
def matVec {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) : Fin M × Fin M → ℂ :=
  fun p ↦ Θ p.1 p.2

/-- Inverse matricization `unvec(r)` reconstructing an `M × M` matrix from `r`. -/
def unvecSqMat {M : ℕ} (r : Fin M × Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j ↦ r (i, j)

@[simp]
theorem matVec_unvecSqMat {M : ℕ} (r : Fin M × Fin M → ℂ) :
    matVec (unvecSqMat r) = r := by
  unfold matVec unvecSqMat; rfl

@[simp]
theorem unvecSqMat_matVec {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) :
    unvecSqMat (matVec Θ) = Θ := by
  unfold unvecSqMat matVec; rfl

/-- The $M^2 \times M^2$ commutation matrix $\mathbf{P}$ swapping `(j, i) ↔ (i, j)`
(Equation (11)). -/
def commutationMatrix (M : ℕ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  fun p q ↦ if p = (q.2, q.1) then 1 else 0

theorem commutationMatrix_apply (M : ℕ) (p q : Fin M × Fin M) :
    commutationMatrix M p q = if p = (q.2, q.1) then 1 else 0 := by
  unfold commutationMatrix; rfl

@[simp]
theorem commutationMatrix_mulVec (M : ℕ) (r : Fin M × Fin M → ℂ) (p : Fin M × Fin M) :
    ((commutationMatrix M) *ᵥ r) p = r (p.2, p.1) := by
  simp only [Matrix.mulVec, dotProduct, commutationMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · simp
  · intro q _ hq
    have hne : p ≠ (q.2, q.1) := fun h ↦ hq (by cases p; cases q; simp_all)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Equation (11): `P *ᵥ vec(Θ) = vec(Θᵀ)`. -/
theorem commutationMatrix_mulVec_matVec {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) :
    commutationMatrix M *ᵥ matVec Θ = matVec Θᵀ := by
  ext ⟨i, j⟩
  simp [matVec]

/-- The commutation matrix is an involution: `P * P = 1`. -/
theorem commutationMatrix_sq (M : ℕ) :
    commutationMatrix M * commutationMatrix M = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.mul_apply, commutationMatrix_apply, Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single (j₁, i₁)]
  · by_cases h : i₁ = i₂ ∧ j₁ = j₂
    · simp [h]
    · have h' : ¬ (j₁ = j₂ ∧ i₁ = i₂) := fun ⟨a, b⟩ ↦ h ⟨b, a⟩
      simp [h, h']
  · intro q _ hq
    have hne : ¬ (i₁ = q.2 ∧ j₁ = q.1) := fun ⟨a, b⟩ ↦ hq (Prod.ext b.symm a.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The commutation matrix is Hermitian (`Pᴴ = P`). -/
theorem commutationMatrix_isHermitian (M : ℕ) :
    (commutationMatrix M).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.conjTranspose_apply, commutationMatrix_apply, Prod.ext_iff]
  by_cases h : i₁ = j₂ ∧ j₁ = i₂
  · simp [h]
  · have h' : ¬ (i₂ = j₁ ∧ j₂ = i₁) := fun ⟨a, b⟩ ↦ h ⟨b.symm, a.symm⟩
    simp [h, h']

/-- Linear characterization of matrix symmetry via `ker (I - P)` (Equation (11)). -/
theorem isSymm_iff_one_sub_commutationMatrix_mulVec_eq_zero {M : ℕ}
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    Θ.IsSymm ↔ (1 - commutationMatrix M) *ᵥ matVec Θ = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, commutationMatrix_mulVec_matVec]
  constructor
  · intro h
    rw [h]
  · intro h
    ext i j
    have hij := congrFun h (j, i)
    simpa [matVec] using hij

/-- Upper-triangular index type `{(i, j) : Fin M × Fin M | i ≤ j}` of cardinality `M(M+1)/2`. -/
abbrev UpperTriIdx (M : ℕ) :=
  {p : Fin M × Fin M // p.1 ≤ p.2}

/-- The dimension of the space of symmetric `M × M` matrices is `M * (M + 1) / 2`. -/
theorem card_upperTriIdx (M : ℕ) :
    Fintype.card (UpperTriIdx M) = M * (M + 1) / 2 := by
  rw [Fintype.card_subtype]
  have hdecomp :
      (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≤ p.2) =
        Finset.univ.biUnion fun j : Fin M ↦ (Finset.Iic j).image (fun i ↦ (i, j)) := by
    ext ⟨i, j⟩
    simp
  have hinj : ∀ j : Fin M, Set.InjOn (fun i : Fin M ↦ (i, j)) (Finset.Iic j) :=
    fun j _ _ _ _ h ↦ (Prod.ext_iff.mp h).1
  rw [hdecomp, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injOn (hinj _),
      Fin.card_Iic, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have hsum : ∑ x : Fin M, (x : ℕ) = M * (M - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) M, Finset.sum_range_id]
    rw [hsum]
    cases M with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      have hmul : (n + 1) * (n + 1 + 1) = 2 * (n + 1) + (n + 1) * n := by ring
      rw [hmul, Nat.mul_add_div (by norm_num : 0 < 2)]
      omega
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_Iic]
    rintro _ ⟨i₁, _, rfl⟩ ⟨i₂, _, h⟩
    exact hne (Prod.ext_iff.mp h).2.symm

/-- Canonical orthonormal basis matrix `N` for `ker (1 - commutationMatrix M)` (Equation (12)):
diagonal basis vectors have entry `1` at `(i, i)`, and off-diagonal basis vectors `(i, j)`
(`i < j`) have entries `1 / √2` at `(i, j)` and `(j, i)`. -/
def symmBasisMatrix (M : ℕ) : Matrix (Fin M × Fin M) (UpperTriIdx M) ℂ :=
  fun p q ↦
    if q.1.1 = q.1.2 then
      if p = q.1 then 1 else 0
    else if p = q.1 ∨ p = (q.1.2, q.1.1) then
      ((Real.sqrt 2 : ℂ))⁻¹
    else 0

theorem symmBasisMatrix_apply (M : ℕ) (p : Fin M × Fin M) (q : UpperTriIdx M) :
    symmBasisMatrix M p q =
      if q.1.1 = q.1.2 then
        if p = q.1 then 1 else 0
      else if p = q.1 ∨ p = (q.1.2, q.1.1) then
        ((Real.sqrt 2 : ℂ))⁻¹
      else 0 := by
  unfold symmBasisMatrix; rfl

private lemma symmBasisMatrix_support_eq {M : ℕ} {p : Fin M × Fin M} {q₁ q₂ : UpperTriIdx M}
    (h1 : symmBasisMatrix M p q₁ ≠ 0) (h2 : symmBasisMatrix M p q₂ ≠ 0) :
    q₁ = q₂ := by
  obtain ⟨⟨i₁, j₁⟩, hq₁⟩ := q₁
  obtain ⟨⟨i₂, j₂⟩, hq₂⟩ := q₂
  have hp1 : p = (i₁, j₁) ∨ p = (j₁, i₁) := by
    by_cases hd : i₁ = j₁
    · simp only [symmBasisMatrix_apply, hd, ↓reduceIte, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, Classical.not_not] at h1
      exact Or.inl (by simpa [hd] using h1)
    · simp only [symmBasisMatrix_apply, hd, ↓reduceIte, ne_eq, ite_eq_right_iff] at h1
      by_contra hnot
      exact h1 (fun hp ↦ absurd hp hnot)
  have hp2 : p = (i₂, j₂) ∨ p = (j₂, i₂) := by
    by_cases hd : i₂ = j₂
    · simp only [symmBasisMatrix_apply, hd, ↓reduceIte, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, Classical.not_not] at h2
      exact Or.inl (by simpa [hd] using h2)
    · simp only [symmBasisMatrix_apply, hd, ↓reduceIte, ne_eq, ite_eq_right_iff] at h2
      by_contra hnot
      exact h2 (fun hp ↦ absurd hp hnot)
  apply Subtype.ext
  rcases hp1 with rfl | rfl <;> rcases hp2 with h | h
  · exact h
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    exact Prod.ext (le_antisymm hq₁ hq₂) (le_antisymm hq₂ hq₁)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    exact Prod.ext (le_antisymm hq₁ hq₂) (le_antisymm hq₂ hq₁)
  · obtain ⟨h_a, h_b⟩ := Prod.ext_iff.mp h
    exact Prod.ext h_b h_a

/-- Orthonormality of the symmetric basis matrix: `Nᴴ * N = 1`. -/
theorem symmBasisMatrix_conjTranspose_mul_self (M : ℕ) :
    (symmBasisMatrix M)ᴴ * symmBasisMatrix M = 1 := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases hq : q₁ = q₂
  · subst hq
    by_cases hd : q₁.1.1 = q₁.1.2
    · rw [Finset.sum_eq_single q₁.1]
      · simp [symmBasisMatrix_apply, hd]
      · intro p _ hp
        simp [symmBasisMatrix_apply, hd, hp]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hne_swap : q₁.1 ≠ (q₁.1.2, q₁.1.1) := fun h ↦
        hd (congrArg Prod.fst h)
      have hsum :
          ∑ p : Fin M × Fin M, star (symmBasisMatrix M p q₁) * symmBasisMatrix M p q₁ =
            star (symmBasisMatrix M q₁.1 q₁) * symmBasisMatrix M q₁.1 q₁ +
              star (symmBasisMatrix M (q₁.1.2, q₁.1.1) q₁) *
                symmBasisMatrix M (q₁.1.2, q₁.1.1) q₁ := by
        rw [← Finset.sum_subset (s₁ := {q₁.1, (q₁.1.2, q₁.1.1)}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne_swap]
        · intro p _ hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [symmBasisMatrix_apply, hd, hp.1, hp.2]
      rw [hsum]
      simp only [symmBasisMatrix_apply, hd, ↓reduceIte, or_true, true_or]
      have hsqrt : star ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
        have hst : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
          simp
        rw [hst]
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      rw [hsqrt]
      norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases h1 : symmBasisMatrix M p q₁ = 0
    · simp [h1]
    · have h2 : symmBasisMatrix M p q₂ = 0 := by
        by_contra h2
        exact hq (symmBasisMatrix_support_eq h1 h2)
      simp [h2]

/-- The image of `symmBasisMatrix M` equals `ker (1 - commutationMatrix M)` (Equation (12)). -/
theorem mem_range_mulVec_symmBasisMatrix_iff {M : ℕ} (r : Fin M × Fin M → ℂ) :
    (∃ x : UpperTriIdx M → ℂ, symmBasisMatrix M *ᵥ x = r) ↔
      (1 - commutationMatrix M) *ᵥ r = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    ext ⟨i, j⟩
    rw [commutationMatrix_mulVec]
    simp only [Matrix.mulVec, dotProduct, symmBasisMatrix_apply]
    refine Finset.sum_congr (M := ℂ) rfl fun q _ ↦ ?_
    obtain ⟨⟨a, b⟩, hq⟩ := q
    by_cases hd : a = b
    · simp [hd, and_comm]
    · have hiff :
          (i = a ∧ j = b ∨ i = b ∧ j = a) ↔
            (j = a ∧ i = b ∨ j = b ∧ i = a) := by
        tauto
      simp [hd, hiff]
  · intro hr
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hr
    let x : UpperTriIdx M → ℂ := fun q ↦
      if q.1.1 = q.1.2 then r q.1 else (Real.sqrt 2 : ℂ) * r q.1
    refine ⟨x, ?_⟩
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, symmBasisMatrix_apply, x]
    by_cases hij : i = j
    · subst hij
      let q₀ : UpperTriIdx M := ⟨(i, i), le_refl i⟩
      rw [Finset.sum_eq_single q₀]
      · simp [q₀]
      · intro q _ hq
        obtain ⟨⟨a, b⟩, hq'⟩ := q
        by_cases hd : a = b
        · simp only [hd, ↓reduceIte, Prod.mk.injEq]
          split_ifs with h1
          · obtain ⟨ha, hb⟩ := h1
            subst a b
            exact absurd rfl hq
          · simp
        · simp only [hd, ↓reduceIte, Prod.mk.injEq]
          split_ifs with h1
          · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> { subst a b; exact absurd rfl hd }
          · simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    · let p₀ : Fin M × Fin M := if i ≤ j then (i, j) else (j, i)
      have hp₀ : p₀.1 ≤ p₀.2 := by
        by_cases hle : i ≤ j
        · simp [p₀, hle]
        · simp [p₀, hle, le_of_not_ge hle]
      let q₀ : UpperTriIdx M := ⟨p₀, hp₀⟩
      have hd₀ : q₀.1.1 ≠ q₀.1.2 := by
        by_cases hle : i ≤ j <;> simp [q₀, p₀, hle, hij, Ne.symm hij]
      have hmem₀ : (i, j) = q₀.1 ∨ (i, j) = (q₀.1.2, q₀.1.1) := by
        by_cases hle : i ≤ j <;> simp [q₀, p₀, hle]
      have hr_eq : r q₀.1 = r (i, j) := by
        by_cases hle : i ≤ j
        · simp [q₀, p₀, hle]
        · have hsym := congrFun hr (i, j)
          simp only [commutationMatrix_mulVec] at hsym
          simpa [q₀, p₀, hle] using hsym.symm
      rw [Finset.sum_eq_single q₀]
      · simp only [hd₀, ↓reduceIte, hmem₀, hr_eq]
        have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
        field_simp [hsqrt]
      · intro q _ hq
        obtain ⟨⟨a, b⟩, hq'⟩ := q
        by_cases hd : a = b
        · simp only [hd, ↓reduceIte, Prod.mk.injEq]
          split_ifs with h1
          · obtain ⟨ha, hb⟩ := h1
            exact absurd (ha.trans hb.symm) hij
          · simp
        · simp only [hd, ↓reduceIte, Prod.mk.injEq]
          split_ifs with h1
          · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · subst ha hb
              by_cases hle : i ≤ j
              · exact absurd (Subtype.ext (by simp [q₀, p₀, hle])) hq
              · exact absurd hq' hle
            · subst ha hb
              by_cases hle : i ≤ j
              · exact absurd (le_antisymm hle hq') hij
              · exact absurd (Subtype.ext (by simp [q₀, p₀, hle])) hq
          · simp
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- Linear coefficient vector `s = vec(∑_{l ≠ k} F_kᴴ H_{lk} G_l)` in Equation (10a). -/
def ilLinearVec {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    Fin M × Fin M → ℂ :=
  matVec (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, (ch.F k)ᴴ * ch.H l k * ch.G l)

/-- Quadratic Hessian matrix `Σ = ∑_{l ≠ k} (G_lᵀ G_l*) ⊗ (F_kᴴ F_k)` in Equation (10a). -/
def ilSigmaMat {K M : ℕ} {N_T N_R : Fin K → ℕ} (ch : BDRISChannel K M N_T N_R) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  fun p q ↦
    ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
      ((ch.G l)ᵀ * (ch.G l).map star) p.2 q.2 * ((ch.F k)ᴴ * ch.F k) p.1 q.1

private lemma re_dotProduct_ilSigmaMat_eq_sum {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    Complex.re (star (matVec Θ) ⬝ᵥ (ilSigmaMat ch *ᵥ matVec Θ)) =
      ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
        sqFrobeniusNorm (ch.F k * Θ * (ch.G l)ᴴ) := by
  have hterm : ∀ k l : Fin K,
      sqFrobeniusNorm (ch.F k * Θ * (ch.G l)ᴴ) =
        Complex.re (∑ p : Fin M × Fin M, ∑ q : Fin M × Fin M,
          star (Θ p.1 p.2) *
            (((ch.G l)ᵀ * (ch.G l).map star) p.2 q.2 * ((ch.F k)ᴴ * ch.F k) p.1 q.1) *
            Θ q.1 q.2) := by
    intro k l
    rw [sqFrobeniusNorm_def]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.map_apply, star_sum, star_mul', star_star,
      Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    -- LHS indices: (b, a, j₂, i₂, j₁, i₁); RHS indices: (i₁, j₁, i₂, j₂, a, b)
    conv_lhs => arg 2; ext b; arg 2; ext a; arg 2; ext j₂; arg 2; ext i₂; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; arg 2; ext a; arg 2; ext j₂; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℂ) rfl fun i₁ _ ↦ ?_
    conv_lhs => arg 2; ext b; arg 2; ext a; arg 2; ext j₂; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℂ) rfl fun j₁ _ ↦ ?_
    conv_lhs => arg 2; ext b; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℂ) rfl fun i₂ _ ↦ ?_
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℂ) rfl fun j₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℂ) rfl fun a _ ↦ ?_
    refine Finset.sum_congr (M := ℂ) rfl fun b _ ↦ ?_
    ring
  simp only [hterm, ← Complex.re_sum, dotProduct, Matrix.mulVec, ilSigmaMat, matVec]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  -- LHS indices: (p, q, k, l); RHS indices: (k, l, p, q)
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℂ) rfl fun k _ ↦ ?_
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℂ) rfl fun l _ ↦ ?_
  refine Finset.sum_congr (M := ℂ) rfl fun p _ ↦ ?_
  refine Finset.sum_congr (M := ℂ) rfl fun q _ ↦ ?_
  simp only [Pi.star_apply, matVec]
  ring

private lemma ilSigmaMat_isHermitian {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) :
    (ilSigmaMat ch).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, ilSigmaMat, star_sum, star_mul']
  refine Finset.sum_congr (M := ℂ) rfl fun k _ ↦
    Finset.sum_congr (M := ℂ) rfl fun l _ ↦ ?_
  have h1 : star (((ch.G l)ᵀ * (ch.G l).map star) q.2 p.2) =
      ((ch.G l)ᵀ * (ch.G l).map star) p.2 q.2 := by
    simp [Matrix.mul_apply, mul_comm]
  have h2 : star (((ch.F k)ᴴ * ch.F k) q.1 p.1) =
      ((ch.F k)ᴴ * ch.F k) p.1 q.1 := by
    simp [Matrix.mul_apply, mul_comm]
  rw [h1, h2]

/-- Vectorized quadratic expansion of `IL(Θ)` (Equation (10a)):
`IL(Θ) = IL(0) + Re(rᴴ Σ r) + 2 Re(rᴴ s)` with `r = vec(Θ)`. -/
theorem ilCost_eq_quadratic_matVec {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (Θ : Matrix (Fin M) (Fin M) ℂ) :
    ch.ilCost Θ =
      ch.ilCost 0 +
        Complex.re (star (matVec Θ) ⬝ᵥ (ilSigmaMat ch *ᵥ matVec Θ)) +
        2 * Complex.re (star (matVec Θ) ⬝ᵥ ilLinearVec ch) := by
  rw [re_dotProduct_ilSigmaMat_eq_sum]
  have hlin :
      Complex.re (star (matVec Θ) ⬝ᵥ ilLinearVec ch) =
        ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
          Complex.re ((ch.H l k)ᴴ * (ch.F k * Θ * (ch.G l)ᴴ)).trace := by
    have h1 :
        star (matVec Θ) ⬝ᵥ ilLinearVec ch =
          star (∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
            ((ch.H l k)ᴴ * (ch.F k * Θ * (ch.G l)ᴴ)).trace) := by
      simp only [dotProduct, matVec, ilLinearVec, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      -- LHS indices: (i, j, k, l, a, b); RHS indices: (k, l, a, b, j, i)
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℂ) rfl fun k _ ↦ ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℂ) rfl fun l _ ↦ ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℂ) rfl fun a _ ↦ ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℂ) rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℂ) rfl fun j _ ↦ ?_
      refine Finset.sum_congr (M := ℂ) rfl fun i _ ↦ ?_
      simp only [Pi.star_apply, matVec]
      ring
    rw [h1, RCLike.star_def, Complex.conj_re]
    simp only [Complex.re_sum]
  rw [hlin]
  have hil0 : ch.ilCost 0 = ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k,
      sqFrobeniusNorm (ch.H l k) := by
    simp [BDRISChannel.ilCost_def]
  rw [hil0]
  simp only [BDRISChannel.ilCost_def, BDRISChannel.effChannel_def,
    sqFrobeniusNorm_add, Finset.sum_add_distrib, Finset.mul_sum]

/-- Regularized symmetric normal matrix `Nᴴ * Σ * N + lam • 1` (Equation (14)). -/
def regularizedSymmMatrix {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (lam : ℝ) :
    Matrix (UpperTriIdx M) (UpperTriIdx M) ℂ :=
  (symmBasisMatrix M)ᴴ * ilSigmaMat ch * symmBasisMatrix M + (lam : ℂ) • 1

/-- For `lam > 0`, `Nᴴ * Σ * N + lam • 1` is strictly positive definite and hence invertible. -/
theorem isUnit_regularizedSymmMatrix {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (regularizedSymmMatrix ch lam) := by
  have hpos : ∀ v : UpperTriIdx M → ℂ, v ≠ 0 →
      0 < Complex.re (star v ⬝ᵥ (regularizedSymmMatrix ch lam *ᵥ v)) := by
    intro v hv
    let r := symmBasisMatrix M *ᵥ v
    have hquad :
        Complex.re (star v ⬝ᵥ (((symmBasisMatrix M)ᴴ * ilSigmaMat ch * symmBasisMatrix M) *ᵥ v)) =
          Complex.re (star r ⬝ᵥ (ilSigmaMat ch *ᵥ r)) := by
      congr 1
      simp only [r, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hnonneg : 0 ≤ Complex.re (star r ⬝ᵥ (ilSigmaMat ch *ᵥ r)) := by
      have hr : r = matVec (unvecSqMat r) := (matVec_unvecSqMat r).symm
      rw [hr, re_dotProduct_ilSigmaMat_eq_sum]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sqFrobeniusNorm_nonneg _
    have hv_norm : 0 < Complex.re (star v ⬝ᵥ v) := by
      have hsum : Complex.re (star v ⬝ᵥ v) = ∑ q : UpperTriIdx M, ‖v q‖ ^ 2 := by
        simp [dotProduct, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply, mul_comm]
      rw [hsum]
      obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨q₀, Finset.mem_univ q₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq₀)⟩
    have hsplit :
        Complex.re (star v ⬝ᵥ (regularizedSymmMatrix ch lam *ᵥ v)) =
          Complex.re (star r ⬝ᵥ (ilSigmaMat ch *ᵥ r)) +
            lam * Complex.re (star v ⬝ᵥ v) := by
      simp only [regularizedSymmMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hquad]
    linarith [mul_pos hlam hv_norm]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hp := hpos v hv_ne
  rw [hv_zero, dotProduct_zero, Complex.zero_re] at hp
  exact lt_irrefl 0 hp

/-- Closed-form regularized solution `x(λ) = -(Nᴴ Σ N + λ I)⁻¹ Nᴴ s` of the relaxed QCQP
`(P_2)` (Equation (14), Algorithm 2 `\label{alg:BDRISrelaxed}`). -/
def regularizedSymmSol {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (lam : ℝ) : UpperTriIdx M → ℂ :=
  -((regularizedSymmMatrix ch lam)⁻¹ *ᵥ ((symmBasisMatrix M)ᴴ *ᵥ ilLinearVec ch))

/-- Regularized symmetric quadratic objective `IL(unvec(N x)) + λ xᴴ x` for `(P_2)`. -/
def regularizedSymmObj {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) (lam : ℝ) (x : UpperTriIdx M → ℂ) : ℝ :=
  ch.ilCost (unvecSqMat (symmBasisMatrix M *ᵥ x)) + lam * Complex.re (star x ⬝ᵥ x)

/-- Global optimality of `regularizedSymmSol ch lam` (Equation (14)) for `lam > 0`. -/
theorem regularizedSymmSol_isMin {K M : ℕ} {N_T N_R : Fin K → ℕ}
    (ch : BDRISChannel K M N_T N_R) {lam : ℝ} (hlam : 0 < lam)
    (x : UpperTriIdx M → ℂ) :
    regularizedSymmObj ch lam (regularizedSymmSol ch lam) ≤ regularizedSymmObj ch lam x := by
  let A := regularizedSymmMatrix ch lam
  let b := (symmBasisMatrix M)ᴴ *ᵥ ilLinearVec ch
  let x₀ := regularizedSymmSol ch lam
  let δ := x - x₀
  have hA_unit : IsUnit A := isUnit_regularizedSymmMatrix ch hlam
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hAx₀ : A *ᵥ x₀ = -b := by
    dsimp only [x₀, regularizedSymmSol, A, b]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det,
      Matrix.one_mulVec]
  have hA_herm : A.IsHermitian := by
    dsimp only [A, regularizedSymmMatrix]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (ilSigmaMat_isHermitian ch).eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp [Matrix.mul_assoc]
  have hobj_formula : ∀ y : UpperTriIdx M → ℂ,
      regularizedSymmObj ch lam y =
        ch.ilCost 0 + Complex.re (star y ⬝ᵥ (A *ᵥ y)) + 2 * Complex.re (star y ⬝ᵥ b) := by
    intro y
    rw [regularizedSymmObj, ilCost_eq_quadratic_matVec, matVec_unvecSqMat]
    have hq :
        Complex.re (star (symmBasisMatrix M *ᵥ y) ⬝ᵥ (ilSigmaMat ch *ᵥ (symmBasisMatrix M *ᵥ y))) +
          lam * Complex.re (star y ⬝ᵥ y) = Complex.re (star y ⬝ᵥ (A *ᵥ y)) := by
      have h1 :
          star (symmBasisMatrix M *ᵥ y) ⬝ᵥ (ilSigmaMat ch *ᵥ (symmBasisMatrix M *ᵥ y)) =
            star y ⬝ᵥ (((symmBasisMatrix M)ᴴ * ilSigmaMat ch * symmBasisMatrix M) *ᵥ y) := by
        simp only [Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      rw [h1]
      simp only [A, regularizedSymmMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hl :
        Complex.re (star (symmBasisMatrix M *ᵥ y) ⬝ᵥ ilLinearVec ch) =
          Complex.re (star y ⬝ᵥ b) := by
      congr 1
      simp only [b, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    rw [hl]
    linarith
  have hx_eq : x = x₀ + δ := (add_sub_cancel x₀ x).symm
  have hsym_cross :
      Complex.re (star x₀ ⬝ᵥ (A *ᵥ δ)) = Complex.re (star δ ⬝ᵥ (A *ᵥ x₀)) := by
    have h1 : star x₀ ⬝ᵥ (A *ᵥ δ) = star (star δ ⬝ᵥ (Aᴴ *ᵥ x₀)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℂ) rfl fun i _ ↦
        Finset.sum_congr (M := ℂ) rfl fun j _ ↦ ?_
      have hss : star (star δ i) = δ i := star_star (δ i)
      simp only [Pi.star_apply] at hss ⊢
      rw [hss]
      ring
    rw [h1, hA_herm.eq, RCLike.star_def, Complex.conj_re]
  have hdiff :
      regularizedSymmObj ch lam x - regularizedSymmObj ch lam x₀ =
        Complex.re (star δ ⬝ᵥ (A *ᵥ δ)) := by
    rw [hx_eq, hobj_formula (x₀ + δ), hobj_formula x₀]
    simp only [Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, Complex.add_re,
      hsym_cross, hAx₀, dotProduct_neg, Complex.neg_re]
    ring
  have hquad_nonneg : 0 ≤ Complex.re (star δ ⬝ᵥ (A *ᵥ δ)) := by
    let r := symmBasisMatrix M *ᵥ δ
    have hq1 :
        Complex.re (star δ ⬝ᵥ (((symmBasisMatrix M)ᴴ * ilSigmaMat ch * symmBasisMatrix M) *ᵥ δ)) =
          Complex.re (star r ⬝ᵥ (ilSigmaMat ch *ᵥ r)) := by
      congr 1
      simp only [r, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hnonneg1 : 0 ≤ Complex.re (star r ⬝ᵥ (ilSigmaMat ch *ᵥ r)) := by
      have hr : r = matVec (unvecSqMat r) := (matVec_unvecSqMat r).symm
      rw [hr, re_dotProduct_ilSigmaMat_eq_sum]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sqFrobeniusNorm_nonneg _
    have hnonneg2 : 0 ≤ Complex.re (star δ ⬝ᵥ δ) := by
      have hsum : Complex.re (star δ ⬝ᵥ δ) = ∑ q : UpperTriIdx M, ‖δ q‖ ^ 2 := by
        simp [dotProduct, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply, mul_comm]
      rw [hsum]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [A, regularizedSymmMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hq1]
    nlinarith
  linarith

/-- Unitary factor `Q ∈ U(M)` extracted from the Autonne--Takagi factorization `Θ = Q D Qᵀ`
of a complex symmetric matrix `Θ` (Remark 2, line 400). -/
def takagiUnitary {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) (hΘ : Θ.IsSymm) :
    Matrix.unitaryGroup (Fin M) ℂ :=
  Classical.choose hΘ.exists_unitaryGroup_mul_diagonal_mul_transpose

/-- Nonnegative Takagi singular values `d : Fin M → ℝ` in `Θ = Q * diagonal d * Qᵀ`. -/
def takagiSingularValues {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) (hΘ : Θ.IsSymm) :
    Fin M → ℝ :=
  Classical.choose (Classical.choose_spec hΘ.exists_unitaryGroup_mul_diagonal_mul_transpose)

theorem takagiSingularValues_nonneg {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) (hΘ : Θ.IsSymm)
    (i : Fin M) :
    0 ≤ takagiSingularValues Θ hΘ i :=
  (Classical.choose_spec (Classical.choose_spec
    hΘ.exists_unitaryGroup_mul_diagonal_mul_transpose)).1 i

theorem eq_takagiUnitary_mul_diagonal_mul_transpose {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ)
    (hΘ : Θ.IsSymm) :
    Θ =
      (takagiUnitary Θ hΘ : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun i ↦ (takagiSingularValues Θ hΘ i : ℂ)) *
        (takagiUnitary Θ hΘ : Matrix (Fin M) (Fin M) ℂ)ᵀ :=
  (Classical.choose_spec (Classical.choose_spec
    hΘ.exists_unitaryGroup_mul_diagonal_mul_transpose)).2

/-- Optimal unitary projection `uni(Θ) = Q * Qᵀ` of a complex symmetric matrix `Θ = Q D Qᵀ`
onto `U(M)` via Autonne--Takagi factorization (Remark 2, line 400, Algorithm 2). -/
def unitarySymmProj {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) (hΘ : Θ.IsSymm) :
    Matrix (Fin M) (Fin M) ℂ :=
  (takagiUnitary Θ hΘ : Matrix (Fin M) (Fin M) ℂ) *
    (takagiUnitary Θ hΘ : Matrix (Fin M) (Fin M) ℂ)ᵀ

theorem unitarySymmProj_def {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ) (hΘ : Θ.IsSymm) :
    unitarySymmProj Θ hΘ =
      (takagiUnitary Θ hΘ : Matrix (Fin M) (Fin M) ℂ) *
        (takagiUnitary Θ hΘ : Matrix (Fin M) (Fin M) ℂ)ᵀ := by
  unfold unitarySymmProj; rfl

/-- `unitarySymmProj Θ hΘ` is always a passive lossless reciprocal BD-RIS matrix. -/
theorem isPassiveLosslessBDRIS_unitarySymmProj {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ)
    (hΘ : Θ.IsSymm) :
    IsPassiveLosslessBDRIS (unitarySymmProj Θ hΘ) :=
  isPassiveLosslessBDRIS_mul_transpose (takagiUnitary Θ hΘ)

/-- Global Frobenius-norm optimality of `unitarySymmProj` (Remark 2, line 400):
for every complex symmetric matrix `Θ` and every unitary matrix `W ∈ U(M)`,
`‖Θ - uni(Θ)‖_F^2 ≤ ‖Θ - W‖_F^2`. -/
theorem sqFrobeniusNorm_sub_unitarySymmProj_le {M : ℕ} (Θ : Matrix (Fin M) (Fin M) ℂ)
    (hΘ : Θ.IsSymm) (W : Matrix.unitaryGroup (Fin M) ℂ) :
    sqFrobeniusNorm (Θ - unitarySymmProj Θ hΘ) ≤
      sqFrobeniusNorm (Θ - (W : Matrix (Fin M) (Fin M) ℂ)) := by
  let Q := takagiUnitary Θ hΘ
  let Qm : Matrix (Fin M) (Fin M) ℂ := Q
  let Qt : Matrix.unitaryGroup (Fin M) ℂ := Matrix.UnitaryGroup.transpose Q
  let d := takagiSingularValues Θ hΘ
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let U : Matrix.unitaryGroup (Fin M) ℂ := star Q * W * star Qt
  let Um : Matrix (Fin M) (Fin M) ℂ := U
  have hQm_mul : Qm * Qmᴴ = 1 := Q.2.2
  have hQt_mul : (Qt : Matrix (Fin M) (Fin M) ℂ)ᴴ * (Qt : Matrix (Fin M) (Fin M) ℂ) = 1 := Qt.2.1
  have hW_eq : (W : Matrix (Fin M) (Fin M) ℂ) = Qm * Um * Qmᵀ := by
    calc
      (W : Matrix (Fin M) (Fin M) ℂ)
        = (Qm * Qmᴴ) * (W : Matrix (Fin M) (Fin M) ℂ) *
            ((Qt : Matrix (Fin M) (Fin M) ℂ)ᴴ * (Qt : Matrix (Fin M) (Fin M) ℂ)) := by
          rw [hQm_mul, hQt_mul, Matrix.one_mul, Matrix.mul_one]
      _ = Qm * (Qmᴴ * (W : Matrix (Fin M) (Fin M) ℂ) *
            (Qt : Matrix (Fin M) (Fin M) ℂ)ᴴ) * Qmᵀ := by
          dsimp only [Qm, Qt, Matrix.UnitaryGroup.transpose]
          simp only [Matrix.mul_assoc]
      _ = Qm * Um * Qmᵀ := by
          change Qm * (Qmᴴ * (W : Matrix (Fin M) (Fin M) ℂ) * (Qmᵀ)ᴴ) * Qmᵀ =
            Qm * (Qmᴴ * (W : Matrix (Fin M) (Fin M) ℂ) * (Qmᵀ)ᴴ) * Qmᵀ
          rfl
  have hΘ_eq : Θ = Qm * D * Qmᵀ := eq_takagiUnitary_mul_diagonal_mul_transpose Θ hΘ
  have hproj_eq : unitarySymmProj Θ hΘ = Qm * 1 * Qmᵀ := by
    rw [unitarySymmProj_def, Matrix.mul_one]
  have hleft : sqFrobeniusNorm (Θ - unitarySymmProj Θ hΘ) = sqFrobeniusNorm (D - 1) := by
    conv_lhs => arg 1; arg 1; rw [hΘ_eq]
    conv_lhs => arg 1; arg 2; rw [hproj_eq]
    have hfac :
        Qm * D * Qmᵀ - Qm * 1 * Qmᵀ =
          Qm * ((D - 1) * (Qt : Matrix (Fin M) (Fin M) ℂ)) := by
      dsimp only [Qm, Qt, Matrix.UnitaryGroup.transpose]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hfac, sqFrobeniusNorm_unitary_mul Q, sqFrobeniusNorm_mul_unitary _ Qt]
  have hright :
      sqFrobeniusNorm (Θ - (W : Matrix (Fin M) (Fin M) ℂ)) = sqFrobeniusNorm (D - Um) := by
    conv_lhs => arg 1; arg 1; rw [hΘ_eq]
    conv_lhs => arg 1; arg 2; rw [hW_eq]
    have hfac :
        Qm * D * Qmᵀ - Qm * Um * Qmᵀ =
          Qm * ((D - Um) * (Qt : Matrix (Fin M) (Fin M) ℂ)) := by
      dsimp only [Qm, Qt, Matrix.UnitaryGroup.transpose]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hfac, sqFrobeniusNorm_unitary_mul Q, sqFrobeniusNorm_mul_unitary _ Qt]
  rw [hleft, hright]
  have hD_conj : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hUm_unit : Umᴴ * Um = 1 := U.2.1
  have hre_symm : ∀ A : Matrix (Fin M) (Fin M) ℂ,
      Complex.re (Aᴴ * D).trace = Complex.re (D * A).trace := by
    intro A
    have hc : (Aᴴ * D).trace = star (D * A).trace := by
      calc
        (Aᴴ * D).trace = star ((Aᴴ * D)ᴴ).trace := by
          rw [Matrix.trace_conjTranspose, star_star]
        _ = star (D * A).trace := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_conj]
    rw [hc, RCLike.star_def, Complex.conj_re]
  have hexp1 :
      sqFrobeniusNorm (D - 1) =
        Complex.re (D * D).trace + Complex.re (1 : Matrix (Fin M) (Fin M) ℂ).trace -
          2 * Complex.re D.trace := by
    simp only [sqFrobeniusNorm_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hD_conj,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub,
      Complex.sub_re]
    ring
  have hexp2 :
      sqFrobeniusNorm (D - Um) =
        Complex.re (D * D).trace + Complex.re (1 : Matrix (Fin M) (Fin M) ℂ).trace -
          2 * Complex.re (D * Um).trace := by
    simp only [sqFrobeniusNorm_def, Matrix.conjTranspose_sub, hD_conj, Matrix.sub_mul,
      Matrix.mul_sub, hUm_unit, Matrix.trace_sub, Complex.sub_re, hre_symm Um]
    ring
  rw [hexp1, hexp2]
  have htr_le : Complex.re (D * Um).trace ≤ Complex.re D.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum,
      Complex.ofReal_re]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcol : ∑ j : Fin M, ‖Um j i‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re (congrFun (congrFun hUm_unit i) i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum, RCLike.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im] at h1
      convert h1 using 2 with j
      simp only [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hdiag_le : ‖Um i i‖ ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖Um j i‖) (Finset.mem_univ i)
    have hre_le : Complex.re (Um i i) ≤ 1 := by
      have h1 : Complex.re (Um i i) ≤ ‖Um i i‖ := Complex.re_le_norm (Um i i)
      have h2 : ‖Um i i‖ ≤ 1 := by nlinarith [norm_nonneg (Um i i)]
      linarith
    have hre_prod : (↑(d i) * Um i i).re = d i * (Um i i).re := by
      simp
    rw [hre_prod]
    dsimp only [d]
    exact mul_le_of_le_one_right (takagiSingularValues_nonneg Θ hΘ i) hre_le
  linarith

end Papers.arxiv_2503_19547
