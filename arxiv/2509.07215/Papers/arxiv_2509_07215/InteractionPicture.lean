module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro R. Urzúa, "Construction of the
   Jaynes-Cummings interaction over the finite two-dimensional oscillator", arXiv:2509.07215
   (v1), https://arxiv.org/abs/2509.07215. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2509_07215.FiniteTwoDimJCM

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Dynamical Evolution, Interaction Picture, and Repaired Finite Detuning

Formalization of Section 4 (`\label{dyn_evol}`, `main.tex:199-214`, Eqs. (23)–(25)) of
`arXiv:2509.07215v1` under standard Lean axioms:

1. Free and full unitary time evolution (`free2JCEvolution`, `finite2JCEvolution`), unitarity,
   excitation-sector invariance, Schrödinger-picture evolution `schrodingerState` solving
   $\mathrm{i}\partial_t\ket{\psi(t)} = \hat{\mathcal{H}}_{\mathrm{2JC}}\ket{\psi(t)}$, norm
   preservation, and conservation of $\langle\hat{\mathcal{N}}\rangle$.
2. Repaired finite detuning `finiteDetuning`, its large-$d$ limit $\Omega_a - \omega$, diagonal
   detuning matrix `finiteDetuningOp`, interaction-picture Hamiltonian `intPicture2JCHam`,
   exact Eq. (24) (`intPicture2JCHam_eq_repaired`), explicit action on coupled basis kets, and the
   interaction-picture state `interactionState` solving
   $\mathrm{i}\partial_t\ket{\psi_I(t)} = \hat{\mathcal{V}}_{\mathrm{int}}(t)\ket{\psi_I(t)}$.
3. Case 1 errata counterexamples refuting the literal free-Hamiltonian conjugation in Eq. (23) and
   the literal $\Omega_a / 2$ detuning in Eq. (24) (`eq23_literal_freeHam_conj_ne_intPicture`,
   `detuning_literal_half_Omega_ne`).
-/

public section

namespace Papers.arxiv_2509_07215

open Complex Filter Matrix
open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Private Matrix-Exponential, Unitarity, and Basis Helpers -/

private lemma free2JCHam_eq_diagonal (d : ℕ) (ωx ωy Ωa : ℝ) :
    free2JCHam d ωx ωy Ωa = Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦
      ((ωx / d : ℝ) : ℂ) * ((p.1.1 : ℂ) * ((d : ℂ) - (p.1.1 : ℂ) + 1)) +
        ((ωy / d : ℝ) : ℂ) * ((p.1.2 : ℂ) * ((d : ℂ) - (p.1.2 : ℂ) + 1)) +
        ((Ωa / 2 : ℝ) : ℂ) * (if p.2 = 0 then 1 else -1) := by
  ext ⟨⟨ix, iy⟩, is⟩ ⟨⟨jx, jy⟩, js⟩; rw [free2JCHam_def, spinPlus_mul_spinMinus_eq_diagonal]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, liftXOp_apply,
    liftYOp_apply, liftAtomOp_apply, sigmaZ_apply, smul_eq_mul, Prod.ext_iff]
  fin_cases is <;> fin_cases js <;>
    by_cases hx : ix = jx <;> by_cases hy : iy = jy <;> simp [hx, hy]

private lemma toEuclideanLin_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M N : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  change (M * N).toLpLin 2 2 v = M.toLpLin 2 2 (N.toLpLin 2 2 v)
  rw [Matrix.toLpLin_mul (q := 2), LinearMap.comp_apply]

private lemma toEuclideanLin_coupledKet_ofLp (d : ℕ) (M : FiniteTwoDimJCMOp d)
    (nx ny : Fin (d + 1)) (s : Fin 2) (k : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (M.toEuclideanLin (coupledKet d nx ny s)).ofLp k = M k ((nx, ny), s) := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]; simp [coupledKet_apply]

private lemma diagonal_toEuclideanLin_coupledKet (d : ℕ)
    (f : (Fin (d + 1) × Fin (d + 1)) × Fin 2 → ℂ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    (Matrix.diagonal f).toEuclideanLin (coupledKet d nx ny s) =
      f ((nx, ny), s) • coupledKet d nx ny s := by
  ext ⟨⟨kx, ky⟩, ks⟩; rw [toEuclideanLin_coupledKet_ofLp, Matrix.diagonal_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, coupledKet_apply]; split_ifs with h <;> simp [h]

private lemma liftAtomOp_sigma_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) :
    (liftAtomOp d sigmaPlus).toEuclideanLin (coupledKet d nx ny atomExcited) = 0 ∧
    (liftAtomOp d sigmaMinus).toEuclideanLin (coupledKet d nx ny atomExcited) =
      coupledKet d nx ny atomGround ∧
    (liftAtomOp d sigmaPlus).toEuclideanLin (coupledKet d nx ny atomGround) =
      coupledKet d nx ny atomExcited ∧
    (liftAtomOp d sigmaMinus).toEuclideanLin (coupledKet d nx ny atomGround) = 0 := by
  simp [liftAtomOp_toEuclideanLin_coupledKet]

private lemma mul_liftAtomOp_apply (d : ℕ) (M : FiniteTwoDimJCMOp d)
    (hM : ∀ a b, a.2 ≠ b.2 → M a b = 0) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (M * liftAtomOp d S) i j = M i (j.1, i.2) * S i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (j.1, i.2) fun k hk ↦ by
    by_cases h1 : k.1 = j.1
    · simp [hM i k fun h2 ↦ hk (Prod.ext h1 h2.symm)]
    · simp [h1]]
  simp

private lemma liftXOp_mul_liftAtomOp_apply (d : ℕ)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (liftXOp d A * liftAtomOp d S) i j =
      if i.1.2 = j.1.2 then A i.1.1 j.1.1 * S i.2 j.2 else 0 := by
  rw [mul_liftAtomOp_apply _ _ (fun _ _ h ↦ by simp [h])]; simp

private lemma liftYOp_mul_liftAtomOp_apply (d : ℕ)
    (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (liftYOp d B * liftAtomOp d S) i j =
      if i.1.1 = j.1.1 then B i.1.2 j.1.2 * S i.2 j.2 else 0 := by
  rw [mul_liftAtomOp_apply _ _ (fun _ _ h ↦ by simp [h])]; simp

private lemma conjTranspose_exp_neg_I_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (((-(t : ℂ)) * Complex.I) • H))ᴴ =
      NormedSpace.exp (((t : ℂ) * Complex.I) • H) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1; ext i j; simp [mul_comm]

private lemma neg_I_smul_neg {V : Type*} [AddCommGroup V] [Module ℂ V] (H : V) (t : ℝ) :
    -((((-(t : ℂ)) * Complex.I) • H)) = (((t : ℂ) * Complex.I) • H) := by
  rw [← neg_smul, neg_mul, neg_neg]

private lemma inner_toEuclideanLin_left {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (u v : EuclideanSpace ℂ α) :
    ⟪M.toEuclideanLin u, v⟫_ℂ = ⟪u, Mᴴ.toEuclideanLin v⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
    Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_toEuclideanLin_of_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (v : EuclideanSpace ℂ α) :
    ‖U.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hin : ⟪U.toEuclideanLin v, U.toEuclideanLin v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hU, Matrix.toLpLin_one,
        LinearMap.id_apply]
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using congrArg Complex.re hin
  nlinarith [norm_nonneg (U.toEuclideanLin v), norm_nonneg v]

private lemma mem_excitationSector_of_commute {d N : ℕ} (M : FiniteTwoDimJCMOp d)
    (hcomm : M * totalExcitationOp d - totalExcitationOp d * M = 0)
    {v : FiniteTwoDimJCMSpace d} (hv : v ∈ excitationSector d N) :
    M.toEuclideanLin v ∈ excitationSector d N := by
  rw [mem_excitationSector_iff] at hv ⊢
  simpa [toEuclideanLin_mul_apply, hv] using congrArg
    (fun A : FiniteTwoDimJCMOp d ↦ A.toEuclideanLin v) (sub_eq_zero.mp hcomm).symm

/-! ### 2. Free and Full Unitary Time Evolution and Schrödinger State -/

section UnitaryEvolution

/-- Free unitary time-evolution operator
$\hat{U}_0(t) = e^{-\mathrm{i} t \hat{\mathcal{H}}_0}$. -/
noncomputable def free2JCEvolution (d : ℕ) (ωx ωy Ωa t : ℝ) : FiniteTwoDimJCMOp d :=
  NormedSpace.exp (((-(t : ℂ)) * Complex.I) • free2JCHam d ωx ωy Ωa)
/-- Definitional expansion of `free2JCEvolution`. -/
lemma free2JCEvolution_def (d : ℕ) (ωx ωy Ωa t : ℝ) :
    free2JCEvolution d ωx ωy Ωa t =
      NormedSpace.exp (((-(t : ℂ)) * Complex.I) • free2JCHam d ωx ωy Ωa) := by rfl
/-- Diagonal normal form of `free2JCEvolution`. -/
theorem free2JCEvolution_eq_diagonal (d : ℕ) (ωx ωy Ωa t : ℝ) :
    free2JCEvolution d ωx ωy Ωa t =
      Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦
        Complex.exp (((-(t : ℂ)) * Complex.I) *
          (((ωx / d : ℝ) : ℂ) * ((p.1.1 : ℂ) * ((d : ℂ) - (p.1.1 : ℂ) + 1)) +
            ((ωy / d : ℝ) : ℂ) * ((p.1.2 : ℂ) * ((d : ℂ) - (p.1.2 : ℂ) + 1)) +
            ((Ωa / 2 : ℝ) : ℂ) * (if p.2 = 0 then 1 else -1))) := by
  rw [free2JCEvolution_def, free2JCHam_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext p; simp [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
/-- Entrywise evaluation of `free2JCEvolution`. -/
@[simp, grind =] lemma free2JCEvolution_apply (d : ℕ) (ωx ωy Ωa t : ℝ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    free2JCEvolution d ωx ωy Ωa t i j =
      if i = j then
        Complex.exp (((-(t : ℂ)) * Complex.I) *
          (((ωx / d : ℝ) : ℂ) * ((i.1.1 : ℂ) * ((d : ℂ) - (i.1.1 : ℂ) + 1)) +
            ((ωy / d : ℝ) : ℂ) * ((i.1.2 : ℂ) * ((d : ℂ) - (i.1.2 : ℂ) + 1)) +
            ((Ωa / 2 : ℝ) : ℂ) * (if i.2 = 0 then 1 else -1)))
      else 0 := by
  rw [free2JCEvolution_eq_diagonal, Matrix.diagonal_apply]
/-- At $t = 0$, the free unitary evolution is the identity. -/
lemma free2JCEvolution_zero (d : ℕ) (ωx ωy Ωa : ℝ) :
    free2JCEvolution d ωx ωy Ωa 0 = 1 := by simp [free2JCEvolution_def]
/-- Conjugate transpose of `free2JCEvolution` as an exponential with $+\mathrm{i} t$. -/
lemma conjTranspose_free2JCEvolution_eq_exp (d : ℕ) (ωx ωy Ωa t : ℝ) :
    (free2JCEvolution d ωx ωy Ωa t)ᴴ =
      NormedSpace.exp (((t : ℂ) * Complex.I) • free2JCHam d ωx ωy Ωa) := by
  rw [free2JCEvolution_def]
  exact conjTranspose_exp_neg_I_smul _ (isHermitian_free2JCHam d ωx ωy Ωa) t
/-- Conjugate transpose of `free2JCEvolution` equals time reversal $t \mapsto -t$. -/
lemma conjTranspose_free2JCEvolution (d : ℕ) (ωx ωy Ωa t : ℝ) :
    (free2JCEvolution d ωx ωy Ωa t)ᴴ = free2JCEvolution d ωx ωy Ωa (-t) := by
  rw [conjTranspose_free2JCEvolution_eq_exp, free2JCEvolution_def]; simp
/-- Left unitarity $\hat{U}_0(t)^\dagger \hat{U}_0(t) = \mathbb{I}$. -/
theorem free2JCEvolution_conjTranspose_mul_self (d : ℕ) (ωx ωy Ωa t : ℝ) :
    (free2JCEvolution d ωx ωy Ωa t)ᴴ * free2JCEvolution d ωx ωy Ωa t = 1 := by
  rw [conjTranspose_free2JCEvolution_eq_exp, free2JCEvolution_def, ← neg_I_smul_neg]
  exact Matrix.exp_neg_mul_exp _
/-- Right unitarity $\hat{U}_0(t) \hat{U}_0(t)^\dagger = \mathbb{I}$. -/
theorem free2JCEvolution_mul_conjTranspose_self (d : ℕ) (ωx ωy Ωa t : ℝ) :
    free2JCEvolution d ωx ωy Ωa t * (free2JCEvolution d ωx ωy Ωa t)ᴴ = 1 := by
  rw [conjTranspose_free2JCEvolution_eq_exp, free2JCEvolution_def, ← neg_I_smul_neg]
  exact Matrix.exp_mul_exp_neg _
/-- Action of `free2JCEvolution` on a coupled basis ket $\ket{j, n_x, n_y, s}$. -/
theorem free2JCEvolution_toEuclideanLin_coupledKet (d : ℕ) (ωx ωy Ωa t : ℝ)
    (nx ny : Fin (d + 1)) (s : Fin 2) :
    (free2JCEvolution d ωx ωy Ωa t).toEuclideanLin (coupledKet d nx ny s) =
      Complex.exp (((-(t : ℂ)) * Complex.I) *
        (((ωx / d : ℝ) : ℂ) * ((nx : ℂ) * ((d : ℂ) - (nx : ℂ) + 1)) +
          ((ωy / d : ℝ) : ℂ) * ((ny : ℂ) * ((d : ℂ) - (ny : ℂ) + 1)) +
          ((Ωa / 2 : ℝ) : ℂ) * (if s = 0 then 1 else -1))) • coupledKet d nx ny s := by
  rw [free2JCEvolution_eq_diagonal, diagonal_toEuclideanLin_coupledKet]

/-- Full unitary time-evolution operator
$\hat{U}(t) = e^{-\mathrm{i} t \hat{\mathcal{H}}_{\mathrm{2JC}}}$. -/
noncomputable def finite2JCEvolution (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) : FiniteTwoDimJCMOp d :=
  NormedSpace.exp (((-(t : ℂ)) * Complex.I) • finite2JCHam d ωx ωy Ωa gx gy)
/-- Definitional expansion of `finite2JCEvolution`. -/
lemma finite2JCEvolution_def (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    finite2JCEvolution d ωx ωy Ωa gx gy t =
      NormedSpace.exp (((-(t : ℂ)) * Complex.I) • finite2JCHam d ωx ωy Ωa gx gy) := by rfl
/-- At $t = 0$, the full unitary evolution is the identity. -/
lemma finite2JCEvolution_zero (d : ℕ) (ωx ωy Ωa gx gy : ℝ) :
    finite2JCEvolution d ωx ωy Ωa gx gy 0 = 1 := by simp [finite2JCEvolution_def]
/-- Conjugate transpose of `finite2JCEvolution` as an exponential with $+\mathrm{i} t$. -/
lemma conjTranspose_finite2JCEvolution_eq_exp (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    (finite2JCEvolution d ωx ωy Ωa gx gy t)ᴴ =
      NormedSpace.exp (((t : ℂ) * Complex.I) • finite2JCHam d ωx ωy Ωa gx gy) := by
  rw [finite2JCEvolution_def]
  exact conjTranspose_exp_neg_I_smul _ (isHermitian_finite2JCHam d ωx ωy Ωa gx gy) t
/-- Conjugate transpose of `finite2JCEvolution` equals time reversal $t \mapsto -t$. -/
lemma conjTranspose_finite2JCEvolution (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    (finite2JCEvolution d ωx ωy Ωa gx gy t)ᴴ = finite2JCEvolution d ωx ωy Ωa gx gy (-t) := by
  rw [conjTranspose_finite2JCEvolution_eq_exp, finite2JCEvolution_def]; simp
/-- Left unitarity $\hat{U}(t)^\dagger \hat{U}(t) = \mathbb{I}$. -/
theorem finite2JCEvolution_conjTranspose_mul_self (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    (finite2JCEvolution d ωx ωy Ωa gx gy t)ᴴ * finite2JCEvolution d ωx ωy Ωa gx gy t = 1 := by
  rw [conjTranspose_finite2JCEvolution_eq_exp, finite2JCEvolution_def, ← neg_I_smul_neg]
  exact Matrix.exp_neg_mul_exp _
/-- Right unitarity $\hat{U}(t) \hat{U}(t)^\dagger = \mathbb{I}$. -/
theorem finite2JCEvolution_mul_conjTranspose_self (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    finite2JCEvolution d ωx ωy Ωa gx gy t * (finite2JCEvolution d ωx ωy Ωa gx gy t)ᴴ = 1 := by
  rw [conjTranspose_finite2JCEvolution_eq_exp, finite2JCEvolution_def, ← neg_I_smul_neg]
  exact Matrix.exp_mul_exp_neg _

section MatrixCalculus
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma commute_exp_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : A * B - B * A = 0) :
    NormedSpace.exp A * B - B * NormedSpace.exp A = 0 := by
  let F : ℝ → Matrix ι ι ℂ :=
    fun s ↦ NormedSpace.exp (s • (-A)) * B * NormedSpace.exp (s • A)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
    have hL := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
    have hR := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
    convert (hL.mul_const B).mul hR using 1
    have hmid : (-A) * B + B * A = 0 := by
      have h' := sub_eq_zero.mp hAB; simp only [Matrix.neg_mul, h']; abel
    have hmul0 : NormedSpace.exp (s • (-A)) * ((-A) * B + B * A) *
        NormedSpace.exp (s • A) = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul]
    rw [← hmul0]; simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
    (fun s ↦ (hF_deriv s).deriv) 1 0
  simp only [F, one_smul, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
    Matrix.mul_one] at hconst
  have hmul := congrArg (NormedSpace.exp A * ·) hconst
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at hmul
  rw [show NormedSpace.exp A * NormedSpace.exp (-A) = 1 from Matrix.exp_mul_exp_neg A,
    Matrix.one_mul] at hmul
  exact sub_eq_zero.mpr hmul.symm

private lemma hasDerivAt_toEuclideanLin_comp {α : Type*} [Fintype α] [DecidableEq α]
    {f : ℝ → Matrix α α ℂ} {f' : Matrix α α ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (ψ : EuclideanSpace ℂ α) :
    HasDerivAt (fun s : ℝ ↦ (f s).toEuclideanLin ψ) (f'.toEuclideanLin ψ) t := by
  let L : Matrix α α ℂ →ₗ[ℝ] EuclideanSpace ℂ α :=
    { toFun := fun M ↦ M.toEuclideanLin ψ
      map_add' := fun M N ↦ by simp
      map_smul' := fun r M ↦ by simp [← Complex.coe_smul] }
  exact (ContinuousLinearMap.mk L L.continuous_of_finiteDimensional).hasFDerivAt.comp_hasDerivAt
    t hf

end MatrixCalculus

/-- Time evolution commutes with the total excitation operator:
$[\hat{U}(t), \hat{\mathcal{N}}] = 0$. -/
theorem finite2JCEvolution_comm_totalExcitationOp (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    finite2JCEvolution d ωx ωy Ωa gx gy t * totalExcitationOp d -
      totalExcitationOp d * finite2JCEvolution d ωx ωy Ωa gx gy t = 0 := by
  rw [finite2JCEvolution_def]; refine commute_exp_of_commute ?_
  have hc := sub_eq_zero.mp (finite2JCHam_comm_totalExcitationOp d ωx ωy Ωa gx gy)
  rw [smul_mul_assoc, mul_smul_comm, hc, sub_self]
/-- Every excitation sector is invariant under the full unitary evolution $\hat{U}(t)$. -/
theorem finite2JCEvolution_maps_excitationSector (d N : ℕ) (ωx ωy Ωa gx gy t : ℝ)
    {v : FiniteTwoDimJCMSpace d} (hv : v ∈ excitationSector d N) :
    (finite2JCEvolution d ωx ωy Ωa gx gy t).toEuclideanLin v ∈ excitationSector d N :=
  mem_excitationSector_of_commute _
    (finite2JCEvolution_comm_totalExcitationOp d ωx ωy Ωa gx gy t) hv
/-- Schrödinger-picture state $\ket{\psi(t)} = \hat{U}(t)\ket{\psi_0}$. -/
noncomputable def schrodingerState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) : FiniteTwoDimJCMSpace d :=
  (finite2JCEvolution d ωx ωy Ωa gx gy t).toEuclideanLin ψ₀
/-- Definitional expansion of `schrodingerState`. -/
lemma schrodingerState_def (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    schrodingerState d ωx ωy Ωa gx gy ψ₀ t =
      (finite2JCEvolution d ωx ωy Ωa gx gy t).toEuclideanLin ψ₀ := by rfl
/-- At $t = 0$, the Schrödinger state equals the initial state $\ket{\psi_0}$. -/
lemma schrodingerState_zero (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) :
    schrodingerState d ωx ωy Ωa gx gy ψ₀ 0 = ψ₀ := by
  simp [schrodingerState_def, finite2JCEvolution_zero]

section SchrodingerDerivative
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Schrödinger equation $\partial_t\ket{\psi(t)} =
-\mathrm{i}\hat{\mathcal{H}}_{\mathrm{2JC}}\ket{\psi(t)}$. -/
theorem hasDerivAt_schrodingerState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    HasDerivAt (schrodingerState d ωx ωy Ωa gx gy ψ₀)
      ((-Complex.I) • (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin
        (schrodingerState d ωx ωy Ωa gx gy ψ₀ t)) t := by
  let K : FiniteTwoDimJCMOp d := (-Complex.I) • finite2JCHam d ωx ωy Ωa gx gy
  have hsmul : ∀ s : ℝ, (((-(s : ℂ)) * Complex.I) • finite2JCHam d ωx ωy Ωa gx gy) =
      s • K := fun s ↦ by rw [← Complex.coe_smul, smul_smul]; congr 1; ring
  have hfun : schrodingerState d ωx ωy Ωa gx gy ψ₀ =
      fun s : ℝ ↦ (NormedSpace.exp (s • K)).toEuclideanLin ψ₀ := by
    funext s; rw [schrodingerState_def, finite2JCEvolution_def, hsmul s]; rfl
  rw [hfun]
  have hderiv := hasDerivAt_toEuclideanLin_comp (hasDerivAt_exp_smul_const' (𝕂 := ℝ) K t) ψ₀
  convert hderiv using 1
  dsimp only; rw [toEuclideanLin_mul_apply, map_smul, LinearMap.smul_apply]

end SchrodingerDerivative

/-- Unitary evolution preserves the norm of `schrodingerState`. -/
theorem norm_schrodingerState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    ‖schrodingerState d ωx ωy Ωa gx gy ψ₀ t‖ = ‖ψ₀‖ := by
  rw [schrodingerState_def]
  exact norm_toEuclideanLin_of_unitary _
    (finite2JCEvolution_conjTranspose_mul_self d ωx ωy Ωa gx gy t) _
/-- Unitary evolution preserves state normalization. -/
theorem isNormalizedState_schrodingerState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    {ψ₀ : FiniteTwoDimJCMSpace d} (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) (t : ℝ) :
    QuantumInformation.IsNormalizedState (schrodingerState d ωx ωy Ωa gx gy ψ₀ t) := by
  rwa [QuantumInformation.isNormalizedState_iff, norm_schrodingerState]
/-- Schrödinger evolution preserves membership in every excitation sector. -/
theorem schrodingerState_mem_excitationSector (d N : ℕ) (ωx ωy Ωa gx gy : ℝ)
    {ψ₀ : FiniteTwoDimJCMSpace d} (hψ₀ : ψ₀ ∈ excitationSector d N) (t : ℝ) :
    schrodingerState d ωx ωy Ωa gx gy ψ₀ t ∈ excitationSector d N :=
  finite2JCEvolution_maps_excitationSector d N ωx ωy Ωa gx gy t hψ₀
/-- Conservation of total excitation expectation value
$\langle\hat{\mathcal{N}}\rangle_{\psi(t)} = \langle\hat{\mathcal{N}}\rangle_{\psi_0}$. -/
theorem expectationValue_totalExcitationOp_schrodingerState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    QuantumInformation.expectationValue (totalExcitationOp d).toEuclideanLin
        (schrodingerState d ωx ωy Ωa gx gy ψ₀ t) =
      QuantumInformation.expectationValue (totalExcitationOp d).toEuclideanLin ψ₀ := by
  rw [QuantumInformation.expectationValue_apply, QuantumInformation.expectationValue_apply,
    schrodingerState_def]
  have hcomm : (finite2JCEvolution d ωx ωy Ωa gx gy t)ᴴ * totalExcitationOp d *
      finite2JCEvolution d ωx ωy Ωa gx gy t = totalExcitationOp d := by
    have hc := sub_eq_zero.mp (finite2JCEvolution_comm_totalExcitationOp d ωx ωy Ωa gx gy t)
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc,
      finite2JCEvolution_conjTranspose_mul_self, Matrix.one_mul]
  rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hcomm]

end UnitaryEvolution

/-! ### 3. Repaired Finite Detuning and Interaction-Picture Hamiltonian -/

section InteractionPictureSection

/-- Repaired finite detuning $\Delta(\hat{n}) = \Omega_a - \omega\left(1 - \frac{2n}{d}\right)$
(for $d = 2j$), repairing the $\Omega_a / 2$ error in `main.tex:210`. -/
noncomputable def finiteDetuning (d : ℕ) (ω Ωa : ℝ) (n : ℕ) : ℝ :=
  Ωa - ω * (1 - 2 * (n : ℝ) / (d : ℝ))
/-- Definitional expansion of `finiteDetuning`. -/
lemma finiteDetuning_def (d : ℕ) (ω Ωa : ℝ) (n : ℕ) :
    finiteDetuning d ω Ωa n = Ωa - ω * (1 - 2 * (n : ℝ) / (d : ℝ)) := by rfl
/-- Asymptotic bosonic limit $\lim_{d \to \infty} \Delta_d(n) = \Omega_a - \omega$. -/
theorem tendsto_finiteDetuning_atTop (ω Ωa : ℝ) (n : ℕ) :
    Tendsto (fun d : ℕ ↦ finiteDetuning d ω Ωa n) atTop (𝓝 (Ωa - ω)) := by
  have hdiv : Tendsto (fun d : ℕ ↦ (2 * (n : ℝ)) / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun d : ℕ ↦ (1 : ℝ) - 2 * (n : ℝ) / (d : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hdiv
  have hmul : Tendsto (fun d : ℕ ↦ ω * (1 - 2 * (n : ℝ) / (d : ℝ))) atTop (𝓝 ω) := by
    simpa using tendsto_const_nhds.mul hsub
  simpa [finiteDetuning_def] using tendsto_const_nhds.sub hmul
/-- Repaired diagonal detuning operator
$\Delta(\hat{n}) = \Omega_a \mathbb{I} - \omega\left(\mathbb{I} - \frac{2}{d}\hat{n}\right)$. -/
noncomputable def finiteDetuningOp (d : ℕ) (ω Ωa : ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (Ωa : ℂ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) -
    (ω : ℂ) • ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) -
      ((2 : ℂ) / (d : ℂ)) • modeNumberOp d)
/-- Definitional expansion of `finiteDetuningOp`. -/
lemma finiteDetuningOp_def (d : ℕ) (ω Ωa : ℝ) :
    finiteDetuningOp d ω Ωa =
      (Ωa : ℂ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) -
        (ω : ℂ) • ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) -
          ((2 : ℂ) / (d : ℂ)) • modeNumberOp d) := by rfl
/-- Diagonal normal form of `finiteDetuningOp`. -/
theorem finiteDetuningOp_eq_diagonal (d : ℕ) (ω Ωa : ℝ) :
    finiteDetuningOp d ω Ωa =
      Matrix.diagonal fun n : Fin (d + 1) ↦ (finiteDetuning d ω Ωa n : ℂ) := by
  ext i k
  simp only [finiteDetuningOp_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    modeNumberOp_apply, Matrix.diagonal_apply, finiteDetuning_def, smul_eq_mul]
  split_ifs with h
  · subst h; push_cast; ring
  · simp
/-- Entrywise evaluation of `finiteDetuningOp`. -/
@[simp, grind =] lemma finiteDetuningOp_apply (d : ℕ) (ω Ωa : ℝ) (i k : Fin (d + 1)) :
    finiteDetuningOp d ω Ωa i k = if i = k then (finiteDetuning d ω Ωa i : ℂ) else 0 := by
  rw [finiteDetuningOp_eq_diagonal, Matrix.diagonal_apply]

private lemma isHermitian_finiteDetuningOp (d : ℕ) (ω Ωa : ℝ) :
    (finiteDetuningOp d ω Ωa).IsHermitian := by
  rw [Matrix.IsHermitian, finiteDetuningOp_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1; ext n; simp

private lemma exp_finiteDetuningOp_eq_diagonal (d : ℕ) (ω Ωa : ℝ) (c : ℂ) :
    NormedSpace.exp (c • finiteDetuningOp d ω Ωa) =
      Matrix.diagonal fun n : Fin (d + 1) ↦
        Complex.exp (c * (finiteDetuning d ω Ωa n : ℂ)) := by
  rw [finiteDetuningOp_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext n; simp [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

private lemma liftXOp_exp_detuning_coupledKet (d : ℕ) (ω Ωa : ℝ) (c : ℂ)
    (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftXOp d (NormedSpace.exp (c • finiteDetuningOp d ω Ωa))).toEuclideanLin
        (coupledKet d nx ny s) =
      Complex.exp (c * (finiteDetuning d ω Ωa nx : ℂ)) • coupledKet d nx ny s := by
  rw [exp_finiteDetuningOp_eq_diagonal, liftXOp_toEuclideanLin_coupledKet]
  simp [Matrix.diagonal_apply]

private lemma liftYOp_exp_detuning_coupledKet (d : ℕ) (ω Ωa : ℝ) (c : ℂ)
    (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftYOp d (NormedSpace.exp (c • finiteDetuningOp d ω Ωa))).toEuclideanLin
        (coupledKet d nx ny s) =
      Complex.exp (c * (finiteDetuning d ω Ωa ny : ℂ)) • coupledKet d nx ny s := by
  rw [exp_finiteDetuningOp_eq_diagonal, liftYOp_toEuclideanLin_coupledKet]
  simp [Matrix.diagonal_apply]

/-- Interaction-picture Hamiltonian
$\hat{\mathcal{V}}_{\mathrm{int}}(t) =
\hat{U}_0(t)^\dagger \hat{V}_{\mathrm{int}} \hat{U}_0(t)$ (Eq. 23, `main.tex:202`). -/
noncomputable def intPicture2JCHam (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) : FiniteTwoDimJCMOp d :=
  (free2JCEvolution d ωx ωy Ωa t)ᴴ * int2JCHam d gx gy * free2JCEvolution d ωx ωy Ωa t
/-- Definitional expansion of `intPicture2JCHam`. -/
lemma intPicture2JCHam_def (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    intPicture2JCHam d ωx ωy Ωa gx gy t =
      (free2JCEvolution d ωx ωy Ωa t)ᴴ * int2JCHam d gx gy *
        free2JCEvolution d ωx ωy Ωa t := by rfl
/-- `intPicture2JCHam` is Hermitian for all real parameters and times. -/
theorem isHermitian_intPicture2JCHam (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    (intPicture2JCHam d ωx ωy Ωa gx gy t).IsHermitian := by
  rw [Matrix.IsHermitian, intPicture2JCHam_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_int2JCHam d gx gy).eq, Matrix.mul_assoc]
/-- At $t = 0$, the interaction-picture Hamiltonian reduces to `int2JCHam`. -/
lemma intPicture2JCHam_zero (d : ℕ) (ωx ωy Ωa gx gy : ℝ) :
    intPicture2JCHam d ωx ωy Ωa gx gy 0 = int2JCHam d gx gy := by
  simp [intPicture2JCHam_def, free2JCEvolution_zero]

private lemma free2JCEvolution_comm_totalExcitationOp (d : ℕ) (ωx ωy Ωa t : ℝ) :
    free2JCEvolution d ωx ωy Ωa t * totalExcitationOp d -
      totalExcitationOp d * free2JCEvolution d ωx ωy Ωa t = 0 := by
  rw [free2JCEvolution_def]; refine commute_exp_of_commute ?_
  have hc := sub_eq_zero.mp (free2JCHam_comm_totalExcitationOp d ωx ωy Ωa)
  rw [smul_mul_assoc, mul_smul_comm, hc, sub_self]

/-- The interaction-picture Hamiltonian commutes with $\hat{\mathcal{N}}$. -/
theorem intPicture2JCHam_comm_totalExcitationOp (d : ℕ) (ωx ωy Ωa gx gy t : ℝ) :
    intPicture2JCHam d ωx ωy Ωa gx gy t * totalExcitationOp d -
      totalExcitationOp d * intPicture2JCHam d ωx ωy Ωa gx gy t = 0 := by
  have hcU := sub_eq_zero.mp (free2JCEvolution_comm_totalExcitationOp d ωx ωy Ωa t)
  have hcU' : (free2JCEvolution d ωx ωy Ωa t)ᴴ * totalExcitationOp d =
      totalExcitationOp d * (free2JCEvolution d ωx ωy Ωa t)ᴴ := by
    rw [conjTranspose_free2JCEvolution]
    exact sub_eq_zero.mp (free2JCEvolution_comm_totalExcitationOp d ωx ωy Ωa (-t))
  have hcV := sub_eq_zero.mp (int2JCHam_comm_totalExcitationOp d gx gy)
  rw [intPicture2JCHam_def, sub_eq_zero]
  calc (free2JCEvolution d ωx ωy Ωa t)ᴴ * int2JCHam d gx gy *
        free2JCEvolution d ωx ωy Ωa t * totalExcitationOp d
    _ = (free2JCEvolution d ωx ωy Ωa t)ᴴ * int2JCHam d gx gy *
          (totalExcitationOp d * free2JCEvolution d ωx ωy Ωa t) := by rw [Matrix.mul_assoc, hcU]
    _ = (free2JCEvolution d ωx ωy Ωa t)ᴴ * (totalExcitationOp d * int2JCHam d gx gy) *
          free2JCEvolution d ωx ωy Ωa t := by
        rw [Matrix.mul_assoc ((free2JCEvolution d ωx ωy Ωa t)ᴴ),
          ← Matrix.mul_assoc (int2JCHam d gx gy), ← hcV, ← Matrix.mul_assoc]
    _ = totalExcitationOp d * ((free2JCEvolution d ωx ωy Ωa t)ᴴ * int2JCHam d gx gy *
          free2JCEvolution d ωx ωy Ωa t) := by simp only [← Matrix.mul_assoc, hcU']

/-- Every excitation sector is invariant under `intPicture2JCHam`. -/
theorem intPicture2JCHam_maps_excitationSector (d N : ℕ) (ωx ωy Ωa gx gy t : ℝ)
    {v : FiniteTwoDimJCMSpace d} (hv : v ∈ excitationSector d N) :
    (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin v ∈ excitationSector d N :=
  mem_excitationSector_of_commute _
    (intPicture2JCHam_comm_totalExcitationOp d ωx ωy Ωa gx gy t) hv

private lemma exp_detuning_phase {d : ℕ} (hd : 1 ≤ d) (ω ω' Ωa t : ℝ)
    {m n y : Fin (d + 1)} (hmn : (m : ℕ) = (n : ℕ) + 1) :
    Complex.exp (((-(-t : ℝ) : ℂ) * Complex.I) *
        (((ω / d : ℝ) : ℂ) * ((m : ℂ) * ((d : ℂ) - (m : ℂ) + 1)) +
          ((ω' / d : ℝ) : ℂ) * ((y : ℂ) * ((d : ℂ) - (y : ℂ) + 1)) +
          ((Ωa / 2 : ℝ) : ℂ) * (-1))) *
      Complex.exp (((-(t : ℂ)) * Complex.I) *
        (((ω / d : ℝ) : ℂ) * ((n : ℂ) * ((d : ℂ) - (n : ℂ) + 1)) +
          ((ω' / d : ℝ) : ℂ) * ((y : ℂ) * ((d : ℂ) - (y : ℂ) + 1)) +
          ((Ωa / 2 : ℝ) : ℂ) * 1)) =
      Complex.exp (((-(t : ℂ)) * Complex.I) * (finiteDetuning d ω Ωa n : ℂ)) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmnc : (m : ℂ) = (n : ℂ) + 1 := by exact_mod_cast hmn
  rw [← Complex.exp_add]; congr 1; rw [finiteDetuning_def]; push_cast; rw [hmnc]
  field_simp [hd0]; ring

private lemma free2JCEvolution_conj_liftXOp_spinPlus {d : ℕ} (hd : 1 ≤ d) (ωx ωy Ωa t : ℝ) :
    (free2JCEvolution d ωx ωy Ωa t)ᴴ * (liftXOp d (spinPlus d) * liftAtomOp d sigmaMinus) *
        free2JCEvolution d ωx ωy Ωa t =
      liftXOp d (spinPlus d) * liftAtomOp d sigmaMinus *
        liftXOp d (NormedSpace.exp (((-(t : ℂ)) * Complex.I) • finiteDetuningOp d ωx Ωa)) := by
  conv_rhs => rw [Matrix.mul_assoc, ← liftXOp_comm_liftAtomOp, ← Matrix.mul_assoc, ← liftXOp_mul]
  ext ⟨⟨ix, iy⟩, is⟩ ⟨⟨jx, jy⟩, js⟩
  rw [conjTranspose_free2JCEvolution, free2JCEvolution_eq_diagonal, free2JCEvolution_eq_diagonal,
    exp_finiteDetuningOp_eq_diagonal]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, liftXOp_mul_liftAtomOp_apply]
  by_cases hy : iy = jy
  · subst hy
    fin_cases is <;> fin_cases js <;>
      simp only [sigmaMinus_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        and_false, and_self, and_true, ↓reduceIte, mul_zero, zero_mul, mul_one]
    by_cases hix : (ix : ℕ) = (jx : ℕ) + 1
    · have hp := exp_detuning_phase hd ωx ωy Ωa t (y := iy) hix
      simp only [mul_one] at hp
      rw [mul_assoc, mul_comm (spinPlus d ix jx), ← mul_assoc, hp, mul_comm]
    · simp [spinPlus_apply, hix]
  · simp [hy]

private lemma free2JCEvolution_conj_liftYOp_spinPlus {d : ℕ} (hd : 1 ≤ d) (ωx ωy Ωa t : ℝ) :
    (free2JCEvolution d ωx ωy Ωa t)ᴴ * (liftYOp d (spinPlus d) * liftAtomOp d sigmaMinus) *
        free2JCEvolution d ωx ωy Ωa t =
      liftYOp d (spinPlus d) * liftAtomOp d sigmaMinus *
        liftYOp d (NormedSpace.exp (((-(t : ℂ)) * Complex.I) • finiteDetuningOp d ωy Ωa)) := by
  conv_rhs => rw [Matrix.mul_assoc, ← liftYOp_comm_liftAtomOp, ← Matrix.mul_assoc, ← liftYOp_mul]
  ext ⟨⟨ix, iy⟩, is⟩ ⟨⟨jx, jy⟩, js⟩
  rw [conjTranspose_free2JCEvolution, free2JCEvolution_eq_diagonal, free2JCEvolution_eq_diagonal,
    exp_finiteDetuningOp_eq_diagonal]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, liftYOp_mul_liftAtomOp_apply]
  by_cases hx : ix = jx
  · subst hx
    fin_cases is <;> fin_cases js <;>
      simp only [sigmaMinus_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        and_false, and_self, and_true, ↓reduceIte, mul_zero, zero_mul, mul_one]
    by_cases hiy : (iy : ℕ) = (jy : ℕ) + 1
    · have hp := exp_detuning_phase hd ωy ωx Ωa t (y := ix) hiy
      have hswap : ∀ a b c : ℂ, a + b + c = b + a + c := fun _ _ _ ↦ by ring
      simp only [mul_one, hswap] at hp
      rw [mul_assoc, mul_comm (spinPlus d iy jy), ← mul_assoc, hp, mul_comm]
    · simp [spinPlus_apply, hiy]
  · simp [hx]

/-- Exact interaction-picture formula (Eq. 24, `main.tex:206-209`) with repaired
`finiteDetuningOp`. -/
theorem intPicture2JCHam_eq_repaired {d : ℕ} (hd : 1 ≤ d) (ωx ωy Ωa gx gy t : ℝ) :
    intPicture2JCHam d ωx ωy Ωa gx gy t =
      ((gx / Real.sqrt d : ℝ) : ℂ) •
        (liftXOp d (spinPlus d) * liftAtomOp d sigmaMinus *
          liftXOp d (NormedSpace.exp (((-(t : ℂ)) * Complex.I) • finiteDetuningOp d ωx Ωa)) +
        liftXOp d (NormedSpace.exp (((t : ℂ) * Complex.I) • finiteDetuningOp d ωx Ωa)) *
          liftAtomOp d sigmaPlus * liftXOp d (spinMinus d)) +
      ((gy / Real.sqrt d : ℝ) : ℂ) •
        (liftYOp d (spinPlus d) * liftAtomOp d sigmaMinus *
          liftYOp d (NormedSpace.exp (((-(t : ℂ)) * Complex.I) • finiteDetuningOp d ωy Ωa)) +
        liftYOp d (NormedSpace.exp (((t : ℂ) * Complex.I) • finiteDetuningOp d ωy Ωa)) *
          liftAtomOp d sigmaPlus * liftYOp d (spinMinus d)) := by
  have hx_plus := free2JCEvolution_conj_liftXOp_spinPlus hd ωx ωy Ωa t
  have hy_plus := free2JCEvolution_conj_liftYOp_spinPlus hd ωx ωy Ωa t
  have hx_minus : (free2JCEvolution d ωx ωy Ωa t)ᴴ *
        (liftXOp d (spinMinus d) * liftAtomOp d sigmaPlus) * free2JCEvolution d ωx ωy Ωa t =
      liftXOp d (NormedSpace.exp (((t : ℂ) * Complex.I) • finiteDetuningOp d ωx Ωa)) *
        liftAtomOp d sigmaPlus * liftXOp d (spinMinus d) := by
    have hc := congrArg Matrix.conjTranspose hx_plus
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_liftXOp, conjTranspose_liftAtomOp, conjTranspose_spinPlus,
      conjTranspose_sigmaMinus,
      conjTranspose_exp_neg_I_smul _ (isHermitian_finiteDetuningOp _ _ _)] at hc
    conv_lhs at hc => rw [← liftXOp_comm_liftAtomOp]
    simpa only [Matrix.mul_assoc] using hc
  have hy_minus : (free2JCEvolution d ωx ωy Ωa t)ᴴ *
        (liftYOp d (spinMinus d) * liftAtomOp d sigmaPlus) * free2JCEvolution d ωx ωy Ωa t =
      liftYOp d (NormedSpace.exp (((t : ℂ) * Complex.I) • finiteDetuningOp d ωy Ωa)) *
        liftAtomOp d sigmaPlus * liftYOp d (spinMinus d) := by
    have hc := congrArg Matrix.conjTranspose hy_plus
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_liftYOp, conjTranspose_liftAtomOp, conjTranspose_spinPlus,
      conjTranspose_sigmaMinus,
      conjTranspose_exp_neg_I_smul _ (isHermitian_finiteDetuningOp _ _ _)] at hc
    conv_lhs at hc => rw [← liftYOp_comm_liftAtomOp]
    simpa only [Matrix.mul_assoc] using hc
  rw [intPicture2JCHam_def, int2JCHam_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hx_plus, hx_minus, hy_plus, hy_minus]

/-- Explicit action of `intPicture2JCHam` on an excited coupled basis ket
$\ket{j, n_x, n_y, e}$. -/
theorem intPicture2JCHam_toEuclideanLin_coupledKet_atomExcited {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy t : ℝ) (nx ny : Fin (d + 1)) :
    (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin (coupledKet d nx ny atomExcited) =
      (if hnx : (nx : ℕ) < d then
        (((gx / Real.sqrt d : ℝ) : ℂ) *
          (Real.sqrt (((nx : ℝ) + 1) * ((d - (nx : ℕ) : ℕ) : ℝ)) : ℂ) *
          Complex.exp (((-(t : ℂ)) * Complex.I) * (finiteDetuning d ωx Ωa nx : ℂ))) •
          coupledKet d ⟨(nx : ℕ) + 1, by omega⟩ ny atomGround else 0) +
      (if hny : (ny : ℕ) < d then
        (((gy / Real.sqrt d : ℝ) : ℂ) *
          (Real.sqrt (((ny : ℝ) + 1) * ((d - (ny : ℕ) : ℕ) : ℝ)) : ℂ) *
          Complex.exp (((-(t : ℂ)) * Complex.I) * (finiteDetuning d ωy Ωa ny : ℂ))) •
          coupledKet d nx ⟨(ny : ℕ) + 1, by omega⟩ atomGround else 0) := by
  obtain ⟨hp, hm, _, _⟩ := liftAtomOp_sigma_coupledKet d nx ny
  have hkillX : (liftAtomOp d sigmaPlus * liftXOp d (spinMinus d)).toEuclideanLin
      (coupledKet d nx ny atomExcited) = 0 := by
    rw [← liftXOp_comm_liftAtomOp, toEuclideanLin_mul_apply, hp, map_zero]
  have hkillY : (liftAtomOp d sigmaPlus * liftYOp d (spinMinus d)).toEuclideanLin
      (coupledKet d nx ny atomExcited) = 0 := by
    rw [← liftYOp_comm_liftAtomOp, toEuclideanLin_mul_apply, hp, map_zero]
  rw [intPicture2JCHam_eq_repaired hd]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, liftXOp_exp_detuning_coupledKet,
    map_smul, map_smul, hm, liftXOp_spinPlus_coupledKet,
    Matrix.mul_assoc, toEuclideanLin_mul_apply, hkillX, map_zero]
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, liftYOp_exp_detuning_coupledKet,
    map_smul, map_smul, hm, liftYOp_spinPlus_coupledKet,
    Matrix.mul_assoc, toEuclideanLin_mul_apply, hkillY, map_zero]
  simp only [add_zero]; congr 1
  · split_ifs <;> [(rw [smul_smul, smul_smul]; congr 1; ring); simp only [smul_zero]]
  · split_ifs <;> [(rw [smul_smul, smul_smul]; congr 1; ring); simp only [smul_zero]]

/-- Explicit action of `intPicture2JCHam` on a ground coupled basis ket
$\ket{j, n_x, n_y, g}$. -/
theorem intPicture2JCHam_toEuclideanLin_coupledKet_atomGround {d : ℕ} (hd : 1 ≤ d)
    (ωx ωy Ωa gx gy t : ℝ) (nx ny : Fin (d + 1)) :
    (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin (coupledKet d nx ny atomGround) =
      (if hnx : 0 < (nx : ℕ) then
        (((gx / Real.sqrt d : ℝ) : ℂ) *
          (Real.sqrt ((nx : ℝ) * ((d - (nx : ℕ) + 1 : ℕ) : ℝ)) : ℂ) *
          Complex.exp (((t : ℂ) * Complex.I) *
            (finiteDetuning d ωx Ωa ((nx : ℕ) - 1) : ℂ))) •
          coupledKet d ⟨(nx : ℕ) - 1, by omega⟩ ny atomExcited else 0) +
      (if hny : 0 < (ny : ℕ) then
        (((gy / Real.sqrt d : ℝ) : ℂ) *
          (Real.sqrt ((ny : ℝ) * ((d - (ny : ℕ) + 1 : ℕ) : ℝ)) : ℂ) *
          Complex.exp (((t : ℂ) * Complex.I) *
            (finiteDetuning d ωy Ωa ((ny : ℕ) - 1) : ℂ))) •
          coupledKet d nx ⟨(ny : ℕ) - 1, by omega⟩ atomExcited else 0) := by
  obtain ⟨_, _, _, hm⟩ := liftAtomOp_sigma_coupledKet d nx ny
  have hkillX : (liftAtomOp d sigmaMinus * liftXOp d (NormedSpace.exp
        (((-(t : ℂ)) * Complex.I) • finiteDetuningOp d ωx Ωa))).toEuclideanLin
      (coupledKet d nx ny atomGround) = 0 := by
    rw [← liftXOp_comm_liftAtomOp, toEuclideanLin_mul_apply, hm, map_zero]
  have hkillY : (liftAtomOp d sigmaMinus * liftYOp d (NormedSpace.exp
        (((-(t : ℂ)) * Complex.I) • finiteDetuningOp d ωy Ωa))).toEuclideanLin
      (coupledKet d nx ny atomGround) = 0 := by
    rw [← liftYOp_comm_liftAtomOp, toEuclideanLin_mul_apply, hm, map_zero]
  rw [intPicture2JCHam_eq_repaired hd]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [Matrix.mul_assoc _ (liftAtomOp d sigmaMinus),
    toEuclideanLin_mul_apply (liftXOp d (spinPlus d)), hkillX, map_zero, zero_add]
  rw [Matrix.mul_assoc _ (liftAtomOp d sigmaMinus),
    toEuclideanLin_mul_apply (liftYOp d (spinPlus d)), hkillY, map_zero, zero_add]
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, liftXOp_spinMinus_coupledKet]
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, liftYOp_spinMinus_coupledKet]
  congr 1
  · split_ifs
    · rw [map_smul, map_smul,
        (liftAtomOp_sigma_coupledKet d ⟨(nx : ℕ) - 1, by omega⟩ ny).2.2.1,
        liftXOp_exp_detuning_coupledKet, smul_smul, smul_smul, mul_assoc]
    · simp only [map_zero, smul_zero]
  · split_ifs
    · rw [map_smul, map_smul,
        (liftAtomOp_sigma_coupledKet d nx ⟨(ny : ℕ) - 1, by omega⟩).2.2.1,
        liftYOp_exp_detuning_coupledKet, smul_smul, smul_smul, mul_assoc]
    · simp only [map_zero, smul_zero]

/-- Interaction-picture state
$\ket{\psi_I(t)} = \hat{U}_0(t)^\dagger \ket{\psi(t)}$. -/
noncomputable def interactionState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) : FiniteTwoDimJCMSpace d :=
  (free2JCEvolution d ωx ωy Ωa t)ᴴ.toEuclideanLin (schrodingerState d ωx ωy Ωa gx gy ψ₀ t)
/-- Definitional expansion of `interactionState`. -/
lemma interactionState_def (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    interactionState d ωx ωy Ωa gx gy ψ₀ t =
      (free2JCEvolution d ωx ωy Ωa t)ᴴ.toEuclideanLin
        (schrodingerState d ωx ωy Ωa gx gy ψ₀ t) := by rfl
/-- At $t = 0$, the interaction-picture state equals the initial state $\ket{\psi_0}$. -/
lemma interactionState_zero (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) :
    interactionState d ωx ωy Ωa gx gy ψ₀ 0 = ψ₀ := by
  simp [interactionState_def, free2JCEvolution_zero, schrodingerState_zero]
/-- Interaction-picture evolution preserves the vector norm. -/
theorem norm_interactionState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    ‖interactionState d ωx ωy Ωa gx gy ψ₀ t‖ = ‖ψ₀‖ := by
  rw [interactionState_def, norm_toEuclideanLin_of_unitary, norm_schrodingerState]
  rw [Matrix.conjTranspose_conjTranspose]
  exact free2JCEvolution_mul_conjTranspose_self d ωx ωy Ωa t
/-- Interaction-picture evolution preserves state normalization. -/
theorem isNormalizedState_interactionState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    {ψ₀ : FiniteTwoDimJCMSpace d} (hψ₀ : QuantumInformation.IsNormalizedState ψ₀) (t : ℝ) :
    QuantumInformation.IsNormalizedState (interactionState d ωx ωy Ωa gx gy ψ₀ t) := by
  rwa [QuantumInformation.isNormalizedState_iff, norm_interactionState]
/-- Interaction-picture evolution preserves membership in every excitation sector. -/
theorem interactionState_mem_excitationSector (d N : ℕ) (ωx ωy Ωa gx gy : ℝ)
    {ψ₀ : FiniteTwoDimJCMSpace d} (hψ₀ : ψ₀ ∈ excitationSector d N) (t : ℝ) :
    interactionState d ωx ωy Ωa gx gy ψ₀ t ∈ excitationSector d N := by
  rw [interactionState_def, conjTranspose_free2JCEvolution]
  exact mem_excitationSector_of_commute _
    (free2JCEvolution_comm_totalExcitationOp d ωx ωy Ωa (-t))
    (schrodingerState_mem_excitationSector d N ωx ωy Ωa gx gy hψ₀ t)

section InteractionDerivative

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Interaction-picture Schrödinger equation (Eq. 25, `main.tex:212`):
$\partial_t \ket{\psi_I(t)} = -\mathrm{i}\hat{\mathcal{V}}_{\mathrm{int}}(t)\ket{\psi_I(t)}$. -/
theorem hasDerivAt_interactionState (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    HasDerivAt (interactionState d ωx ωy Ωa gx gy ψ₀)
      ((-Complex.I) • (intPicture2JCHam d ωx ωy Ωa gx gy t).toEuclideanLin
        (interactionState d ωx ωy Ωa gx gy ψ₀ t)) t := by
  let K0 : FiniteTwoDimJCMOp d := Complex.I • free2JCHam d ωx ωy Ωa
  let K : FiniteTwoDimJCMOp d := (-Complex.I) • finite2JCHam d ωx ωy Ωa gx gy
  have hU' : ∀ s : ℝ, (free2JCEvolution d ωx ωy Ωa s)ᴴ = NormedSpace.exp (s • K0) := fun s ↦ by
    rw [conjTranspose_free2JCEvolution_eq_exp, ← Complex.coe_smul, smul_smul]; rfl
  have hV : ∀ s : ℝ, finite2JCEvolution d ωx ωy Ωa gx gy s = NormedSpace.exp (s • K) :=
    fun s ↦ by
      have hsmul : ((-(s : ℂ)) * Complex.I) • finite2JCHam d ωx ωy Ωa gx gy = s • K := by
        rw [← Complex.coe_smul, smul_smul]; congr 1; ring
      rw [finite2JCEvolution_def, hsmul]; rfl
  have hfun : interactionState d ωx ωy Ωa gx gy ψ₀ =
      fun s : ℝ ↦ (NormedSpace.exp (s • K0) * NormedSpace.exp (s • K)).toEuclideanLin ψ₀ := by
    funext s
    rw [interactionState_def, schrodingerState_def, ← toEuclideanLin_mul_apply, hU' s, hV s]
  rw [hfun]
  have hderiv := hasDerivAt_toEuclideanLin_comp
    ((hasDerivAt_exp_smul_const (𝕂 := ℝ) K0 t).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) K t)) ψ₀
  convert hderiv using 1
  have hmat : NormedSpace.exp (t • K0) * K0 * NormedSpace.exp (t • K) +
        NormedSpace.exp (t • K0) * (K * NormedSpace.exp (t • K)) =
      ((-Complex.I) • intPicture2JCHam d ωx ωy Ωa gx gy t) *
        (NormedSpace.exp (t • K0) * NormedSpace.exp (t • K)) := by
    have hKsum : K0 + K = (-Complex.I) • int2JCHam d gx gy := by
      simp only [K0, K, finite2JCHam_def, smul_add, neg_smul]; abel
    calc NormedSpace.exp (t • K0) * K0 * NormedSpace.exp (t • K) +
          NormedSpace.exp (t • K0) * (K * NormedSpace.exp (t • K))
      _ = NormedSpace.exp (t • K0) * (K0 + K) * NormedSpace.exp (t • K) := by
          simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      _ = (-Complex.I) • ((free2JCEvolution d ωx ωy Ωa t)ᴴ * int2JCHam d gx gy *
            NormedSpace.exp (t • K)) := by
          rw [hKsum, ← hU' t, Matrix.mul_smul, Matrix.smul_mul]
      _ = (-Complex.I) • ((free2JCEvolution d ωx ωy Ωa t)ᴴ * int2JCHam d gx gy *
            (free2JCEvolution d ωx ωy Ωa t * (free2JCEvolution d ωx ωy Ωa t)ᴴ) *
            NormedSpace.exp (t • K)) := by
          rw [free2JCEvolution_mul_conjTranspose_self, Matrix.mul_one]
      _ = ((-Complex.I) • intPicture2JCHam d ωx ωy Ωa gx gy t) *
            (NormedSpace.exp (t • K0) * NormedSpace.exp (t • K)) := by
          rw [intPicture2JCHam_def, ← hU' t, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  dsimp only; rw [hmat]; simp only [toEuclideanLin_mul_apply, map_smul, LinearMap.smul_apply]

end InteractionDerivative

end InteractionPictureSection

/-! ### 4. Case 1 Errata Counterexamples (`main.tex:202-210`) -/

section ErrataCounterexamples

/-- Case 1 counterexample refuting literal Eq. (23) (`main.tex:202`):
using $\hat{T} = \hat{\mathcal{H}}_0$ instead of
$\hat{U}_0(t) = e^{-\mathrm{i}t\hat{\mathcal{H}}_0}$ gives
$\hat{\mathcal{H}}_0^\dagger \hat{V}_{\mathrm{int}} \hat{\mathcal{H}}_0 \ne
\hat{\mathcal{V}}_{\mathrm{int}}(0)$. -/
theorem eq23_literal_freeHam_conj_ne_intPicture :
    (free2JCHam 1 1 1 1)ᴴ * int2JCHam 1 1 1 * free2JCHam 1 1 1 1 ≠
      intPicture2JCHam 1 1 1 1 1 1 0 := by
  intro heq
  rw [intPicture2JCHam_zero, (isHermitian_free2JCHam 1 1 1 1).eq, free2JCHam_eq_diagonal] at heq
  have hentry := congrArg
    (fun M : FiniteTwoDimJCMOp 1 ↦ M ((1, 0), atomGround) ((0, 0), atomExcited)) heq
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
  have hval : int2JCHam 1 1 1 ((1, 0), atomGround) ((0, 0), atomExcited) = 1 := by
    rw [int2JCHam_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      liftXOp_mul_liftAtomOp_apply, liftYOp_mul_liftAtomOp_apply,
      spinPlus_apply, spinMinus_apply, sigmaPlus_apply, sigmaMinus_apply]
    norm_num
  simp only [Fin.val_one, Nat.cast_one, Fin.val_zero, CharP.cast_eq_zero, sub_zero,
    zero_add, mul_one, mul_zero, add_zero, zero_mul, atomGround_ne_atomExcited, ↓reduceIte,
    hval] at hentry
  norm_num at hentry

private lemma eq24_entry_eval (c : ℝ) :
    (((1 / Real.sqrt 1 : ℝ) : ℂ) •
        (liftXOp 1 (spinPlus 1) * liftAtomOp 1 sigmaMinus *
          liftXOp 1 (NormedSpace.exp (((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
            finiteDetuningOp 1 1 c)) +
        liftXOp 1 (NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
            finiteDetuningOp 1 1 c)) *
          liftAtomOp 1 sigmaPlus * liftXOp 1 (spinMinus 1)) +
      ((1 / Real.sqrt 1 : ℝ) : ℂ) •
        (liftYOp 1 (spinPlus 1) * liftAtomOp 1 sigmaMinus *
          liftYOp 1 (NormedSpace.exp (((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
            finiteDetuningOp 1 1 c)) +
        liftYOp 1 (NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
            finiteDetuningOp 1 1 c)) *
          liftAtomOp 1 sigmaPlus * liftYOp 1 (spinMinus 1)))
      ((1, 0), atomGround) ((0, 0), atomExcited) =
      Complex.exp (((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (finiteDetuning 1 1 c 0 : ℂ)) := by
  have hxL : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      liftXOp 1 (spinPlus 1) * liftAtomOp 1 sigmaMinus * liftXOp 1 A =
        liftXOp 1 (spinPlus 1 * A) * liftAtomOp 1 sigmaMinus := fun A ↦ by
    rw [Matrix.mul_assoc, ← liftXOp_comm_liftAtomOp, ← Matrix.mul_assoc, ← liftXOp_mul]
  have hxR : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      liftXOp 1 A * liftAtomOp 1 sigmaPlus * liftXOp 1 (spinMinus 1) =
        liftXOp 1 (A * spinMinus 1) * liftAtomOp 1 sigmaPlus := fun A ↦ by
    rw [Matrix.mul_assoc, ← liftXOp_comm_liftAtomOp, ← Matrix.mul_assoc, ← liftXOp_mul]
  have hyL : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      liftYOp 1 (spinPlus 1) * liftAtomOp 1 sigmaMinus * liftYOp 1 B =
        liftYOp 1 (spinPlus 1 * B) * liftAtomOp 1 sigmaMinus := fun B ↦ by
    rw [Matrix.mul_assoc, ← liftYOp_comm_liftAtomOp, ← Matrix.mul_assoc, ← liftYOp_mul]
  have hyR : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      liftYOp 1 B * liftAtomOp 1 sigmaPlus * liftYOp 1 (spinMinus 1) =
        liftYOp 1 (B * spinMinus 1) * liftAtomOp 1 sigmaPlus := fun B ↦ by
    rw [Matrix.mul_assoc, ← liftYOp_comm_liftAtomOp, ← Matrix.mul_assoc, ← liftYOp_mul]
  rw [hxL, hxR, hyL, hyR, exp_finiteDetuningOp_eq_diagonal]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    liftXOp_mul_liftAtomOp_apply, liftYOp_mul_liftAtomOp_apply, Matrix.mul_diagonal,
    spinPlus_apply, sigmaPlus_apply, sigmaMinus_apply]
  simp

/-- Case 1 counterexample refuting the literal $\Omega_a / 2$ detuning in `main.tex:206-210`:
at resonance $\omega = \Omega_a = 1$, $d = 1$, $n = 0$, the literal detuning gives
$\frac{1}{2} - 1 \ne 0$ while the repaired detuning vanishes (`finiteDetuning 1 1 1 0 = 0`),
and substituting `finiteDetuningOp 1 1 (1 / 2)` into Eq. (24) at $t = \pi / 2$ disagrees with
`intPicture2JCHam 1 1 1 1 1 1 (Real.pi / 2)`. -/
theorem detuning_literal_half_Omega_ne :
    ((1 : ℝ) / 2 - 1 * (1 - 2 * (0 : ℝ) / (1 : ℝ)) ≠ 0 ∧ finiteDetuning 1 1 1 0 = 0) ∧
      ((1 / Real.sqrt 1 : ℝ) : ℂ) •
        (liftXOp 1 (spinPlus 1) * liftAtomOp 1 sigmaMinus *
          liftXOp 1 (NormedSpace.exp (((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
            finiteDetuningOp 1 1 (1 / 2))) +
        liftXOp 1 (NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
            finiteDetuningOp 1 1 (1 / 2))) *
          liftAtomOp 1 sigmaPlus * liftXOp 1 (spinMinus 1)) +
      ((1 / Real.sqrt 1 : ℝ) : ℂ) •
        (liftYOp 1 (spinPlus 1) * liftAtomOp 1 sigmaMinus *
          liftYOp 1 (NormedSpace.exp (((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
            finiteDetuningOp 1 1 (1 / 2))) +
        liftYOp 1 (NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
            finiteDetuningOp 1 1 (1 / 2))) *
          liftAtomOp 1 sigmaPlus * liftYOp 1 (spinMinus 1)) ≠
      intPicture2JCHam 1 1 1 1 1 1 (Real.pi / 2) := by
  refine ⟨⟨by norm_num, by simp [finiteDetuning_def]⟩, ?_⟩
  intro heq
  rw [intPicture2JCHam_eq_repaired le_rfl] at heq
  have hentry := congrArg
    (fun M : FiniteTwoDimJCMOp 1 ↦ M ((1, 0), atomGround) ((0, 0), atomExcited)) heq
  simp only [Nat.cast_one] at hentry
  rw [eq24_entry_eval (1 / 2), eq24_entry_eval 1] at hentry
  have hl : ((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (finiteDetuning 1 1 (1 / 2) 0 : ℂ) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by simp [finiteDetuning_def]; ring
  have hr : ((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (finiteDetuning 1 1 1 0 : ℂ) = 0 := by
    simp [finiteDetuning_def]
  rw [hl, hr, Complex.exp_zero] at hentry
  have him := congrArg Complex.im hentry
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' him

end ErrataCounterexamples

end Papers.arxiv_2509_07215
