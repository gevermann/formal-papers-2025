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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2509_07215.CoherentStates
public import Papers.arxiv_2509_07215.Dynamics
public import Papers.arxiv_2509_07215.InteractionPicture

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Tactic.FinCases

/-!
# Expectation Values, Initial Coherent and Fock States, and Exchange Symmetry

Formalization of Section 4.1 (`\subsection{Expectation values}`, `main.tex:244-285`, Eq. (30))
of `arXiv:2509.07215v1` under standard Lean axioms:

1. Two-mode and atomic observables (`modeNumberXOp`, `modeNumberYOp`, `atomSigmaZOp`,
   `totalExcitationOp_eq_sum`) and Schrödinger/interaction-picture equivalence for diagonal
   observables (`expectationValue_diagonal_schrodinger_eq_interaction`,
   `expectationValue_modeNumberXOp_schrodinger_eq_interaction`,
   `expectationValue_modeNumberYOp_schrodinger_eq_interaction`,
   `expectationValue_atomSigmaZOp_schrodinger_eq_interaction`).
2. Closed-form $N = 1$ resonant Rabi expectation values
   (`expectationValue_modeNumberXOp_resonant_oneExcitation`,
   `expectationValue_modeNumberYOp_resonant_oneExcitation`,
   `expectationValue_atomSigmaZOp_resonant_oneExcitation`).
3. Two-mode coherent product initial states (`coupledCoherentState`,
   `isNormalizedState_coupledCoherentState`) and initial coherent/Fock expectation values
   (`expectationValue_modeNumberXOp_coupledCoherentState`,
   `expectationValue_modeNumberYOp_coupledCoherentState`,
   `expectationValue_atomSigmaZOp_coupledCoherentState_atomExcited`,
   `expectationValue_atomSigmaZOp_coupledCoherentState_atomGround`,
   `expectationValue_modeNumberXOp_coupledKet`, `expectationValue_modeNumberYOp_coupledKet`,
   `expectationValue_atomSigmaZOp_coupledKet`).
4. Coordinate $x \leftrightarrow y$ exchange symmetry (`swapXY`, `swapXY_coupledCoherentState`,
   `swapXY_coupledKet_diag`, `swapXY_finite2JCHam_comm`, `swapXY_schrodingerState_eq`,
   `expectationValue_modeNumberXOp_eq_modeNumberYOp_of_resonant`,
   `expectationValue_modeNumberXOp_eq_modeNumberYOp_coupledCoherentState`,
   `expectationValue_modeNumberXOp_eq_modeNumberYOp_coupledKet_diag`).
5. Case 1 errata counterexamples (`fockKet_finrank_ne_literal_eq30`,
   `coherentMean_alpha_sq_ne_sin_sq`).
-/

public section

namespace Papers.arxiv_2509_07215

open Complex Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Private Calculus and Inner-Product Helpers -/

private lemma hasDerivAt_inner_const_left {α : Type*} [Fintype α]
    (v : EuclideanSpace ℂ α) {u : ℝ → EuclideanSpace ℂ α} {u' : EuclideanSpace ℂ α} {t : ℝ}
    (hu : HasDerivAt u u' t) : HasDerivAt (fun s : ℝ ↦ ⟪v, u s⟫_ℂ) ⟪v, u'⟫_ℂ t := by
  let L : EuclideanSpace ℂ α →ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ ⟪v, w⟫_ℂ, map_add' := fun x y ↦ inner_add_right v x y
      map_smul' := fun r x ↦ by simp [← Complex.coe_smul] }
  exact (ContinuousLinearMap.mk L L.continuous_of_finiteDimensional).hasFDerivAt.comp_hasDerivAt
    t hu

private lemma hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ ‖f s‖ ^ 2) (2 * ((starRingEnd ℂ (f t)) * f').re) t := by
  have hre : HasDerivAt (fun s : ℝ ↦ (f s).re ^ 2) (2 * (f t).re * f'.re) t :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf).pow 2).congr_deriv (by simp)
  have him : HasDerivAt (fun s : ℝ ↦ (f s).im ^ 2) (2 * (f t).im * f'.im) t :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf).pow 2).congr_deriv (by simp)
  have hfun : (fun s : ℝ ↦ ‖f s‖ ^ 2) = fun s : ℝ ↦ (f s).re ^ 2 + (f s).im ^ 2 :=
    funext fun s ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [hfun]; convert hre.add him using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_euclideanNormSq {α : Type*} [Fintype α]
    {u : ℝ → EuclideanSpace ℂ α} {u' : EuclideanSpace ℂ α} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ ‖u s‖ ^ 2) (2 * (⟪u t, u'⟫_ℂ).re) t := by
  classical
  have hcoord (k : α) : HasDerivAt (fun s : ℝ ↦ (u s).ofLp k) (u'.ofLp k) t := by
    have heq : (fun s : ℝ ↦ (u s).ofLp k) = fun s ↦ ⟪EuclideanSpace.single k 1, u s⟫_ℂ :=
      funext fun s ↦ by rw [EuclideanSpace.inner_single_left]; simp
    rw [heq]; convert hasDerivAt_inner_const_left (EuclideanSpace.single k 1) hu using 1
    rw [EuclideanSpace.inner_single_left]; simp
  rw [show (fun s : ℝ ↦ ‖u s‖ ^ 2) = fun s ↦ ∑ k : α, ‖(u s).ofLp k‖ ^ 2 from
    funext fun s ↦ EuclideanSpace.norm_sq_eq _]
  convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      hasDerivAt_normSq_complex (hcoord k) using 1
  rw [← Finset.mul_sum, PiLp.inner_apply, Complex.re_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma inner_toEuclideanLin_left_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (u v : EuclideanSpace ℂ α) :
    ⟪M.toEuclideanLin u, v⟫_ℂ = ⟪u, Mᴴ.toEuclideanLin v⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
    Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma herm_schrodinger_normSq_const {α : Type*} [Fintype α] [DecidableEq α]
    (H : ℝ → Matrix α α ℂ) (hH : ∀ s : ℝ, (H s).IsHermitian)
    {u : ℝ → EuclideanSpace ℂ α}
    (hu : ∀ s : ℝ, HasDerivAt u ((-Complex.I) • (H s).toEuclideanLin (u s)) s) (t : ℝ) :
    ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := by
  have hderiv (s : ℝ) : HasDerivAt (fun r : ℝ ↦ ‖u r‖ ^ 2) 0 s := by
    have hconj : starRingEnd ℂ ⟪u s, (H s).toEuclideanLin (u s)⟫_ℂ =
        ⟪u s, (H s).toEuclideanLin (u s)⟫_ℂ := by
      rw [inner_conj_symm, inner_toEuclideanLin_left_eq, (hH s).eq]
    have him : (⟪u s, (H s).toEuclideanLin (u s)⟫_ℂ).im = 0 := by
      have h' := congrArg Complex.im hconj; rw [Complex.conj_im] at h'; linarith
    convert hasDerivAt_euclideanNormSq (hu s) using 1
    rw [inner_smul_right, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, him]; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-! ### 2. Observables, Initial States, Eq. (30), and $x \leftrightarrow y$ Exchange Symmetry -/

section ObservablesAndSymmetry

/-- $x$-mode number operator $\hat{n}_x = \hat{n} \otimes I_{d+1} \otimes I_2$. -/
noncomputable def modeNumberXOp (d : ℕ) : FiniteTwoDimJCMOp d := liftXOp d (modeNumberOp d)
/-- Definitional expansion of `modeNumberXOp`. -/
lemma modeNumberXOp_def (d : ℕ) : modeNumberXOp d = liftXOp d (modeNumberOp d) := by rfl
/-- Diagonal normal form of `modeNumberXOp`. -/
theorem modeNumberXOp_eq_diagonal (d : ℕ) :
    modeNumberXOp d =
      Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦ (p.1.1 : ℂ) := by
  ext ⟨⟨ix, iy⟩, is⟩ ⟨⟨jx, jy⟩, js⟩
  rw [modeNumberXOp_def, liftXOp_apply, modeNumberOp_apply, Matrix.diagonal_apply]
  by_cases hx : ix = jx <;> by_cases hy : iy = jy <;> by_cases hs : is = js <;>
    simp [hx, hy, hs, Prod.ext_iff]
/-- Entrywise evaluation of `modeNumberXOp`. -/
@[simp, grind =] lemma modeNumberXOp_apply (d : ℕ) (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    modeNumberXOp d i j = if i = j then (i.1.1 : ℂ) else 0 := by
  rw [modeNumberXOp_eq_diagonal, Matrix.diagonal_apply]
/-- `modeNumberXOp` is Hermitian. -/
theorem isHermitian_modeNumberXOp (d : ℕ) : (modeNumberXOp d).IsHermitian := by
  rw [Matrix.IsHermitian, modeNumberXOp_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1; ext p; simp

/-- $y$-mode number operator $\hat{n}_y = I_{d+1} \otimes \hat{n} \otimes I_2$. -/
noncomputable def modeNumberYOp (d : ℕ) : FiniteTwoDimJCMOp d := liftYOp d (modeNumberOp d)
/-- Definitional expansion of `modeNumberYOp`. -/
lemma modeNumberYOp_def (d : ℕ) : modeNumberYOp d = liftYOp d (modeNumberOp d) := by rfl
/-- Diagonal normal form of `modeNumberYOp`. -/
theorem modeNumberYOp_eq_diagonal (d : ℕ) :
    modeNumberYOp d =
      Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦ (p.1.2 : ℂ) := by
  ext ⟨⟨ix, iy⟩, is⟩ ⟨⟨jx, jy⟩, js⟩
  rw [modeNumberYOp_def, liftYOp_apply, modeNumberOp_apply, Matrix.diagonal_apply]
  by_cases hx : ix = jx <;> by_cases hy : iy = jy <;> by_cases hs : is = js <;>
    simp [hx, hy, hs, Prod.ext_iff]
/-- Entrywise evaluation of `modeNumberYOp`. -/
@[simp, grind =] lemma modeNumberYOp_apply (d : ℕ) (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    modeNumberYOp d i j = if i = j then (i.1.2 : ℂ) else 0 := by
  rw [modeNumberYOp_eq_diagonal, Matrix.diagonal_apply]
/-- `modeNumberYOp` is Hermitian. -/
theorem isHermitian_modeNumberYOp (d : ℕ) : (modeNumberYOp d).IsHermitian := by
  rw [Matrix.IsHermitian, modeNumberYOp_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1; ext p; simp

/-- Atomic inversion operator $\hat{\sigma}_z = I_{(d+1)^2} \otimes \sigma_z$. -/
noncomputable def atomSigmaZOp (d : ℕ) : FiniteTwoDimJCMOp d := liftAtomOp d sigmaZ
/-- Definitional expansion of `atomSigmaZOp`. -/
lemma atomSigmaZOp_def (d : ℕ) : atomSigmaZOp d = liftAtomOp d sigmaZ := by rfl
/-- Diagonal normal form of `atomSigmaZOp`. -/
theorem atomSigmaZOp_eq_diagonal (d : ℕ) :
    atomSigmaZOp d = Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦
      if p.2 = 0 then (1 : ℂ) else -1 := by
  ext ⟨⟨ix, iy⟩, is⟩ ⟨⟨jx, jy⟩, js⟩
  rw [atomSigmaZOp_def, liftAtomOp_apply, sigmaZ_apply, Matrix.diagonal_apply]
  fin_cases is <;> fin_cases js <;>
    by_cases hx : ix = jx <;> by_cases hy : iy = jy <;> simp [hx, hy, Prod.ext_iff]
/-- Entrywise evaluation of `atomSigmaZOp`. -/
@[simp, grind =] lemma atomSigmaZOp_apply (d : ℕ) (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    atomSigmaZOp d i j = if i = j then (if i.2 = 0 then (1 : ℂ) else -1) else 0 := by
  rw [atomSigmaZOp_eq_diagonal, Matrix.diagonal_apply]
/-- `atomSigmaZOp` is Hermitian. -/
theorem isHermitian_atomSigmaZOp (d : ℕ) : (atomSigmaZOp d).IsHermitian :=
  isHermitian_liftAtomOp isHermitian_sigmaZ

/-- Decomposition $\hat{\mathcal{N}} = \hat{n}_x + \hat{n}_y + \frac{1}{2}(1 + \hat{\sigma}_z)$. -/
theorem totalExcitationOp_eq_sum (d : ℕ) :
    totalExcitationOp d =
      modeNumberXOp d + modeNumberYOp d + (1 / 2 : ℂ) • (1 + atomSigmaZOp d) := by
  rw [totalExcitationOp_def, modeNumberXOp_def, modeNumberYOp_def, atomSigmaZOp_def]

/-- Diagonal expectations agree between Schrödinger and interaction pictures. -/
theorem expectationValue_diagonal_schrodinger_eq_interaction (d : ℕ)
    (f : (Fin (d + 1) × Fin (d + 1)) × Fin 2 → ℂ) (ωx ωy Ωa gx gy : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    QuantumInformation.expectationValue (Matrix.diagonal f).toEuclideanLin
        (schrodingerState d ωx ωy Ωa gx gy ψ₀ t) =
      QuantumInformation.expectationValue (Matrix.diagonal f).toEuclideanLin
        (interactionState d ωx ωy Ωa gx gy ψ₀ t) := by
  rw [QuantumInformation.expectationValue_apply, QuantumInformation.expectationValue_apply,
    interactionState_def]
  have hU : (free2JCEvolution d ωx ωy Ωa t) * Matrix.diagonal f *
      (free2JCEvolution d ωx ωy Ωa t)ᴴ = Matrix.diagonal f := by
    rw [conjTranspose_free2JCEvolution, free2JCEvolution_eq_diagonal, free2JCEvolution_eq_diagonal]
    ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      rw [mul_right_comm _ (f i), ← Complex.exp_add]
      rw [show (-(t : ℂ) * Complex.I * _ + -((-t : ℝ) : ℂ) * Complex.I * _) = 0 by
        push_cast; ring, Complex.exp_zero, one_mul]
    · simp [h]
  have hmul (M N : FiniteTwoDimJCMOp d) (v : FiniteTwoDimJCMSpace d) :
      (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
    change (M * N).toLpLin 2 2 v = M.toLpLin 2 2 (N.toLpLin 2 2 v)
    rw [Matrix.toLpLin_mul (q := 2), LinearMap.comp_apply]
  congr 1; rw [inner_toEuclideanLin_left_eq, Matrix.conjTranspose_conjTranspose, ← hmul, ← hmul, hU]

/-- Schrödinger and interaction pictures yield identical $\langle\hat{n}_x(t)\rangle$. -/
theorem expectationValue_modeNumberXOp_schrodinger_eq_interaction (d : ℕ)
    (ωx ωy Ωa gx gy : ℝ) (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (schrodingerState d ωx ωy Ωa gx gy ψ₀ t) =
      QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (interactionState d ωx ωy Ωa gx gy ψ₀ t) :=
  modeNumberXOp_eq_diagonal d ▸
    expectationValue_diagonal_schrodinger_eq_interaction d _ ωx ωy Ωa gx gy ψ₀ t

/-- Schrödinger and interaction pictures yield identical $\langle\hat{n}_y(t)\rangle$. -/
theorem expectationValue_modeNumberYOp_schrodinger_eq_interaction (d : ℕ)
    (ωx ωy Ωa gx gy : ℝ) (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (schrodingerState d ωx ωy Ωa gx gy ψ₀ t) =
      QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (interactionState d ωx ωy Ωa gx gy ψ₀ t) :=
  modeNumberYOp_eq_diagonal d ▸
    expectationValue_diagonal_schrodinger_eq_interaction d _ ωx ωy Ωa gx gy ψ₀ t

/-- Schrödinger and interaction pictures yield identical $\langle\hat{\sigma}_z(t)\rangle$. -/
theorem expectationValue_atomSigmaZOp_schrodinger_eq_interaction (d : ℕ)
    (ωx ωy Ωa gx gy : ℝ) (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    QuantumInformation.expectationValue (atomSigmaZOp d).toEuclideanLin
        (schrodingerState d ωx ωy Ωa gx gy ψ₀ t) =
      QuantumInformation.expectationValue (atomSigmaZOp d).toEuclideanLin
        (interactionState d ωx ωy Ωa gx gy ψ₀ t) :=
  atomSigmaZOp_eq_diagonal d ▸
    expectationValue_diagonal_schrodinger_eq_interaction d _ ωx ωy Ωa gx gy ψ₀ t

private lemma expectationValue_diagonal_apply (d : ℕ)
    (f : (Fin (d + 1) × Fin (d + 1)) × Fin 2 → ℝ) (ψ : FiniteTwoDimJCMSpace d) :
    QuantumInformation.expectationValue
        (Matrix.diagonal fun p ↦ (f p : ℂ)).toEuclideanLin ψ =
      ∑ p : (Fin (d + 1) × Fin (d + 1)) × Fin 2, f p * ‖ψ.ofLp p‖ ^ 2 := by
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply]
  have hterm (p : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
      ⟪ψ.ofLp p, ((Matrix.diagonal fun q ↦ (f q : ℂ)).toEuclideanLin ψ).ofLp p⟫_ℂ =
        ((f p * ‖ψ.ofLp p‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, ← smul_eq_mul,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma expectationValue_modeNumberXOp_eq (d : ℕ) (ψ : FiniteTwoDimJCMSpace d) :
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin ψ =
      ∑ p : (Fin (d + 1) × Fin (d + 1)) × Fin 2, (p.1.1 : ℝ) * ‖ψ.ofLp p‖ ^ 2 :=
  modeNumberXOp_eq_diagonal d ▸ expectationValue_diagonal_apply d (fun p ↦ (p.1.1 : ℝ)) ψ

private lemma expectationValue_modeNumberYOp_eq (d : ℕ) (ψ : FiniteTwoDimJCMSpace d) :
    QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin ψ =
      ∑ p : (Fin (d + 1) × Fin (d + 1)) × Fin 2, (p.1.2 : ℝ) * ‖ψ.ofLp p‖ ^ 2 :=
  modeNumberYOp_eq_diagonal d ▸ expectationValue_diagonal_apply d (fun p ↦ (p.1.2 : ℝ)) ψ

private lemma expectationValue_atomSigmaZOp_eq (d : ℕ) (ψ : FiniteTwoDimJCMSpace d) :
    QuantumInformation.expectationValue (atomSigmaZOp d).toEuclideanLin ψ =
      ∑ p : (Fin (d + 1) × Fin (d + 1)) × Fin 2,
        (if p.2 = 0 then (1 : ℝ) else -1) * ‖ψ.ofLp p‖ ^ 2 := by
  rw [atomSigmaZOp_eq_diagonal]
  have hf : (fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦ if p.2 = 0 then (1 : ℂ) else -1) =
      fun p ↦ (((if p.2 = 0 then (1 : ℝ) else -1) : ℝ) : ℂ) := funext fun p ↦ by split_ifs <;> simp
  rw [hf]; exact expectationValue_diagonal_apply d _ ψ

private lemma normSq_resonantRabiSolBC (d : ℕ) (ω Ωa g t : ℝ) :
    ‖resonantRabiSolBC d ω Ωa g t‖ ^ 2 = (4 * g ^ 2 / finiteRabiFreqSq d ω Ωa g 0) *
      Real.sin (Real.sqrt (finiteRabiFreqSq d ω Ωa g 0) * t / 2) ^ 2 := by
  have hnonneg : 0 ≤ finiteRabiFreqSq d ω Ωa g 0 := by
    rw [finiteRabiFreqSq_def]
    simp only [CharP.cast_eq_zero, zero_add, zero_div, sub_zero, mul_one]; positivity
  rw [resonantRabiSolBC_def, norm_mul,
    show -Complex.I * ((finiteDetuning d ω Ωa 0 / 2 : ℝ) : ℂ) * (t : ℂ) =
      ((-(finiteDetuning d ω Ωa 0 / 2 * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [div_pow, Real.sq_sqrt hnonneg]; ring

private lemma sum_threeStateAnsatz_diag {d : ℕ} (hd : 1 ≤ d) (A B C : ℝ → ℂ) (t : ℝ)
    (f : (Fin (d + 1) × Fin (d + 1)) × Fin 2 → ℝ) :
    ∑ p : (Fin (d + 1) × Fin (d + 1)) × Fin 2,
        f p * ‖(threeStateAnsatzState d 0 0 hd hd A B C t).ofLp p‖ ^ 2 =
      f ((0, 0), atomExcited) * ‖A t‖ ^ 2 + f ((⟨1, by omega⟩, 0), atomGround) * ‖B t‖ ^ 2 +
        f ((0, ⟨1, by omega⟩), atomGround) * ‖C t‖ ^ 2 := by
  let p0 : (Fin (d + 1) × Fin (d + 1)) × Fin 2 := ((0, 0), atomExcited)
  let p1 : (Fin (d + 1) × Fin (d + 1)) × Fin 2 := ((⟨1, by omega⟩, 0), atomGround)
  let p2 : (Fin (d + 1) × Fin (d + 1)) × Fin 2 := ((0, ⟨1, by omega⟩), atomGround)
  have h01 : p0 ≠ p1 := by simp [p0, p1]
  have h02 : p0 ≠ p2 := by simp [p0, p2]
  have h12 : p1 ≠ p2 := by simp [p1, p2, Prod.ext_iff, Fin.ext_iff]
  have hsum (p : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
      f p * ‖(threeStateAnsatzState d 0 0 hd hd A B C t).ofLp p‖ ^ 2 =
      (if p = p0 then f p0 * ‖A t‖ ^ 2 else 0) + (if p = p1 then f p1 * ‖B t‖ ^ 2 else 0) +
      (if p = p2 then f p2 * ‖C t‖ ^ 2 else 0) := by
    rw [threeStateAnsatzState_apply]
    change f p * ‖(if p = p0 then A t else 0) + (if p = p1 then B t else 0) +
        (if p = p2 then C t else 0)‖ ^ 2 = _
    by_cases hp0 : p = p0
    · subst hp0; simp [h01, h02]
    · by_cases hp1 : p = p1
      · subst hp1; simp [hp0, h12]
      · by_cases hp2 : p = p2
        · subst hp2; simp [h02.symm, h12.symm]
        · simp [hp0, hp1, hp2]
  simp_rw [hsum, Finset.sum_add_distrib]; simp [p0, p1, p2]

/-- Closed-form $\langle\hat{n}_x(t)\rangle$ in the $N = 1$ resonant Rabi evolution. -/
theorem expectationValue_modeNumberXOp_resonant_oneExcitation {d : ℕ} (hd : 1 ≤ d)
    (ω Ωa g t : ℝ) :
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (interactionState d ω ω Ωa g g (coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited) t) =
      (4 * g ^ 2 / finiteRabiFreqSq d ω Ωa g 0) *
        Real.sin (Real.sqrt (finiteRabiFreqSq d ω Ωa g 0) * t / 2) ^ 2 := by
  rw [interactionState_resonant_oneExcitation_eq hd, expectationValue_modeNumberXOp_eq,
    sum_threeStateAnsatz_diag hd, normSq_resonantRabiSolBC]; simp

/-- Closed-form $\langle\hat{n}_y(t)\rangle$ in the $N = 1$ resonant Rabi evolution. -/
theorem expectationValue_modeNumberYOp_resonant_oneExcitation {d : ℕ} (hd : 1 ≤ d)
    (ω Ωa g t : ℝ) :
    QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (interactionState d ω ω Ωa g g (coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited) t) =
      (4 * g ^ 2 / finiteRabiFreqSq d ω Ωa g 0) *
        Real.sin (Real.sqrt (finiteRabiFreqSq d ω Ωa g 0) * t / 2) ^ 2 := by
  rw [interactionState_resonant_oneExcitation_eq hd, expectationValue_modeNumberYOp_eq,
    sum_threeStateAnsatz_diag hd, normSq_resonantRabiSolBC]; simp

/-- Closed-form atomic inversion $\langle\hat{\sigma}_z(t)\rangle$ in $N = 1$ resonant Rabi. -/
theorem expectationValue_atomSigmaZOp_resonant_oneExcitation {d : ℕ} (hd : 1 ≤ d)
    (ω Ωa g t : ℝ) :
    QuantumInformation.expectationValue (atomSigmaZOp d).toEuclideanLin
        (interactionState d ω ω Ωa g g (coupledKet d ⟨0, by omega⟩ ⟨0, by omega⟩ atomExcited) t) =
      1 - (16 * g ^ 2 / finiteRabiFreqSq d ω Ωa g 0) *
        Real.sin (Real.sqrt (finiteRabiFreqSq d ω Ωa g 0) * t / 2) ^ 2 := by
  have hnorm := threeStateODESol_norm_sq_const (threeStateODESol_resonantRabiSol d ω Ωa g) t
  have hA0 : resonantRabiSolA d ω Ωa g 0 = 1 := by simp [resonantRabiSolA_def]
  have hBC0 : resonantRabiSolBC d ω Ωa g 0 = 0 := by simp [resonantRabiSolBC_def]
  simp only [hA0, hBC0, norm_one, norm_zero] at hnorm
  norm_num at hnorm
  rw [interactionState_resonant_oneExcitation_eq hd, expectationValue_atomSigmaZOp_eq,
    sum_threeStateAnsatz_diag hd]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (atomGround_ne_atomExcited h))]
  simp only [one_mul, neg_mul]
  rw [normSq_resonantRabiSolBC] at hnorm ⊢; linear_combination hnorm

/-- Two-mode coherent product initial state $\ket{j, \alpha_x, \alpha_y, s}$ (`main.tex:255`). -/
noncomputable def coupledCoherentState (d : ℕ) (αx αy : ℝ) (s : Fin 2) :
    FiniteTwoDimJCMSpace d :=
  ∑ nx : Fin (d + 1), ∑ ny : Fin (d + 1),
    (coherentCoeff d αx nx * coherentCoeff d αy ny) • coupledKet d nx ny s
/-- Definitional expansion of `coupledCoherentState`. -/
lemma coupledCoherentState_def (d : ℕ) (αx αy : ℝ) (s : Fin 2) :
    coupledCoherentState d αx αy s = ∑ nx : Fin (d + 1), ∑ ny : Fin (d + 1),
      (coherentCoeff d αx nx * coherentCoeff d αy ny) • coupledKet d nx ny s := by rfl
/-- Coordinate evaluation of `coupledCoherentState`. -/
@[simp, grind =] lemma coupledCoherentState_apply (d : ℕ) (αx αy : ℝ) (s : Fin 2)
    (k : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (coupledCoherentState d αx αy s).ofLp k =
      if k.2 = s then coherentCoeff d αx k.1.1 * coherentCoeff d αy k.1.2 else 0 := by
  rw [coupledCoherentState_def, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    coupledKet_apply]
  by_cases hs : k.2 = s
  · rw [ite_eq_left hs, Finset.sum_eq_single k.1.1]
    · rw [Finset.sum_eq_single k.1.2]
      · simp [Prod.ext_iff, hs]
      · intro ny _ hny; simp [Prod.ext_iff, hny.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro nx _ hnx; exact Finset.sum_eq_zero fun ny _ ↦ by simp [Prod.ext_iff, hnx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hs]
    exact Finset.sum_eq_zero fun nx _ ↦ Finset.sum_eq_zero fun ny _ ↦ by simp [Prod.ext_iff, hs]

private lemma sum_coupledCoherentState_prod (d : ℕ) (αx αy : ℝ) (s : Fin 2)
    (fx fy : Fin (d + 1) → ℝ) (fs : Fin 2 → ℝ) :
    ∑ p : (Fin (d + 1) × Fin (d + 1)) × Fin 2,
        fx p.1.1 * fy p.1.2 * fs p.2 * ‖(coupledCoherentState d αx αy s).ofLp p‖ ^ 2 =
      (∑ nx : Fin (d + 1), fx nx * coherentModeProb d αx nx) *
        (∑ ny : Fin (d + 1), fy ny * coherentModeProb d αy ny) * fs s := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun nx _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ny _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · simp [coherentModeProb_apply, mul_pow]; ring
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every `coupledCoherentState d αx αy s` is normalized. -/
theorem isNormalizedState_coupledCoherentState (d : ℕ) (αx αy : ℝ) (s : Fin 2) :
    QuantumInformation.IsNormalizedState (coupledCoherentState d αx αy s) := by
  rw [QuantumInformation.isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq]
  have h := sum_coupledCoherentState_prod d αx αy s (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [one_mul, mul_one, sum_coherentModeProb_eq_one] at h; exact h

private lemma sum_nat_coherentModeProb (d : ℕ) (α : ℝ) :
    ∑ n : Fin (d + 1), (n : ℝ) * coherentModeProb d α n = (d : ℝ) * Real.sin (α / 2) ^ 2 := by
  have hmean := expectationValue_modeNumberOp_finiteCoherentState d α
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply] at hmean
  have hterm (n : Fin (d + 1)) :
      ⟪(finiteCoherentState d α).ofLp n,
          ((modeNumberOp d).toEuclideanLin (finiteCoherentState d α)).ofLp n⟫_ℂ =
        (((n : ℝ) * coherentModeProb d α n : ℝ) : ℂ) := by
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, modeNumberOp_eq_diagonal,
      Matrix.mulVec_diagonal, finiteCoherentState_apply]
    rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [coherentModeProb_apply]
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re] at hmean; exact hmean

/-- Initial $x$-mode mean excitation $\langle\hat{n}_x\rangle = d\sin^2(\alpha_x/2)$. -/
theorem expectationValue_modeNumberXOp_coupledCoherentState (d : ℕ) (αx αy : ℝ) (s : Fin 2) :
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (coupledCoherentState d αx αy s) = (d : ℝ) * Real.sin (αx / 2) ^ 2 := by
  rw [expectationValue_modeNumberXOp_eq]
  have h := sum_coupledCoherentState_prod d αx αy s (fun n ↦ (n : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [mul_one, one_mul, sum_nat_coherentModeProb, sum_coherentModeProb_eq_one] at h; exact h

/-- Initial $y$-mode mean excitation $\langle\hat{n}_y\rangle = d\sin^2(\alpha_y/2)$. -/
theorem expectationValue_modeNumberYOp_coupledCoherentState (d : ℕ) (αx αy : ℝ) (s : Fin 2) :
    QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (coupledCoherentState d αx αy s) = (d : ℝ) * Real.sin (αy / 2) ^ 2 := by
  rw [expectationValue_modeNumberYOp_eq]
  have h := sum_coupledCoherentState_prod d αx αy s (fun _ ↦ 1) (fun n ↦ (n : ℝ)) (fun _ ↦ 1)
  simp only [one_mul, mul_one, sum_coherentModeProb_eq_one, sum_nat_coherentModeProb] at h; exact h

/-- Initial atomic inversion $\langle\hat{\sigma}_z\rangle = +1$ for excited coherent state. -/
theorem expectationValue_atomSigmaZOp_coupledCoherentState_atomExcited (d : ℕ) (αx αy : ℝ) :
    QuantumInformation.expectationValue (atomSigmaZOp d).toEuclideanLin
        (coupledCoherentState d αx αy atomExcited) = 1 := by
  rw [expectationValue_atomSigmaZOp_eq]
  have h := sum_coupledCoherentState_prod d αx αy atomExcited (fun _ ↦ 1) (fun _ ↦ 1)
    (fun r ↦ if r = 0 then (1 : ℝ) else -1)
  simp only [one_mul, sum_coherentModeProb_eq_one, mul_one, ↓reduceIte] at h; exact h

/-- Initial atomic inversion $\langle\hat{\sigma}_z\rangle = -1$ for ground coherent state. -/
theorem expectationValue_atomSigmaZOp_coupledCoherentState_atomGround (d : ℕ) (αx αy : ℝ) :
    QuantumInformation.expectationValue (atomSigmaZOp d).toEuclideanLin
        (coupledCoherentState d αx αy atomGround) = -1 := by
  rw [expectationValue_atomSigmaZOp_eq]
  have h := sum_coupledCoherentState_prod d αx αy atomGround (fun _ ↦ 1) (fun _ ↦ 1)
    (fun r ↦ if r = 0 then (1 : ℝ) else -1)
  simp only [one_mul, sum_coherentModeProb_eq_one, atomGround_ne_atomExcited, ↓reduceIte] at h
  exact h

/-- Fock basis initial $x$-mode expectation value $\langle\hat{n}_x\rangle = n_x$. -/
theorem expectationValue_modeNumberXOp_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (coupledKet d nx ny s) = (nx : ℝ) := by
  rw [expectationValue_modeNumberXOp_eq,
    Finset.sum_eq_single_of_mem ((nx, ny), s) (Finset.mem_univ _)
      fun p _ hp ↦ by simp [hp]]
  simp

/-- Fock basis initial $y$-mode expectation value $\langle\hat{n}_y\rangle = n_y$. -/
theorem expectationValue_modeNumberYOp_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (coupledKet d nx ny s) = (ny : ℝ) := by
  rw [expectationValue_modeNumberYOp_eq,
    Finset.sum_eq_single_of_mem ((nx, ny), s) (Finset.mem_univ _)
      fun p _ hp ↦ by simp [hp]]
  simp

/-- Fock basis initial atomic inversion $\langle\hat{\sigma}_z\rangle = \pm 1$. -/
theorem expectationValue_atomSigmaZOp_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    QuantumInformation.expectationValue (atomSigmaZOp d).toEuclideanLin
        (coupledKet d nx ny s) = if s = 0 then 1 else -1 := by
  rw [expectationValue_atomSigmaZOp_eq,
    Finset.sum_eq_single_of_mem ((nx, ny), s) (Finset.mem_univ _)
      fun p _ hp ↦ by simp [hp]]
  simp

/-- Case 1 counterexample refuting literal Eq. (30) (`main.tex:282`):
$\dim \mathcal{H}_d = d + 1 \ne d$, and $\dim \mathcal{H}_{\mathrm{2JC}} = 2(d + 1)^2$. -/
theorem fockKet_finrank_ne_literal_eq30 (d : ℕ) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin (d + 1))) = d + 1 ∧
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (d + 1))) ≠ d ∧
      Module.finrank ℂ (FiniteTwoDimJCMSpace d) = 2 * (d + 1) ^ 2 := by
  refine ⟨finrank_euclideanSpace_fin, by rw [finrank_euclideanSpace_fin]; omega, ?_⟩
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]; ring

/-- Case 1 counterexample refuting $|\alpha_k|^2 = \bar{n}_k / (2j)$ at `main.tex:255`:
for any $d \ge 1$ and $\alpha_x = \pi$, the true normalized mean
$\bar{n}_x / d = \sin^2(\pi/2) = 1 \ne \pi^2$. -/
theorem coherentMean_alpha_sq_ne_sin_sq :
    (∀ d : ℕ, 1 ≤ d → ∀ (αy : ℝ) (s : Fin 2),
      Real.pi ^ 2 ≠
        QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
          (coupledCoherentState d Real.pi αy s) / (d : ℝ)) ∧
      Real.pi ^ 2 ≠ Real.sin (Real.pi / 2) ^ 2 := by
  have hpi : Real.pi ^ 2 ≠ Real.sin (Real.pi / 2) ^ 2 := by
    rw [Real.sin_pi_div_two, one_pow]; nlinarith [Real.two_le_pi]
  refine ⟨fun d hd αy s ↦ ?_, hpi⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expectationValue_modeNumberXOp_coupledCoherentState, mul_div_cancel_left₀ _ hd0]
  exact hpi

/-- Coordinate $x \leftrightarrow y$ exchange isometric equivalence on `FiniteTwoDimJCMSpace d`. -/
noncomputable def swapXY (d : ℕ) : FiniteTwoDimJCMSpace d ≃ₗᵢ[ℂ] FiniteTwoDimJCMSpace d where
  toFun ψ := WithLp.toLp 2 (fun p ↦ ψ.ofLp ((p.1.2, p.1.1), p.2))
  invFun ψ := WithLp.toLp 2 (fun p ↦ ψ.ofLp ((p.1.2, p.1.1), p.2))
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv ⟨fun p ↦ ((p.1.2, p.1.1), p.2), fun p ↦ ((p.1.2, p.1.1), p.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun _ ↦ rfl)
/-- Definitional expansion of `swapXY`. -/
lemma swapXY_def (d : ℕ) (ψ : FiniteTwoDimJCMSpace d) :
    swapXY d ψ = WithLp.toLp 2 (fun p ↦ ψ.ofLp ((p.1.2, p.1.1), p.2)) := by rfl
/-- Coordinate evaluation of `swapXY`. -/
@[simp, grind =] lemma swapXY_apply (d : ℕ) (ψ : FiniteTwoDimJCMSpace d)
    (p : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (swapXY d ψ).ofLp p = ψ.ofLp ((p.1.2, p.1.1), p.2) := by rfl
/-- `swapXY d` is self-inverse. -/
@[simp] lemma swapXY_symm (d : ℕ) : (swapXY d).symm = swapXY d := by rfl
/-- Action of `swapXY` on a coupled basis ket exchanges $n_x \leftrightarrow n_y$. -/
@[simp] lemma swapXY_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    swapXY d (coupledKet d nx ny s) = coupledKet d ny nx s := by
  ext ⟨⟨ix, iy⟩, is⟩; simp [coupledKet_apply, Prod.ext_iff, and_comm]
/-- Balanced coherent states `coupledCoherentState d α α s` are `swapXY`-invariant. -/
theorem swapXY_coupledCoherentState (d : ℕ) (α : ℝ) (s : Fin 2) :
    swapXY d (coupledCoherentState d α α s) = coupledCoherentState d α α s := by
  ext ⟨⟨ix, iy⟩, is⟩; simp [mul_comm]
/-- Every diagonal Fock ket $\ket{j, n, n, s}$ is `swapXY`-invariant. -/
theorem swapXY_coupledKet_diag (d : ℕ) (n : Fin (d + 1)) (s : Fin 2) :
    swapXY d (coupledKet d n n s) = coupledKet d n n s := swapXY_coupledKet d n n s

private lemma finite2JCHam_swapXY_entry (d : ℕ) (ω Ωa g : ℝ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    finite2JCHam d ω ω Ωa g g ((i.1.2, i.1.1), i.2) ((j.1.2, j.1.1), j.2) =
      finite2JCHam d ω ω Ωa g g i j := by
  rcases i with ⟨⟨ix, iy⟩, is⟩; rcases j with ⟨⟨jx, jy⟩, js⟩
  rw [finite2JCHam_def, Matrix.add_apply, Matrix.add_apply]; congr 1
  · rw [free2JCHam_def, spinPlus_mul_spinMinus_eq_diagonal]
    simp only [Matrix.add_apply, Matrix.smul_apply, liftXOp_apply, liftYOp_apply,
      liftAtomOp_apply, Matrix.diagonal_apply, sigmaZ_apply, smul_eq_mul]
    by_cases h1 : ix = jx <;> by_cases h2 : iy = jy <;> by_cases h3 : is = js <;>
      simp [h1, h2, h3]; ring
  · have hX (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) a b :
        (liftXOp d A * liftAtomOp d S) a b =
          if a.1.2 = b.1.2 then A a.1.1 b.1.1 * S a.2 b.2 else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (b.1, a.2)]
      · simp
      · intro k hk; by_cases h1 : k.1 = b.1
        · simp [show a.2 ≠ k.2 from fun h2 ↦ hk (Prod.ext h1 h2.symm)]
        · simp [h1]
    have hY (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) a b :
        (liftYOp d B * liftAtomOp d S) a b =
          if a.1.1 = b.1.1 then B a.1.2 b.1.2 * S a.2 b.2 else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (b.1, a.2)]
      · simp
      · intro k hk; by_cases h1 : k.1 = b.1
        · simp [show a.2 ≠ k.2 from fun h2 ↦ hk (Prod.ext h1 h2.symm)]
        · simp [h1]
    rw [int2JCHam_def]; simp only [Matrix.add_apply, Matrix.smul_apply, hX, hY, smul_eq_mul]; ring

/-- Exchange symmetry of the resonant Hamiltonian: `swapXY` commutes with
`finite2JCHam d ω ω Ωa g g`. -/
theorem swapXY_finite2JCHam_comm (d : ℕ) (ω Ωa g : ℝ) (ψ : FiniteTwoDimJCMSpace d) :
    swapXY d ((finite2JCHam d ω ω Ωa g g).toEuclideanLin ψ) =
      (finite2JCHam d ω ω Ωa g g).toEuclideanLin (swapXY d ψ) := by
  ext i
  simp only [swapXY_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct]
  exact (Fintype.sum_equiv ⟨fun p ↦ ((p.1.2, p.1.1), p.2), fun p ↦ ((p.1.2, p.1.1), p.2),
    fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun j ↦ by simp [finite2JCHam_swapXY_entry])).symm

/-- `swapXY` intertwines resonant Schrödinger evolution. -/
theorem swapXY_schrodingerState_eq (d : ℕ) (ω Ωa g : ℝ)
    (ψ₀ : FiniteTwoDimJCMSpace d) (t : ℝ) :
    swapXY d (schrodingerState d ω ω Ωa g g ψ₀ t) =
      schrodingerState d ω ω Ωa g g (swapXY d ψ₀) t := by
  let u : ℝ → FiniteTwoDimJCMSpace d := fun s ↦
    swapXY d (schrodingerState d ω ω Ωa g g ψ₀ s) -
      schrodingerState d ω ω Ωa g g (swapXY d ψ₀) s
  have hu (s : ℝ) : HasDerivAt u
      ((-Complex.I) • (finite2JCHam d ω ω Ωa g g).toEuclideanLin (u s)) s := by
    let L : FiniteTwoDimJCMSpace d →ₗ[ℝ] FiniteTwoDimJCMSpace d :=
      { toFun := fun v ↦ swapXY d v, map_add' := map_add (swapXY d)
        map_smul' := fun r v ↦ by simp [← Complex.coe_smul] }
    have hL : HasDerivAt (fun r ↦ swapXY d (schrodingerState d ω ω Ωa g g ψ₀ r))
        (swapXY d ((-Complex.I) • (finite2JCHam d ω ω Ωa g g).toEuclideanLin
          (schrodingerState d ω ω Ωa g g ψ₀ s))) s :=
      (ContinuousLinearMap.mk L L.continuous_of_finiteDimensional).hasFDerivAt.comp_hasDerivAt
        s (hasDerivAt_schrodingerState d ω ω Ωa g g ψ₀ s)
    rw [map_smul, swapXY_finite2JCHam_comm] at hL
    convert hL.sub (hasDerivAt_schrodingerState d ω ω Ωa g g (swapXY d ψ₀) s) using 1
    simp only [u, map_sub, smul_sub]
  have hconst := herm_schrodinger_normSq_const (fun _ ↦ finite2JCHam d ω ω Ωa g g)
    (fun _ ↦ isHermitian_finite2JCHam d ω ω Ωa g g) hu t
  have hu0 : u 0 = 0 := by simp [u, schrodingerState_zero]
  rw [hu0, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hconst
  exact sub_eq_zero.mp hconst

/-- In perfect resonance ($\omega_x = \omega_y$, $g_x = g_y$), any `swapXY`-invariant initial
state satisfies $\langle\hat{n}_x(t)\rangle = \langle\hat{n}_y(t)\rangle$ for all $t \in \mathbb{R}$
in both Schrödinger and interaction pictures. -/
theorem expectationValue_modeNumberXOp_eq_modeNumberYOp_of_resonant (d : ℕ) (ω Ωa g : ℝ)
    {ψ₀ : FiniteTwoDimJCMSpace d} (hψ₀ : swapXY d ψ₀ = ψ₀) (t : ℝ) :
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (schrodingerState d ω ω Ωa g g ψ₀ t) =
      QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (schrodingerState d ω ω Ωa g g ψ₀ t) ∧
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (interactionState d ω ω Ωa g g ψ₀ t) =
      QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (interactionState d ω ω Ωa g g ψ₀ t) := by
  have hXY (φ : FiniteTwoDimJCMSpace d) :
      QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin (swapXY d φ) =
        QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin φ := by
    rw [expectationValue_modeNumberXOp_eq, expectationValue_modeNumberYOp_eq]
    exact Fintype.sum_equiv ⟨fun p ↦ ((p.1.2, p.1.1), p.2), fun p ↦ ((p.1.2, p.1.1), p.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun _ ↦ by simp)
  have hS : QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (schrodingerState d ω ω Ωa g g ψ₀ t) =
      QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (schrodingerState d ω ω Ωa g g ψ₀ t) := by
    rw [← hXY (schrodingerState d ω ω Ωa g g ψ₀ t), swapXY_schrodingerState_eq, hψ₀]
  refine ⟨hS, ?_⟩
  rw [← expectationValue_modeNumberXOp_schrodinger_eq_interaction,
    ← expectationValue_modeNumberYOp_schrodinger_eq_interaction]
  exact hS

/-- Under perfect resonance, balanced coherent initial states maintain
$\langle\hat{n}_x(t)\rangle = \langle\hat{n}_y(t)\rangle$ for all $t \in \mathbb{R}$. -/
theorem expectationValue_modeNumberXOp_eq_modeNumberYOp_coupledCoherentState (d : ℕ)
    (ω Ωa g α : ℝ) (s : Fin 2) (t : ℝ) :
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (schrodingerState d ω ω Ωa g g (coupledCoherentState d α α s) t) =
      QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (schrodingerState d ω ω Ωa g g (coupledCoherentState d α α s) t) :=
  (expectationValue_modeNumberXOp_eq_modeNumberYOp_of_resonant d ω Ωa g
    (swapXY_coupledCoherentState d α s) t).1

/-- Under perfect resonance, diagonal Fock initial states maintain
$\langle\hat{n}_x(t)\rangle = \langle\hat{n}_y(t)\rangle$ for all $t \in \mathbb{R}$. -/
theorem expectationValue_modeNumberXOp_eq_modeNumberYOp_coupledKet_diag (d : ℕ)
    (ω Ωa g : ℝ) (n : Fin (d + 1)) (s : Fin 2) (t : ℝ) :
    QuantumInformation.expectationValue (modeNumberXOp d).toEuclideanLin
        (schrodingerState d ω ω Ωa g g (coupledKet d n n s) t) =
      QuantumInformation.expectationValue (modeNumberYOp d).toEuclideanLin
        (schrodingerState d ω ω Ωa g g (coupledKet d n n s) t) :=
  (expectationValue_modeNumberXOp_eq_modeNumberYOp_of_resonant d ω Ωa g
    (swapXY_coupledKet_diag d n s) t).1

end ObservablesAndSymmetry

end Papers.arxiv_2509_07215
