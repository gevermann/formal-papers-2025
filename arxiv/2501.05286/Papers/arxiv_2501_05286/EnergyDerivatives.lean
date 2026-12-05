module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oumarou Oumarou, Pauline J. Ollitrault,
   Cristian L. Cortes, Maximilian Scheurer, Robert M. Parrish, Christian Gogolin, "Molecular
   Properties from Quantum Krylov Subspace Diagonalization", arXiv:2501.05286,
   https://arxiv.org/abs/2501.05286, DOI: https://doi.org/10.1021/acs.jctc.5c00194. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05286.KrylovSubspace
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Analytical Derivatives of Quantum Krylov Energies and Nuclear Gradients

Formalization of Section 2.2 (`main.tex:241-318`) and Appendix A (`main.tex:808-824`) of
*Molecular Properties from Quantum Krylov Subspace Diagonalization* (`arXiv:2501.05286`).

## Main results

* `generalizedEigenvalue_deriv_eq`, `generalizedEigenvalue_deriv_quotient_eq`, and
  `generalizedEigenvalue_deriv_sum_eq`: Appendix A derivation of Eq.
  `eq:general_derivative_of_gs_energy` (`main.tex:246`) and its quotient form (`main.tex:823`).
* `hasDerivAt_matrix_pow_entry`, `hasDerivAt_krylovHam_entry`, `hasDerivAt_krylovOverlap_entry`,
  `krylovHamDeriv_isHankel`: product rule for matrix powers and Krylov matrix element derivatives
  (Eq. `eq:derivative_of_theta_dependent_hamiltonian`, `main.tex:251-255`).
* `card_deriv_ordered_exponent_pairs` and `card_deriv_unordered_exponent_pairs`: exact quadratic
  `D(2D - 1)` ordered and `D²` unordered counts of distinct derivative expectation values
  (`main.tex:256`).
* `krylov_energy_deriv_decomposition`: exact decomposition of the Krylov energy derivative into
  the Hellmann-Feynman expectation value plus the Krylov basis-response (Pulay) term
  `2 Re ⟨Φ_m, (H - E_m I) Ψ_m⟩`.
* `hellmannFeynman_of_exact_eigenstate` and `hellmannFeynman_of_dim_one`: sharp conditions under
  which the Pulay term vanishes and `dE_m/dθ = ⟨Ψ_m | H' | Ψ_m⟩` holds exactly.
* `hasDerivAt_molecularHam_oneBody`, `hasDerivAt_molecularHam_twoBody`,
  `hasDerivAt_molecularKrylovHam_oneBody`, `molecular_nuclear_gradient_chain_rule`:
  derivatives of `H_mol` (Eqs. `eq:est_hamiltonian`, `eq:derivative_of_k_dependent_hamiltonian`,
  `eq:derivative_1rdm`, repaired `eq:derivative_2rdm`, and repaired `eq:nucl_grad_chain_rule`).
* `counterexample_finite_krylov_hellmann_feynman`, `counterexample_two_body_half_factor`,
  `counterexample_nuclear_repulsion_term`: concrete compiling counterexamples documenting the
  formalization notes in `README.md`.
-/

public section

namespace Papers.arxiv_2501_05286

open Matrix Finset
open scoped Topology ComplexOrder

/-! ### Calculus Helpers for Complex-Valued Functions of a Real Parameter -/

section DerivHelpers

/-- Complex conjugation preserves `HasDerivAt` for functions `ℝ → ℂ`. -/
private lemma hasDerivAt_star_complex {f : ℝ → ℂ} {f' : ℂ} {θ₀ : ℝ}
    (hf : HasDerivAt f f' θ₀) :
    HasDerivAt (fun θ ↦ star (f θ)) (star f') θ₀ := by
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ₀ hf
  simpa [Function.comp_def, Complex.star_def] using h

/-- `HasDerivAt` for a finite sum of `ℝ → ℂ` functions. -/
private lemma hasDerivAt_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {f' : ι → ℂ} {θ₀ : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) θ₀) :
    HasDerivAt (fun θ ↦ ∑ i ∈ s, f i θ) (∑ i ∈ s, f' i) θ₀ := by
  simpa using HasDerivAt.fun_sum hf

/-- `HasDerivAt` for the complex quadratic form `star (c θ) ⬝ᵥ (A θ *ᵥ c θ)`. -/
private lemma hasDerivAt_quadForm {m : Type*} [Fintype m]
    {A : ℝ → Matrix m m ℂ} {A' : Matrix m m ℂ} {c : ℝ → m → ℂ} {c' : m → ℂ} {θ₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun θ ↦ A θ i j) (A' i j) θ₀)
    (hc : ∀ i, HasDerivAt (fun θ ↦ c θ i) (c' i) θ₀) :
    HasDerivAt (fun θ ↦ star (c θ) ⬝ᵥ (A θ *ᵥ c θ))
      (star c' ⬝ᵥ (A θ₀ *ᵥ c θ₀) + star (c θ₀) ⬝ᵥ (A' *ᵥ c θ₀) +
        star (c θ₀) ⬝ᵥ (A θ₀ *ᵥ c')) θ₀ := by
  have hfun : (fun θ ↦ star (c θ) ⬝ᵥ (A θ *ᵥ c θ)) =
      fun θ ↦ ∑ i : m, ∑ j : m, star (c θ i) * (A θ i j * c θ j) := by
    ext θ
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [hfun]
  have hderiv : HasDerivAt
      (fun θ ↦ ∑ i : m, ∑ j : m, star (c θ i) * (A θ i j * c θ j))
      (∑ i : m, ∑ j : m,
        (star (c' i) * (A θ₀ i j * c θ₀ j) +
          star (c θ₀ i) * (A' i j * c θ₀ j + A θ₀ i j * c' j))) θ₀ := by
    refine hasDerivAt_finset_sum_complex Finset.univ fun i _ ↦ ?_
    refine hasDerivAt_finset_sum_complex Finset.univ fun j _ ↦ ?_
    exact (hasDerivAt_star_complex (hc i)).mul ((hA i j).mul (hc j))
  convert hderiv using 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper: Hermitian symmetry for `star x ⬝ᵥ (A *ᵥ y)`. -/
private lemma dotProduct_mulVec_hermitian {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (x y : m → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (star y ⬝ᵥ (A *ᵥ x)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
    star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : star (A i j) = A j i := by
    have := congrArg (fun M : Matrix m m ℂ ↦ M j i) hA.eq
    simpa [Matrix.conjTranspose_apply] using this
  rw [hij]
  ring

/-- Helper: double-sum formula for `⟨ψ₀, M ψ₀⟩`. -/
private lemma inner_toEuclideanCLM_eq_double_sum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) :
    inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M ψ₀) =
      ∑ a : n, ∑ b : n, star (ψ₀.ofLp a) * (M a b * ψ₀.ofLp b) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.ofLp_toEuclideanCLM, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

end DerivHelpers

/-! ### Appendix A: Derivative of a Generalized Eigenvalue (`main.tex:246`, `main.tex:808-824`) -/

section GeneralizedEigenvalueDeriv

/-- Appendix A (`main.tex:808-823`) and Eq. `eq:general_derivative_of_gs_energy` (`main.tex:246`):
for differentiable parameter-dependent Hermitian matrices `H(θ), S(θ)` and a differentiable
generalized eigenpair `(E(θ), c(θ))` satisfying `H(θ) c(θ) = E(θ) S(θ) c(θ)` near `θ₀` with
`c(θ₀)ᴴ S(θ₀) c(θ₀) ≠ 0`,
`E'(θ₀) = (cᴴ H' c - E cᴴ S' c) / (cᴴ S c)`. -/
theorem generalizedEigenvalue_deriv_eq {m : Type*} [Fintype m]
    {H S : ℝ → Matrix m m ℂ} {H' S' : Matrix m m ℂ}
    {c : ℝ → m → ℂ} {c' : m → ℂ} {E : ℝ → ℝ} {E' : ℝ} {θ₀ : ℝ}
    (hH : (H θ₀).IsHermitian) (hS : (S θ₀).IsHermitian)
    (hdH : ∀ i j, HasDerivAt (fun θ ↦ H θ i j) (H' i j) θ₀)
    (hdS : ∀ i j, HasDerivAt (fun θ ↦ S θ i j) (S' i j) θ₀)
    (hdc : ∀ i, HasDerivAt (fun θ ↦ c θ i) (c' i) θ₀)
    (hdE : HasDerivAt E E' θ₀)
    (heig : ∀ᶠ θ in 𝓝 θ₀, IsGeneralizedEigenpair (H θ) (S θ) (E θ) (c θ))
    (hnorm : star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c θ₀) ≠ 0) :
    (E' : ℂ) =
      (star (c θ₀) ⬝ᵥ (H' *ᵥ c θ₀) - (E θ₀ : ℂ) * (star (c θ₀) ⬝ᵥ (S' *ᵥ c θ₀))) /
        (star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c θ₀)) := by
  have heig₀ : H θ₀ *ᵥ c θ₀ = (E θ₀ : ℂ) • (S θ₀ *ᵥ c θ₀) :=
    (isGeneralizedEigenpair_iff _ _ _ _).mp heig.self_of_nhds
  have hLHS_deriv := hasDerivAt_quadForm hdH hdc
  have hS_deriv := hasDerivAt_quadForm hdS hdc
  have hE_complex : HasDerivAt (fun θ ↦ (E θ : ℂ)) (E' : ℂ) θ₀ := hdE.ofReal_comp
  have hRHS_deriv := hE_complex.mul hS_deriv
  have heq_nhds : (fun θ ↦ star (c θ) ⬝ᵥ (H θ *ᵥ c θ)) =ᶠ[𝓝 θ₀]
      fun θ ↦ (E θ : ℂ) * (star (c θ) ⬝ᵥ (S θ *ᵥ c θ)) := by
    filter_upwards [heig] with θ hθ
    rw [(isGeneralizedEigenpair_iff _ _ _ _).mp hθ, dotProduct_smul, smul_eq_mul]
  have hderiv_eq :
      star c' ⬝ᵥ (H θ₀ *ᵥ c θ₀) + star (c θ₀) ⬝ᵥ (H' *ᵥ c θ₀) + star (c θ₀) ⬝ᵥ (H θ₀ *ᵥ c') =
        (E' : ℂ) * (star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c θ₀)) +
          (E θ₀ : ℂ) * (star c' ⬝ᵥ (S θ₀ *ᵥ c θ₀) + star (c θ₀) ⬝ᵥ (S' *ᵥ c θ₀) +
            star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c')) :=
    hLHS_deriv.unique (hRHS_deriv.congr_of_eventuallyEq heq_nhds)
  have hcancel1 : star c' ⬝ᵥ (H θ₀ *ᵥ c θ₀) = (E θ₀ : ℂ) * (star c' ⬝ᵥ (S θ₀ *ᵥ c θ₀)) := by
    rw [heig₀, dotProduct_smul, smul_eq_mul]
  have hcancel2 : star (c θ₀) ⬝ᵥ (H θ₀ *ᵥ c') = (E θ₀ : ℂ) * (star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c')) := by
    rw [dotProduct_mulVec_hermitian hH, heig₀, dotProduct_smul, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      ← dotProduct_mulVec_hermitian hS]
  rw [hcancel1, hcancel2] at hderiv_eq
  have hlin : (E' : ℂ) * (star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c θ₀)) =
      star (c θ₀) ⬝ᵥ (H' *ᵥ c θ₀) - (E θ₀ : ℂ) * (star (c θ₀) ⬝ᵥ (S' *ᵥ c θ₀)) := by
    linear_combination -hderiv_eq
  exact eq_div_of_mul_eq hnorm hlin

/-- Equivalent quotient-rule form of Appendix A (`main.tex:823`):
`E' = ((cᴴ H' c)(cᴴ S c) - (cᴴ S' c)(cᴴ H c)) / (cᴴ S c)²`. -/
theorem generalizedEigenvalue_deriv_quotient_eq {m : Type*} [Fintype m]
    {H S : ℝ → Matrix m m ℂ} {H' S' : Matrix m m ℂ}
    {c : ℝ → m → ℂ} {c' : m → ℂ} {E : ℝ → ℝ} {E' : ℝ} {θ₀ : ℝ}
    (hH : (H θ₀).IsHermitian) (hS : (S θ₀).IsHermitian)
    (hdH : ∀ i j, HasDerivAt (fun θ ↦ H θ i j) (H' i j) θ₀)
    (hdS : ∀ i j, HasDerivAt (fun θ ↦ S θ i j) (S' i j) θ₀)
    (hdc : ∀ i, HasDerivAt (fun θ ↦ c θ i) (c' i) θ₀)
    (hdE : HasDerivAt E E' θ₀)
    (heig : ∀ᶠ θ in 𝓝 θ₀, IsGeneralizedEigenpair (H θ) (S θ) (E θ) (c θ))
    (hnorm : star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c θ₀) ≠ 0) :
    (E' : ℂ) =
      ((star (c θ₀) ⬝ᵥ (H' *ᵥ c θ₀)) * (star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c θ₀)) -
        (star (c θ₀) ⬝ᵥ (S' *ᵥ c θ₀)) * (star (c θ₀) ⬝ᵥ (H θ₀ *ᵥ c θ₀))) /
        (star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c θ₀)) ^ 2 := by
  rw [generalizedEigenvalue_deriv_eq hH hS hdH hdS hdc hdE heig hnorm]
  have heig₀ : H θ₀ *ᵥ c θ₀ = (E θ₀ : ℂ) • (S θ₀ *ᵥ c θ₀) :=
    (isGeneralizedEigenpair_iff _ _ _ _).mp heig.self_of_nhds
  rw [heig₀, dotProduct_smul, smul_eq_mul]
  field_simp [hnorm]

/-- Sum form of Eq. `eq:general_derivative_of_gs_energy` (`main.tex:246`):
`E' = (1 / ∑ i j, (c_i)* c_j S_{ij}) * ∑ i j, (c_i)* c_j (H'_{ij} - E S'_{ij})`. -/
theorem generalizedEigenvalue_deriv_sum_eq {m : Type*} [Fintype m]
    {H S : ℝ → Matrix m m ℂ} {H' S' : Matrix m m ℂ}
    {c : ℝ → m → ℂ} {c' : m → ℂ} {E : ℝ → ℝ} {E' : ℝ} {θ₀ : ℝ}
    (hH : (H θ₀).IsHermitian) (hS : (S θ₀).IsHermitian)
    (hdH : ∀ i j, HasDerivAt (fun θ ↦ H θ i j) (H' i j) θ₀)
    (hdS : ∀ i j, HasDerivAt (fun θ ↦ S θ i j) (S' i j) θ₀)
    (hdc : ∀ i, HasDerivAt (fun θ ↦ c θ i) (c' i) θ₀)
    (hdE : HasDerivAt E E' θ₀)
    (heig : ∀ᶠ θ in 𝓝 θ₀, IsGeneralizedEigenpair (H θ) (S θ) (E θ) (c θ))
    (hnorm : star (c θ₀) ⬝ᵥ (S θ₀ *ᵥ c θ₀) ≠ 0) :
    (E' : ℂ) =
      (∑ i : m, ∑ j : m, star (c θ₀ i) * c θ₀ j * (H' i j - (E θ₀ : ℂ) * S' i j)) /
        (∑ i : m, ∑ j : m, star (c θ₀ i) * c θ₀ j * S θ₀ i j) := by
  rw [generalizedEigenvalue_deriv_eq hH hS hdH hdS hdc hdE heig hnorm]
  congr 1
  · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end GeneralizedEigenvalueDeriv

/-! ### Product Rule for Krylov Matrix Derivatives and `O(D²)` Scaling (`main.tex:248-256`) -/

section MatrixPowerDeriv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Noncommutative matrix power derivative `d/dθ (H(θ)^k) = ∑_{r=0}^{k-1} H^r H' H^{k-1-r}`
(`main.tex:251`). -/
noncomputable def matrixPowDeriv (H H' : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  ∑ r : Fin k, H ^ r.1 * H' * H ^ (k - 1 - r.1)

/-- Entrywise derivative of `H(θ)^k` equals `matrixPowDeriv (H θ₀) H' k` (`main.tex:251`). -/
theorem hasDerivAt_matrix_pow_entry {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ} {θ₀ : ℝ}
    (hdH : ∀ a b, HasDerivAt (fun θ ↦ H θ a b) (H' a b) θ₀) :
    ∀ k a b, HasDerivAt (fun θ ↦ (H θ ^ k) a b) (matrixPowDeriv (H θ₀) H' k a b) θ₀ := by
  intro k
  induction k with
  | zero =>
    intro a b
    have hconst : (fun θ ↦ (H θ ^ 0) a b) = fun _ ↦ (1 : Matrix n n ℂ) a b := by
      ext θ; simp
    have hzero : matrixPowDeriv (H θ₀) H' 0 a b = 0 := by
      simp [matrixPowDeriv]
    rw [hconst, hzero]
    exact hasDerivAt_const θ₀ _
  | succ k ih =>
    intro a b
    have hpow : (fun θ ↦ (H θ ^ (k + 1)) a b) =
        fun θ ↦ ∑ x : n, (H θ ^ k) a x * H θ x b := by
      ext θ
      simp [pow_succ, Matrix.mul_apply]
    rw [hpow]
    have hsum : HasDerivAt (fun θ ↦ ∑ x : n, (H θ ^ k) a x * H θ x b)
        (∑ x : n, (matrixPowDeriv (H θ₀) H' k a x * H θ₀ x b +
          (H θ₀ ^ k) a x * H' x b)) θ₀ :=
      hasDerivAt_finset_sum_complex Finset.univ fun x _ ↦ (ih a x).mul (hdH x b)
    convert hsum using 1
    have hsplit : matrixPowDeriv (H θ₀) H' (k + 1) =
        matrixPowDeriv (H θ₀) H' k * H θ₀ + H θ₀ ^ k * H' := by
      simp only [matrixPowDeriv, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
        Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hexp : k - r.1 = (k - 1 - r.1) + 1 := by omega
        simp only [Nat.add_sub_cancel, hexp, pow_succ, Matrix.mul_assoc]
      · simp
    rw [hsplit, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

/-- Eq. `eq:derivative_of_theta_dependent_hamiltonian` (`main.tex:251`): derivative of the Krylov
projected Hamiltonian entry `H̃_{ij}(θ)` is
`∑_{k=0}^{i+j} ⟨ψ₀ | H(θ₀)^k H' H(θ₀)^{i+j-k} | ψ₀⟩`. -/
theorem hasDerivAt_krylovHam_entry {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ} {θ₀ : ℝ}
    (hH : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsHermitian)
    (hdH : ∀ a b, HasDerivAt (fun θ ↦ H θ a b) (H' a b) θ₀)
    (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (i j : Fin D) :
    HasDerivAt (fun θ ↦ krylovHam (H θ) ψ₀ D i j)
      (∑ k : Fin (i.1 + j.1 + 1),
        inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (H θ₀ ^ k.1 * H' * H θ₀ ^ (i.1 + j.1 - k.1)) ψ₀)) θ₀ := by
  have heq : (fun θ ↦ krylovHam (H θ) ψ₀ D i j) =ᶠ[𝓝 θ₀]
      fun θ ↦ ∑ a : n, ∑ b : n,
        star (ψ₀.ofLp a) * ((H θ ^ (i.1 + j.1 + 1)) a b * ψ₀.ofLp b) := by
    filter_upwards [hH] with θ hθ
    rw [krylovHam_eq_moment hθ, inner_toEuclideanCLM_eq_double_sum]
  have hd : HasDerivAt
      (fun θ ↦ ∑ a : n, ∑ b : n,
        star (ψ₀.ofLp a) * ((H θ ^ (i.1 + j.1 + 1)) a b * ψ₀.ofLp b))
      (∑ a : n, ∑ b : n,
        star (ψ₀.ofLp a) *
          (matrixPowDeriv (H θ₀) H' (i.1 + j.1 + 1) a b * ψ₀.ofLp b)) θ₀ := by
    refine hasDerivAt_finset_sum_complex Finset.univ fun a _ ↦ ?_
    refine hasDerivAt_finset_sum_complex Finset.univ fun b _ ↦ ?_
    have h1 := (hasDerivAt_matrix_pow_entry hdH (i.1 + j.1 + 1) a b).mul_const (ψ₀.ofLp b)
    exact h1.const_mul (star (ψ₀.ofLp a))
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← inner_toEuclideanCLM_eq_double_sum]
  simp only [matrixPowDeriv, map_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum,
    Nat.add_sub_cancel]

/-- Derivative of the Krylov overlap matrix entry `S̃_{ij}(θ)` (`main.tex:255`):
`dS̃_{ij}/dθ = ∑_{k=0}^{i+j-1} ⟨ψ₀ | H(θ₀)^k H' H(θ₀)^{i+j-1-k} | ψ₀⟩`. -/
theorem hasDerivAt_krylovOverlap_entry {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ} {θ₀ : ℝ}
    (hH : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsHermitian)
    (hdH : ∀ a b, HasDerivAt (fun θ ↦ H θ a b) (H' a b) θ₀)
    (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (i j : Fin D) :
    HasDerivAt (fun θ ↦ krylovOverlap (H θ) ψ₀ D i j)
      (∑ k : Fin (i.1 + j.1),
        inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (H θ₀ ^ k.1 * H' * H θ₀ ^ (i.1 + j.1 - 1 - k.1)) ψ₀)) θ₀ := by
  have heq : (fun θ ↦ krylovOverlap (H θ) ψ₀ D i j) =ᶠ[𝓝 θ₀]
      fun θ ↦ ∑ a : n, ∑ b : n,
        star (ψ₀.ofLp a) * ((H θ ^ (i.1 + j.1)) a b * ψ₀.ofLp b) := by
    filter_upwards [hH] with θ hθ
    rw [krylovOverlap_eq_moment hθ, inner_toEuclideanCLM_eq_double_sum]
  have hd : HasDerivAt
      (fun θ ↦ ∑ a : n, ∑ b : n,
        star (ψ₀.ofLp a) * ((H θ ^ (i.1 + j.1)) a b * ψ₀.ofLp b))
      (∑ a : n, ∑ b : n,
        star (ψ₀.ofLp a) *
          (matrixPowDeriv (H θ₀) H' (i.1 + j.1) a b * ψ₀.ofLp b)) θ₀ := by
    refine hasDerivAt_finset_sum_complex Finset.univ fun a _ ↦ ?_
    refine hasDerivAt_finset_sum_complex Finset.univ fun b _ ↦ ?_
    have h1 := (hasDerivAt_matrix_pow_entry hdH (i.1 + j.1) a b).mul_const (ψ₀.ofLp b)
    exact h1.const_mul (star (ψ₀.ofLp a))
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← inner_toEuclideanCLM_eq_double_sum]
  simp only [matrixPowDeriv, map_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum]

/-- The derivative matrix `dH̃/dθ` retains the Hankel property (`main.tex:254`). -/
theorem krylovHamDeriv_isHankel (H H' : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) :
    IsHankel (Matrix.of fun i j : Fin D ↦
      inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (matrixPowDeriv H H' (i.1 + j.1 + 1)) ψ₀)) := by
  rw [isHankel_iff]
  intro i₁ j₁ i₂ j₂ hij
  simp only [Matrix.of_apply, hij]

/-- Exact quadratic count of ordered exponent pairs `(a, b)` with `a + b ≤ 2D - 2` occurring in
Eq. `eq:derivative_of_theta_dependent_hamiltonian` across all `0 ≤ i, j < D`:
`|{(a, b) : a + b ≤ 2D - 2}| = D(2D - 1)` (`main.tex:256`). -/
theorem card_deriv_ordered_exponent_pairs {D : ℕ} (hD : 0 < D) :
    ((Finset.range (2 * D - 1) ×ˢ Finset.range (2 * D - 1)).filter
      fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ 2 * D - 2).card = D * (2 * D - 1) := by
  have haux : ∀ m : ℕ,
      ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ m).card = (m + 1) * (m + 2) / 2 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hpart :
          ((Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter
            fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ m + 1) =
          ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
            fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ m) ∪
          (Finset.range (m + 2)).image fun a ↦ (a, m + 1 - a) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          by_cases hle : a + b ≤ m
          · exact Or.inl ⟨⟨by omega, by omega⟩, hle⟩
          · exact Or.inr ⟨a, ha, rfl, by omega⟩
        · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
          · exact ⟨⟨ha', by omega⟩, by omega⟩
      have hdisj : Disjoint
          ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
            fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ m)
          ((Finset.range (m + 2)).image fun a ↦ (a, m + 1 - a)) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨a', ha', rfl, rfl⟩
        omega
      have hinj : Set.InjOn (fun a ↦ (a, m + 1 - a)) (Finset.range (m + 2) : Set ℕ) := by
        intro a₁ _ a₂ _ h
        exact (Prod.mk.inj h).1
      rw [hpart, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
        Finset.card_range]
      have h2 : ∃ q, (m + 1) * (m + 2) = 2 * q := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
      rcases h2 with ⟨q, hq⟩
      have hnext : (m + 1 + 1) * (m + 1 + 2) = 2 * (q + (m + 2)) := by linarith
      rw [hq, hnext, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have hm : 2 * D - 1 = (2 * D - 2) + 1 := by omega
  rw [hm, haux (2 * D - 2)]
  have h2D : (2 * D - 2 + 1) * (2 * D - 2 + 2) = 2 * (D * (2 * D - 1)) := by
    have h1 : 2 * D - 2 + 1 = 2 * D - 1 := by omega
    have h2 : 2 * D - 2 + 2 = 2 * D := by omega
    rw [h1, h2]
    ring
  rw [h2D, Nat.mul_div_cancel_left _ (by decide), ← hm]

/-- Exact quadratic count of unordered exponent pairs `(a, b)` with `a ≤ b` and `a + b ≤ 2D - 2`
(accounting for Hermitian conjugate symmetry `⟨ψ₀ | H^b H' H^a | ψ₀⟩ = ⟨ψ₀ | H^a H' H^b | ψ₀⟩*`):
`|{(a, b) : a ≤ b ∧ a + b ≤ 2D - 2}| = D²` (`main.tex:256`). -/
theorem card_deriv_unordered_exponent_pairs (D : ℕ) :
    ((Finset.range (2 * D) ×ˢ Finset.range (2 * D)).filter
      fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ 2 * D - 2).card = D ^ 2 := by
  induction D with
  | zero => decide
  | succ D ih =>
    by_cases hD0 : D = 0
    · subst hD0; decide
    · have hpart :
          ((Finset.range (2 * (D + 1)) ×ˢ Finset.range (2 * (D + 1))).filter
            fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ 2 * (D + 1) - 2) =
          ((Finset.range (2 * D) ×ˢ Finset.range (2 * D)).filter
            fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ 2 * D - 2) ∪
          (((Finset.range D).image fun a ↦ (a, 2 * D - 1 - a)) ∪
            ((Finset.range (D + 1)).image fun a ↦ (a, 2 * D - a))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab, hsum⟩
          by_cases hle : a + b ≤ 2 * D - 2
          · exact Or.inl ⟨⟨by omega, by omega⟩, hab, hle⟩
          · by_cases heq1 : a + b = 2 * D - 1
            · exact Or.inr (Or.inl ⟨a, by omega, rfl, by omega⟩)
            · exact Or.inr (Or.inr ⟨a, by omega, rfl, by omega⟩)
        · rintro (⟨⟨ha, hb⟩, hab, hsum⟩ | ⟨a', ha', rfl, rfl⟩ | ⟨a', ha', rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, hab, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      have hdisj1 : Disjoint
          ((Finset.range (2 * D) ×ˢ Finset.range (2 * D)).filter
            fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ 2 * D - 2)
          (((Finset.range D).image fun a ↦ (a, 2 * D - 1 - a)) ∪
            ((Finset.range (D + 1)).image fun a ↦ (a, 2 * D - a))) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range,
          Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨a', ha', rfl, rfl⟩ | ⟨a', ha', rfl, rfl⟩ <;> omega
      have hdisj2 : Disjoint
          ((Finset.range D).image fun a ↦ (a, 2 * D - 1 - a))
          ((Finset.range (D + 1)).image fun a ↦ (a, 2 * D - a)) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨a₁, ha₁, rfl, rfl⟩
        rcases h2 with ⟨a₂, ha₂, hEq1, hEq2⟩
        omega
      have hinj1 : Set.InjOn (fun a ↦ (a, 2 * D - 1 - a)) (Finset.range D : Set ℕ) :=
        fun _ _ _ _ h ↦ (Prod.mk.inj h).1
      have hinj2 : Set.InjOn (fun a ↦ (a, 2 * D - a)) (Finset.range (D + 1) : Set ℕ) :=
        fun _ _ _ _ h ↦ (Prod.mk.inj h).1
      rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
        ih, Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
        Finset.card_range, Finset.card_range]
      ring

end MatrixPowerDeriv

/-! ### Exact Krylov Pulay Decomposition and Hellmann-Feynman Repair (`main.tex:294-301`) -/

section PulayAndHellmannFeynman

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Krylov basis-response (Pulay) vector `|Φ⟩ := ∑_i c_i (d/dθ (H^i |ψ₀⟩))`. -/
noncomputable def krylovBasisResponse (H H' : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) {D : ℕ}
    (c : Fin D → ℂ) : EuclideanSpace ℂ n :=
  ∑ i : Fin D, c i • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (matrixPowDeriv H H' i.1) ψ₀

/-- Product-rule identity for matrix power derivative:
`matrixPowDeriv H H' (i + j) = matrixPowDeriv H H' i * H^j + H^i * matrixPowDeriv H H' j`. -/
private lemma matrixPowDeriv_add (H H' : Matrix n n ℂ) (i j : ℕ) :
    matrixPowDeriv H H' (i + j) =
      matrixPowDeriv H H' i * H ^ j + H ^ i * matrixPowDeriv H H' j := by
  simp only [matrixPowDeriv, Finset.sum_mul, Finset.mul_sum]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : i + j - 1 - r.1 = (i - 1 - r.1) + j := by omega
    simp only [Fin.val_castAdd, hexp, pow_add, Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : i + j - 1 - (i + r.1) = j - 1 - r.1 := by omega
    simp only [Fin.val_natAdd, hexp, pow_add, Matrix.mul_assoc]

/-- Exact derivative decomposition of the Krylov energy (`main.tex:246`, `main.tex:251`,
`main.tex:294-301`):
for a normalized Krylov eigenstate `|Ψ₀⟩ = ∑_i c_i H^i |ψ₀⟩`,
`dE/dθ = Re ⟨Ψ₀ | H' | Ψ₀⟩ + 2 Re ⟨Φ₀ | (H - E I) | Ψ₀⟩`,
where `|Φ₀⟩ = ∑_i c_i (d/dθ (H^i |ψ₀⟩))` is the Krylov basis-response (Pulay) vector. -/
theorem krylov_energy_deriv_decomposition {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ}
    {ψ₀ : EuclideanSpace ℂ n} {D : ℕ} {c : ℝ → Fin D → ℂ} {c' : Fin D → ℂ}
    {E : ℝ → ℝ} {E' : ℝ} {θ₀ : ℝ}
    (hH : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsHermitian)
    (hH' : H'.IsHermitian)
    (hdH : ∀ a b, HasDerivAt (fun θ ↦ H θ a b) (H' a b) θ₀)
    (hdc : ∀ i, HasDerivAt (fun θ ↦ c θ i) (c' i) θ₀)
    (hdE : HasDerivAt E E' θ₀)
    (heig : ∀ᶠ θ in 𝓝 θ₀,
      IsGeneralizedEigenpair (krylovHam (H θ) ψ₀ D) (krylovOverlap (H θ) ψ₀ D) (E θ) (c θ))
    (hnorm : ‖krylovCombination (fun k : Fin D ↦ krylovState (H θ₀) ψ₀ k.1) (c θ₀)‖ = 1) :
    let Ψ₀ := krylovCombination (fun k : Fin D ↦ krylovState (H θ₀) ψ₀ k.1) (c θ₀)
    let Φ₀ := krylovBasisResponse (H θ₀) H' ψ₀ (c θ₀)
    (E' : ℂ) =
      inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H' Ψ₀) +
        inner ℂ Φ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) Ψ₀ - (E θ₀ : ℂ) • Ψ₀) +
        inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) Ψ₀ - (E θ₀ : ℂ) • Ψ₀) Φ₀ ∧
      E' = (inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H' Ψ₀)).re +
        2 * (inner ℂ Φ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) Ψ₀ -
          (E θ₀ : ℂ) • Ψ₀)).re := by
  intro Ψ₀ Φ₀
  have hH₀ : (H θ₀).IsHermitian := hH.self_of_nhds
  let Htilde' : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.of fun i j ↦ inner ℂ ψ₀
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (matrixPowDeriv (H θ₀) H' (i.1 + j.1 + 1)) ψ₀)
  let Stilde' : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.of fun i j ↦ inner ℂ ψ₀
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (matrixPowDeriv (H θ₀) H' (i.1 + j.1)) ψ₀)
  have hdHtilde : ∀ i j, HasDerivAt (fun θ ↦ krylovHam (H θ) ψ₀ D i j) (Htilde' i j) θ₀ := by
    intro i j
    have h1 := hasDerivAt_krylovHam_entry hH hdH ψ₀ D i j
    refine h1.congr_deriv ?_
    simp only [Htilde', Matrix.of_apply, matrixPowDeriv, map_sum, FunLike.coe_sum,
      Finset.sum_apply, inner_sum, Nat.add_sub_cancel]
  have hdStilde : ∀ i j, HasDerivAt (fun θ ↦ krylovOverlap (H θ) ψ₀ D i j) (Stilde' i j) θ₀ := by
    intro i j
    have h1 := hasDerivAt_krylovOverlap_entry hH hdH ψ₀ D i j
    refine h1.congr_deriv ?_
    simp only [Stilde', Matrix.of_apply, matrixPowDeriv, map_sum, FunLike.coe_sum,
      Finset.sum_apply, inner_sum]
  have hSnorm : star (c θ₀) ⬝ᵥ (krylovOverlap (H θ₀) ψ₀ D *ᵥ c θ₀) = 1 := by
    rw [krylovOverlap_eq_overlapMatrix, ← inner_krylovCombination_eq_quadForm]
    change inner ℂ Ψ₀ Ψ₀ = 1
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hHtilde_herm : (krylovHam (H θ₀) ψ₀ D).IsHermitian := by
    rw [krylovHam_eq_projectedHam]
    exact projectedHam_isHermitian hH₀ _
  have hStilde_herm : (krylovOverlap (H θ₀) ψ₀ D).IsHermitian := by
    rw [krylovOverlap_eq_overlapMatrix]
    exact overlapMatrix_isHermitian _
  have hE' := generalizedEigenvalue_deriv_eq hHtilde_herm hStilde_herm
    hdHtilde hdStilde hdc hdE heig (by rw [hSnorm]; exact one_ne_zero)
  rw [hSnorm, div_one] at hE'
  have hpowDeriv_herm : ∀ k : ℕ, (matrixPowDeriv (H θ₀) H' k).IsHermitian := by
    intro k
    rw [Matrix.IsHermitian, matrixPowDeriv, Matrix.conjTranspose_sum]
    refine Finset.sum_bij (fun (r : Fin k) _ ↦ (⟨k - 1 - r.1, by omega⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _) (fun r₁ _ r₂ _ h ↦ by ext; simp at h; omega)
      (fun r _ ↦ ⟨⟨k - 1 - r.1, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
      fun r _ ↦ ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hH₀.eq, hH'.eq,
      Matrix.mul_assoc]
    have hexp : k - 1 - (k - 1 - r.1) = r.1 := by omega
    rw [hexp]
  have hpow_herm : ∀ k : ℕ, (H θ₀ ^ k).IsHermitian := fun k ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hH₀.eq]
  have hinner_herm : ∀ {M : Matrix n n ℂ}, M.IsHermitian → ∀ x y : EuclideanSpace ℂ n,
      inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M x) y =
        inner ℂ x (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M y) := by
    intro M hM x y
    rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM, hM.eq]
  have hH_entry : ∀ i j : Fin D,
      Htilde' i j =
        inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (matrixPowDeriv (H θ₀) H' i.1) ψ₀)
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) (krylovState (H θ₀) ψ₀ j.1)) +
        inner ℂ (krylovState (H θ₀) ψ₀ i.1)
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H' (krylovState (H θ₀) ψ₀ j.1)) +
        inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) (krylovState (H θ₀) ψ₀ i.1))
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (matrixPowDeriv (H θ₀) H' j.1) ψ₀) := by
    intro i j
    have h1 : matrixPowDeriv (H θ₀) H' (i.1 + j.1 + 1) =
        matrixPowDeriv (H θ₀) H' i.1 * H θ₀ * H θ₀ ^ j.1 +
          H θ₀ ^ i.1 * H' * H θ₀ ^ j.1 +
          H θ₀ ^ i.1 * H θ₀ * matrixPowDeriv (H θ₀) H' j.1 := by
      have ha : i.1 + j.1 + 1 = i.1 + (1 + j.1) := by omega
      rw [ha, matrixPowDeriv_add, matrixPowDeriv_add]
      have hbase : matrixPowDeriv (H θ₀) H' 1 = H' := by
        simp [matrixPowDeriv]
      rw [hbase, pow_one, Matrix.mul_add, pow_add, pow_one]
      simp only [Matrix.mul_assoc, add_assoc]
    simp only [Htilde', Matrix.of_apply, h1, map_add, add_apply, inner_add_right,
      krylovState_eq_pow_apply]
    congr 1
    · congr 1
      · rw [hinner_herm (hpowDeriv_herm i.1)]
        simp only [map_mul, mul_apply_eq_comp, Matrix.mul_assoc]
      · rw [hinner_herm (hpow_herm i.1)]
        simp only [map_mul, mul_apply_eq_comp, Matrix.mul_assoc]
    · rw [hinner_herm hH₀, hinner_herm (hpow_herm i.1)]
      simp only [map_mul, mul_apply_eq_comp, Matrix.mul_assoc]
  have hS_entry : ∀ i j : Fin D,
      Stilde' i j =
        inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (matrixPowDeriv (H θ₀) H' i.1) ψ₀)
          (krylovState (H θ₀) ψ₀ j.1) +
        inner ℂ (krylovState (H θ₀) ψ₀ i.1)
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (matrixPowDeriv (H θ₀) H' j.1) ψ₀) := by
    intro i j
    simp only [Stilde', Matrix.of_apply, matrixPowDeriv_add, map_add, add_apply,
      inner_add_right, krylovState_eq_pow_apply]
    congr 1
    · rw [hinner_herm (hpowDeriv_herm i.1)]
      simp only [map_mul, mul_apply_eq_comp]
    · rw [hinner_herm (hpow_herm i.1)]
      simp only [map_mul, mul_apply_eq_comp]
  have hmain : (E' : ℂ) =
      inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H' Ψ₀) +
        inner ℂ Φ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) Ψ₀ - (E θ₀ : ℂ) • Ψ₀) +
        inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) Ψ₀ - (E θ₀ : ℂ) • Ψ₀) Φ₀ := by
    rw [hE']
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, hH_entry, hS_entry,
      Ψ₀, Φ₀, krylovCombination_eq_sum, krylovBasisResponse, map_sum, map_smul,
      inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      sum_inner, inner_sum, Complex.star_def, Complex.conj_ofReal]
    simp only [Finset.mul_sum, mul_add, mul_sub, add_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hmain, ?_⟩
  have hre := congrArg Complex.re hmain
  rw [Complex.ofReal_re, Complex.add_re, Complex.add_re] at hre
  have hconj :
      (inner ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) Ψ₀ - (E θ₀ : ℂ) • Ψ₀) Φ₀).re =
        (inner ℂ Φ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀) Ψ₀ - (E θ₀ : ℂ) • Ψ₀)).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  linarith

/-- Sharp repair of Eq. `eq:derivative_1rdm` (`main.tex:294-296`): when the normalized Krylov state
`|Ψ₀⟩` is an exact eigenstate of `H(θ₀)` (the converged Krylov limit `H(θ₀)|Ψ₀⟩ = E(θ₀)|Ψ₀⟩`), the
Pulay term vanishes and the Hellmann-Feynman formula `dE/dθ = ⟨Ψ₀ | H' | Ψ₀⟩` holds exactly. -/
theorem hellmannFeynman_of_exact_eigenstate {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ}
    {ψ₀ : EuclideanSpace ℂ n} {D : ℕ} {c : ℝ → Fin D → ℂ} {c' : Fin D → ℂ}
    {E : ℝ → ℝ} {E' : ℝ} {θ₀ : ℝ}
    (hH : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsHermitian)
    (hH' : H'.IsHermitian)
    (hdH : ∀ a b, HasDerivAt (fun θ ↦ H θ a b) (H' a b) θ₀)
    (hdc : ∀ i, HasDerivAt (fun θ ↦ c θ i) (c' i) θ₀)
    (hdE : HasDerivAt E E' θ₀)
    (heig : ∀ᶠ θ in 𝓝 θ₀,
      IsGeneralizedEigenpair (krylovHam (H θ) ψ₀ D) (krylovOverlap (H θ) ψ₀ D) (E θ) (c θ))
    (hnorm : ‖krylovCombination (fun k : Fin D ↦ krylovState (H θ₀) ψ₀ k.1) (c θ₀)‖ = 1)
    (hexact : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H θ₀)
      (krylovCombination (fun k : Fin D ↦ krylovState (H θ₀) ψ₀ k.1) (c θ₀)) =
      (E θ₀ : ℂ) • krylovCombination (fun k : Fin D ↦ krylovState (H θ₀) ψ₀ k.1) (c θ₀)) :
    let Ψ₀ := krylovCombination (fun k : Fin D ↦ krylovState (H θ₀) ψ₀ k.1) (c θ₀)
    (E' : ℂ) = inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H' Ψ₀) := by
  intro Ψ₀
  have hdec := (krylov_energy_deriv_decomposition hH hH' hdH hdc hdE heig hnorm).1
  simpa [Ψ₀, hexact] using hdec

/-- For `D = 1` (`|ψ₀⟩` independent of `θ`), the Krylov basis-response vector vanishes identically
and the Hellmann-Feynman formula holds unconditionally. -/
theorem hellmannFeynman_of_dim_one {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ}
    {ψ₀ : EuclideanSpace ℂ n} {c : ℝ → Fin 1 → ℂ} {c' : Fin 1 → ℂ}
    {E : ℝ → ℝ} {E' : ℝ} {θ₀ : ℝ}
    (hH : ∀ᶠ θ in 𝓝 θ₀, (H θ).IsHermitian)
    (hH' : H'.IsHermitian)
    (hdH : ∀ a b, HasDerivAt (fun θ ↦ H θ a b) (H' a b) θ₀)
    (hdc : ∀ i, HasDerivAt (fun θ ↦ c θ i) (c' i) θ₀)
    (hdE : HasDerivAt E E' θ₀)
    (heig : ∀ᶠ θ in 𝓝 θ₀,
      IsGeneralizedEigenpair (krylovHam (H θ) ψ₀ 1) (krylovOverlap (H θ) ψ₀ 1) (E θ) (c θ))
    (hnorm : ‖krylovCombination (fun k : Fin 1 ↦ krylovState (H θ₀) ψ₀ k.1) (c θ₀)‖ = 1) :
    let Ψ₀ := krylovCombination (fun k : Fin 1 ↦ krylovState (H θ₀) ψ₀ k.1) (c θ₀)
    (E' : ℂ) = inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H' Ψ₀) := by
  intro Ψ₀
  have hdec := (krylov_energy_deriv_decomposition hH hH' hdH hdc hdE heig hnorm).1
  have hPhi0 : krylovBasisResponse (H θ₀) H' ψ₀ (c θ₀) = 0 := by
    simp [krylovBasisResponse, matrixPowDeriv]
  simpa [Ψ₀, hPhi0] using hdec

end PulayAndHellmannFeynman

/-! ### Molecular Electronic-Structure Hamiltonian Derivatives (`main.tex:264-301`) -/

section MolecularDerivatives

variable {n σ : Type*} [Fintype n] [DecidableEq n] [Fintype σ]

/-- Differentiating `molecularHam` with respect to a single one-electron integral `k_{pq}` yields
`E_{pq}` (yielding Eq. `eq:derivative_of_k_dependent_hamiltonian`, `main.tex:290`). -/
theorem hasDerivAt_molecularHam_oneBody [DecidableEq σ] (eNuc : ℝ) (k : σ → σ → ℝ)
    (g : σ → σ → σ → σ → ℝ) (E : σ → σ → Matrix n n ℂ) (p₀ q₀ : σ) (t₀ : ℝ) :
    ∀ a b : n,
      HasDerivAt
        (fun t : ℝ ↦ molecularHam eNuc
          (fun p q ↦ if p = p₀ ∧ q = q₀ then t else k p q) g E a b)
        (E p₀ q₀ a b) t₀ := by
  intro a b
  have hfun : (fun t : ℝ ↦ molecularHam eNuc
      (fun p q ↦ if p = p₀ ∧ q = q₀ then t else k p q) g E a b) =
      fun t : ℝ ↦ ((eNuc : ℂ) • (1 : Matrix n n ℂ)) a b +
        (∑ p : σ, ∑ q : σ, (((if p = p₀ ∧ q = q₀ then t else k p q : ℝ) : ℂ) * E p q a b)) +
        (((1 / 2 : ℝ) : ℂ) •
          (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ, (g p q r s : ℂ) • (E p q * E r s))) a b := by
    ext t
    simp only [molecularHam_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ p : σ, ∑ q : σ,
        (((if p = p₀ ∧ q = q₀ then t else k p q : ℝ) : ℂ) * E p q a b))
      (∑ p : σ, ∑ q : σ, (if p = p₀ ∧ q = q₀ then E p q a b else 0)) t₀ := by
    refine hasDerivAt_finset_sum_complex Finset.univ fun p _ ↦ ?_
    refine hasDerivAt_finset_sum_complex Finset.univ fun q _ ↦ ?_
    by_cases h : p = p₀ ∧ q = q₀
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      simpa using (hasDerivAt_id t₀).ofReal_comp.mul_const (E p q a b)
    · simp only [h, ite_false]
      exact hasDerivAt_const t₀ _
  have hsum_val : (∑ p : σ, ∑ q : σ, (if p = p₀ ∧ q = q₀ then E p q a b else 0)) =
      E p₀ q₀ a b := by
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single q₀]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [hp]
    · simp
  rw [hsum_val] at hsum
  have hall := ((hasDerivAt_const t₀ (((eNuc : ℂ) • (1 : Matrix n n ℂ)) a b)).fun_add hsum).fun_add
    (hasDerivAt_const t₀ ((((1 / 2 : ℝ) : ℂ) •
      (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ, (g p q r s : ℂ) • (E p q * E r s))) a b))
  simpa only [zero_add, add_zero] using hall

/-- Differentiating `molecularHam` with respect to a single two-electron integral `g_{pqrs}` yields
`(1/2) • (E_{pq} * E_{rs})` (from the `1/2` prefactor in Eq. `eq:est_hamiltonian`,
`main.tex:265`). -/
theorem hasDerivAt_molecularHam_twoBody [DecidableEq σ] (eNuc : ℝ) (k : σ → σ → ℝ)
    (g : σ → σ → σ → σ → ℝ) (E : σ → σ → Matrix n n ℂ) (p₀ q₀ r₀ s₀ : σ) (t₀ : ℝ) :
    ∀ a b : n,
      HasDerivAt
        (fun t : ℝ ↦ molecularHam eNuc k
          (fun p q r s ↦ if p = p₀ ∧ q = q₀ ∧ r = r₀ ∧ s = s₀ then t else g p q r s) E a b)
        ((((1 / 2 : ℝ) : ℂ) • (E p₀ q₀ * E r₀ s₀)) a b) t₀ := by
  intro a b
  have hfun : (fun t : ℝ ↦ molecularHam eNuc k
      (fun p q r s ↦ if p = p₀ ∧ q = q₀ ∧ r = r₀ ∧ s = s₀ then t else g p q r s) E a b) =
      fun t : ℝ ↦ ((eNuc : ℂ) • (1 : Matrix n n ℂ) +
        (∑ p : σ, ∑ q : σ, (k p q : ℂ) • E p q)) a b +
        ((1 / 2 : ℝ) : ℂ) *
          (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ,
            (((if p = p₀ ∧ q = q₀ ∧ r = r₀ ∧ s = s₀ then t else g p q r s : ℝ) : ℂ) *
              (E p q * E r s) a b)) := by
    ext t
    simp only [molecularHam_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ,
        (((if p = p₀ ∧ q = q₀ ∧ r = r₀ ∧ s = s₀ then t else g p q r s : ℝ) : ℂ) *
          (E p q * E r s) a b))
      (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ,
        (if p = p₀ ∧ q = q₀ ∧ r = r₀ ∧ s = s₀ then (E p q * E r s) a b else 0)) t₀ := by
    refine hasDerivAt_finset_sum_complex Finset.univ fun p _ ↦ ?_
    refine hasDerivAt_finset_sum_complex Finset.univ fun q _ ↦ ?_
    refine hasDerivAt_finset_sum_complex Finset.univ fun r _ ↦ ?_
    refine hasDerivAt_finset_sum_complex Finset.univ fun s _ ↦ ?_
    by_cases h : p = p₀ ∧ q = q₀ ∧ r = r₀ ∧ s = s₀
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp only [and_self, ite_true]
      simpa using (hasDerivAt_id t₀).ofReal_comp.mul_const ((E p q * E r s) a b)
    · simp only [h, ite_false]
      exact hasDerivAt_const t₀ _
  have hsum_val : (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ,
      (if p = p₀ ∧ q = q₀ ∧ r = r₀ ∧ s = s₀ then (E p q * E r s) a b else 0)) =
      (E p₀ q₀ * E r₀ s₀) a b := by
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single q₀]
      · rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single s₀]
          · simp
          · intro s _ hs; simp [hs]
          · simp
        · intro r _ hr; refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [hr]
        · simp
      · intro q _ hq
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_; simp [hq]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦
        Finset.sum_eq_zero fun s _ ↦ ?_
      simp [hp]
    · simp
  rw [hsum_val] at hsum
  have hall := (hasDerivAt_const t₀ (((eNuc : ℂ) • (1 : Matrix n n ℂ) +
      (∑ p : σ, ∑ q : σ, (k p q : ℂ) • E p q)) a b)).fun_add (hsum.const_mul ((1 / 2 : ℝ) : ℂ))
  simpa only [zero_add, Matrix.smul_apply, smul_eq_mul] using hall

/-- Eq. `eq:derivative_of_k_dependent_hamiltonian` (`main.tex:290`): derivative of `H̃_{ij}` with
respect to a one-electron integral `k_{pq}`. -/
theorem hasDerivAt_molecularKrylovHam_oneBody [DecidableEq σ] (eNuc : ℝ) (k : σ → σ → ℝ)
    (g : σ → σ → σ → σ → ℝ) (E : σ → σ → Matrix n n ℂ) (p₀ q₀ : σ) (t₀ : ℝ)
    (hH : ∀ᶠ t in 𝓝 t₀, (molecularHam eNuc
      (fun p q ↦ if p = p₀ ∧ q = q₀ then t else k p q) g E).IsHermitian)
    (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (i j : Fin D) :
    let H₀ := molecularHam eNuc (fun p q ↦ if p = p₀ ∧ q = q₀ then t₀ else k p q) g E
    HasDerivAt
      (fun t ↦ krylovHam
        (molecularHam eNuc (fun p q ↦ if p = p₀ ∧ q = q₀ then t else k p q) g E) ψ₀ D i j)
      (∑ r : Fin (i.1 + j.1 + 1),
        inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (H₀ ^ r.1 * E p₀ q₀ * H₀ ^ (i.1 + j.1 - r.1)) ψ₀)) t₀ :=
  hasDerivAt_krylovHam_entry hH (hasDerivAt_molecularHam_oneBody eNuc k g E p₀ q₀ t₀) ψ₀ D i j

/-- Repaired nuclear gradient chain rule (`main.tex:274`, including `dE_nuc/dx` and the `1/2`
factor from Eq. `eq:est_hamiltonian` `main.tex:265`): for nuclear-coordinate-dependent
`E_nuc(x), k_{pq}(x), g_{pqrs}(x)` and a normalized exact eigenstate `|Ψ₀⟩`,
`dE₀/dx = dE_nuc/dx + ∑_{p,q} ⟨Ψ₀|E_{pq}|Ψ₀⟩ (dk_{pq}/dx) +`
`(1/2) ∑_{p,q,r,s} ⟨Ψ₀|E_{pq}E_{rs}|Ψ₀⟩ (dg_{pqrs}/dx)`. -/
theorem molecular_nuclear_gradient_chain_rule
    {eNuc : ℝ → ℝ} {eNuc' : ℝ}
    {k : ℝ → σ → σ → ℝ} {k' : σ → σ → ℝ}
    {g : ℝ → σ → σ → σ → σ → ℝ} {g' : σ → σ → σ → σ → ℝ}
    (Eop : σ → σ → Matrix n n ℂ)
    {ψ₀ : EuclideanSpace ℂ n} {D : ℕ} {c : ℝ → Fin D → ℂ} {c' : Fin D → ℂ}
    {E : ℝ → ℝ} {E' : ℝ} {x₀ : ℝ}
    (hdeNuc : HasDerivAt eNuc eNuc' x₀)
    (hdk : ∀ p q, HasDerivAt (fun x ↦ k x p q) (k' p q) x₀)
    (hdg : ∀ p q r s, HasDerivAt (fun x ↦ g x p q r s) (g' p q r s) x₀)
    (hH : ∀ᶠ x in 𝓝 x₀, (molecularHam (eNuc x) (k x) (g x) Eop).IsHermitian)
    (hH' : (molecularHam eNuc' k' g' Eop).IsHermitian)
    (hdc : ∀ i, HasDerivAt (fun x ↦ c x i) (c' i) x₀)
    (hdE : HasDerivAt E E' x₀)
    (heig : ∀ᶠ x in 𝓝 x₀,
      IsGeneralizedEigenpair (krylovHam (molecularHam (eNuc x) (k x) (g x) Eop) ψ₀ D)
        (krylovOverlap (molecularHam (eNuc x) (k x) (g x) Eop) ψ₀ D) (E x) (c x))
    (hnorm : ‖krylovCombination (fun i : Fin D ↦
      krylovState (molecularHam (eNuc x₀) (k x₀) (g x₀) Eop) ψ₀ i.1) (c x₀)‖ = 1)
    (hexact : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (molecularHam (eNuc x₀) (k x₀) (g x₀) Eop)
      (krylovCombination (fun i : Fin D ↦
        krylovState (molecularHam (eNuc x₀) (k x₀) (g x₀) Eop) ψ₀ i.1) (c x₀)) =
      (E x₀ : ℂ) • krylovCombination (fun i : Fin D ↦
        krylovState (molecularHam (eNuc x₀) (k x₀) (g x₀) Eop) ψ₀ i.1) (c x₀)) :
    let Ψ₀ := krylovCombination (fun i : Fin D ↦
      krylovState (molecularHam (eNuc x₀) (k x₀) (g x₀) Eop) ψ₀ i.1) (c x₀)
    (E' : ℂ) = (eNuc' : ℂ) +
      (∑ p : σ, ∑ q : σ,
        (k' p q : ℂ) * inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Eop p q) Ψ₀)) +
      ((1 / 2 : ℝ) : ℂ) *
        (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ,
          (g' p q r s : ℂ) *
            inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Eop p q * Eop r s) Ψ₀)) := by
  intro Ψ₀
  have hdH : ∀ a b, HasDerivAt (fun x ↦ molecularHam (eNuc x) (k x) (g x) Eop a b)
      (molecularHam eNuc' k' g' Eop a b) x₀ := by
    intro a b
    have hfun : (fun x ↦ molecularHam (eNuc x) (k x) (g x) Eop a b) =
        fun x ↦ (eNuc x : ℂ) * (1 : Matrix n n ℂ) a b +
          (∑ p : σ, ∑ q : σ, (k x p q : ℂ) * Eop p q a b) +
          ((1 / 2 : ℝ) : ℂ) *
            (∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ,
              (g x p q r s : ℂ) * (Eop p q * Eop r s) a b) := by
      ext x
      simp only [molecularHam_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
    rw [hfun]
    have h1 : HasDerivAt (fun x ↦ (eNuc x : ℂ) * (1 : Matrix n n ℂ) a b)
        ((eNuc' : ℂ) * (1 : Matrix n n ℂ) a b) x₀ :=
      hdeNuc.ofReal_comp.mul_const _
    have h2 : HasDerivAt (fun x ↦ ∑ p : σ, ∑ q : σ, (k x p q : ℂ) * Eop p q a b)
        (∑ p : σ, ∑ q : σ, (k' p q : ℂ) * Eop p q a b) x₀ :=
      hasDerivAt_finset_sum_complex Finset.univ fun p _ ↦
        hasDerivAt_finset_sum_complex Finset.univ fun q _ ↦
          (hdk p q).ofReal_comp.mul_const _
    have h3 : HasDerivAt
        (fun x ↦ ((1 / 2 : ℝ) : ℂ) *
          ∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ, (g x p q r s : ℂ) * (Eop p q * Eop r s) a b)
        (((1 / 2 : ℝ) : ℂ) *
          ∑ p : σ, ∑ q : σ, ∑ r : σ, ∑ s : σ, (g' p q r s : ℂ) * (Eop p q * Eop r s) a b) x₀ := by
      refine HasDerivAt.const_mul _ ?_
      refine hasDerivAt_finset_sum_complex Finset.univ fun p _ ↦ ?_
      refine hasDerivAt_finset_sum_complex Finset.univ fun q _ ↦ ?_
      refine hasDerivAt_finset_sum_complex Finset.univ fun r _ ↦ ?_
      refine hasDerivAt_finset_sum_complex Finset.univ fun s _ ↦ ?_
      exact (hdg p q r s).ofReal_comp.mul_const _
    have hall := (h1.fun_add h2).fun_add h3
    convert hall using 1
    simp only [molecularHam_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hHF := hellmannFeynman_of_exact_eigenstate hH hH' hdH hdc hdE heig hnorm hexact
  rw [hHF]
  change inner ℂ Ψ₀
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (molecularHam eNuc' k' g' Eop) Ψ₀) = _
  rw [molecularHam_eq]
  simp only [map_add, map_smul, map_sum, map_one, add_apply, smul_apply, FunLike.coe_sum,
    one_apply_eq_self, Finset.sum_apply, inner_add_right, inner_smul_right, inner_sum]
  have hΨnorm : inner ℂ Ψ₀ Ψ₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  rw [hΨnorm, mul_one]

end MolecularDerivatives

/-! ### Formalization Notes Counterexamples (`README.md ## Formalization Notes`) -/

section FormalizationNotesCounterexamples

/-- Counterexample Hamiltonian `H(θ) = diag(-1 + θ, -2θ, 1 + θ)` on `ℂ³`. -/
private noncomputable def ceHam (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i : Fin 3 ↦ match i with
    | 0 => ((-1 + θ : ℝ) : ℂ)
    | 1 => ((-2 * θ : ℝ) : ℂ)
    | 2 => ((1 + θ : ℝ) : ℂ)

/-- Derivative `H'(θ) = diag(1, -2, 1)` on `ℂ³`. -/
private noncomputable def ceHamDeriv : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i : Fin 3 ↦ match i with
    | 0 => (1 : ℂ)
    | 1 => (-2 : ℂ)
    | 2 => (1 : ℂ)

/-- Uniform unit reference state `|ψ₀⟩ = (1/√3, 1/√3, 1/√3)` in `ℂ³`. -/
private noncomputable def ceRefState : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun _ : Fin 3 ↦ ((Real.sqrt 3)⁻¹ : ℂ)

/-- Second moment `m₂(θ) = 2/3 + 2θ²` of `ceHam θ` on `ceRefState`. -/
private noncomputable def ceM2 (θ : ℝ) : ℝ :=
  2 / 3 + 2 * θ ^ 2

/-- Third moment `m₃(θ) = 2θ - 2θ³` of `ceHam θ` on `ceRefState`. -/
private noncomputable def ceM3 (θ : ℝ) : ℝ :=
  2 * θ - 2 * θ ^ 3

/-- Smooth lowest `D = 2` Krylov eigenvalue `E₀(θ) = (m₃ - √(m₃² + 4 m₂³)) / (2 m₂)`. -/
private noncomputable def ceE0 (θ : ℝ) : ℝ :=
  (ceM3 θ - Real.sqrt (ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3)) / (2 * ceM2 θ)

/-- Smooth normalized `D = 2` Krylov eigenvector `c(θ)`. -/
private noncomputable def ceVec (θ : ℝ) : Fin 2 → ℂ :=
  let s : ℝ := Real.sqrt (ceM2 θ ^ 2 + ceM2 θ * ceE0 θ ^ 2)
  fun i : Fin 2 ↦ match i with
    | 0 => ((ceM2 θ / s : ℝ) : ℂ)
    | 1 => ((ceE0 θ / s : ℝ) : ℂ)

private lemma ceM2_pos (θ : ℝ) : 0 < ceM2 θ := by
  unfold ceM2
  positivity

private lemma ceDisc_pos (θ : ℝ) : 0 < ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3 := by
  have hm2 : 0 < ceM2 θ := ceM2_pos θ
  positivity

private lemma ceHam_isHermitian (θ : ℝ) : (ceHam θ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ceHam, Matrix.conjTranspose_apply]

private lemma ceHam_moment (θ : ℝ) (k : ℕ) :
    inner ℂ ceRefState (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHam θ ^ k) ceRefState) =
      ((((-1 + θ) ^ k + (-2 * θ) ^ k + (1 + θ) ^ k) / 3 : ℝ) : ℂ) := by
  have hpow : ceHam θ ^ k = Matrix.diagonal fun i : Fin 3 ↦ match i with
      | 0 => (((-1 + θ : ℝ) : ℂ) ^ k)
      | 1 => (((-2 * θ : ℝ) : ℂ) ^ k)
      | 2 => (((1 + θ : ℝ) : ℂ) ^ k) := by
    rw [ceHam, Matrix.diagonal_pow]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hpow, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.ofLp_toEuclideanCLM, dotProduct, Matrix.mulVec_diagonal, ceRefState,
    Fin.sum_univ_three, Pi.star_apply, RCLike.star_def]
  rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have hsq : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = ((3 : ℝ)⁻¹ : ℂ) := by
    have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    exact_mod_cast h3
  have hcast :
      ((((-1 + θ) ^ k + (-2 * θ) ^ k + (1 + θ) ^ k) / 3 : ℝ) : ℂ) =
        (((((-1 + θ : ℝ) : ℂ) ^ k) + (((-2 * θ : ℝ) : ℂ) ^ k) +
          (((1 + θ : ℝ) : ℂ) ^ k)) * ((3 : ℝ)⁻¹ : ℂ)) := by
    push_cast
    ring
  rw [hcast, ← hsq]
  ring

private lemma ceE0_quadratic (θ : ℝ) :
    ceM2 θ * ceE0 θ ^ 2 - ceM3 θ * ceE0 θ - ceM2 θ ^ 2 = 0 := by
  have hm2 : ceM2 θ ≠ 0 := ne_of_gt (ceM2_pos θ)
  have hdisc : 0 ≤ ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3 := le_of_lt (ceDisc_pos θ)
  have hsq : Real.sqrt (ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3) ^ 2 = ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3 :=
    Real.sq_sqrt hdisc
  set s := Real.sqrt (ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3)
  have hcalc : ceM2 θ * ((ceM3 θ - s) / (2 * ceM2 θ)) ^ 2 -
      ceM3 θ * ((ceM3 θ - s) / (2 * ceM2 θ)) - ceM2 θ ^ 2 =
      (s ^ 2 - (ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3)) / (4 * ceM2 θ) := by
    field_simp [hm2]
    ring
  change ceM2 θ * ((ceM3 θ - s) / (2 * ceM2 θ)) ^ 2 -
      ceM3 θ * ((ceM3 θ - s) / (2 * ceM2 θ)) - ceM2 θ ^ 2 = 0
  rw [hcalc, hsq, sub_self, zero_div]

private lemma ceDenom_pos (θ : ℝ) : 0 < ceM2 θ ^ 2 + ceM2 θ * ceE0 θ ^ 2 := by
  have hm2 := ceM2_pos θ
  positivity

private lemma hasDerivAt_ceE0_zero : HasDerivAt ceE0 (3 / 2 : ℝ) 0 := by
  have hm2 : HasDerivAt ceM2 0 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (2 / 3 : ℝ)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2)
    exact h.congr_deriv (by norm_num)
  have hm3 : HasDerivAt ceM3 2 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_sub
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 2)
    exact h.congr_deriv (by norm_num)
  have hdisc : HasDerivAt (fun θ ↦ ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3) 0 0 := by
    have h := (hm3.pow 2).fun_add ((hm2.pow 3).const_mul 4)
    exact h.congr_deriv (by norm_num [ceM2, ceM3])
  have hsqrt : HasDerivAt (fun θ ↦ Real.sqrt (ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3)) 0 0 := by
    have hpos : (ceM3 0 ^ 2 + 4 * ceM2 0 ^ 3) ≠ 0 := ne_of_gt (ceDisc_pos 0)
    simpa using hdisc.sqrt hpos
  have hnum : HasDerivAt
      (fun θ ↦ ceM3 θ - Real.sqrt (ceM3 θ ^ 2 + 4 * ceM2 θ ^ 3)) 2 0 := by
    simpa using hm3.fun_sub hsqrt
  have hden : HasDerivAt (fun θ ↦ 2 * ceM2 θ) 0 0 := by
    simpa using hm2.const_mul 2
  have hden_ne : 2 * ceM2 0 ≠ 0 := by norm_num [ceM2]
  have hdiv := hnum.fun_div hden hden_ne
  exact hdiv.congr_deriv (by norm_num [ceM2])

/-- **Formalization Note 1 Counterexample** (Eq. `eq:derivative_1rdm`, `main.tex:294-297`):
For a finite Krylov dimension `D = 2` on a genuine 3-dimensional Hermitian Hamiltonian family
`H(θ) = diag(-1 + θ, -2θ, 1 + θ)` with derivative `H' = diag(1, -2, 1)` and unit reference state
`|ψ₀⟩ = (1/√3)(1, 1, 1)`, all standing hypotheses hold (`H(θ)` is Hermitian, `S̃(θ)` is positive
definite, `(E₀(θ), c(θ))` is a smooth normalized lowest generalized eigenpair of `(H̃(θ), S̃(θ))`),
yet `dE₀/dθ(0) = 3/2 ≠ 1/2 = ⟨Ψ₀ | H' | Ψ₀⟩` because the Krylov basis-response (Pulay) term
equals `1 ≠ 0`. -/
theorem counterexample_finite_krylov_hellmann_feynman :
    ∃ (H : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (H' : Matrix (Fin 3) (Fin 3) ℂ)
      (ψ₀ : EuclideanSpace ℂ (Fin 3)) (E : ℝ → ℝ) (c : ℝ → Fin 2 → ℂ),
      (∀ θ, (H θ).IsHermitian) ∧
      H'.IsHermitian ∧
      (∀ a b, HasDerivAt (fun θ ↦ H θ a b) (H' a b) 0) ∧
      ‖ψ₀‖ = 1 ∧
      (∀ θ, (krylovOverlap (H θ) ψ₀ 2).PosDef) ∧
      (∀ θ, IsGeneralizedEigenpair (krylovHam (H θ) ψ₀ 2)
        (krylovOverlap (H θ) ψ₀ 2) (E θ) (c θ)) ∧
      ‖krylovCombination (fun k : Fin 2 ↦ krylovState (H 0) ψ₀ k.1) (c 0)‖ = 1 ∧
      HasDerivAt E (3 / 2 : ℝ) 0 ∧
      inner ℂ
        (krylovCombination (fun k : Fin 2 ↦ krylovState (H 0) ψ₀ k.1) (c 0))
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) H'
          (krylovCombination (fun k : Fin 2 ↦ krylovState (H 0) ψ₀ k.1) (c 0))) =
        ((1 / 2 : ℝ) : ℂ) ∧
      (3 / 2 : ℝ) ≠ (1 / 2 : ℝ) := by
  refine ⟨ceHam, ceHamDeriv, ceRefState, ceE0, ceVec, ?_⟩
  have hH'_herm : ceHamDeriv.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ceHamDeriv, Matrix.conjTranspose_apply]
  have hdH : ∀ a b, HasDerivAt (fun θ ↦ ceHam θ a b) (ceHamDeriv a b) 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [ceHam, ceHamDeriv, Matrix.diagonal_apply]
    · simpa using ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).fun_add (hasDerivAt_id 0)).ofReal_comp
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).ofReal_comp
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id 0)).ofReal_comp
  have hψ₀_norm : ‖ceRefState‖ = 1 := by
    have hsq : ‖ceRefState‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [ceRefState, Fin.sum_univ_three, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 3), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [norm_nonneg ceRefState]
  have hS_diag : ∀ θ : ℝ, krylovOverlap (ceHam θ) ceRefState 2 =
      Matrix.diagonal (fun i : Fin 2 ↦ match i with | 0 => (1 : ℂ) | 1 => (ceM2 θ : ℂ)) := by
    intro θ
    ext i j
    rw [krylovOverlap_eq_moment (ceHam_isHermitian θ), ceHam_moment]
    fin_cases i <;> fin_cases j <;>
      simp [ceM2] <;> ring
  have hH_mat : ∀ θ : ℝ, ∀ i j : Fin 2, krylovHam (ceHam θ) ceRefState 2 i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => (ceM2 θ : ℂ)
      | 1, 0 => (ceM2 θ : ℂ)
      | 1, 1 => (ceM3 θ : ℂ) := by
    intro θ i j
    rw [krylovHam_eq_moment (ceHam_isHermitian θ), ceHam_moment]
    fin_cases i <;> fin_cases j <;>
      simp [ceM2, ceM3] <;> ring
  have hPosDef : ∀ θ, (krylovOverlap (ceHam θ) ceRefState 2).PosDef := by
    intro θ
    rw [hS_diag θ, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · simp
    · exact Complex.lt_def.mpr ⟨by simpa using ceM2_pos θ, by simp⟩
  have heig : ∀ θ, IsGeneralizedEigenpair (krylovHam (ceHam θ) ceRefState 2)
      (krylovOverlap (ceHam θ) ceRefState 2) (ceE0 θ) (ceVec θ) := by
    intro θ
    rw [isGeneralizedEigenpair_iff]
    ext i
    have hq := ceE0_quadratic θ
    have hs_ne : Real.sqrt (ceM2 θ ^ 2 + ceM2 θ * ceE0 θ ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (ceDenom_pos θ))
    fin_cases i
    · rw [hS_diag, Pi.smul_apply, Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hH_mat, smul_eq_mul, ceVec,
        zero_mul, zero_add, one_mul]
      push_cast
      ring
    · rw [hS_diag, Pi.smul_apply, Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hH_mat, smul_eq_mul, ceVec]
      set s := Real.sqrt (ceM2 θ ^ 2 + ceM2 θ * ceE0 θ ^ 2)
      have hreal : ceM2 θ * (ceM2 θ / s) + ceM3 θ * (ceE0 θ / s) =
          ceE0 θ * (ceM2 θ * (ceE0 θ / s)) := by
        have hlin : ceM2 θ * ceM2 θ + ceM3 θ * ceE0 θ = ceE0 θ * (ceM2 θ * ceE0 θ) := by
          linarith [hq]
        calc
          ceM2 θ * (ceM2 θ / s) + ceM3 θ * (ceE0 θ / s)
            = (ceM2 θ * ceM2 θ + ceM3 θ * ceE0 θ) / s := by ring
          _ = (ceE0 θ * (ceM2 θ * ceE0 θ)) / s := by rw [hlin]
          _ = ceE0 θ * (ceM2 θ * (ceE0 θ / s)) := by ring
      exact_mod_cast hreal
  have hnorm0 :
      ‖krylovCombination (fun k : Fin 2 ↦ krylovState (ceHam 0) ceRefState k.1) (ceVec 0)‖ = 1 := by
    have hsq : ((‖krylovCombination (fun k : Fin 2 ↦ krylovState (ceHam 0) ceRefState k.1)
        (ceVec 0)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
        ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_krylovCombination_eq_quadForm,
        ← krylovOverlap_eq_overlapMatrix, hS_diag 0]
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply,
        RCLike.star_def, ceVec, Complex.conj_ofReal]
      have hdpos := ceDenom_pos 0
      set s := Real.sqrt (ceM2 0 ^ 2 + ceM2 0 * ceE0 0 ^ 2)
      have hsqrt_sq : s ^ 2 = ceM2 0 ^ 2 + ceM2 0 * ceE0 0 ^ 2 :=
        Real.sq_sqrt (le_of_lt hdpos)
      have hne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdpos)
      have hreal : (ceM2 0 / s) * (1 * (ceM2 0 / s)) + (ceE0 0 / s) * (ceM2 0 * (ceE0 0 / s)) =
          1 := by
        field_simp [hne]
        linarith [hsqrt_sq]
      exact_mod_cast hreal
    have hsq_real : ‖krylovCombination (fun k : Fin 2 ↦ krylovState (ceHam 0) ceRefState k.1)
        (ceVec 0)‖ ^ 2 = 1 := by
      exact_mod_cast hsq
    nlinarith [norm_nonneg
      (krylovCombination (fun k : Fin 2 ↦ krylovState (ceHam 0) ceRefState k.1) (ceVec 0))]
  have hHF_val : inner ℂ
      (krylovCombination (fun k : Fin 2 ↦ krylovState (ceHam 0) ceRefState k.1) (ceVec 0))
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) ceHamDeriv
        (krylovCombination (fun k : Fin 2 ↦ krylovState (ceHam 0) ceRefState k.1) (ceVec 0))) =
      ((1 / 2 : ℝ) : ℂ) := by
    have hm2_0 : ceM2 0 = 2 / 3 := by norm_num [ceM2]
    have hm3_0 : ceM3 0 = 0 := by norm_num [ceM3]
    have hE0_sq : ceE0 0 ^ 2 = 2 / 3 := by
      have hq := ceE0_quadratic 0
      rw [hm2_0, hm3_0] at hq
      linarith
    have hdenom_0 : ceM2 0 ^ 2 + ceM2 0 * ceE0 0 ^ 2 = 8 / 9 := by
      rw [hm2_0, hE0_sq]; norm_num
    -- Expand `⟨c₀ ψ₀ + c₁ H₀ ψ₀, H' (c₀ ψ₀ + c₁ H₀ ψ₀)⟩` via the 4 basis moments.
    have hdiag_inner : ∀ (d : Fin 3 → ℂ),
        inner ℂ ceRefState
          (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (Matrix.diagonal d) ceRefState) =
        ((d 0 + d 1 + d 2) * ((3 : ℝ)⁻¹ : ℂ)) := by
      intro d
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.ofLp_toEuclideanCLM, dotProduct, Matrix.mulVec_diagonal, ceRefState,
        Fin.sum_univ_three, Pi.star_apply, RCLike.star_def]
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
      have hsq : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = ((3 : ℝ)⁻¹ : ℂ) := by
        have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        exact_mod_cast h3
      rw [← hsq]
      ring
    have h00 : inner ℂ ceRefState
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) ceHamDeriv ceRefState) = 0 := by
      rw [ceHamDeriv, hdiag_inner]
      norm_num
    have h01 : inner ℂ ceRefState
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHamDeriv * ceHam 0) ceRefState) = 0 := by
      have hmul : ceHamDeriv * ceHam 0 = Matrix.diagonal fun i : Fin 3 ↦ match i with
          | 0 => (-1 : ℂ) | 1 => 0 | 2 => 1 := by
        rw [ceHamDeriv, ceHam, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; fin_cases i <;> simp
      rw [hmul, hdiag_inner]
      norm_num
    have h10 : inner ℂ ceRefState
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHam 0 * ceHamDeriv) ceRefState) = 0 := by
      have hmul : ceHam 0 * ceHamDeriv = Matrix.diagonal fun i : Fin 3 ↦ match i with
          | 0 => (-1 : ℂ) | 1 => 0 | 2 => 1 := by
        rw [ceHam, ceHamDeriv, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; fin_cases i <;> simp
      rw [hmul, hdiag_inner]
      norm_num
    have h11 : inner ℂ ceRefState
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
          (ceHam 0 * ceHamDeriv * ceHam 0) ceRefState) = ((2 / 3 : ℝ) : ℂ) := by
      have hmul : ceHam 0 * ceHamDeriv * ceHam 0 = Matrix.diagonal fun i : Fin 3 ↦ match i with
          | 0 => (1 : ℂ) | 1 => 0 | 2 => 1 := by
        rw [ceHam, ceHamDeriv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; fin_cases i <;> simp
      rw [hmul, hdiag_inner]
      push_cast
      ring
    have hadj0 : ∀ v : EuclideanSpace ℂ (Fin 3),
        inner ℂ (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHam 0) ceRefState) v =
          inner ℂ ceRefState (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHam 0) v) := by
      intro v
      rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
        (ceHam_isHermitian 0).eq]
    rw [krylovCombination_eq_sum, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, krylovState_eq_pow_apply, pow_zero, pow_one, map_one,
      one_apply_eq_self, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hadj0]
    have hm01 : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) ceHamDeriv
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHam 0) ceRefState) =
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHamDeriv * ceHam 0) ceRefState := by
      rw [map_mul]; rfl
    have hm10 : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHam 0)
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) ceHamDeriv ceRefState) =
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHam 0 * ceHamDeriv) ceRefState := by
      rw [map_mul]; rfl
    have hm11 : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHam 0)
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ceHamDeriv * ceHam 0) ceRefState) =
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
          (ceHam 0 * ceHamDeriv * ceHam 0) ceRefState := by
      rw [Matrix.mul_assoc,
        map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) (ceHam 0) (ceHamDeriv * ceHam 0)]
      rfl
    rw [hm01, hm10, hm11, h00, h01, h10, h11]
    simp only [mul_zero, zero_add, add_zero, ceVec, Complex.conj_ofReal]
    set s := Real.sqrt (ceM2 0 ^ 2 + ceM2 0 * ceE0 0 ^ 2)
    have hs_sq : s ^ 2 = 8 / 9 := by
      dsimp only [s]; rw [Real.sq_sqrt (by rw [hdenom_0]; norm_num), hdenom_0]
    have hs_ne : s ≠ 0 := by
      intro h; rw [h] at hs_sq; norm_num at hs_sq
    have hreal : (ceE0 0 / s) * ((ceE0 0 / s) * (2 / 3 : ℝ)) = 1 / 2 := by
      have : (ceE0 0 / s) * ((ceE0 0 / s) * (2 / 3 : ℝ)) = (ceE0 0 ^ 2 * 2) / (3 * s ^ 2) := by
        ring
      rw [this, hE0_sq, hs_sq]
      norm_num
    exact_mod_cast hreal
  exact ⟨ceHam_isHermitian, hH'_herm, hdH, hψ₀_norm, hPosDef, heig, hnorm0,
    hasDerivAt_ceE0_zero, hHF_val, by norm_num⟩

/-- **Formalization Note 2a Counterexample** (Eq. `eq:est_hamiltonian` `main.tex:265` vs
Eq. `eq:derivative_2rdm` `main.tex:300`): on a 1-orbital molecular Hamiltonian with `E_{00} = I`
and unit eigenstate `|Ψ₀⟩`, `H_mol(g) = (1/2) g I` has exact energy `E₀(g) = g / 2`, so
`dE₀/dg = 1/2 ≠ 1 = ⟨Ψ₀ | E_{00} E_{00} | Ψ₀⟩`. -/
theorem counterexample_two_body_half_factor :
    let Eop : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
    let Ψ₀ : EuclideanSpace ℂ (Fin 1) := Cslib.Quantum.ket 0
    (∀ g : ℝ, Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ)
      (molecularHam 0 (fun _ _ ↦ 0) (fun _ _ _ _ ↦ g) Eop) Ψ₀ = ((g / 2 : ℝ) : ℂ) • Ψ₀) ∧
    HasDerivAt (fun g : ℝ ↦ g / 2) (1 / 2 : ℝ) 0 ∧
    inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (Eop 0 0 * Eop 0 0) Ψ₀) = 1 ∧
    (1 / 2 : ℝ) ≠ 1 := by
  intro Eop Ψ₀
  refine ⟨fun g ↦ ?_, ?_, ?_, by norm_num⟩
  · simp only [molecularHam_eq, Eop, Fin.sum_univ_one, Matrix.mul_one, Complex.ofReal_zero,
      zero_smul, zero_add, map_smul, map_one, smul_apply, one_apply_eq_self, smul_smul]
    congr 1
    push_cast
    ring
  · simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
  · simp [Eop, Ψ₀, inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]

/-- **Formalization Note 2b Counterexample** (Eq. `eq:est_hamiltonian` `main.tex:264` vs
Eq. `eq:nucl_grad_chain_rule` `main.tex:274`): when `E_nuc(x) = x` varies while `k, g` are
constant, `dE₀/dx = 1 ≠ 0` even though `dk/dx = 0` and `dg/dx = 0`. -/
theorem counterexample_nuclear_repulsion_term :
    let Eop : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
    let Ψ₀ : EuclideanSpace ℂ (Fin 1) := Cslib.Quantum.ket 0
    (∀ x : ℝ, Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ)
      (molecularHam x (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) Eop) Ψ₀ = (x : ℂ) • Ψ₀) ∧
    HasDerivAt (fun x : ℝ ↦ x) 1 0 ∧
    (1 : ℝ) ≠ 0 := by
  intro Eop Ψ₀
  refine ⟨fun x ↦ ?_, hasDerivAt_id 0, one_ne_zero⟩
  simp only [molecularHam_eq, Eop, Fin.sum_univ_one, Matrix.mul_one, Complex.ofReal_zero,
    zero_smul, add_zero, smul_zero, map_smul, map_one, smul_apply, one_apply_eq_self]

end FormalizationNotesCounterexamples

end Papers.arxiv_2501_05286

end
