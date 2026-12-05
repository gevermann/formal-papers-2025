module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Closed-Form Optimal
   Quantum Circuits for Single-Query Identification of Boolean Functions", arXiv:2512.15901,
   https://arxiv.org/abs/2512.15901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2512_15901.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry, Square-Root Measurement Optimality, and the Optimal Success Probability `3 / 4`

This module formalizes Section 3 (`main.tex:133–171`) of Leonardo Bohac, *Closed-Form Optimal
Quantum Circuits for Single-Query Identification of Boolean Functions* (`arXiv:2512.15901`).

We prove:
1. For any equiprobable **geometrically uniform** pure-state ensemble `{U_g |φ⟩}_{g ∈ G}` generated
   by a unitary representation `U : G →* U(ι)` of a finite group `G`, the **square-root
   measurement** (`squareRootPOVM`) achieves average success probability
   `(1 / |G|²) (Re Tr √Γ)²` where `Γ = Matrix.gram ℂ ψ` is the Gram matrix, and is globally
   optimal over all POVMs `M : Cslib.Quantum.POVM G ι` (`povm_avg_success_le_squareRootPOVM`).
2. The optimal Gram matrix `G⋆` (`eq:gram_opt`, `main.tex:153–162`) is positive semidefinite with
   characteristic polynomial `X (X - 4/3)³`, eigenvalues `{4/3, 4/3, 4/3, 0}`, and
   `Re Tr √G⋆ = 3 √(4/3) = 2 √3`, yielding `P⋆ = (1/16) (3 √(4/3))² = 3/4` (`main.tex:163–169`).
3. For any unit probe state (even entangled with an arbitrary finite ancilla register `ι`) and any
   4-outcome POVM `M`, the linear dependence `O_{f₀} + O_{f₁} = O_{f₂} + O_{f₃}` forces `0` into
   the spectrum of the Gram matrix, giving the universal upper bound `povmSuccessProb φ M ≤ 3 / 4`,
   and in particular `twoQubitPovmSuccessProb φ M ≤ 3 / 4` and `unitarySuccessProb U₀ U₁ ≤ 3 / 4`.

## Main definitions

* `Papers.arxiv_2512_15901.frameOp`: the ensemble frame operator `S = ∑_a |ψ_a⟩⟨ψ_a|`.
* `Papers.arxiv_2512_15901.squareRootPOVM`: the square-root (pretty-good) measurement POVM.
* `Papers.arxiv_2512_15901.optimalGram`: the optimal Gram matrix `G⋆` (`eq:gram_opt`).

## Main results

* `Papers.arxiv_2512_15901.trace_sqrt_gram_eq_trace_sqrt_frameOp`:
  `Tr(√(Matrix.gram ℂ ψ)) = Tr(√(frameOp ψ))`.
* `Papers.arxiv_2512_15901.squareRootPOVM_avg_success_guEnsemble`:
  the SRM achieves `(∑_g √λ_g(Γ))² / |G|²` on any equiprobable geometrically uniform ensemble.
* `Papers.arxiv_2512_15901.povm_avg_success_le_squareRootPOVM`:
  every POVM on a geometrically uniform ensemble has average success probability at most that of
  `squareRootPOVM`.
* `Papers.arxiv_2512_15901.optimalGram_eigenvalues_multiset`, `optimalGram_charpoly`,
  `optimalGram_trace_sqrt`: exact spectral characterization of `G⋆`.
* `Papers.arxiv_2512_15901.povmSuccessProb_le_three_fourths`,
  `twoQubitPovmSuccessProb_le_three_fourths`, `unitarySuccessProb_le_three_fourths`:
  universal `3 / 4` optimality upper bounds.
-/

public section

namespace Papers.arxiv_2512_15901

open Matrix Finset
open scoped InnerProductSpace ComplexOrder MatrixOrder Kronecker

/-! ### Positivity, quadratic form, and spectral calculus helpers -/

section QuadHelpers

private theorem ofReal_nonneg_complex {c : ℝ} (hc : 0 ≤ c) : (0 : ℂ) ≤ (c : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa only [Complex.ofReal_re] using hc, Complex.ofReal_im c⟩

private theorem posSemidef_coe_smul {ι : Type*} [Finite ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.isHermitian.eq, Complex.star_def,
      Complex.conj_ofReal]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (ofReal_nonneg_complex hc) (hA.dotProduct_mulVec_nonneg v)

private theorem star_dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℂ ι) :
    star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h

private theorem pureState_mulVec {ι : Type*} [Fintype ι] (u : EuclideanSpace ℂ ι) (v : ι → ℂ) :
    Cslib.Quantum.pureState u *ᵥ v = (star u.ofLp ⬝ᵥ v) • u.ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.pureState_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem pureState_quad {ι : Type*} [Fintype ι] (u : EuclideanSpace ℂ ι) (v : ι → ℂ) :
    star v ⬝ᵥ (Cslib.Quantum.pureState u *ᵥ v) =
      ((‖inner ℂ u (WithLp.toLp 2 v)‖ ^ 2 : ℝ) : ℂ) := by
  have hinn : inner ℂ u (WithLp.toLp 2 v) = star u.ofLp ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [pureState_mulVec, dotProduct_smul, smul_eq_mul, ← hinn]
  have hstar : star v ⬝ᵥ u.ofLp = star (inner ℂ u (WithLp.toLp 2 v)) := by
    rw [hinn]
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hstar, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

end QuadHelpers

section SpectralHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isHermitian_cfc_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f * hA.cfc g = hA.cfc (fun t ↦ f t * g t) := by
  have hsu : star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) =
      1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
  have h1 : star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        (diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues) *
          star (hA.eigenvectorUnitary : Matrix ι ι ℂ))) =
      diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [← Matrix.mul_assoc, hsu, Matrix.one_mul]
  rw [h1, ← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem isHermitian_cfc_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (hA.cfc f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  ext i
  simp

private theorem isHermitian_cfc_posSemidef {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (hA.cfc f).PosSemidef := by
  have hfac : hA.cfc f =
      (hA.cfc (fun t ↦ Real.sqrt (f t)))ᴴ * hA.cfc (fun t ↦ Real.sqrt (f t)) := by
    rw [(isHermitian_cfc_isHermitian hA _).eq, isHermitian_cfc_mul]
    simp only [Matrix.IsHermitian.cfc]
    congr 2
    ext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast (Real.mul_self_sqrt (hf i)).symm
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem isHermitian_cfc_trace {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i : ι, (f (hA.eigenvalues i) : ℂ) := by
  have hsu : star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) =
      1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, hsu,
    Matrix.one_mul, Matrix.trace_diagonal]
  rfl

private theorem isHermitian_cfc_self {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hA.cfc id = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

private theorem isHermitian_cfc_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hA.cfc (fun _ ↦ 1) = 1 := by
  have hus : (hA.eigenvectorUnitary : Matrix ι ι ℂ) * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) =
      1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : diagonal (RCLike.ofReal ∘ (fun _ : ℝ ↦ (1 : ℝ)) ∘ hA.eigenvalues) =
      (1 : Matrix ι ι ℂ) := by
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hd, Matrix.mul_one, hus]

private theorem isHermitian_cfc_sqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A = hA.isHermitian.cfc Real.sqrt := by
  have hpsd : (hA.isHermitian.cfc Real.sqrt).PosSemidef :=
    isHermitian_cfc_posSemidef hA.isHermitian Real.sqrt fun i ↦ Real.sqrt_nonneg _
  rw [CFC.sqrt_eq_iff _ _ hA.nonneg hpsd.nonneg, isHermitian_cfc_mul]
  have heq : hA.isHermitian.cfc (fun t ↦ Real.sqrt t * Real.sqrt t) = hA.isHermitian.cfc id := by
    simp only [Matrix.IsHermitian.cfc]
    congr 2
    ext i
    simp only [Function.comp_apply, id_eq, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  rw [heq, isHermitian_cfc_self]

private theorem isHermitian_cfc_mulVec_eigenvector {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (j : ι) :
    hA.cfc f *ᵥ (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp =
      (f (hA.eigenvalues j) : ℂ) • (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  change (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ
      (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ
        ((star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ ⇑(hA.eigenvectorBasis j))) = _
  rw [hA.star_eigenvectorUnitary_mulVec j, Matrix.diagonal_mulVec_single, mul_one]
  have hs : Pi.single j ((RCLike.ofReal ∘ f ∘ hA.eigenvalues) j) =
      ((f (hA.eigenvalues j) : ℂ)) • Pi.single j (1 : ℂ) := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  rw [hs, Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec j]

/-- If a matrix `U` commutes with a Hermitian matrix `A`, then `U` commutes with `hA.cfc f`
for every real function `f : ℝ → ℝ`. -/
private theorem unitary_comm_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    {U : Matrix ι ι ℂ} (hcomm : U * A = A * U) :
    U * hA.cfc f = hA.cfc f * U := by
  have hus : (hA.eigenvectorUnitary : Matrix ι ι ℂ) * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) =
      1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hvec : ∀ j : ι, (U * hA.cfc f) *ᵥ (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp =
      (hA.cfc f * U) *ᵥ (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp := by
    intro j
    have hAe : A *ᵥ (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp =
        (hA.eigenvalues j : ℂ) • (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp := by
      ext k
      have hk := congrFun (hA.mulVec_eigenvectorBasis j) k
      simpa only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] using hk
    set e : ι → ℂ := (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp
    set w : ι → ℂ := U *ᵥ e
    have hAw : A *ᵥ w = (hA.eigenvalues j : ℂ) • w := by
      calc A *ᵥ w = (A * U) *ᵥ e := by rw [Matrix.mulVec_mulVec]
        _ = (U * A) *ᵥ e := by rw [hcomm]
        _ = U *ᵥ (A *ᵥ e) := by rw [← Matrix.mulVec_mulVec]
        _ = U *ᵥ ((hA.eigenvalues j : ℂ) • e) := by rw [hAe]
        _ = (hA.eigenvalues j : ℂ) • w := by rw [Matrix.mulVec_smul]
    set V := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    set c := star V *ᵥ w
    have hc : ∀ i : ι, (hA.eigenvalues i : ℂ) * c i = (hA.eigenvalues j : ℂ) * c i := by
      intro i
      have h1 : (star V *ᵥ (A *ᵥ w)) i = (hA.eigenvalues j : ℂ) * c i := by
        rw [hAw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h2 : (star V *ᵥ (A *ᵥ w)) i = (hA.eigenvalues i : ℂ) * c i := by
        have hdiag := hA.conjStarAlgAut_star_eigenvectorUnitary
        rw [Unitary.conjStarAlgAut_star_apply] at hdiag
        have hmul : star V * A = diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star V := by
          calc star V * A = (star V * A * V) * star V := by
                rw [Matrix.mul_assoc, hus, Matrix.mul_one]
            _ = diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star V :=
                congrArg (· * star V) hdiag
        rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        rfl
      exact h2.symm.trans h1
    have hfc : diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ c =
        (f (hA.eigenvalues j) : ℂ) • c := by
      ext i
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hij : hA.eigenvalues i = hA.eigenvalues j
      · simp [hij]
      · have hci : c i = 0 := by
          have hsub : ((hA.eigenvalues i : ℂ) - (hA.eigenvalues j : ℂ)) * c i = 0 := by
            linear_combination hc i
          have hne : (hA.eigenvalues i : ℂ) - (hA.eigenvalues j : ℂ) ≠ 0 := by
            intro h0
            exact hij (Complex.ofReal_injective (sub_eq_zero.mp h0))
          exact (mul_eq_zero.mp hsub).resolve_left hne
        simp [hci]
    have hrhs : hA.cfc f *ᵥ w = (f (hA.eigenvalues j) : ℂ) • w := by
      rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      change V *ᵥ (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ c) = _
      rw [hfc, Matrix.mulVec_smul]
      change (f (hA.eigenvalues j) : ℂ) • (V *ᵥ (star V *ᵥ w)) = _
      rw [Matrix.mulVec_mulVec, hus, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, isHermitian_cfc_mulVec_eigenvector, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, hrhs]
  have hmul : (U * hA.cfc f) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) =
      (hA.cfc f * U) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
    ext i j
    have hv := congrFun (hvec j) i
    calc ((U * hA.cfc f) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) i j
        = (((U * hA.cfc f) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ Pi.single j 1) i := by
          rw [Matrix.mulVec_single_one]; rfl
      _ = ((U * hA.cfc f) *ᵥ (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp) i := by
          rw [← Matrix.mulVec_mulVec, hA.eigenvectorUnitary_mulVec j]
      _ = ((hA.cfc f * U) *ᵥ (hA.eigenvectorBasis j : EuclideanSpace ℂ ι).ofLp) i := hv
      _ = (((hA.cfc f * U) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ Pi.single j 1) i := by
          rw [← hA.eigenvectorUnitary_mulVec j, Matrix.mulVec_mulVec]
      _ = ((hA.cfc f * U) * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) i j := by
          rw [Matrix.mulVec_single_one]; rfl
  calc U * hA.cfc f
      = (U * hA.cfc f) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
          star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
        rw [Matrix.mul_assoc, hus, Matrix.mul_one]
    _ = (hA.cfc f * U) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
          star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [hmul]
    _ = hA.cfc f * U := by
        rw [Matrix.mul_assoc, hus, Matrix.mul_one]

end SpectralHelpers

/-! ### Frame operator, Gram matrix, and Square-Root Measurement (SRM) -/

section FrameOperator

variable {α ι : Type*}

/-- The **frame operator** `S = ∑_a |ψ_a⟩⟨ψ_a|` of a finite pure-state ensemble `ψ`. -/
noncomputable def frameOp [Fintype α] (ψ : α → EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  ∑ a : α, Cslib.Quantum.pureState (ψ a)

/-- Entry formula for `frameOp`. -/
theorem frameOp_apply [Fintype α] (ψ : α → EuclideanSpace ℂ ι) (y x : ι) :
    frameOp ψ y x = ∑ a : α, (ψ a).ofLp y * star ((ψ a).ofLp x) := by
  simp only [frameOp, Matrix.sum_apply, Cslib.Quantum.pureState_apply]

/-- The frame operator is positive semidefinite. -/
theorem frameOp_posSemidef [Fintype α] (ψ : α → EuclideanSpace ℂ ι) :
    (frameOp ψ).PosSemidef := by
  classical
  unfold frameOp
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Cslib.Quantum.posSemidef_pureState (ψ a)).add ih

/-- The frame operator is Hermitian. -/
theorem frameOp_isHermitian [Fintype α] (ψ : α → EuclideanSpace ℂ ι) :
    (frameOp ψ).IsHermitian :=
  (frameOp_posSemidef ψ).isHermitian

/-- Matrix whose columns are the ensemble states `ψ a`. -/
private noncomputable def ensembleMatrix (ψ : α → EuclideanSpace ℂ ι) : Matrix ι α ℂ :=
  fun i a ↦ (ψ a).ofLp i

private theorem ensembleMatrix_mul_conjTranspose [Fintype α] (ψ : α → EuclideanSpace ℂ ι) :
    ensembleMatrix ψ * (ensembleMatrix ψ)ᴴ = frameOp ψ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ensembleMatrix, frameOp,
    Matrix.sum_apply, Cslib.Quantum.pureState_apply]

private theorem conjTranspose_mul_ensembleMatrix [Fintype ι] (ψ : α → EuclideanSpace ℂ ι) :
    (ensembleMatrix ψ)ᴴ * ensembleMatrix ψ = Matrix.gram ℂ ψ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ensembleMatrix, Matrix.gram_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end FrameOperator

section SquareRootMeasurement

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Moore–Penrose inverse square root `S^{-1/2}` of `frameOp ψ`. -/
noncomputable def srmInvSqrt (ψ : α → EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  (frameOp_isHermitian ψ).cfc (fun t ↦ if 0 < t then (Real.sqrt t)⁻¹ else 0)

/-- Orthogonal projection `P_{im(S)}` onto the range of `frameOp ψ`. -/
noncomputable def srmProj (ψ : α → EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  (frameOp_isHermitian ψ).cfc (fun t ↦ if 0 < t then 1 else 0)

private noncomputable def srmInvQuarter (ψ : α → EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  (frameOp_isHermitian ψ).cfc (fun t ↦ if 0 < t then (Real.sqrt (Real.sqrt t))⁻¹ else 0)

private noncomputable def srmQuarter (ψ : α → EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  (frameOp_isHermitian ψ).cfc (fun t ↦ if 0 < t then Real.sqrt (Real.sqrt t) else 0)

private theorem srmInvSqrt_isHermitian (ψ : α → EuclideanSpace ℂ ι) :
    (srmInvSqrt ψ).IsHermitian :=
  isHermitian_cfc_isHermitian (frameOp_isHermitian ψ) _

private theorem srmInvQuarter_isHermitian (ψ : α → EuclideanSpace ℂ ι) :
    (srmInvQuarter ψ).IsHermitian :=
  isHermitian_cfc_isHermitian (frameOp_isHermitian ψ) _

private theorem srmQuarter_isHermitian (ψ : α → EuclideanSpace ℂ ι) :
    (srmQuarter ψ).IsHermitian :=
  isHermitian_cfc_isHermitian (frameOp_isHermitian ψ) _

private theorem srmInvQuarter_mul_self (ψ : α → EuclideanSpace ℂ ι) :
    srmInvQuarter ψ * srmInvQuarter ψ = srmInvSqrt ψ := by
  rw [srmInvQuarter, srmInvSqrt, isHermitian_cfc_mul]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  ext i
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  split_ifs with h
  · rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  · simp

private theorem srmQuarter_mul_self (ψ : α → EuclideanSpace ℂ ι) :
    srmQuarter ψ * srmQuarter ψ = CFC.sqrt (frameOp ψ) := by
  rw [srmQuarter, isHermitian_cfc_sqrt (frameOp_posSemidef ψ), isHermitian_cfc_mul]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  ext i
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  have hnn : 0 ≤ (frameOp_isHermitian ψ).eigenvalues i :=
    (frameOp_posSemidef ψ).eigenvalues_nonneg i
  split_ifs with h
  · exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg _)
  · have h0 : (frameOp_isHermitian ψ).eigenvalues i = 0 := le_antisymm (not_lt.mp h) hnn
    simp [h0]

private theorem srmInvSqrt_mul_frameOp (ψ : α → EuclideanSpace ℂ ι) :
    srmInvSqrt ψ * frameOp ψ = CFC.sqrt (frameOp ψ) := by
  conv_lhs => rw [← isHermitian_cfc_self (frameOp_isHermitian ψ)]
  rw [srmInvSqrt, isHermitian_cfc_sqrt (frameOp_posSemidef ψ), isHermitian_cfc_mul]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  ext i
  simp only [Function.comp_apply, id_eq, RCLike.ofReal_eq_complex_ofReal]
  have hnn : 0 ≤ (frameOp_isHermitian ψ).eigenvalues i :=
    (frameOp_posSemidef ψ).eigenvalues_nonneg i
  split_ifs with h
  · have hs : Real.sqrt ((frameOp_isHermitian ψ).eigenvalues i) ≠ 0 :=
      (Real.sqrt_pos.mpr h).ne'
    have hmul : (Real.sqrt ((frameOp_isHermitian ψ).eigenvalues i))⁻¹ *
        (frameOp_isHermitian ψ).eigenvalues i =
        Real.sqrt ((frameOp_isHermitian ψ).eigenvalues i) := by
      have hsq : Real.sqrt ((frameOp_isHermitian ψ).eigenvalues i) *
          Real.sqrt ((frameOp_isHermitian ψ).eigenvalues i) =
          (frameOp_isHermitian ψ).eigenvalues i := Real.mul_self_sqrt hnn
      conv_lhs => rhs; rw [← hsq]
      rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    exact_mod_cast hmul
  · have h0 : (frameOp_isHermitian ψ).eigenvalues i = 0 := le_antisymm (not_lt.mp h) hnn
    simp [h0]

private theorem srmInvSqrt_mul_frameOp_mul_srmInvSqrt (ψ : α → EuclideanSpace ℂ ι) :
    srmInvSqrt ψ * frameOp ψ * srmInvSqrt ψ = srmProj ψ := by
  rw [srmInvSqrt_mul_frameOp, isHermitian_cfc_sqrt (frameOp_posSemidef ψ), srmInvSqrt,
    srmProj, isHermitian_cfc_mul]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  ext i
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  split_ifs with h
  · exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne'
  · simp

/-- Every ensemble state lies in the range of its frame operator: `P_{im(S)} |ψ_a⟩ = |ψ_a⟩`. -/
theorem srmProj_mulVec_self (ψ : α → EuclideanSpace ℂ ι) (a : α) :
    srmProj ψ *ᵥ (ψ a).ofLp = (ψ a).ofLp := by
  set hS := frameOp_isHermitian ψ
  set V := (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  have hus : V * star V = 1 := Unitary.mul_star_self_of_mem hS.eigenvectorUnitary.2
  have hzero : ∀ i : ι, ¬(0 < hS.eigenvalues i) → (star V *ᵥ (ψ a).ofLp) i = 0 := by
    intro i hi
    have hlam0 : hS.eigenvalues i = 0 :=
      le_antisymm (not_lt.mp hi) ((frameOp_posSemidef ψ).eigenvalues_nonneg i)
    have heig := hS.eigenvalues_eq i
    rw [hlam0] at heig
    set ei : EuclideanSpace ℂ ι := hS.eigenvectorBasis i
    have hquad : (star ei.ofLp ⬝ᵥ (frameOp ψ *ᵥ ei.ofLp)).re =
        ∑ b : α, ‖inner ℂ (ψ b) ei‖ ^ 2 := by
      have hsum : frameOp ψ *ᵥ ei.ofLp = ∑ b : α, Cslib.Quantum.pureState (ψ b) *ᵥ ei.ofLp := by
        rw [frameOp, Matrix.sum_mulVec]
      rw [hsum, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [pureState_quad (ψ b) ei.ofLp, Complex.ofReal_re]
    have hsum0 : ∑ b : α, ‖inner ℂ (ψ b) ei‖ ^ 2 = 0 := by
      have hre : (star ei.ofLp ⬝ᵥ (frameOp ψ *ᵥ ei.ofLp)).re = 0 := by
        simpa only [RCLike.re_to_complex, ei] using heig.symm
      linarith
    have ha0 : ‖inner ℂ (ψ a) ei‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a (Finset.mem_univ a)
    have hinn0 : inner ℂ ei (ψ a) = 0 := by
      rw [← inner_conj_symm]
      have h0 : inner ℂ (ψ a) ei = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
      rw [h0, map_zero]
    have hcoord : (star V *ᵥ (ψ a).ofLp) i = inner ℂ ei (ψ a) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp only [Matrix.mulVec, dotProduct, Matrix.star_apply, Pi.star_apply, V, ei]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hcoord, hinn0]
  have hdiag : diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) ∘
      hS.eigenvalues) *ᵥ (star V *ᵥ (ψ a).ofLp) = star V *ᵥ (ψ a).ofLp := by
    ext i
    rw [Matrix.mulVec_diagonal]
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    split_ifs with hi
    · simp
    · simp [hzero i hi]
  rw [srmProj, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  change V *ᵥ (diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) ∘
      hS.eigenvalues) *ᵥ (star V *ᵥ (ψ a).ofLp)) = (ψ a).ofLp
  rw [hdiag, Matrix.mulVec_mulVec, hus, Matrix.one_mulVec]

/-- The square-root measurement vector `|μ_a⟩ = S^{-1/2} |ψ_a⟩`. -/
noncomputable def srmVec (ψ : α → EuclideanSpace ℂ ι) (a : α) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (srmInvSqrt ψ *ᵥ (ψ a).ofLp)

/-- The **square-root measurement** (pretty-good measurement) POVM on a nonempty ensemble `ψ`:
`E_a = |μ_a⟩⟨μ_a| + (1 / |α|)(I - P_{im(S)})`. -/
noncomputable def squareRootPOVM [Nonempty α] (ψ : α → EuclideanSpace ℂ ι) :
    Cslib.Quantum.POVM α ι where
  effect a := Cslib.Quantum.pureState (srmVec ψ a) +
    (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • (1 - srmProj ψ)
  posSemidef a := by
    have hcomp : 1 - srmProj ψ =
        (frameOp_isHermitian ψ).cfc (fun t ↦ if 0 < t then 0 else 1) := by
      rw [← isHermitian_cfc_one (frameOp_isHermitian ψ), srmProj]
      simp only [Matrix.IsHermitian.cfc, ← map_sub]
      congr 1
      ext i j
      rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        split_ifs <;> simp
      · simp [hij]
    have hpsd_comp : (1 - srmProj ψ).PosSemidef := by
      rw [hcomp]
      exact isHermitian_cfc_posSemidef (frameOp_isHermitian ψ) _ fun i ↦ by split_ifs <;> norm_num
    have hpsd_smul : ((((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • (1 - srmProj ψ)).PosSemidef :=
      posSemidef_coe_smul hpsd_comp (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact (Cslib.Quantum.posSemidef_pureState (srmVec ψ a)).add hpsd_smul
  sum_effect := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ a : α, Cslib.Quantum.pureState (srmVec ψ a) = srmProj ψ := by
      have hterm : ∀ a : α, Cslib.Quantum.pureState (srmVec ψ a) =
          srmInvSqrt ψ * Cslib.Quantum.pureState (ψ a) * (srmInvSqrt ψ)ᴴ := by
        intro a
        ext i j
        simp only [Cslib.Quantum.pureState_apply, srmVec, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
          star_sum, star_mul']
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← frameOp, (srmInvSqrt_isHermitian ψ).eq]
      exact srmInvSqrt_mul_frameOp_mul_srmInvSqrt ψ
    have h2 : ∑ _a : α, (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • (1 - srmProj ψ) = 1 - srmProj ψ := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hcard, one_smul]
    rw [h1, h2, add_sub_cancel]

/-- **Tight-frame square-root measurement formula**: if the frame operator satisfies `S² = c • S`
for a positive real `c > 0`, then `S^{-1/2} |ψ_m⟩ = c^{-1/2} |ψ_m⟩` and every SRM outcome
probability is `c⁻¹ |⟨ψ_m | ψ_k⟩|²`. -/
theorem squareRootPOVM_prob_of_frameOp_sq [Nonempty α] (ψ : α → EuclideanSpace ℂ ι)
    {c : ℝ} (hc : 0 < c) (hsq : frameOp ψ * frameOp ψ = (c : ℂ) • frameOp ψ) (m k : α) :
    (squareRootPOVM ψ).prob (ψ k) m = c⁻¹ * ‖inner ℂ (ψ m) (ψ k)‖ ^ 2 := by
  have heig : ∀ z : ι, (frameOp_isHermitian ψ).eigenvalues z = 0 ∨
      (frameOp_isHermitian ψ).eigenvalues z = c := by
    intro z
    have hmv := (frameOp_isHermitian ψ).mulVec_eigenvectorBasis z
    set v := ((frameOp_isHermitian ψ).eigenvectorBasis z : EuclideanSpace ℂ ι).ofLp
    have hv_ne : v ≠ 0 := by
      intro h0
      have hn := (frameOp_isHermitian ψ).eigenvectorBasis.orthonormal.1 z
      have hv0 : ((frameOp_isHermitian ψ).eigenvectorBasis z : EuclideanSpace ℂ ι) = 0 := by
        ext w; exact congrFun h0 w
      rw [hv0, norm_zero] at hn
      exact zero_ne_one hn
    have hmv_c : frameOp ψ *ᵥ v = ((frameOp_isHermitian ψ).eigenvalues z : ℂ) • v := by
      ext w
      simpa only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] using congrFun hmv w
    have hsq_v : (frameOp ψ * frameOp ψ) *ᵥ v =
        (((frameOp_isHermitian ψ).eigenvalues z : ℂ) *
          ((frameOp_isHermitian ψ).eigenvalues z : ℂ)) • v := by
      rw [← Matrix.mulVec_mulVec, hmv_c, Matrix.mulVec_smul, hmv_c, smul_smul]
    rw [hsq, Matrix.smul_mulVec, hmv_c, smul_smul] at hsq_v
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hv_ne
    have hscal := congrFun hsq_v w
    simp only [Pi.smul_apply, smul_eq_mul] at hscal
    have hquad : (((frameOp_isHermitian ψ).eigenvalues z : ℂ)) *
        (((frameOp_isHermitian ψ).eigenvalues z : ℂ) - (c : ℂ)) = 0 := by
      have hdiff : ((c : ℂ) * ((frameOp_isHermitian ψ).eigenvalues z : ℂ) -
          ((frameOp_isHermitian ψ).eigenvalues z : ℂ) *
            ((frameOp_isHermitian ψ).eigenvalues z : ℂ)) * v w = 0 := by
        linear_combination hscal
      have h0 := (mul_eq_zero.mp hdiff).resolve_right hw
      linear_combination -h0
    rcases mul_eq_zero.mp hquad with h0 | hce
    · left; exact Complex.ofReal_injective (by simpa using h0)
    · right; exact Complex.ofReal_injective (sub_eq_zero.mp hce)
  have hinv_eq : srmInvSqrt ψ = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • srmProj ψ := by
    rw [srmInvSqrt, srmProj, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, ← map_smul]
    congr 1
    ext a b
    rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]
      rcases heig a with h0 | hce
      · simp [h0]
      · simp [hce, hc]
    · simp [hab]
  have hsrm_vec : srmVec ψ m = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • ψ m := by
    ext z
    change (srmInvSqrt ψ *ᵥ (ψ m).ofLp) z = ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • ψ m).ofLp z
    rw [hinv_eq, Matrix.smul_mulVec, srmProj_mulVec_self]
    rfl
  have hcomp : (1 - srmProj ψ) *ᵥ (ψ k).ofLp = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, srmProj_mulVec_self, sub_self]
  have hprob_c : ((squareRootPOVM ψ).prob (ψ k) m : ℂ) =
      star (ψ k).ofLp ⬝ᵥ (Cslib.Quantum.pureState (srmVec ψ m) *ᵥ (ψ k).ofLp) := by
    rw [Cslib.Quantum.POVM.ofReal_prob]
    change star (ψ k).ofLp ⬝ᵥ
      ((Cslib.Quantum.pureState (srmVec ψ m) +
        (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • (1 - srmProj ψ)) *ᵥ (ψ k).ofLp) = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hcomp, smul_zero, add_zero]
  rw [pureState_quad (srmVec ψ m) (ψ k).ofLp] at hprob_c
  have hnorm : ‖inner ℂ (srmVec ψ m) (ψ k)‖ ^ 2 = c⁻¹ * ‖inner ℂ (ψ m) (ψ k)‖ ^ 2 := by
    rw [hsrm_vec, inner_smul_left, Complex.conj_ofReal, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hc.le]
  exact Complex.ofReal_injective (by simpa only [hnorm] using hprob_c)

end SquareRootMeasurement

/-- **Trace identity between the Gram matrix and the frame operator**:
`Tr(√(Matrix.gram ℂ ψ)) = Tr(√(frameOp ψ))`. -/
theorem trace_sqrt_gram_eq_trace_sqrt_frameOp {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (ψ : α → EuclideanSpace ℂ ι) :
    ((Matrix.isHermitian_gram ℂ ψ).cfc Real.sqrt).trace =
      ((frameOp_isHermitian ψ).cfc Real.sqrt).trace := by
  rw [← isHermitian_cfc_sqrt (Matrix.posSemidef_gram ℂ ψ),
    ← isHermitian_cfc_sqrt (frameOp_posSemidef ψ)]
  set Φ := ensembleMatrix ψ
  set R := Φᴴ * srmInvSqrt ψ * Φ
  have hR_psd : R.PosSemidef := by
    have hfac : R = (srmInvQuarter ψ * Φ)ᴴ * (srmInvQuarter ψ * Φ) := by
      rw [Matrix.conjTranspose_mul, (srmInvQuarter_isHermitian ψ).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (srmInvQuarter ψ), srmInvQuarter_mul_self, ← Matrix.mul_assoc]
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hproj_Φ : srmProj ψ * Φ = Φ := by
    ext i a
    have hv := congrFun (srmProj_mulVec_self ψ a) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, ensembleMatrix, Φ] using hv
  have hR_sq : R * R = Matrix.gram ℂ ψ := by
    calc R * R
        = Φᴴ * (srmInvSqrt ψ * (Φ * Φᴴ) * srmInvSqrt ψ) * Φ := by
          simp only [R, Matrix.mul_assoc]
      _ = Φᴴ * (srmProj ψ * Φ) := by
          rw [ensembleMatrix_mul_conjTranspose, srmInvSqrt_mul_frameOp_mul_srmInvSqrt,
            Matrix.mul_assoc]
      _ = Matrix.gram ℂ ψ := by
          rw [hproj_Φ, conjTranspose_mul_ensembleMatrix]
  have hsqrt : CFC.sqrt (Matrix.gram ℂ ψ) = R :=
    (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_gram ℂ ψ).nonneg hR_psd.nonneg).mpr hR_sq
  rw [hsqrt, Matrix.trace_mul_cycle, ensembleMatrix_mul_conjTranspose, Matrix.trace_mul_comm,
    srmInvSqrt_mul_frameOp]

/-- The real trace of `√(Matrix.gram ℂ ψ)` equals the sum of the square roots of the Gram
matrix eigenvalues (`main.tex:164–169`). -/
theorem trace_sqrt_gram_re_eq_sum_sqrt_eigenvalues {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (ψ : α → EuclideanSpace ℂ ι) :
    (CFC.sqrt (Matrix.gram ℂ ψ)).trace.re =
      ∑ a : α, Real.sqrt ((Matrix.isHermitian_gram ℂ ψ).eigenvalues a) := by
  rw [isHermitian_cfc_sqrt (Matrix.posSemidef_gram ℂ ψ), isHermitian_cfc_trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Complex.ofReal_re _

/-! ### Geometrically uniform pure-state ensembles and SRM optimality (Section 3.1) -/

section GeometricallyUniform

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Geometrically uniform pure-state ensemble `{U_g |φ⟩}_{g ∈ G}` generated from a single probe
state `|φ⟩` by a unitary group representation `U : G →* U(ι)` (`main.tex:138–142`). -/
noncomputable def guEnsemble (U : G →* Matrix.unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι)
    (g : G) : EuclideanSpace ℂ ι :=
  Cslib.Quantum.unitaryEquiv (U g) φ

private theorem guEnsemble_frameOp_comm (U : G →* Matrix.unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ ι) (h : G) :
    (U h : Matrix ι ι ℂ) * frameOp (guEnsemble U φ) =
      frameOp (guEnsemble U φ) * (U h : Matrix ι ι ℂ) := by
  have hconj : (U h : Matrix ι ι ℂ) * frameOp (guEnsemble U φ) * (U h : Matrix ι ι ℂ)ᴴ =
      frameOp (guEnsemble U φ) := by
    simp only [frameOp, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ g : G, (U h : Matrix ι ι ℂ) * Cslib.Quantum.pureState (guEnsemble U φ g) *
        (U h : Matrix ι ι ℂ)ᴴ = Cslib.Quantum.pureState (guEnsemble U φ (h * g)) := by
      intro g
      ext i j
      have hm : guEnsemble U φ (h * g) =
          Cslib.Quantum.unitaryEquiv (U h) (guEnsemble U φ g) := by
        simp only [guEnsemble, map_mul, Cslib.Quantum.unitaryEquiv_mul]
      rw [hm]
      simp only [Cslib.Quantum.pureState_apply, Cslib.Quantum.unitaryEquiv_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
        Finset.mul_sum, star_sum, star_mul']
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ Cslib.Quantum.pureState (guEnsemble U φ g))
  have hunit : (U h : Matrix ι ι ℂ)ᴴ * (U h : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (U h).2
  calc (U h : Matrix ι ι ℂ) * frameOp (guEnsemble U φ)
      = ((U h : Matrix ι ι ℂ) * frameOp (guEnsemble U φ) * (U h : Matrix ι ι ℂ)ᴴ) *
          (U h : Matrix ι ι ℂ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hunit, Matrix.mul_one]
    _ = frameOp (guEnsemble U φ) * (U h : Matrix ι ι ℂ) := by rw [hconj]

private theorem guEnsemble_srm_overlap_const
    (U : G →* Matrix.unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι) (g : G) :
    star (guEnsemble U φ g).ofLp ⬝ᵥ (srmInvSqrt (guEnsemble U φ) *ᵥ (guEnsemble U φ g).ofLp) =
      ((Fintype.card G : ℂ)⁻¹) * (CFC.sqrt (frameOp (guEnsemble U φ))).trace := by
  set ψ := guEnsemble U φ
  have hconst : ∀ h : G,
      star (ψ h).ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ (ψ h).ofLp) =
        star φ.ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ φ.ofLp) := by
    intro h
    have hcomm := unitary_comm_cfc (frameOp_isHermitian ψ)
      (fun t ↦ if 0 < t then (Real.sqrt t)⁻¹ else 0) (guEnsemble_frameOp_comm U φ h)
    change (U h : Matrix ι ι ℂ) * srmInvSqrt ψ = srmInvSqrt ψ * (U h : Matrix ι ι ℂ) at hcomm
    have hpsi : (ψ h).ofLp = (U h : Matrix ι ι ℂ) *ᵥ φ.ofLp := rfl
    have hunit : (U h : Matrix ι ι ℂ)ᴴ * (U h : Matrix ι ι ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (U h).2
    rw [hpsi, Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.vecMul_vecMul, hunit, Matrix.vecMul_one]
  have hsum : ∑ h : G, star (ψ h).ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ (ψ h).ofLp) =
      (CFC.sqrt (frameOp ψ)).trace := by
    rw [← srmInvSqrt_mul_frameOp, frameOp, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hp : Cslib.Quantum.pureState (ψ h) = Matrix.vecMulVec (ψ h).ofLp (star (ψ h).ofLp) := by
      ext i j; exact Cslib.Quantum.pureState_apply (ψ h) i j
    rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have hsum2 : ∑ h : G, star (ψ h).ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ (ψ h).ofLp) =
      (Fintype.card G : ℂ) * (star φ.ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ φ.ofLp)) := by
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hconst g]
  apply mul_left_cancel₀ hcard
  rw [← hsum2, hsum, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- **Square-root measurement success probability for a geometrically uniform ensemble**
(`main.tex:164–169`): every state `|ψ_g⟩ = U_g |φ⟩` is correctly identified with probability
`((∑_h √λ_h(Γ)) / |G|)²`. -/
theorem squareRootPOVM_prob_guEnsemble [DecidableEq G] (U : G →* Matrix.unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ ι) (g : G) :
    (squareRootPOVM (guEnsemble U φ)).prob (guEnsemble U φ g) g =
      ((∑ h : G, Real.sqrt ((Matrix.isHermitian_gram ℂ (guEnsemble U φ)).eigenvalues h)) /
        Fintype.card G) ^ 2 := by
  set ψ := guEnsemble U φ
  have htr_eq : (CFC.sqrt (frameOp ψ)).trace =
      ((∑ h : G, Real.sqrt ((Matrix.isHermitian_gram ℂ ψ).eigenvalues h) : ℝ) : ℂ) := by
    rw [isHermitian_cfc_sqrt (frameOp_posSemidef ψ), ← trace_sqrt_gram_eq_trace_sqrt_frameOp,
      isHermitian_cfc_trace, Complex.ofReal_sum]
  have hcomp : (1 - srmProj ψ) *ᵥ (ψ g).ofLp = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, srmProj_mulVec_self, sub_self]
  have hprob_c : ((squareRootPOVM ψ).prob (ψ g) g : ℂ) =
      star (ψ g).ofLp ⬝ᵥ (Cslib.Quantum.pureState (srmVec ψ g) *ᵥ (ψ g).ofLp) := by
    rw [Cslib.Quantum.POVM.ofReal_prob]
    change star (ψ g).ofLp ⬝ᵥ
      ((Cslib.Quantum.pureState (srmVec ψ g) +
        (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) • (1 - srmProj ψ)) *ᵥ (ψ g).ofLp) = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hcomp, smul_zero, add_zero]
  have hinner : star (ψ g).ofLp ⬝ᵥ (Cslib.Quantum.pureState (srmVec ψ g) *ᵥ (ψ g).ofLp) =
      (star (ψ g).ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ (ψ g).ofLp)) *
        star (star (ψ g).ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ (ψ g).ofLp)) := by
    rw [pureState_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
    have hstar : star (star (ψ g).ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ (ψ g).ofLp)) =
        star (srmVec ψ g).ofLp ⬝ᵥ (ψ g).ofLp := by
      simp only [srmVec, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [← hstar]
    rfl
  rw [guEnsemble_srm_overlap_const U φ g, htr_eq] at hinner
  apply Complex.ofReal_injective
  rw [hprob_c, hinner, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast]
  simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, map_natCast]
  ring

/-- Average success probability of the square-root measurement on a geometrically uniform ensemble
equals `(∑_h √λ_h(Γ))² / |G|²` (`main.tex:164–169`). -/
theorem squareRootPOVM_avg_success_guEnsemble [DecidableEq G] (U : G →* Matrix.unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ ι) :
    ((Fintype.card G : ℝ)⁻¹) *
        ∑ g : G, (squareRootPOVM (guEnsemble U φ)).prob (guEnsemble U φ g) g =
      (∑ h : G, Real.sqrt ((Matrix.isHermitian_gram ℂ (guEnsemble U φ)).eigenvalues h)) ^ 2 /
        (Fintype.card G : ℝ) ^ 2 := by
  simp_rw [squareRootPOVM_prob_guEnsemble]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- **Global optimality of the square-root measurement for geometrically uniform ensembles**
(Helstrom / Eldar–Forney / Hausladen–Wootters, `main.tex:143–147`): every POVM `M` achieves
average success probability at most that of `squareRootPOVM`. -/
theorem povm_avg_success_le_squareRootPOVM (U : G →* Matrix.unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ ι) (M : Cslib.Quantum.POVM G ι) :
    ((Fintype.card G : ℝ)⁻¹) * ∑ g : G, M.prob (guEnsemble U φ g) g ≤
      ((Fintype.card G : ℝ)⁻¹) *
        ∑ g : G, (squareRootPOVM (guEnsemble U φ)).prob (guEnsemble U φ g) g := by
  classical
  set ψ := guEnsemble U φ
  set c : ℝ := (CFC.sqrt (frameOp ψ)).trace.re / Fintype.card G
  set Y : Matrix ι ι ℂ := (c : ℂ) • CFC.sqrt (frameOp ψ)
  have hre_tr : ((CFC.sqrt (frameOp ψ)).trace.re : ℂ) = (CFC.sqrt (frameOp ψ)).trace := by
    rw [isHermitian_cfc_sqrt (frameOp_posSemidef ψ), isHermitian_cfc_trace]
    simp [Complex.re_sum]
  have hc_eq : ∀ g : G,
      star (ψ g).ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ (ψ g).ofLp) = (c : ℂ) := by
    intro g
    rw [guEnsemble_srm_overlap_const U φ g, ← hre_tr]
    simp only [c]
    push_cast
    ring
  -- Dual optimality condition (Holevo–Yuen–Kennedy–Lax): `c • √S - |ψ_g⟩⟨ψ_g| ⪰ 0` for all `g`.
  have hdual : ∀ g : G, (Y - Cslib.Quantum.pureState (ψ g)).PosSemidef := by
    intro g
    have hY_herm : Y.IsHermitian := by
      have hsq : (CFC.sqrt (frameOp ψ)).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (frameOp ψ))).isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsq.eq, Complex.star_def,
        Complex.conj_ofReal]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hY_herm.sub (Cslib.Quantum.posSemidef_pureState (ψ g)).isHermitian, fun v ↦ ?_⟩
    set w : EuclideanSpace ℂ ι := WithLp.toLp 2 (srmQuarter ψ *ᵥ v)
    set u : EuclideanSpace ℂ ι := WithLp.toLp 2 (srmInvQuarter ψ *ᵥ (ψ g).ofLp)
    have hnorm_u : ((‖u‖ ^ 2 : ℝ) : ℂ) = (c : ℂ) := by
      rw [← star_dotProduct_self_eq_norm_sq u]
      have hu : star u.ofLp ⬝ᵥ u.ofLp =
          star (ψ g).ofLp ⬝ᵥ (srmInvSqrt ψ *ᵥ (ψ g).ofLp) := by
        change star (srmInvQuarter ψ *ᵥ (ψ g).ofLp) ⬝ᵥ (srmInvQuarter ψ *ᵥ (ψ g).ofLp) = _
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          (srmInvQuarter_isHermitian ψ).eq, srmInvQuarter_mul_self, ← Matrix.dotProduct_mulVec]
      rw [hu, hc_eq g]
    have hnorm_w : ((‖w‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ (CFC.sqrt (frameOp ψ) *ᵥ v) := by
      rw [← star_dotProduct_self_eq_norm_sq w]
      change star (srmQuarter ψ *ᵥ v) ⬝ᵥ (srmQuarter ψ *ᵥ v) = _
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        (srmQuarter_isHermitian ψ).eq, srmQuarter_mul_self, ← Matrix.dotProduct_mulVec]
    have hinn : inner ℂ u w = star (ψ g).ofLp ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (srmInvQuarter ψ *ᵥ (ψ g).ofLp) ⬝ᵥ (srmQuarter ψ *ᵥ v) = _
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        (srmInvQuarter_isHermitian ψ).eq]
      have hcomm_q : srmInvQuarter ψ * srmQuarter ψ = srmProj ψ := by
        rw [srmInvQuarter, srmQuarter, srmProj, isHermitian_cfc_mul]
        simp only [Matrix.IsHermitian.cfc]
        congr 2
        ext i
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        split_ifs with h
        · have hpos : 0 < Real.sqrt (Real.sqrt ((frameOp_isHermitian ψ).eigenvalues i)) :=
            Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)
          exact_mod_cast inv_mul_cancel₀ hpos.ne'
        · simp
      rw [hcomm_q, ← Matrix.dotProduct_mulVec]
      have hp_herm : (srmProj ψ).IsHermitian :=
        isHermitian_cfc_isHermitian (frameOp_isHermitian ψ) _
      rw [Matrix.dotProduct_mulVec, ← hp_herm.eq, ← Matrix.star_mulVec, srmProj_mulVec_self]
    have hcs : ‖inner ℂ u w‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) u w
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      simpa only [sq, mul_mul_mul_comm] using h2
    have hpure : star v ⬝ᵥ (Cslib.Quantum.pureState (ψ g) *ᵥ v) =
        ((‖inner ℂ u w‖ ^ 2 : ℝ) : ℂ) := by
      rw [pureState_quad (ψ g) v]
      have heq : inner ℂ (ψ g) (WithLp.toLp 2 v) = inner ℂ u w := by
        rw [hinn, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [heq]
    have hY_quad : star v ⬝ᵥ (Y *ᵥ v) = ((‖u‖ ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Y, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hnorm_w, ← hnorm_u,
        Complex.ofReal_mul]
    rw [Matrix.sub_mulVec, dotProduct_sub, hY_quad, hpure, ← Complex.ofReal_sub]
    exact ofReal_nonneg_complex (sub_nonneg.mpr hcs)
  -- Apply `Tr(E_g (Y - |ψ_g⟩⟨ψ_g|)) ≥ 0` and sum over `g : G`.
  have hle_each : ∀ g : G, M.prob (ψ g) g ≤ M.densityProb Y g := by
    intro g
    rw [← Cslib.Quantum.POVM.densityProb_pureState]
    have hnn := Matrix.PosSemidef.trace_mul_nonneg (M.posSemidef g) (hdual g)
    have hre_nn : 0 ≤ (M.effect g * (Y - Cslib.Quantum.pureState (ψ g))).trace.re :=
      (Complex.nonneg_iff.mp hnn).1
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hre_nn
    change (M.effect g * Cslib.Quantum.pureState (ψ g)).trace.re ≤ (M.effect g * Y).trace.re
    linarith
  have hsum_le : ∑ g : G, M.prob (ψ g) g ≤ Y.trace.re := by
    calc ∑ g : G, M.prob (ψ g) g
        ≤ ∑ g : G, M.densityProb Y g := Finset.sum_le_sum fun g _ ↦ hle_each g
      _ = Y.trace.re := M.sum_densityProb Y
  have hY_trace : Y.trace.re =
      ((CFC.sqrt (frameOp ψ)).trace.re) ^ 2 / Fintype.card G := by
    have htr_c : Y.trace = ((c * (CFC.sqrt (frameOp ψ)).trace.re : ℝ) : ℂ) := by
      rw [Matrix.trace_smul, smul_eq_mul, ← hre_tr, Complex.ofReal_mul, Complex.ofReal_re]
    rw [htr_c, Complex.ofReal_re]
    simp only [c]
    ring
  rw [hY_trace] at hsum_le
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
  have hrhs : (Fintype.card G : ℝ)⁻¹ *
      (((CFC.sqrt (frameOp ψ)).trace.re) ^ 2 / Fintype.card G) =
      ((CFC.sqrt (frameOp ψ)).trace.re) ^ 2 / (Fintype.card G : ℝ) ^ 2 := by
    field_simp [hcard_pos.ne']
  have hsrm : ((Fintype.card G : ℝ)⁻¹) *
      ∑ g : G, (squareRootPOVM ψ).prob (ψ g) g =
      ((CFC.sqrt (frameOp ψ)).trace.re) ^ 2 / (Fintype.card G : ℝ) ^ 2 := by
    rw [squareRootPOVM_avg_success_guEnsemble U φ, ← trace_sqrt_gram_re_eq_sum_sqrt_eigenvalues]
    congr 2
    have htr_eq : (CFC.sqrt (Matrix.gram ℂ ψ)).trace = (CFC.sqrt (frameOp ψ)).trace := by
      rw [isHermitian_cfc_sqrt (Matrix.posSemidef_gram ℂ ψ),
        isHermitian_cfc_sqrt (frameOp_posSemidef ψ)]
      exact trace_sqrt_gram_eq_trace_sqrt_frameOp ψ
    exact congrArg Complex.re htr_eq
  linarith

end GeometricallyUniform

/-! ### The optimal Gram matrix `G⋆` and its spectrum (Section 3.2) -/

/-- The optimal Gram matrix `G⋆` (`eq:gram_opt`, `main.tex:153–162`):
diagonal entries `1`, entries `(0, 1), (1, 0), (2, 3), (3, 2)` equal to `-1/3`, and all other
off-diagonal entries equal to `1/3`. -/
noncomputable def optimalGram : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -(1 / 3)
    else 1 / 3

/-- Entry formula for `optimalGram` (`eq:gram_opt`). -/
theorem optimalGram_apply (i j : Fin 4) :
    optimalGram i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -(1 / 3)
      else 1 / 3 := by
  rfl

/-- `G⋆` is Hermitian. -/
theorem optimalGram_isHermitian : optimalGram.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [optimalGram, Matrix.conjTranspose_apply]

/-- `G⋆` satisfies `(G⋆)² = (4/3) G⋆`, i.e. `(3/4) G⋆` is an orthogonal projection. -/
theorem optimalGram_mul_self : optimalGram * optimalGram = (4 / 3 : ℂ) • optimalGram := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [optimalGram, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `G⋆` is positive semidefinite. -/
theorem optimalGram_posSemidef : optimalGram.PosSemidef := by
  have hfac : optimalGram = ((3 / 4 : ℝ) : ℂ) • (optimalGramᴴ * optimalGram) := by
    rw [optimalGram_isHermitian.eq, optimalGram_mul_self, smul_smul]
    norm_num
  rw [hfac]
  exact posSemidef_coe_smul (Matrix.posSemidef_conjTranspose_mul_self optimalGram) (by norm_num)

/-- Closed-form matrix square root of `G⋆`: `√G⋆ = (√3 / 2) G⋆`. -/
theorem optimalGram_sqrt :
    CFC.sqrt optimalGram = ((Real.sqrt 3 / 2 : ℝ) : ℂ) • optimalGram := by
  have hpos : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
  have hR_psd : (((Real.sqrt 3 / 2 : ℝ) : ℂ) • optimalGram).PosSemidef :=
    posSemidef_coe_smul optimalGram_posSemidef hpos
  rw [CFC.sqrt_eq_iff _ _ optimalGram_posSemidef.nonneg hR_psd.nonneg, Matrix.smul_mul,
    Matrix.mul_smul, optimalGram_mul_self, smul_smul, smul_smul]
  have hcoeff : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) * (4 / 3 : ℂ) = 1 := by
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    push_cast
    linear_combination (1 / 3 : ℂ) * h3
  rw [hcoeff, one_smul]

/-- `Re Tr(√G⋆) = 3 √(4/3)` (`main.tex:166–169`). -/
theorem optimalGram_trace_sqrt :
    (CFC.sqrt optimalGram).trace.re = 3 * Real.sqrt (4 / 3) := by
  rw [optimalGram_sqrt, Matrix.trace_smul, smul_eq_mul]
  have htr : optimalGram.trace = 4 := by
    simp [Matrix.trace, optimalGram]
  rw [htr]
  have hre : (((Real.sqrt 3 / 2 : ℝ) : ℂ) * 4).re = 2 * Real.sqrt 3 := by
    have h4 : (((Real.sqrt 3 / 2 : ℝ) : ℂ) * 4) = ((2 * Real.sqrt 3 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h4, Complex.ofReal_re]
  rw [hre]
  have hsq : (2 * Real.sqrt 3) ^ 2 = (3 * Real.sqrt (4 / 3)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-- Evaluating the SRM formula on `G⋆` gives `P⋆ = (1/16)(3 √(4/3))² = 3/4`
(`main.tex:167–169`). -/
theorem optimalGram_srm_value :
    ((CFC.sqrt optimalGram).trace.re) ^ 2 / 16 = 3 / 4 := by
  rw [optimalGram_trace_sqrt, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Normalized `4 × 4` Walsh–Hadamard matrix diagonalizing `G⋆`. -/
private noncomputable def walsh4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 0, 2 => 1 / 2 | 0, 3 => 1 / 2
    | 1, 0 => 1 / 2 | 1, 1 => -(1 / 2) | 1, 2 => 1 / 2 | 1, 3 => -(1 / 2)
    | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | 2, 2 => -(1 / 2) | 2, 3 => -(1 / 2)
    | 3, 0 => 1 / 2 | 3, 1 => -(1 / 2) | 3, 2 => -(1 / 2) | 3, 3 => 1 / 2

private theorem walsh4_mul_self : walsh4 * walsh4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walsh4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private theorem walsh4_conj_optimalGram :
    walsh4 * optimalGram * walsh4 =
      Matrix.diagonal (fun i : Fin 4 ↦ if i = 2 then (0 : ℂ) else 4 / 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walsh4, optimalGram, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Characteristic polynomial of `G⋆`: `χ_{G⋆}(X) = X (X - 4/3)³` (`main.tex:163`). -/
theorem optimalGram_charpoly :
    optimalGram.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C (4 / 3 : ℂ)) ^ 3 := by
  have hsim : optimalGram.charpoly =
      (Matrix.diagonal (fun i : Fin 4 ↦ if i = 2 then (0 : ℂ) else 4 / 3)).charpoly := by
    rw [← walsh4_conj_optimalGram, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      walsh4_mul_self, Matrix.one_mul]
  rw [hsim, Matrix.charpoly_diagonal, Fin.prod_univ_four]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero, sub_zero]
  ring

/-- The multiset of eigenvalues of `G⋆` is `{4/3, 4/3, 4/3, 0}` (`main.tex:163`). -/
theorem optimalGram_eigenvalues_multiset :
    Finset.univ.val.map optimalGram_isHermitian.eigenvalues =
      {4 / 3, 4 / 3, 4 / 3, 0} := by
  have hroots := optimalGram_isHermitian.roots_charpoly_eq_eigenvalues
  rw [optimalGram_charpoly] at hroots
  have hmul_ne : Polynomial.X * (Polynomial.X - Polynomial.C (4 / 3 : ℂ)) ^ 3 ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero _))
  have hr : (Polynomial.X * (Polynomial.X - Polynomial.C (4 / 3 : ℂ)) ^ 3).roots =
      {0, (4 / 3 : ℂ), 4 / 3, 4 / 3} := by
    rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C]
    simp
    rfl
  rw [hr] at hroots
  have hre := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re] at hre
  rw [← hre]
  have h43 : ((4 / 3 : ℂ)).re = 4 / 3 := by norm_num
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Complex.zero_re,
    h43]
  change (0 : ℝ) ::ₘ (4 / 3 : ℝ) ::ₘ (4 / 3 : ℝ) ::ₘ (4 / 3 : ℝ) ::ₘ 0 =
    (4 / 3 : ℝ) ::ₘ (4 / 3 : ℝ) ::ₘ (4 / 3 : ℝ) ::ₘ (0 : ℝ) ::ₘ 0
  rw [Multiset.cons_swap (0 : ℝ) (4 / 3 : ℝ)]
  congr 1
  rw [Multiset.cons_swap (0 : ℝ) (4 / 3 : ℝ)]
  congr 1
  rw [Multiset.cons_swap (0 : ℝ) (4 / 3 : ℝ)]

/-- The sorted eigenvalues of `G⋆` are `[4/3, 4/3, 4/3, 0]` (`main.tex:163`). -/
theorem optimalGram_eigenvalues₀_list :
    List.ofFn optimalGram_isHermitian.eigenvalues₀ = [(4 / 3 : ℝ), 4 / 3, 4 / 3, 0] := by
  rw [← optimalGram_isHermitian.sort_roots_charpoly_eq_eigenvalues₀]
  have hre : optimalGram.charpoly.roots.map RCLike.re =
      ({4 / 3, 4 / 3, 4 / 3, 0} : Multiset ℝ) := by
    rw [optimalGram_isHermitian.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    simpa only [Function.comp_def, RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re] using optimalGram_eigenvalues_multiset
  rw [hre]
  change ([(4 / 3 : ℝ), 4 / 3, 4 / 3, 0] : Multiset ℝ).sort (· ≥ ·) = _
  rw [Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, decide_eq_true_eq, ge_iff_le, List.Pairwise.nil, and_true]
  norm_num

/-! ### Universal `3 / 4` upper bounds for all unitary protocols and all POVMs -/

section UniversalUpperBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ancilla-extended Klein four-group representation `g ↦ O_{f_g} ⊗ I_ι`. -/
noncomputable def oracleAncillaGroupHom :
    Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup ((Fin 2 → Bool) × ι) ℂ where
  toFun g := oracleAncillaUnitary (boolFun (fin4EquivKlein.symm g))
  map_one' := by
    apply Subtype.ext
    rw [OneMemClass.coe_one, oracleAncillaUnitary_coe]
    have h1 := oracleGroupHom.map_one
    rw [oracleGroupHom_apply] at h1
    rw [h1, OneMemClass.coe_one, Matrix.one_kronecker_one]
  map_mul' g h := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, oracleAncillaUnitary_coe, oracleAncillaUnitary_coe,
      oracleAncillaUnitary_coe, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    have hmul := oracleGroupHom.map_mul g h
    simp only [oracleGroupHom_apply] at hmul
    exact congrArg Subtype.val hmul

/-- Linear dependence of the ancilla-extended post-oracle states:
`|ψ₀⟩ + |ψ₁⟩ = |ψ₂⟩ + |ψ₃⟩`. -/
theorem postOracleAncillaState_linear_relation
    (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι)) :
    postOracleAncillaState φ 0 + postOracleAncillaState φ 1 =
      postOracleAncillaState φ 2 + postOracleAncillaState φ 3 := by
  have hmat :
      (oracleAncillaUnitary (ι := ι) (boolFun 0)).val +
        (oracleAncillaUnitary (ι := ι) (boolFun 1)).val =
      (oracleAncillaUnitary (ι := ι) (boolFun 2)).val +
        (oracleAncillaUnitary (ι := ι) (boolFun 3)).val := by
    rw [oracleAncillaUnitary_coe, oracleAncillaUnitary_coe, oracleAncillaUnitary_coe,
      oracleAncillaUnitary_coe, ← Matrix.add_kronecker, ← Matrix.add_kronecker,
      oracleUnitary_linear_relation]
  ext p
  simp only [WithLp.ofLp_add, Pi.add_apply, postOracleAncillaState_eq,
    Cslib.Quantum.unitaryEquiv_apply]
  have hv := congrFun (congrArg (· *ᵥ φ.ofLp) hmat) p
  simpa only [Matrix.add_mulVec, Pi.add_apply] using hv

/-- Null vector `(1, 1, -1, -1)` shared by every post-oracle Gram matrix. -/
private def nullVec4 : Fin 4 → ℂ := fun i ↦ if i.1 < 2 then 1 else -1

/-- For every probe state (even with an arbitrary finite ancilla register `ι`), the vector
`(1, 1, -1, -1)` lies in the kernel of the post-oracle Gram matrix. -/
theorem gram_postOracleAncillaState_mulVec_null
    (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι)) :
    Matrix.gram ℂ (postOracleAncillaState φ) *ᵥ
        (fun i : Fin 4 ↦ if i.1 < 2 then (1 : ℂ) else -1) = 0 := by
  ext m
  simp only [Matrix.mulVec, dotProduct, Matrix.gram_apply, Fin.sum_univ_four, Pi.zero_apply]
  have hrel := postOracleAncillaState_linear_relation φ
  have hdiff : postOracleAncillaState φ 0 + postOracleAncillaState φ 1 -
      postOracleAncillaState φ 2 - postOracleAncillaState φ 3 = 0 := by
    rw [hrel]; abel
  have hinn : inner ℂ (postOracleAncillaState φ m)
      (postOracleAncillaState φ 0 + postOracleAncillaState φ 1 -
        postOracleAncillaState φ 2 - postOracleAncillaState φ 3) = 0 := by
    rw [hdiff, inner_zero_right]
  simp only [inner_sub_right, inner_add_right] at hinn
  norm_num
  linear_combination hinn

/-- For any unit probe state (with arbitrary finite ancilla `ι`), the trace of the square root of
the post-oracle Gram matrix is at most `3 √(4/3)` (`main.tex:151–169`). -/
theorem trace_sqrt_gram_postOracleAncillaState_le
    (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι)) (hφ : ‖φ‖ = 1) :
    (CFC.sqrt (Matrix.gram ℂ (postOracleAncillaState φ))).trace.re ≤ 3 * Real.sqrt (4 / 3) := by
  set ψ := postOracleAncillaState φ
  set Γ := Matrix.gram ℂ ψ
  have hΓ_herm : Γ.IsHermitian := Matrix.isHermitian_gram ℂ ψ
  have hΓ_psd : Γ.PosSemidef := Matrix.posSemidef_gram ℂ ψ
  -- Step 1: `0` is an eigenvalue of `Γ` since `Γ *ᵥ nullVec4 = 0`.
  have h0_mem : (0 : ℝ) ∈ spectrum ℝ Γ := by
    have hdet : Γ.det = 0 := by
      by_contra hne
      have hinj : Function.Injective Γ.mulVec := by
        intro u v huv
        have hmul := congrArg (Γ⁻¹ *ᵥ ·) huv
        simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
          Matrix.one_mulVec] at hmul
        exact hmul
      have hker : Γ *ᵥ nullVec4 = Γ *ᵥ 0 := by
        rw [Matrix.mulVec_zero]
        exact gram_postOracleAncillaState_mulVec_null φ
      have h00 := congrFun (hinj hker) 0
      simp [nullVec4] at h00
    have h0c : (0 : ℂ) ∈ spectrum ℂ Γ := by
      rw [spectrum.mem_iff, map_zero, zero_sub, Matrix.isUnit_iff_isUnit_det, Matrix.det_neg,
        Fintype.card_fin, hdet, mul_zero]
      exact not_isUnit_zero
    rw [← spectrum.algebraMap_mem_iff ℂ]
    simpa only [map_zero] using h0c
  rw [hΓ_herm.spectrum_real_eq_range_eigenvalues] at h0_mem
  obtain ⟨i₀, hi₀⟩ := h0_mem
  -- Step 2: The sum of the four eigenvalues equals `Tr(Γ) = 4`.
  have htr : ∑ i : Fin 4, hΓ_herm.eigenvalues i = 4 := by
    have h1 : Γ.trace = 4 := by
      simp only [Matrix.trace, Matrix.diag_apply, Γ, Matrix.gram_apply]
      have hdiag : ∀ m : Fin 4, inner ℂ (ψ m) (ψ m) = 1 := by
        intro m
        rw [inner_self_eq_norm_sq_to_K]
        have hnm : ‖ψ m‖ = 1 := by
          change ‖postOracleAncillaState φ m‖ = 1
          rw [← hφ, postOracleAncillaState_eq]
          exact (Cslib.Quantum.unitaryEquiv (oracleAncillaUnitary (boolFun m))).norm_map φ
        rw [hnm]
        norm_num
      simp_rw [hdiag]
      rw [Finset.sum_const, Finset.card_fin]
      norm_num
    have h2 := hΓ_herm.trace_eq_sum_eigenvalues
    rw [h1] at h2
    have hre := congrArg Complex.re h2.symm
    simpa only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,
      Complex.re_ofNat] using hre
  -- Step 3: Cauchy–Schwarz on the remaining 3 nonnegative eigenvalues.
  rw [trace_sqrt_gram_re_eq_sum_sqrt_eigenvalues]
  have hsum_erase : ∑ i : Fin 4, Real.sqrt (hΓ_herm.eigenvalues i) =
      ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (hΓ_herm.eigenvalues i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, Real.sqrt_zero, zero_add]
  have hsum_sq_erase : ∑ i ∈ Finset.univ.erase i₀, (Real.sqrt (hΓ_herm.eigenvalues i)) ^ 2 = 4 := by
    have hsq : ∀ i ∈ Finset.univ.erase i₀,
        (Real.sqrt (hΓ_herm.eigenvalues i)) ^ 2 = hΓ_herm.eigenvalues i := fun i _ ↦
      Real.sq_sqrt (hΓ_psd.eigenvalues_nonneg i)
    rw [Finset.sum_congr rfl hsq]
    have hadd := Finset.add_sum_erase Finset.univ hΓ_herm.eigenvalues (Finset.mem_univ i₀)
    linarith
  have hcard3 : (Finset.univ.erase i₀).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  have hcs : (∑ i ∈ Finset.univ.erase i₀, Real.sqrt (hΓ_herm.eigenvalues i)) ^ 2 ≤
      ((Finset.univ.erase i₀).card : ℝ) *
        ∑ i ∈ Finset.univ.erase i₀, (Real.sqrt (hΓ_herm.eigenvalues i)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i₀) (fun _ ↦ (1 : ℝ))
      (fun i ↦ Real.sqrt (hΓ_herm.eigenvalues i))
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  rw [hcard3, hsum_sq_erase] at hcs
  change ∑ i : Fin 4, Real.sqrt (hΓ_herm.eigenvalues i) ≤ 3 * Real.sqrt (4 / 3)
  rw [hsum_erase]
  have hbound_sq : (3 * Real.sqrt (4 / 3)) ^ 2 = 12 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hle_sq : (∑ i ∈ Finset.univ.erase i₀, Real.sqrt (hΓ_herm.eigenvalues i)) ^ 2 ≤
      (3 * Real.sqrt (4 / 3)) ^ 2 := by
    rw [hbound_sq]
    norm_num at hcs ⊢
    exact hcs
  exact le_of_sq_le_sq hle_sq (by positivity)

/-- **Universal `3 / 4` upper bound for ancilla-assisted POVM identification** (`main.tex:74, 168`):
for any finite ancilla register `ι`, any unit probe state `|φ⟩ ∈ ℂ⁴ ⊗ ℂ^ι`, and any 4-outcome POVM
`M`, the average single-query identification probability is at most `3 / 4`. -/
theorem povmSuccessProb_le_three_fourths
    (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι)) (hφ : ‖φ‖ = 1)
    (M : Cslib.Quantum.POVM (Fin 4) ((Fin 2 → Bool) × ι)) :
    povmSuccessProb φ M ≤ 3 / 4 := by
  let M' : Cslib.Quantum.POVM (Multiplicative (ZMod 2 × ZMod 2)) ((Fin 2 → Bool) × ι) :=
    { effect := fun g ↦ M.effect (fin4EquivKlein.symm g)
      posSemidef := fun g ↦ M.posSemidef (fin4EquivKlein.symm g)
      sum_effect := by
        rw [Equiv.sum_comp fin4EquivKlein.symm]
        exact M.sum_effect }
  have hst : ∀ m : Fin 4, guEnsemble (oracleAncillaGroupHom (ι := ι)) φ (fin4EquivKlein m) =
      postOracleAncillaState φ m := by
    intro m
    rw [guEnsemble, postOracleAncillaState_eq]
    change Cslib.Quantum.unitaryEquiv (oracleAncillaUnitary (boolFun (fin4EquivKlein.symm
      (fin4EquivKlein m)))) φ = _
    rw [Equiv.symm_apply_apply]
  have hprob_eq : povmSuccessProb φ M =
      ((Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) : ℝ)⁻¹) *
        ∑ g : Multiplicative (ZMod 2 × ZMod 2),
          M'.prob (guEnsemble (oracleAncillaGroupHom (ι := ι)) φ g) g := by
    have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
    rw [povmSuccessProb_eq, hcard]
    norm_num
    rw [← Equiv.sum_comp fin4EquivKlein]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hst m]
    simp [Cslib.Quantum.POVM.prob, M']
  have hgram_eq :
      (CFC.sqrt (Matrix.gram ℂ (guEnsemble (oracleAncillaGroupHom (ι := ι)) φ))).trace =
      (CFC.sqrt (Matrix.gram ℂ (postOracleAncillaState φ))).trace := by
    have hframe : frameOp (guEnsemble (oracleAncillaGroupHom (ι := ι)) φ) =
        frameOp (postOracleAncillaState φ) := by
      unfold frameOp
      rw [← Equiv.sum_comp fin4EquivKlein]
      exact Finset.sum_congr rfl fun m _ ↦ congrArg Cslib.Quantum.pureState (hst m)
    rw [isHermitian_cfc_sqrt (Matrix.posSemidef_gram ℂ _),
      isHermitian_cfc_sqrt (Matrix.posSemidef_gram ℂ _),
      trace_sqrt_gram_eq_trace_sqrt_frameOp, trace_sqrt_gram_eq_trace_sqrt_frameOp,
      ← isHermitian_cfc_sqrt (frameOp_posSemidef _),
      ← isHermitian_cfc_sqrt (frameOp_posSemidef _), hframe]
  have hopt := (povm_avg_success_le_squareRootPOVM (oracleAncillaGroupHom (ι := ι)) φ M').trans_eq
    (squareRootPOVM_avg_success_guEnsemble (oracleAncillaGroupHom (ι := ι)) φ)
  rw [← trace_sqrt_gram_re_eq_sum_sqrt_eigenvalues, ← hprob_eq, hgram_eq] at hopt
  have hcard : (Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) : ℝ) = 4 := by
    have : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
    exact_mod_cast this
  rw [hcard] at hopt
  have htr_le := trace_sqrt_gram_postOracleAncillaState_le φ hφ
  have htr_nn : 0 ≤ (CFC.sqrt (Matrix.gram ℂ (postOracleAncillaState φ))).trace.re := by
    rw [trace_sqrt_gram_re_eq_sum_sqrt_eigenvalues]
    exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hsq_le : ((CFC.sqrt (Matrix.gram ℂ (postOracleAncillaState φ))).trace.re) ^ 2 ≤
      (3 * Real.sqrt (4 / 3)) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg (4 / 3 : ℝ)]) htr_le
  have h34 : (3 * Real.sqrt (4 / 3)) ^ 2 / 4 ^ 2 = 3 / 4 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc povmSuccessProb φ M
      ≤ ((CFC.sqrt (Matrix.gram ℂ (postOracleAncillaState φ))).trace.re) ^ 2 / 4 ^ 2 := hopt
    _ ≤ (3 * Real.sqrt (4 / 3)) ^ 2 / 4 ^ 2 := by gcongr
    _ = 3 / 4 := h34

end UniversalUpperBound

/-- **Universal `3 / 4` upper bound for all two-qubit POVM protocols** (`main.tex:74, 168`). -/
theorem twoQubitPovmSuccessProb_le_three_fourths (φ : Cslib.Quantum.Qubits 2) (hφ : ‖φ‖ = 1)
    (M : Cslib.Quantum.POVM (Fin 4) (Fin 2 → Bool)) :
    twoQubitPovmSuccessProb φ M ≤ 3 / 4 := by
  let e : (Fin 2 → Bool) ≃ (Fin 2 → Bool) × Unit := (Equiv.prodPUnit (Fin 2 → Bool)).symm
  let φ' : EuclideanSpace ℂ ((Fin 2 → Bool) × Unit) := WithLp.toLp 2 fun p ↦ φ.ofLp p.1
  let M' : Cslib.Quantum.POVM (Fin 4) ((Fin 2 → Bool) × Unit) := M.reindex e
  have hφ' : ‖φ'‖ = 1 := by
    have hsq : ‖φ'‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      simp [φ']
    rw [hφ] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hprob : twoQubitPovmSuccessProb φ M = povmSuccessProb φ' M' := by
    rw [twoQubitPovmSuccessProb_eq, povmSuccessProb_eq]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hst : (postOracleAncillaState φ' m).ofLp = (postOracleState φ m).ofLp ∘ e.symm := by
      ext ⟨x, u⟩
      rw [postOracleAncillaState_eq, Cslib.Quantum.unitaryEquiv_apply, oracleAncillaUnitary_coe]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.univ_unique,
        Finset.sum_singleton, Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte, mul_one,
        Function.comp_apply, e, Equiv.symm_symm, Equiv.prodPUnit_apply, φ', postOracleState_apply]
    have hstar := Cslib.Quantum.star_dotProduct_submatrix_mulVec e (M.effect m)
      (postOracleState φ m).ofLp
    simp only [Cslib.Quantum.POVM.prob, M', Cslib.Quantum.POVM.reindex, hst, hstar]
  rw [hprob]
  exact povmSuccessProb_le_three_fourths φ' hφ' M'

/-- **Universal `3 / 4` upper bound over all two-qubit unitary protocols `(U₀, U₁)`**
(`eq:psucc`, `main.tex:125–131, 168`). -/
theorem unitarySuccessProb_le_three_fourths (U₀ U₁ : Cslib.Quantum.Gate 2) :
    unitarySuccessProb U₀ U₁ ≤ 3 / 4 := by
  rw [unitarySuccessProb_eq_povmSuccessProb]
  have hnorm : ‖Cslib.Quantum.unitaryEquiv U₀ (Cslib.Quantum.ket zeroBits)‖ = 1 := by
    rw [(Cslib.Quantum.unitaryEquiv U₀).norm_map, Cslib.Quantum.norm_ket]
  exact twoQubitPovmSuccessProb_le_three_fourths _ hnorm (measurementPOVM U₁)

/-- For any unit two-qubit probe `φ`, the trace of `√(Matrix.gram ℂ (postOracleState φ))` is at
most `3 √(4/3)` (matching `G⋆`, `main.tex:151–169`). -/
theorem trace_sqrt_gram_postOracleState_le (φ : Cslib.Quantum.Qubits 2) (hφ : ‖φ‖ = 1) :
    (CFC.sqrt (Matrix.gram ℂ (postOracleState φ))).trace.re ≤ 3 * Real.sqrt (4 / 3) := by
  let φ' : EuclideanSpace ℂ ((Fin 2 → Bool) × Unit) := WithLp.toLp 2 fun p ↦ φ.ofLp p.1
  have hφ' : ‖φ'‖ = 1 := by
    have hsq : ‖φ'‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      simp [φ']
    rw [hφ] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hgram : Matrix.gram ℂ (postOracleState φ) = Matrix.gram ℂ (postOracleAncillaState φ') := by
    ext i j
    simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fintype.sum_prod_type_right, Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hst : ∀ m : Fin 4, (postOracleAncillaState φ' m).ofLp (x, ()) =
        (postOracleState φ m).ofLp x := by
      intro m
      rw [postOracleAncillaState_eq, Cslib.Quantum.unitaryEquiv_apply, oracleAncillaUnitary_coe]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.univ_unique,
        Finset.sum_singleton, Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte, mul_one,
        φ', postOracleState_apply]
    simp [hst]
  rw [hgram]
  exact trace_sqrt_gram_postOracleAncillaState_le φ' hφ'

end Papers.arxiv_2512_15901
