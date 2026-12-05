module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Lin, "Dissipative Preparation of
   Many-Body Quantum States: Towards Practical Quantum Advantage", arXiv:2505.21308,
   https://arxiv.org/abs/2505.21308, DOI: https://doi.org/10.1063/5.0283315. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2505_21308.Defs
public import Papers.arxiv_2505_21308.GroundState
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ground Singular Vector and General Non-Normal Eigenvector Preparation
(`arXiv:2505.21308`, §3.5)

This module formalizes Section 3.5 of Lin Lin, *Dissipative Preparation of Many-Body Quantum
States: Towards Practical Quantum Advantage* (`arXiv:2505.21308`, Equations `(23)`–`(24)`,
`main.tex:541–559`):

- Reformulating the ground right (and left) singular vector of a general rectangular matrix
  `T ∈ ℂ^{m × n}` as the ground state of `H = T† T` (respectively `T T†`), bridged to
  `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`.
- The ground-singular-vector jump operator `K = ∫ f(s) e^{i T† T s} A e^{-i T† T s} ds`
  (`eqn:jump_groundsingular`, `main.tex:548`) and exact stationarity of the ground singular
  vector.
- Isometric block encodings `P† U Q = α⁻¹ T` and the necessary normalization bound `α ≥ ‖T‖`
  (`main.tex:550`).
- Even singular value transformation `g^{(SV)}(T/α)` and the QSVT Hamiltonian-simulation identity
  `e^{i (T†/α)(T/α) α² s} = e^{i T† T s} = g^{(SV)}(T/α)` with
  `g(x) = cos(x² α² s) + i sin(x² α² s)` (`main.tex:554–556`).
- Reduction of general (possibly non-normal) matrix eigenpairs `A |v⟩ = λ |v⟩` to ground singular
  vectors of `Ξ = A - λ I` (`main.tex:558`).

## Main definitions

- `Papers.arxiv_2505_21308.gramHamiltonian`: positive-semidefinite Gram Hamiltonian `T† T`.
- `Papers.arxiv_2505_21308.groundSingularJump`: jump operator
  `∫ f(s) e^{i T† T s} A e^{-i T† T s} ds`.
- `Papers.arxiv_2505_21308.IsBlockEncoding`: isometric unitary block encoding `P† U Q = α⁻¹ T`.
- `Papers.arxiv_2505_21308.evenSVT`: even singular value transformation `g^{(SV)}(T)`.
- `Papers.arxiv_2505_21308.shiftedMatrix`: shifted operator `Ξ = A - λ I`.

## Main results

- `norm_toEuclideanLin_ge_of_ground_gramHamiltonian`, `smallest_singVal_eq_sqrt_min_eigenvalue`:
  variational ground singular vector characterization and bridge to `Matrix.OrderedSVD.singVal`.
- `groundSingularVector_fixed_point`: exact stationarity of the ground singular vector under
  `groundSingularJump`.
- `opNorm_le_of_isBlockEncoding`, `spectralOpNorm_le_of_isBlockEncoding`: `α ≥ ‖T‖`.
- `exp_gramHamiltonian_eq_evenSVT`: Equation `(31)` (`main.tex:553–556`).
- `eigenpair_iff_gramHamiltonian_mulVec_eq_zero`,
  `eigenpair_fixed_point_of_groundSingularJump`: general non-normal eigenpair reduction and
  dissipative fixed-point theorem (`main.tex:558`).
-/

public section

noncomputable section

open Complex Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2505_21308

/-! ### Private helper lemmas -/

private theorem sv_star_dotProduct_self_re {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    (star v ⬝ᵥ v).re = ∑ a : κ, ‖v a‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem sv_eq_zero_of_star_dotProduct_self_eq_zero {κ : Type*} [Fintype κ] {v : κ → ℂ}
    (h : star v ⬝ᵥ v = 0) : v = 0 := by
  have hre : ∑ a : κ, ‖v a‖ ^ 2 = 0 := by
    rw [← sv_star_dotProduct_self_re, h, Complex.zero_re]
  ext a
  have ha : ‖v a‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖v i‖).mp hre a (Finset.mem_univ a)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)

/-! ### Gram Hamiltonian `H = T† T` and variational ground singular vector (§3.5) -/

section GramHamiltonianBasic

variable {ι κ : Type*} [Fintype ι]

/-- The positive-semidefinite Gram Hamiltonian `H = T† T` of a rectangular matrix `T`
(`main.tex:546`). -/
def gramHamiltonian (T : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  Tᴴ * T

/-- Product formula for `gramHamiltonian`. -/
theorem gramHamiltonian_eq_conjTranspose_mul (T : Matrix ι κ ℂ) :
    gramHamiltonian T = Tᴴ * T := by rfl

/-- `T† T` is positive semidefinite. -/
theorem posSemidef_gramHamiltonian (T : Matrix ι κ ℂ) : (gramHamiltonian T).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self T

/-- `T† T` is Hermitian. -/
theorem isHermitian_gramHamiltonian (T : Matrix ι κ ℂ) : (gramHamiltonian T).IsHermitian :=
  (posSemidef_gramHamiltonian T).isHermitian

end GramHamiltonianBasic

/-- Left-singular duality: `gramHamiltonian Tᴴ = T * Tᴴ` (`main.tex:544`). -/
theorem gramHamiltonian_conjTranspose {ι κ : Type*} [Fintype κ] (T : Matrix ι κ ℂ) :
    gramHamiltonian Tᴴ = T * Tᴴ := by
  rw [gramHamiltonian, conjTranspose_conjTranspose]

section GramHamiltonian

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Rayleigh quotient identity: `‖T v‖² = Re ⟨v, (T† T) v⟩`. -/
theorem norm_toEuclideanLin_sq_eq_re_dotProduct_gram (T : Matrix ι κ ℂ)
    (v : EuclideanSpace ℂ κ) :
    ‖T.toEuclideanLin v‖ ^ 2 = (star v.ofLp ⬝ᵥ (gramHamiltonian T *ᵥ v.ofLp)).re := by
  rw [EuclideanSpace.norm_sq_eq]
  have hmul : star v.ofLp ⬝ᵥ (gramHamiltonian T *ᵥ v.ofLp) =
      star (T *ᵥ v.ofLp) ⬝ᵥ (T *ᵥ v.ofLp) := by
    rw [gramHamiltonian, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
  rw [hmul, sv_star_dotProduct_self_re]
  rfl

/-- Every eigenvalue of `gramHamiltonian T = T† T` is nonnegative. -/
theorem eigenvalues_gramHamiltonian_nonneg (T : Matrix ι κ ℂ) (i : κ) :
    0 ≤ (isHermitian_gramHamiltonian T).eigenvalues i :=
  (posSemidef_gramHamiltonian T).eigenvalues_nonneg i

/-- On an eigenstate `|v_i⟩` of `T† T`, `‖T |v_i⟩‖ = √(λ_i(T† T))`. -/
theorem norm_toEuclideanLin_eigenvectorBasis_gram (T : Matrix ι κ ℂ) (i : κ) :
    ‖T.toEuclideanLin ((isHermitian_gramHamiltonian T).eigenvectorBasis i)‖ =
      Real.sqrt ((isHermitian_gramHamiltonian T).eigenvalues i) := by
  set hG := isHermitian_gramHamiltonian T
  have hsq : ‖T.toEuclideanLin (hG.eigenvectorBasis i)‖ ^ 2 = hG.eigenvalues i := by
    rw [norm_toEuclideanLin_sq_eq_re_dotProduct_gram, hG.mulVec_eigenvectorBasis i]
    have hmul : star (hG.eigenvectorBasis i).ofLp ⬝ᵥ
        ((hG.eigenvalues i : ℝ) • (hG.eigenvectorBasis i).ofLp) =
        (hG.eigenvalues i : ℂ) *
          (star (hG.eigenvectorBasis i).ofLp ⬝ᵥ (hG.eigenvectorBasis i).ofLp) := by
      simp [Complex.real_smul]
    have hn : star (hG.eigenvectorBasis i).ofLp ⬝ᵥ (hG.eigenvectorBasis i).ofLp = 1 := by
      have hre : (star (hG.eigenvectorBasis i).ofLp ⬝ᵥ (hG.eigenvectorBasis i).ofLp).re = 1 := by
        rw [sv_star_dotProduct_self_re, ← EuclideanSpace.norm_sq_eq,
          hG.eigenvectorBasis.orthonormal.1 i, one_pow]
      have him : (star (hG.eigenvectorBasis i).ofLp ⬝ᵥ (hG.eigenvectorBasis i).ofLp).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]
      exact Complex.ext hre him
    rw [hmul, hn, mul_one, Complex.ofReal_re]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Variational ground singular vector theorem** (`main.tex:543–546`):
if `i₀` attains the minimum eigenvalue of `T† T`, then the ground state `|v_{i₀}⟩` of `T† T`
minimizes `‖T v‖` over all unit vectors `v : EuclideanSpace ℂ κ`. -/
theorem norm_toEuclideanLin_ge_of_ground_gramHamiltonian (T : Matrix ι κ ℂ) {i₀ : κ}
    (hmin : ∀ i : κ, (isHermitian_gramHamiltonian T).eigenvalues i₀ ≤
      (isHermitian_gramHamiltonian T).eigenvalues i)
    {v : EuclideanSpace ℂ κ} (hv : ‖v‖ = 1) :
    ‖T.toEuclideanLin ((isHermitian_gramHamiltonian T).eigenvectorBasis i₀)‖ ≤
      ‖T.toEuclideanLin v‖ := by
  set hG := isHermitian_gramHamiltonian T
  have hsq_le : ‖T.toEuclideanLin (hG.eigenvectorBasis i₀)‖ ^ 2 ≤ ‖T.toEuclideanLin v‖ ^ 2 := by
    rw [norm_toEuclideanLin_eigenvectorBasis_gram,
      Real.sq_sqrt (eigenvalues_gramHamiltonian_nonneg T i₀),
      norm_toEuclideanLin_sq_eq_re_dotProduct_gram]
    have hexpand : star v.ofLp ⬝ᵥ (gramHamiltonian T *ᵥ v.ofLp) =
        ∑ i : κ, (hG.eigenvalues i : ℂ) *
          (star (star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp) *
            (star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp)) := by
      conv_lhs => arg 2; arg 1; rw [eq_sum_eigenvalues_smul_eigenProj hG]
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul (v := star v.ofLp), smul_eq_mul]
      congr 1
      have hPv : eigenProj hG i *ᵥ v.ofLp =
          (star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp) • (hG.eigenvectorBasis i).ofLp := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
          eigenProj_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hG.eigenvectorUnitary_apply a i, hG.eigenvectorUnitary_apply x i]
        ring
      rw [hPv, dotProduct_smul (v := star v.ofLp), smul_eq_mul, mul_comm]
      congr 1
      simp [dotProduct, mul_comm]
    have hre_eq : (star v.ofLp ⬝ᵥ (gramHamiltonian T *ᵥ v.ofLp)).re =
        ∑ i : κ, hG.eigenvalues i * ‖star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp‖ ^ 2 := by
      rw [hexpand, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hsum_norm : ∑ i : κ, ‖star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp‖ ^ 2 = 1 := by
      have h1 : star v.ofLp ⬝ᵥ ((∑ i : κ, eigenProj hG i) *ᵥ v.ofLp) =
          star v.ofLp ⬝ᵥ v.ofLp := by
        rw [sum_eigenProj hG, Matrix.one_mulVec]
      have h2 : (star v.ofLp ⬝ᵥ ((∑ i : κ, eigenProj hG i) *ᵥ v.ofLp)).re =
          ∑ i : κ, ‖star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp‖ ^ 2 := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hPv : eigenProj hG i *ᵥ v.ofLp =
            (star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp) • (hG.eigenvectorBasis i).ofLp := by
          ext a
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
            eigenProj_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hG.eigenvectorUnitary_apply a i, hG.eigenvectorUnitary_apply x i]
          ring
        rw [hPv, dotProduct_smul, smul_eq_mul, mul_comm]
        have hconj : star v.ofLp ⬝ᵥ (hG.eigenvectorBasis i).ofLp =
            star (star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp) := by
          simp [dotProduct, mul_comm]
        rw [hconj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [← h2, h1, sv_star_dotProduct_self_re, ← EuclideanSpace.norm_sq_eq, hv, one_pow]
    rw [hre_eq]
    calc hG.eigenvalues i₀
        = hG.eigenvalues i₀ * 1 := (mul_one _).symm
      _ = hG.eigenvalues i₀ * ∑ i : κ, ‖star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp‖ ^ 2 := by
            rw [hsum_norm]
      _ = ∑ i : κ, hG.eigenvalues i₀ * ‖star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp‖ ^ 2 :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ i : κ, hG.eigenvalues i * ‖star (hG.eigenvectorBasis i).ofLp ⬝ᵥ v.ofLp‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  nlinarith [norm_nonneg (T.toEuclideanLin (hG.eigenvectorBasis i₀)),
    norm_nonneg (T.toEuclideanLin v)]

/-- **Bridge to `PaperLib`'s `Matrix.OrderedSVD.singVal`** (`main.tex:543–546`):
for `T : Matrix (Fin m) (Fin n) ℂ` with `0 < n` and `n ≤ m`, the smallest ordered singular value
`singVal T ⟨n - 1, _⟩` equals `√(λ_{i₀}(T† T))` where `i₀` minimizes the eigenvalues of `T† T`. -/
theorem smallest_singVal_eq_sqrt_min_eigenvalue {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (T : Matrix (Fin m) (Fin n) ℂ) {i₀ : Fin n}
    (hmin : ∀ i : Fin n, (isHermitian_gramHamiltonian T).eigenvalues i₀ ≤
      (isHermitian_gramHamiltonian T).eigenvalues i) :
    Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩ =
      Real.sqrt ((isHermitian_gramHamiltonian T).eigenvalues i₀) := by
  set hG := isHermitian_gramHamiltonian T
  obtain ⟨U, V, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization T
  -- Express `‖T v‖` via SVD `T = U * rectDiag m n (singVal T) * Vᴴ`.
  have hnorm_svd : ∀ v : EuclideanSpace ℂ (Fin n),
      ‖T.toEuclideanLin v‖ ^ 2 =
        ∑ k : Fin n, (Matrix.OrderedSVD.singVal T ⟨k.1, by omega⟩) ^ 2 *
          ‖((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v.ofLp) k‖ ^ 2 := by
    intro v
    have hU' : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp U.2
    let w : Fin n → ℂ := (V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v.ofLp
    let D : Matrix (Fin m) (Fin n) ℂ :=
      Matrix.OrderedSVD.rectDiag m n fun k ↦ (Matrix.OrderedSVD.singVal T k : ℂ)
    have hTv : T *ᵥ v.ofLp = (U : Matrix (Fin m) (Fin m) ℂ) *ᵥ (D *ᵥ w) := by
      rw [hSVD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    have hsq : ‖T.toEuclideanLin v‖ ^ 2 = (star (D *ᵥ w) ⬝ᵥ (D *ᵥ w)).re := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : star (T *ᵥ v.ofLp) ⬝ᵥ (T *ᵥ v.ofLp) = star (D *ᵥ w) ⬝ᵥ (D *ᵥ w) := by
        rw [hTv]
        calc star ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ (D *ᵥ w)) ⬝ᵥ
                ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ (D *ᵥ w))
            = (star (D *ᵥ w) ᵥ* (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⬝ᵥ
                ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ (D *ᵥ w)) := by
                  rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star (D *ᵥ w) ⬝ᵥ (((U : Matrix (Fin m) (Fin m) ℂ)ᴴ *
                (U : Matrix (Fin m) (Fin m) ℂ)) *ᵥ (D *ᵥ w)) := by
                  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec (D *ᵥ w)]
          _ = star (D *ᵥ w) ⬝ᵥ (D *ᵥ w) := by rw [hU', Matrix.one_mulVec]
      simpa [sv_star_dotProduct_self_re] using congr_arg Complex.re h1
    rw [hsq, sv_star_dotProduct_self_re]
    have hDw : ∀ a : Fin m, (D *ᵥ w) a =
        if h : a.1 < n then (Matrix.OrderedSVD.singVal T ⟨a.1, by omega⟩ : ℂ) * w ⟨a.1, h⟩
        else 0 := by
      intro a
      simp only [Matrix.mulVec, dotProduct, D, Matrix.OrderedSVD.rectDiag_apply]
      by_cases ha : a.1 < n
      · simp only [ha, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨a.1, ha⟩ : Fin n)]
        · simp
        · intro b _ hba
          have hne : a.1 ≠ b.1 := fun heq ↦ hba (Fin.ext heq.symm)
          simp [hne]
        · simp
      · simp only [ha, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : a.1 ≠ b.1 := by omega
        simp [hne]
    simp_rw [hDw]
    have hsum_m : ∑ a : Fin m,
        ‖if h : a.1 < n then (Matrix.OrderedSVD.singVal T ⟨a.1, by omega⟩ : ℂ) * w ⟨a.1, h⟩
          else 0‖ ^ 2 =
        ∑ k : Fin n, (Matrix.OrderedSVD.singVal T ⟨k.1, by omega⟩) ^ 2 * ‖w k‖ ^ 2 := by
      have hcast : ∀ a : Fin m,
          ‖if h : a.1 < n then (Matrix.OrderedSVD.singVal T ⟨a.1, by omega⟩ : ℂ) * w ⟨a.1, h⟩
            else 0‖ ^ 2 =
          if h : a.1 < n then
            (Matrix.OrderedSVD.singVal T ⟨a.1, by omega⟩) ^ 2 * ‖w ⟨a.1, h⟩‖ ^ 2
          else 0 := by
        intro a
        split_ifs with h
        · rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Matrix.OrderedSVD.singVal_nonneg T _), mul_pow]
        · simp
      simp_rw [hcast]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin m ↦ a.1 < n)]
      have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ ¬a.1 < n),
          (if h : a.1 < n then
            (Matrix.OrderedSVD.singVal T ⟨a.1, by omega⟩) ^ 2 * ‖w ⟨a.1, h⟩‖ ^ 2
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        simp [(Finset.mem_filter.mp ha).2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun a ha ↦ (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
        (fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2])
    exact hsum_m
  -- Upper bound: take unit vector `v_last := V *ᵥ e_{n-1}` where `‖T v_last‖ = singVal T (n-1)`.
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let eLast : Fin n → ℂ := Pi.single lastIdx 1
  let vLast : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ eLast)
  have hV' : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp V.2
  have hvLast_norm : ‖vLast‖ = 1 := by
    have hsq : ‖vLast‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : star ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ eLast) ⬝ᵥ
          ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ eLast) = star eLast ⬝ᵥ eLast := by
        calc star ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ eLast) ⬝ᵥ
                ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ eLast)
            = (star eLast ᵥ* (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) ⬝ᵥ
                ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ eLast) := by
                  rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star eLast ⬝ᵥ (((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *
                (V : Matrix (Fin n) (Fin n) ℂ)) *ᵥ eLast) := by
                  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = star eLast ⬝ᵥ eLast := by rw [hV', Matrix.one_mulVec]
      have hre := congr_arg Complex.re h1
      rw [sv_star_dotProduct_self_re, sv_star_dotProduct_self_re] at hre
      have he : ∑ a : Fin n, ‖eLast a‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single lastIdx]
        · simp [eLast]
        · intro b _ hb; simp [eLast, Pi.single_eq_of_ne hb]
        · simp
      simpa [vLast] using hre.trans he
    nlinarith [norm_nonneg vLast]
  have hTvLast : ‖T.toEuclideanLin vLast‖ = Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩ := by
    have hsq := hnorm_svd vLast
    have hVw : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ vLast.ofLp = eLast := by
      change (V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ ((V : Matrix (Fin n) (Fin n) ℂ) *ᵥ eLast) = eLast
      rw [Matrix.mulVec_mulVec, hV', Matrix.one_mulVec]
    rw [hVw, Finset.sum_eq_single lastIdx] at hsq
    · simp only [eLast, Pi.single_eq_same, norm_one, one_pow, mul_one] at hsq
      have hnonneg := Matrix.OrderedSVD.singVal_nonneg T (⟨n - 1, by omega⟩ : Fin (min m n))
      nlinarith [norm_nonneg (T.toEuclideanLin vLast)]
    · intro b _ hb; simp [eLast, Pi.single_eq_of_ne hb]
    · simp
  have hle1 : Real.sqrt (hG.eigenvalues i₀) ≤ Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩ := by
    rw [← norm_toEuclideanLin_eigenvectorBasis_gram T i₀, ← hTvLast]
    exact norm_toEuclideanLin_ge_of_ground_gramHamiltonian T hmin hvLast_norm
  -- Lower bound: `‖T v_{i₀}‖² = ∑ σ_k² |w_k|² ≥ σ_{n-1}² ∑ |w_k|² = σ_{n-1}²`.
  have hle2 : Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩ ≤ Real.sqrt (hG.eigenvalues i₀) := by
    have hsq := hnorm_svd (hG.eigenvectorBasis i₀)
    have hVV : (V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp V.2
    have hwnorm : ∑ k : Fin n,
        ‖((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) k‖ ^ 2 = 1 := by
      have h1 : star ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) ⬝ᵥ
          ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) =
          star (hG.eigenvectorBasis i₀).ofLp ⬝ᵥ (hG.eigenvectorBasis i₀).ofLp := by
        have hVstar : star ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) =
            star (hG.eigenvectorBasis i₀).ofLp ᵥ* (V : Matrix (Fin n) (Fin n) ℂ) := by
          have h := Matrix.vecMul_conjTranspose (V : Matrix (Fin n) (Fin n) ℂ)ᴴ
            (star (hG.eigenvectorBasis i₀).ofLp)
          rw [conjTranspose_conjTranspose, star_star] at h
          exact h.symm
        calc star ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) ⬝ᵥ
                ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp)
            = (star (hG.eigenvectorBasis i₀).ofLp ᵥ* (V : Matrix (Fin n) (Fin n) ℂ)) ⬝ᵥ
                ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) := by
                  rw [hVstar]
          _ = star (hG.eigenvectorBasis i₀).ofLp ⬝ᵥ (((V : Matrix (Fin n) (Fin n) ℂ) *
                (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) *ᵥ (hG.eigenvectorBasis i₀).ofLp) := by
                  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = star (hG.eigenvectorBasis i₀).ofLp ⬝ᵥ (hG.eigenvectorBasis i₀).ofLp := by
                  rw [hVV, Matrix.one_mulVec]
      have hre := congr_arg Complex.re h1
      rw [sv_star_dotProduct_self_re, sv_star_dotProduct_self_re, ← EuclideanSpace.norm_sq_eq,
        hG.eigenvectorBasis.orthonormal.1 i₀, one_pow] at hre
      exact hre
    have hmin_sq : (Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩) ^ 2 ≤
        ‖T.toEuclideanLin (hG.eigenvectorBasis i₀)‖ ^ 2 := by
      rw [hsq]
      calc (Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩) ^ 2
          = (Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩) ^ 2 * 1 := (mul_one _).symm
        _ = (Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩) ^ 2 *
              ∑ k : Fin n,
                ‖((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) k‖ ^ 2 := by
              rw [hwnorm]
        _ = ∑ k : Fin n, (Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩) ^ 2 *
              ‖((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) k‖ ^ 2 :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ k : Fin n, (Matrix.OrderedSVD.singVal T ⟨k.1, by omega⟩) ^ 2 *
              ‖((V : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ (hG.eigenvectorBasis i₀).ofLp) k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hle_sv : Matrix.OrderedSVD.singVal T ⟨n - 1, by omega⟩ ≤
                  Matrix.OrderedSVD.singVal T ⟨k.1, by omega⟩ :=
                Matrix.OrderedSVD.singVal_antitone T (show (⟨k.1, by omega⟩ : Fin (min m n)) ≤
                  ⟨n - 1, by omega⟩ by change k.1 ≤ n - 1; omega)
              have hnn := Matrix.OrderedSVD.singVal_nonneg T (⟨n - 1, by omega⟩ : Fin (min m n))
              nlinarith
    rw [norm_toEuclideanLin_eigenvectorBasis_gram] at hmin_sq
    have hnn := Matrix.OrderedSVD.singVal_nonneg T (⟨n - 1, by omega⟩ : Fin (min m n))
    nlinarith [Real.sqrt_nonneg (hG.eigenvalues i₀)]
  exact le_antisymm hle2 hle1

/-- **Ground singular vector jump operator** (`eqn:jump_groundsingular`, `main.tex:548`):
`K = ∫ f(s) e^{i T† T s} A e^{-i T† T s} ds`. -/
def groundSingularJump (T : Matrix ι κ ℂ) (f : ℝ → ℂ) (A : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  timeJumpOperator (gramHamiltonian T) f A

/-- **Ground singular vector stationarity** (`eqn:jump_groundsingular`, `main.tex:546–549`):
if `i₀` attains the minimum eigenvalue of `T† T` and the filter `f` has Fourier transform
vanishing on `[0, ∞)`, then the ground right singular vector `|v_{i₀}⟩⟨v_{i₀}|` is a stationary
fixed point of the Lindblad dynamics generated by `H = T† T` and `groundSingularJump T f A`. -/
theorem groundSingularVector_fixed_point (T : Matrix ι κ ℂ) {f : ℝ → ℂ} (hf : Integrable f)
    (hfhat : ∀ ω : ℝ, 0 ≤ ω →
      ∫ s : ℝ, f s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) = 0)
    (A : Matrix κ κ ℂ) {i₀ : κ}
    (hmin : ∀ i : κ, (isHermitian_gramHamiltonian T).eigenvalues i₀ ≤
      (isHermitian_gramHamiltonian T).eigenvalues i) :
    lindbladian (gramHamiltonian T) {()} (fun _ : Unit ↦ groundSingularJump T f A)
      (eigenProj (isHermitian_gramHamiltonian T) i₀) = 0 ∧
    ∀ t : ℝ, lindbladFlow (gramHamiltonian T) {()} (fun _ : Unit ↦ groundSingularJump T f A) t
      (eigenProj (isHermitian_gramHamiltonian T) i₀) =
        eigenProj (isHermitian_gramHamiltonian T) i₀ := by
  have hK : groundSingularJump T f A =
      freqJumpOperator (isHermitian_gramHamiltonian T)
        (fun ω ↦ ∫ s : ℝ, f s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) A :=
    timeJumpOperator_eq_freqJumpOperator (isHermitian_gramHamiltonian T) hf A
  have hL0 : lindbladian (gramHamiltonian T) {()} (fun _ : Unit ↦ groundSingularJump T f A)
      (eigenProj (isHermitian_gramHamiltonian T) i₀) = 0 := by
    rw [hK]
    exact lindbladian_groundState_eq_zero (isHermitian_gramHamiltonian T) hfhat A hmin
  exact ⟨hL0, fun t ↦ lindbladFlow_eq_self_of_lindbladian_eq_zero _ {()} _ hL0 t⟩

end GramHamiltonian

/-! ### Block encoding, `α ≥ ‖T‖`, even SVT Eq. `(31)`, and non-normal eigenpairs (§3.5) -/

section BlockEncoding

variable {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]

/-- **Isometric unitary block encoding** (`main.tex:550`): a unitary `U` on a dilated space `γ`
together with isometries `P : γ × ι` (`P† P = I`) and `Q : γ × κ` (`Q† Q = I`) is an
`α`-block encoding of `T` (`α > 0`) if `P† U Q = α⁻¹ T`. -/
@[expose] def IsBlockEncoding (T : Matrix ι κ ℂ) (α : ℝ) (U : Matrix γ γ ℂ)
    (P : Matrix γ ι ℂ) (Q : Matrix γ κ ℂ) : Prop :=
  0 < α ∧ U ∈ Matrix.unitaryGroup γ ℂ ∧ Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧
    Pᴴ * U * Q = ((α : ℂ)⁻¹) • T

/-- **Necessary block-encoding normalization bound `α ≥ ‖T‖`** (`main.tex:550`):
if `T / α` is embedded via isometries inside a unitary `U`, then
`‖T.toEuclideanLin‖ ≤ α`. -/
theorem opNorm_le_of_isBlockEncoding {T : Matrix ι κ ℂ} {α : ℝ} {U : Matrix γ γ ℂ}
    {P : Matrix γ ι ℂ} {Q : Matrix γ κ ℂ} (hbe : IsBlockEncoding T α U P Q) :
    ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ α := by
  rcases hbe with ⟨hα, hU, hP, hQ, hsub⟩
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  refine ContinuousLinearMap.opNorm_le_bound _ hα.le fun x ↦ ?_
  change ‖T.toEuclideanLin x‖ ≤ α * ‖x‖
  have hP_proj : (P * Pᴴ) * (P * Pᴴ) = P * Pᴴ := by
    calc (P * Pᴴ) * (P * Pᴴ) = P * (Pᴴ * P) * Pᴴ := by simp only [Matrix.mul_assoc]
      _ = P * Pᴴ := by rw [hP, Matrix.mul_one]
  have hP_le : ∀ y : γ → ℂ, (star (Pᴴ *ᵥ y) ⬝ᵥ (Pᴴ *ᵥ y)).re ≤ (star y ⬝ᵥ y).re := by
    intro y
    let z : γ → ℂ := (1 - P * Pᴴ) *ᵥ y
    have hdecomp : star y ⬝ᵥ y = star (Pᴴ *ᵥ y) ⬝ᵥ (Pᴴ *ᵥ y) + star z ⬝ᵥ z := by
      have h1 : star (Pᴴ *ᵥ y) ⬝ᵥ (Pᴴ *ᵥ y) = star y ⬝ᵥ ((P * Pᴴ) *ᵥ y) := by
        have hPstar : star (Pᴴ *ᵥ y) = star y ᵥ* P := by
          have h := Matrix.vecMul_conjTranspose Pᴴ (star y)
          rw [conjTranspose_conjTranspose, star_star] at h
          exact h.symm
        rw [hPstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have h2 : star z ⬝ᵥ z = star y ⬝ᵥ ((1 - P * Pᴴ) *ᵥ y) := by
        have hself : (1 - P * Pᴴ)ᴴ = 1 - P * Pᴴ := by
          rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
        have hidem : (1 - P * Pᴴ) * (1 - P * Pᴴ) = 1 - P * Pᴴ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_proj,
            sub_self, sub_zero]
        calc star z ⬝ᵥ z
            = (star y ᵥ* (1 - P * Pᴴ)ᴴ) ⬝ᵥ ((1 - P * Pᴴ) *ᵥ y) := by
                rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star y ⬝ᵥ (((1 - P * Pᴴ) * (1 - P * Pᴴ)) *ᵥ y) := by
                rw [hself, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = star y ⬝ᵥ ((1 - P * Pᴴ) *ᵥ y) := by rw [hidem]
      rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    have hre := congr_arg Complex.re hdecomp
    rw [Complex.add_re] at hre
    have hz_nonneg : 0 ≤ (star z ⬝ᵥ z).re := by
      rw [sv_star_dotProduct_self_re]
      exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    linarith
  have hscaled : ‖((α : ℂ)⁻¹ • T).toEuclideanLin x‖ ≤ ‖x‖ := by
    have hsq : ‖((α : ℂ)⁻¹ • T).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hvec : ((α : ℂ)⁻¹ • T) *ᵥ x.ofLp = Pᴴ *ᵥ (U *ᵥ (Q *ᵥ x.ofLp)) := by
        rw [← hsub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hLHS : ∑ i : ι, ‖(((α : ℂ)⁻¹ • T).toEuclideanLin x).ofLp i‖ ^ 2 =
          (star (Pᴴ *ᵥ (U *ᵥ (Q *ᵥ x.ofLp))) ⬝ᵥ (Pᴴ *ᵥ (U *ᵥ (Q *ᵥ x.ofLp)))).re := by
        rw [sv_star_dotProduct_self_re, ← hvec]
        rfl
      have hU_eq : star (U *ᵥ (Q *ᵥ x.ofLp)) ⬝ᵥ (U *ᵥ (Q *ᵥ x.ofLp)) =
          star (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) := by
        calc star (U *ᵥ (Q *ᵥ x.ofLp)) ⬝ᵥ (U *ᵥ (Q *ᵥ x.ofLp))
            = (star (Q *ᵥ x.ofLp) ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ (Q *ᵥ x.ofLp)) := by
                rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star (Q *ᵥ x.ofLp) ⬝ᵥ ((Uᴴ * U) *ᵥ (Q *ᵥ x.ofLp)) := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = star (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) := by rw [hU', Matrix.one_mulVec]
      have hQ_eq : star (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
        calc star (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp)
            = (star x.ofLp ᵥ* Qᴴ) ⬝ᵥ (Q *ᵥ x.ofLp) := by
                rw [Matrix.vecMul_conjTranspose, star_star]
          _ = star x.ofLp ⬝ᵥ ((Qᴴ * Q) *ᵥ x.ofLp) := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = star x.ofLp ⬝ᵥ x.ofLp := by rw [hQ, Matrix.one_mulVec]
      rw [hLHS]
      calc (star (Pᴴ *ᵥ (U *ᵥ (Q *ᵥ x.ofLp))) ⬝ᵥ (Pᴴ *ᵥ (U *ᵥ (Q *ᵥ x.ofLp)))).re
          ≤ (star (U *ᵥ (Q *ᵥ x.ofLp)) ⬝ᵥ (U *ᵥ (Q *ᵥ x.ofLp))).re := hP_le _
        _ = (star x.ofLp ⬝ᵥ x.ofLp).re := by rw [hU_eq, hQ_eq]
        _ = ∑ a : κ, ‖x.ofLp a‖ ^ 2 := sv_star_dotProduct_self_re _
    nlinarith [norm_nonneg (((α : ℂ)⁻¹ • T).toEuclideanLin x), norm_nonneg x]
  have hnorm_smul : ‖((α : ℂ)⁻¹ • T).toEuclideanLin x‖ = α⁻¹ * ‖T.toEuclideanLin x‖ := by
    rw [map_smul, LinearMap.smul_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hα.le]
  rw [hnorm_smul] at hscaled
  calc ‖T.toEuclideanLin x‖ = α * (α⁻¹ * ‖T.toEuclideanLin x‖) := by field_simp [hα.ne']
    _ ≤ α * ‖x‖ := mul_le_mul_of_nonneg_left hscaled hα.le

/-- Block-encoding bound in terms of `PaperLib`'s `Matrix.OrderedSVD.spectralOpNorm`
(`main.tex:550`). -/
theorem spectralOpNorm_le_of_isBlockEncoding {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℂ} {α : ℝ}
    {U : Matrix γ γ ℂ} {P : Matrix γ (Fin m) ℂ} {Q : Matrix γ (Fin n) ℂ}
    (hbe : IsBlockEncoding T α U P Q) :
    Matrix.OrderedSVD.spectralOpNorm T ≤ α := by
  rw [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
  exact opNorm_le_of_isBlockEncoding hbe

end BlockEncoding

section EvenSVT

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Even singular value transformation** `g^{(SV)}(T)` (`main.tex:554–556`):
applies `g : ℝ → ℂ` to the right singular values `σ_i = √(λ_i(T† T))` in the right singular
vector eigenbasis `|v_i⟩⟨v_i|` of `T† T`. -/
def evenSVT (T : Matrix ι κ ℂ) (g : ℝ → ℂ) : Matrix κ κ ℂ :=
  ∑ i : κ,
    g (Real.sqrt ((isHermitian_gramHamiltonian T).eigenvalues i)) •
      eigenProj (isHermitian_gramHamiltonian T) i

/-- **QSVT Hamiltonian simulation identity, Equation `(31)`** (`main.tex:553–556`):
for any nonzero normalization `α : ℝ` and time `s : ℝ`,
`e^{i T† T s} = e^{i (T†/α)(T/α) α² s} = g^{(SV)}(T/α)` where
`g(x) = cos(x² α² s) + i sin(x² α² s)`. -/
theorem exp_gramHamiltonian_eq_evenSVT (T : Matrix ι κ ℂ) {α : ℝ} (hα : α ≠ 0) (s : ℝ) :
    NormedSpace.exp ((Complex.I * (s : ℂ)) • (Tᴴ * T)) =
      NormedSpace.exp
        ((Complex.I * ((α ^ 2 * s : ℝ) : ℂ)) • (((α : ℂ)⁻¹ • T)ᴴ * ((α : ℂ)⁻¹ • T))) ∧
    NormedSpace.exp
        ((Complex.I * ((α ^ 2 * s : ℝ) : ℂ)) • (((α : ℂ)⁻¹ • T)ᴴ * ((α : ℂ)⁻¹ • T))) =
      evenSVT ((α : ℂ)⁻¹ • T)
        (fun x ↦ Complex.cos (((x ^ 2 * α ^ 2 * s : ℝ) : ℂ)) +
          Complex.I * Complex.sin (((x ^ 2 * α ^ 2 * s : ℝ) : ℂ))) := by
  have h1 : (Complex.I * ((α ^ 2 * s : ℝ) : ℂ)) • (((α : ℂ)⁻¹ • T)ᴴ * ((α : ℂ)⁻¹ • T)) =
      (Complex.I * (s : ℂ)) • (Tᴴ * T) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp [hαc]
  refine ⟨by rw [h1], ?_⟩
  let T' : Matrix ι κ ℂ := (α : ℂ)⁻¹ • T
  change NormedSpace.exp ((Complex.I * ((α ^ 2 * s : ℝ) : ℂ)) • gramHamiltonian T') = _
  rw [exp_smul_eq_sum_eigenProj (isHermitian_gramHamiltonian T'), evenSVT]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hsq : Real.sqrt ((isHermitian_gramHamiltonian T').eigenvalues i) ^ 2 =
      (isHermitian_gramHamiltonian T').eigenvalues i :=
    Real.sq_sqrt (eigenvalues_gramHamiltonian_nonneg T' i)
  have harg : Complex.I * ((α ^ 2 * s : ℝ) : ℂ) *
      ((isHermitian_gramHamiltonian T').eigenvalues i : ℂ) =
      (((Real.sqrt ((isHermitian_gramHamiltonian T').eigenvalues i) ^ 2 * α ^ 2 * s : ℝ) : ℂ)) *
        Complex.I := by
    rw [hsq]
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  ring

end EvenSVT

/-! ### General (non-normal) matrix eigenvector preparation (`main.tex:558`) -/

section GeneralEigenpairs

variable {ι : Type*} [DecidableEq ι]

/-- Shifted matrix `Ξ = A - λ I` used to reduce a general eigenpair `A |v⟩ = λ |v⟩` to a
ground singular vector problem (`main.tex:558`). -/
def shiftedMatrix (A : Matrix ι ι ℂ) (lam : ℂ) : Matrix ι ι ℂ :=
  A - lam • 1

/-- Difference formula for `shiftedMatrix`. -/
theorem shiftedMatrix_eq_sub (A : Matrix ι ι ℂ) (lam : ℂ) :
    shiftedMatrix A lam = A - lam • 1 := by rfl

variable [Fintype ι]

/-- **Eigenpair reduction to Gram ground state** (`main.tex:558`):
`A v = λ v` if and only if `(A - λ I)† (A - λ I) v = 0`. -/
theorem eigenpair_iff_gramHamiltonian_mulVec_eq_zero (A : Matrix ι ι ℂ) (lam : ℂ) (v : ι → ℂ) :
    A *ᵥ v = lam • v ↔ gramHamiltonian (shiftedMatrix A lam) *ᵥ v = 0 := by
  refine ⟨fun heig ↦ ?_, fun hgram ↦ ?_⟩
  · have hΞ : shiftedMatrix A lam *ᵥ v = 0 := by
      rw [shiftedMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
    rw [gramHamiltonian, ← Matrix.mulVec_mulVec, hΞ, Matrix.mulVec_zero]
  · have hq : star (shiftedMatrix A lam *ᵥ v) ⬝ᵥ (shiftedMatrix A lam *ᵥ v) = 0 := by
      calc star (shiftedMatrix A lam *ᵥ v) ⬝ᵥ (shiftedMatrix A lam *ᵥ v)
          = (star v ᵥ* (shiftedMatrix A lam)ᴴ) ⬝ᵥ (shiftedMatrix A lam *ᵥ v) := by
              rw [Matrix.vecMul_conjTranspose, star_star]
        _ = star v ⬝ᵥ (gramHamiltonian (shiftedMatrix A lam) *ᵥ v) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, gramHamiltonian]
        _ = 0 := by rw [hgram, dotProduct_zero]
    have hΞ : shiftedMatrix A lam *ᵥ v = 0 := sv_eq_zero_of_star_dotProduct_self_eq_zero hq
    rw [shiftedMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hΞ
    exact hΞ

/-- **Dissipative stationarity of any general (possibly non-normal) matrix eigenvector**
(`main.tex:558`): for any `A : Matrix ι ι ℂ`, any complex eigenvalue `lam : ℂ`, and any unit
eigenvector `v` with `A v = lam • v`, setting `Ξ = A - lam • I` and `H = Ξ† Ξ`, the pure state
`|v⟩⟨v|` is a stationary fixed point of the ground-singular-vector Lindblad dynamics for every
integrable filter `f` whose Fourier transform vanishes on `[0, ∞)`. -/
theorem eigenpair_fixed_point_of_groundSingularJump (A : Matrix ι ι ℂ) (lam : ℂ)
    {v : EuclideanSpace ℂ ι} (heig : A *ᵥ v.ofLp = lam • v.ofLp)
    {f : ℝ → ℂ} (hf : Integrable f)
    (hfhat : ∀ ω : ℝ, 0 ≤ ω →
      ∫ s : ℝ, f s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) = 0)
    (B : Matrix ι ι ℂ) :
    let Ξ := shiftedMatrix A lam
    let H := gramHamiltonian Ξ
    let K := groundSingularJump Ξ f B
    K *ᵥ v.ofLp = 0 ∧
    lindbladian H {()} (fun _ : Unit ↦ K) (Cslib.Quantum.pureState v) = 0 ∧
    ∀ t : ℝ, lindbladFlow H {()} (fun _ : Unit ↦ K) t (Cslib.Quantum.pureState v) =
      Cslib.Quantum.pureState v := by
  intro Ξ H K
  have hHv : H *ᵥ v.ofLp = 0 :=
    (eigenpair_iff_gramHamiltonian_mulVec_eq_zero A lam v.ofLp).mp heig
  have hH : H.IsHermitian := isHermitian_gramHamiltonian Ξ
  have hKv : K *ᵥ v.ofLp = 0 := by
    have hK_eq : K = freqJumpOperator hH
        (fun ω ↦ ∫ s : ℝ, f s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) B :=
      timeJumpOperator_eq_freqJumpOperator hH hf B
    rw [hK_eq, freqJumpOperator_eq_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : hH.eigenvalues j = 0
    · have hi_nn : 0 ≤ hH.eigenvalues i := eigenvalues_gramHamiltonian_nonneg Ξ i
      have hf0 : ∫ s : ℝ, f s *
          Complex.exp (Complex.I * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ) * (s : ℂ)) =
          0 := hfhat _ (by linarith)
      rw [hf0, zero_smul, Matrix.zero_mulVec]
    · have hPj : eigenProj hH j *ᵥ v.ofLp = 0 := by
        have hmul : ((hH.eigenvalues j : ℂ)) • (eigenProj hH j *ᵥ v.ofLp) = 0 := by
          calc ((hH.eigenvalues j : ℂ)) • (eigenProj hH j *ᵥ v.ofLp)
              = (((hH.eigenvalues j : ℂ)) • eigenProj hH j) *ᵥ v.ofLp :=
                  (Matrix.smul_mulVec _ _ _).symm
            _ = (H * eigenProj hH j) *ᵥ v.ofLp := by rw [mul_eigenProj hH j]
            _ = (eigenProj hH j * H) *ᵥ v.ofLp := by rw [(commute_self_eigenProj hH j).eq]
            _ = eigenProj hH j *ᵥ (H *ᵥ v.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [hHv, Matrix.mulVec_zero]
        have hne : (hH.eigenvalues j : ℂ) ≠ 0 := by exact_mod_cast hj
        exact (smul_eq_zero.mp hmul).resolve_left hne
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hPj, Matrix.mulVec_zero, smul_zero]
  have hcoh : coherentLindbladian H (Cslib.Quantum.pureState v) = 0 :=
    coherentLindbladian_pureState_eq_zero_of_eigenvector hH (E := 0) (by simpa using hHv)
  have hdiss : dissipator K (Cslib.Quantum.pureState v) = 0 :=
    dissipator_pureState_eq_zero_of_mulVec_eq_zero K hKv
  have hL0 : lindbladian H {()} (fun _ : Unit ↦ K) (Cslib.Quantum.pureState v) = 0 := by
    rw [lindbladian_apply, Finset.sum_singleton, hcoh, hdiss, add_zero]
  exact ⟨hKv, hL0, fun t ↦ lindbladFlow_eq_self_of_lindbladian_eq_zero H {()} _ hL0 t⟩

end GeneralEigenpairs

end Papers.arxiv_2505_21308
