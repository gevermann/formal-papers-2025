module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayan S Iyer, Shraddha Sharma,
   "Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds",
   arXiv:2510.07241 (v1), https://arxiv.org/abs/2510.07241v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07241.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Section 3.2 & Appendices A.2, B.3: Two-Qubit Weyl States, Exact Bell Spectrum, FEF, and Bounds

This module formalizes Section 3.2 (`sn-article.tex:422-501`), Appendix A.2
(`sn-article.tex:733-773`), and Appendix B.3 (`sn-article.tex:872-883`) of Narayan S Iyer and
Shraddha Sharma, *Quantum-Kaniadakis entropy as a measure of quantum correlations through
implicit bounds*, `arXiv:2510.07241v1` (`sn-article.tex`).

## Main definitions and results

1. **Two-qubit Weyl operator, Bell diagonalization, entropies, and variational FEF (`eqs. 30–32`)**:
   - `twoQubitWeyl`: the two-qubit Bell-diagonal (Weyl) operator
     $\frac{1}{4}\bigl(I_4 + \sum_{i=0}^2 t_i (\sigma_i \otimes \sigma_i)\bigr)$, connected to
     `blochFanoTwoQubit 0 0 (Matrix.diagonal t)`, reduced marginals $\frac{1}{2} I_2$, and
     explicit computational-basis matrix entries (correcting the bottom-left entry print typo in
     `sn-article.tex:742` from $(t_1 + t_2)/4$ to $(t_1 - t_2)/4$).
   - `weylBellEig` and `weylBellUnitary`: exact Bell-basis eigenvalues and unitary diagonalization
     yielding `isDensityMatrix_twoQubitWeyl_iff`, `kaniadakisEntropy_twoQubitWeyl`, and
     `condKaniadakisEntropy_twoQubitWeyl`.
   - `fullyEntangledFraction_twoQubitWeyl`,
     `fullyEntangledFraction_twoQubitWeyl_of_prod_nonpos`, and
     `fullyEntangledFraction_twoQubitWeyl_of_prod_nonneg`: unconditional variational FEF across
     all $t \in \mathbb{R}^3$.
2. **Genuine-carrier discrepancy proofs**:
   - `counterexample_twoQubitWeyl_unscaled_cqke`: at $t = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$
     and $\alpha = \frac{1}{2}$ (all display bases nonnegative), the true conditional Kaniadakis
     entropy is strictly positive whereas the unscaled display in `sn-article.tex:429, 751` is
     strictly negative.
   - `counterexample_twoQubitWeyl_positive_octant_fef`: at $t = (\frac{1}{3}, \frac{1}{3},
     \frac{1}{3})$, $FEF(\rho_2^{\mathrm{weyl}}) = \frac{1}{3} \neq \frac{1}{2} =
     \frac{1}{4}(1 + |t_1| + |t_2| + |t_3|)$.
   - `condKaniadakisEntropy_twoQubitWeyl_nonneg_of_nonneg`: every two-qubit Weyl density matrix
     in the nonnegative octant $t_i \ge 0$ has nonnegative $\alpha$-CQKE for all $\alpha \ge 0$.
3. **Repaired implicit FEF bound (Section 3.2, Theorem 3, eq. 33) and anisotropic witness**:
   - `theorem3_repaired_twoQubitWeyl_fef_bound` and
     `theorem3_repaired_twoQubitWeyl_fef_bound_iff`: exact implicit FEF inequality on the
     negative-correlation octant $t_i \le 0$.
   - `anisoWeylParam` and `exists_anisotropic_twoQubitWeyl_condKaniadakisEntropy_neg`: strictly
     anisotropic negative-correlation density matrix with strictly negative $\alpha$-CQKE.
4. **Exception Region 2 (`eqs. 34–36`) and repaired teleportation theorem (Theorem 4, eq. 37)**:
   - `weylExceptionRegion2Literal` and `weylExceptionRegion2Literal_eq_empty`.
   - `counterexample_twoQubitWeyl_theorem4_negative_octant`: strictly anisotropic negative-octant
     counterexample satisfying the implicit bound while remaining teleportation-useful.
   - `theorem4_repaired_twoQubitWeyl_isTeleportationUseful` and
     `theorem4_repaired_twoQubitWeyl_kernel_lt_half`: for arbitrary signs on $t \in \mathbb{R}^3$,
     every two-qubit Weyl density matrix with negative $\alpha$-CQKE ($\alpha > 0$) is useful for
     quantum teleportation.

All results in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07241

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Two-Qubit Weyl Operator, Matrix Entries, and Bell Unitary Diagonalization -/

/-- The two-qubit Weyl (Bell-diagonal) operator
$\rho_2^{\mathrm{weyl}}(t) = \frac{1}{4}\bigl(I_4 + \sum_{i=0}^2 t_i (\sigma_i \otimes
\sigma_i)\bigr)$ parameterized by $t \in \mathbb{R}^3$. -/
def twoQubitWeyl (t : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (4 : ℂ)⁻¹ • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
    ∑ i : Fin 3, (t i : ℂ) • (pauliBasis i ⊗ₖ pauliBasis i))

/-- Definitional expansion of `twoQubitWeyl`. -/
theorem twoQubitWeyl_def (t : Fin 3 → ℝ) :
    twoQubitWeyl t =
      (4 : ℂ)⁻¹ • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        ∑ i : Fin 3, (t i : ℂ) • (pauliBasis i ⊗ₖ pauliBasis i)) := by rfl

/-- Representation of `twoQubitWeyl t` as `blochFanoTwoQubit 0 0 (Matrix.diagonal t)` with zero
local Bloch vectors and diagonal correlation tensor. -/
theorem twoQubitWeyl_eq_blochFanoTwoQubit (t : Fin 3 → ℝ) :
    twoQubitWeyl t = blochFanoTwoQubit 0 0 (Matrix.diagonal t) := by
  rw [twoQubitWeyl_def, blochFanoTwoQubit_def]
  simp only [map_zero, Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
  · simp

/-- Alice's local Bloch vector vanishes on `twoQubitWeyl t`. -/
@[simp, grind =]
theorem blochVecA_twoQubitWeyl (t : Fin 3 → ℝ) : blochVecA (twoQubitWeyl t) = 0 := by
  rw [twoQubitWeyl_eq_blochFanoTwoQubit, blochVecA_blochFanoTwoQubit]

/-- Bob's local Bloch vector vanishes on `twoQubitWeyl t`. -/
@[simp, grind =]
theorem blochVecB_twoQubitWeyl (t : Fin 3 → ℝ) : blochVecB (twoQubitWeyl t) = 0 := by
  rw [twoQubitWeyl_eq_blochFanoTwoQubit, blochVecB_blochFanoTwoQubit]

/-- The correlation tensor of `twoQubitWeyl t` is `Matrix.diagonal t`. -/
@[simp, grind =]
theorem correlationTensor_twoQubitWeyl (t : Fin 3 → ℝ) :
    correlationTensor (twoQubitWeyl t) = Matrix.diagonal t := by
  rw [twoQubitWeyl_eq_blochFanoTwoQubit, correlationTensor_blochFanoTwoQubit]

/-- Every two-qubit Weyl operator with real parameters is Hermitian. -/
theorem isHermitian_twoQubitWeyl (t : Fin 3 → ℝ) : (twoQubitWeyl t).IsHermitian := by
  rw [twoQubitWeyl_eq_blochFanoTwoQubit]
  exact isHermitian_blochFanoTwoQubit 0 0 (Matrix.diagonal t)

/-- Every two-qubit Weyl operator has trace $1$. -/
@[simp, grind =]
theorem trace_twoQubitWeyl (t : Fin 3 → ℝ) : (twoQubitWeyl t).trace = 1 := by
  rw [twoQubitWeyl_eq_blochFanoTwoQubit]
  exact trace_blochFanoTwoQubit 0 0 (Matrix.diagonal t)

/-- Left partial trace $\mathrm{Tr}_A(\rho_2^{\mathrm{weyl}}(t)) = \frac{1}{2} I_2$. -/
@[simp, grind =]
theorem partialTraceLeft_twoQubitWeyl (t : Fin 3 → ℝ) :
    (twoQubitWeyl t).partialTraceLeft = (2 : ℂ)⁻¹ • 1 := by
  rw [twoQubitWeyl_eq_blochFanoTwoQubit, partialTraceLeft_blochFanoTwoQubit]; simp

/-- Right partial trace $\mathrm{Tr}_B(\rho_2^{\mathrm{weyl}}(t)) = \frac{1}{2} I_2$. -/
@[simp, grind =]
theorem partialTraceRight_twoQubitWeyl (t : Fin 3 → ℝ) :
    (twoQubitWeyl t).partialTraceRight = (2 : ℂ)⁻¹ • 1 := by
  rw [twoQubitWeyl_eq_blochFanoTwoQubit, partialTraceRight_blochFanoTwoQubit]; simp

/-- Explicit $4 \times 4$ matrix representation of `twoQubitWeyl t` in the computational basis
`(|00⟩, |01⟩, |10⟩, |11⟩)` via `finProdFinEquiv`, showing that both anti-diagonal corner entries
at `(0, 3)` and `(3, 0)` equal `(t 0 - t 1) / 4`. -/
theorem twoQubitWeyl_submatrix_finProdFinEquiv (t : Fin 3 → ℝ) :
    (twoQubitWeyl t).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      (4 : ℂ)⁻¹ •
        !![(1 + (t 2 : ℂ)), 0, 0, ((t 0 : ℂ) - (t 1 : ℂ));
           0, (1 - (t 2 : ℂ)), ((t 0 : ℂ) + (t 1 : ℂ)), 0;
           0, ((t 0 : ℂ) + (t 1 : ℂ)), (1 - (t 2 : ℂ)), 0;
           ((t 0 : ℂ) - (t 1 : ℂ)), 0, 0, (1 + (t 2 : ℂ))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoQubitWeyl_def, Fin.sum_univ_three, pauliBasis_zero, pauliBasis_one, pauliBasis_two,
      finProdFinEquiv, Fin.divNat, Fin.modNat] <;>
    ring

/-- Explicit bottom-left computational-basis entry `twoQubitWeyl t (1, 1) (0, 0) =
(t 0 - t 1) / 4`, which differs from `(t 0 + t 1) / 4` whenever `t 1 ≠ 0`. -/
theorem twoQubitWeyl_apply_bottom_left (t : Fin 3 → ℝ) :
    twoQubitWeyl t (1, 1) (0, 0) = ((t 0 : ℂ) - (t 1 : ℂ)) / 4 ∧
      (t 1 ≠ 0 → twoQubitWeyl t (1, 1) (0, 0) ≠ ((t 0 : ℂ) + (t 1 : ℂ)) / 4) := by
  have hentry : twoQubitWeyl t (1, 1) (0, 0) = ((t 0 : ℂ) - (t 1 : ℂ)) / 4 := by
    simp [twoQubitWeyl_def, Fin.sum_univ_three, pauliBasis_zero, pauliBasis_one, pauliBasis_two]
    ring
  refine ⟨hentry, fun ht1 hEq ↦ ht1 ?_⟩
  rw [hentry] at hEq
  have hre := congrArg Complex.re hEq
  simp at hre
  linarith

/-- The four Bell-basis eigenvalues of `twoQubitWeyl t`:
$\lambda_0 = \frac{1 - t_0 - t_1 - t_2}{4}$, $\lambda_1 = \frac{1 + t_0 + t_1 - t_2}{4}$,
$\lambda_2 = \frac{1 + t_0 - t_1 + t_2}{4}$, and $\lambda_3 = \frac{1 - t_0 + t_1 + t_2}{4}$. -/
def weylBellEig (t : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(1 - t 0 - t 1 - t 2) / 4,
    (1 + t 0 + t 1 - t 2) / 4,
    (1 + t 0 - t 1 + t 2) / 4,
    (1 - t 0 + t 1 + t 2) / 4]

/-- Definitional expansion of `weylBellEig`. -/
theorem weylBellEig_def (t : Fin 3 → ℝ) :
    weylBellEig t =
      ![(1 - t 0 - t 1 - t 2) / 4,
        (1 + t 0 + t 1 - t 2) / 4,
        (1 + t 0 - t 1 + t 2) / 4,
        (1 - t 0 + t 1 + t 2) / 4] := by rfl

/-- Zeroth (singlet) Bell eigenvalue of `twoQubitWeyl t`. -/
@[simp, grind =]
theorem weylBellEig_zero (t : Fin 3 → ℝ) :
    weylBellEig t 0 = (1 - t 0 - t 1 - t 2) / 4 := by rfl

/-- First Bell eigenvalue of `twoQubitWeyl t`. -/
@[simp, grind =]
theorem weylBellEig_one (t : Fin 3 → ℝ) :
    weylBellEig t 1 = (1 + t 0 + t 1 - t 2) / 4 := by rfl

/-- Second Bell eigenvalue of `twoQubitWeyl t`. -/
@[simp, grind =]
theorem weylBellEig_two (t : Fin 3 → ℝ) :
    weylBellEig t 2 = (1 + t 0 - t 1 + t 2) / 4 := by rfl

/-- Third Bell eigenvalue of `twoQubitWeyl t`. -/
@[simp, grind =]
theorem weylBellEig_three (t : Fin 3 → ℝ) :
    weylBellEig t 3 = (1 - t 0 + t 1 + t 2) / 4 := by rfl

/-- The four Bell eigenvalues of `twoQubitWeyl t` sum to $1$. -/
@[simp, grind =]
theorem sum_weylBellEig (t : Fin 3 → ℝ) : ∑ k : Fin 4, weylBellEig t k = 1 := by
  simp [Fin.sum_univ_four]; ring

/-- Transition unitary `weylBellUnitary : Matrix (Fin 4) (Fin 2 × Fin 2) ℂ` whose rows are the
four Bell basis vectors $|\Psi^-\rangle, |\Psi^+\rangle, |\Phi^+\rangle, |\Phi^-\rangle$. -/
def weylBellUnitary : Matrix (Fin 4) (Fin 2 × Fin 2) ℂ :=
  let r : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  Matrix.of fun k ij ↦
    match k, ij with
    | 0, (0, 1) => r
    | 0, (1, 0) => -r
    | 1, (0, 1) => r
    | 1, (1, 0) => r
    | 2, (0, 0) => r
    | 2, (1, 1) => r
    | 3, (0, 0) => r
    | 3, (1, 1) => -r
    | _, _ => 0

/-- Definitional expansion of `weylBellUnitary`. -/
theorem weylBellUnitary_def :
    weylBellUnitary =
      let r : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
      Matrix.of fun k ij ↦
        match k, ij with
        | 0, (0, 1) => r
        | 0, (1, 0) => -r
        | 1, (0, 1) => r
        | 1, (1, 0) => r
        | 2, (0, 0) => r
        | 2, (1, 1) => r
        | 3, (0, 0) => r
        | 3, (1, 1) => -r
        | _, _ => 0 := by rfl

private lemma inv_sqrt_two_sq_complex :
    ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num

/-- Column-orthonormality of `weylBellUnitary`: $W^* W = I_4$. -/
@[simp, grind =]
theorem weylBellUnitary_conjTranspose_mul_self :
    weylBellUnitaryᴴ * weylBellUnitary = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [weylBellUnitary_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
    linear_combination 2 * inv_sqrt_two_sq_complex

/-- Row-orthonormality of `weylBellUnitary`: $W W^* = I_4$. -/
@[simp, grind =]
theorem weylBellUnitary_mul_conjTranspose_self :
    weylBellUnitary * weylBellUnitaryᴴ = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [weylBellUnitary_def, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    linear_combination 2 * inv_sqrt_two_sq_complex

private lemma weylBellUnitary_mul_twoQubitWeyl (t : Fin 3 → ℝ) :
    weylBellUnitary * twoQubitWeyl t =
      Matrix.diagonal (fun k : Fin 4 ↦ (weylBellEig t k : ℂ)) * weylBellUnitary := by
  ext k ⟨a, b⟩
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [weylBellUnitary_def, twoQubitWeyl_def, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four,
      pauliBasis_zero, pauliBasis_one, pauliBasis_two] <;>
    ring

/-- Exact Bell diagonalization of `twoQubitWeyl t`:
$W\,\rho_2^{\mathrm{weyl}}(t)\,W^* = \mathrm{diag}(\mathrm{weylBellEig}\,t)$. -/
theorem weylBellUnitary_mul_twoQubitWeyl_mul_conjTranspose (t : Fin 3 → ℝ) :
    weylBellUnitary * twoQubitWeyl t * weylBellUnitaryᴴ =
      Matrix.diagonal (fun k : Fin 4 ↦ (weylBellEig t k : ℂ)) := by
  rw [weylBellUnitary_mul_twoQubitWeyl, Matrix.mul_assoc, weylBellUnitary_mul_conjTranspose_self,
    Matrix.mul_one]

private lemma twoQubitWeyl_eq_conjTranspose_mul_diagonal (t : Fin 3 → ℝ) :
    twoQubitWeyl t =
      weylBellUnitaryᴴ * Matrix.diagonal (fun k : Fin 4 ↦ (weylBellEig t k : ℂ)) *
        weylBellUnitary := by
  rw [← weylBellUnitary_mul_twoQubitWeyl_mul_conjTranspose t]
  calc
    twoQubitWeyl t = 1 * twoQubitWeyl t * 1 := by simp
    _ = (weylBellUnitaryᴴ * weylBellUnitary) * twoQubitWeyl t *
          (weylBellUnitaryᴴ * weylBellUnitary) := by rw [weylBellUnitary_conjTranspose_mul_self]
    _ = weylBellUnitaryᴴ * (weylBellUnitary * twoQubitWeyl t * weylBellUnitaryᴴ) *
          weylBellUnitary := by simp only [Matrix.mul_assoc]

/-- `twoQubitWeyl t` is a genuine density matrix if and only if all four Bell eigenvalues
`weylBellEig t k` are nonnegative (equivalently, $t$ lies in the Weyl tetrahedron). -/
theorem isDensityMatrix_twoQubitWeyl_iff {t : Fin 3 → ℝ} :
    (twoQubitWeyl t).IsDensityMatrix ↔ ∀ k : Fin 4, 0 ≤ weylBellEig t k := by
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun k : Fin 4 ↦ (weylBellEig t k : ℂ))
  constructor
  · intro ht k
    have hD_psd : D.PosSemidef := by
      rw [show D = weylBellUnitary * twoQubitWeyl t * weylBellUnitaryᴴ from
        (weylBellUnitary_mul_twoQubitWeyl_mul_conjTranspose t).symm]
      exact ht.posSemidef.mul_mul_conjTranspose_same weylBellUnitary
    have hk := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD_psd).2 (Pi.single k 1)
    have hval : star (Pi.single k (1 : ℂ)) ⬝ᵥ (D *ᵥ Pi.single k (1 : ℂ)) =
        (weylBellEig t k : ℂ) := by simp [D]
    rw [hval] at hk
    exact (Complex.nonneg_iff.mp hk).1
  · intro hnonneg
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, trace_twoQubitWeyl t⟩
    have hD_herm : D.IsHermitian := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hD_psd : D.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hD_herm, fun x ↦ ?_⟩
      have hquad : star x ⬝ᵥ (D *ᵥ x) =
          ∑ k : Fin 4, (weylBellEig t k : ℂ) * (star (x k) * x k) := by
        simp only [D, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hquad]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (star_mul_self_nonneg (x k))
      exact RCLike.ofReal_nonneg.mpr (hnonneg k)
    have hconj := hD_psd.mul_mul_conjTranspose_same weylBellUnitaryᴴ
    rw [Matrix.conjTranspose_conjTranspose, ← twoQubitWeyl_eq_conjTranspose_mul_diagonal t]
      at hconj
    exact hconj

/-! ### 2. Exact Quantum Kaniadakis Entropies and Unconditional Variational FEF -/

/-- Closed-form quantum Kaniadakis $\alpha$-entropy of a two-qubit Weyl density matrix for
$\alpha \neq 0$:
$S_\alpha^{\mathcal{K}}(\rho_2^{\mathrm{weyl}}(t)) = \frac{1}{2\alpha}\sum_{k=0}^3
\hat{K}_\alpha(\lambda_k(t))$. -/
theorem kaniadakisEntropy_twoQubitWeyl {t : Fin 3 → ℝ} (ht : (twoQubitWeyl t).IsDensityMatrix)
    {α : ℝ} (hα : α ≠ 0) :
    (twoQubitWeyl t).kaniadakisEntropy α =
      (2 * α)⁻¹ * ∑ k : Fin 4, InformationTheory.kaniadakisKernel α (weylBellEig t k) := by
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun k : Fin 4 ↦ (weylBellEig t k : ℂ))
  have hD_herm : D.IsHermitian := by
    rw [show D = weylBellUnitary * twoQubitWeyl t * weylBellUnitaryᴴ from
      (weylBellUnitary_mul_twoQubitWeyl_mul_conjTranspose t).symm]
    exact (ht.posSemidef.mul_mul_conjTranspose_same weylBellUnitary).isHermitian
  have hconj : (twoQubitWeyl t).kaniadakisEntropy α = D.kaniadakisEntropy α := by
    rw [← Matrix.kaniadakisEntropy_conj_of_conjTranspose_mul_self
      weylBellUnitary_conjTranspose_mul_self α (twoQubitWeyl t),
      weylBellUnitary_mul_twoQubitWeyl_mul_conjTranspose]
  rw [hconj, Matrix.kaniadakisEntropy_of_ne_zero hα]
  have hdiag (k : Fin 4) :
      (cfc (InformationTheory.kaniadakisKernel α) D) k k =
        (InformationTheory.kaniadakisKernel α (weylBellEig t k) : ℂ) := by
    let ek : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (Pi.single k 1)
    have hek : Matrix.toEuclideanLin D ek = (weylBellEig t k : ℂ) • ek := by
      ext j; simp [Matrix.toLpLin_apply, ek, D]
    have hk := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v.ofLp k)
      (hD_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul
        (InformationTheory.kaniadakisKernel α) hek)
    have hlhs (M : Matrix (Fin 4) (Fin 4) ℂ) : (Matrix.toEuclideanLin M ek).ofLp k = M k k := by
      simp [Matrix.toLpLin_apply, ek]
    have hrhs (c : ℂ) : (c • ek).ofLp k = c := by simp [ek]
    rw [hlhs, hrhs] at hk
    exact hk
  have htr : (cfc (InformationTheory.kaniadakisKernel α) D).trace =
      ∑ k : Fin 4, (InformationTheory.kaniadakisKernel α (weylBellEig t k) : ℂ) := by
    rw [Matrix.trace]; exact Finset.sum_congr rfl fun k _ ↦ hdiag k
  rw [htr, map_sum]; simp

/-- Closed-form conditional quantum Kaniadakis $\alpha$-entropy of a two-qubit Weyl density matrix
for $\alpha \neq 0$:
$S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_2^{\mathrm{weyl}}(t)} =
\frac{1}{2\alpha}\bigl(\sum_{k=0}^3 \hat{K}_\alpha(\lambda_k(t)) -
2\,\hat{K}_\alpha(\frac{1}{2})\bigr)$. -/
theorem condKaniadakisEntropy_twoQubitWeyl {t : Fin 3 → ℝ}
    (ht : (twoQubitWeyl t).IsDensityMatrix) {α : ℝ} (hα : α ≠ 0) :
    Matrix.condKaniadakisEntropy α (twoQubitWeyl t) =
      (2 * α)⁻¹ *
        ((∑ k : Fin 4, InformationTheory.kaniadakisKernel α (weylBellEig t k)) -
          2 * InformationTheory.kaniadakisKernel α (2⁻¹)) := by
  rw [Matrix.condKaniadakisEntropy_def, kaniadakisEntropy_twoQubitWeyl ht hα,
    partialTraceLeft_twoQubitWeyl]
  have hB : ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).kaniadakisEntropy α =
      (2 * α)⁻¹ * 2 * InformationTheory.kaniadakisKernel α (2⁻¹) := by
    simpa using (Matrix.kaniadakisEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2) hα)
  rw [hB]; ring

/-- Closed-form quantum Kaniadakis mutual information of a two-qubit Weyl density matrix for
$\alpha \neq 0$. -/
theorem kaniadakisMutualInfo_twoQubitWeyl {t : Fin 3 → ℝ}
    (ht : (twoQubitWeyl t).IsDensityMatrix) {α : ℝ} (hα : α ≠ 0) :
    Matrix.kaniadakisMutualInfo α (twoQubitWeyl t) =
      (2 * α)⁻¹ *
        (4 * InformationTheory.kaniadakisKernel α (2⁻¹) -
          ∑ k : Fin 4, InformationTheory.kaniadakisKernel α (weylBellEig t k)) := by
  rw [Matrix.kaniadakisMutualInfo_eq_sub_condKaniadakisEntropy,
    condKaniadakisEntropy_twoQubitWeyl ht hα, partialTraceRight_twoQubitWeyl]
  have hA : ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).kaniadakisEntropy α =
      (2 * α)⁻¹ * 2 * InformationTheory.kaniadakisKernel α (2⁻¹) := by
    simpa using (Matrix.kaniadakisEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2) hα)
  rw [hA]; ring

private def weylBellLocalUnitary (k : Fin 4) : Matrix.unitaryGroup (Fin 2) ℂ :=
  match k with
  | 0 => ⟨!![(0 : ℂ), 1; -1, 0], Matrix.mem_unitaryGroup_iff.mpr
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.vecMul, dotProduct])⟩
  | 1 => ⟨!![(0 : ℂ), 1; 1, 0], Matrix.mem_unitaryGroup_iff.mpr
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.vecMul, dotProduct])⟩
  | 2 => 1
  | 3 => ⟨!![(1 : ℂ), 0; 0, -1], Matrix.mem_unitaryGroup_iff.mpr
      (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.vecMul, dotProduct])⟩

private lemma re_trace_weylBellLocalUnitary (t : Fin 3 → ℝ) (k : Fin 4) :
    RCLike.re ((Matrix.localUnitaryBellProj (weylBellLocalUnitary k) * twoQubitWeyl t).trace) =
      weylBellEig t k := by
  fin_cases k <;>
    simp [weylBellLocalUnitary, Matrix.localUnitaryBellProj_apply, twoQubitWeyl_def,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three, pauliBasis_zero, pauliBasis_one, pauliBasis_two] <;>
    ring

private lemma re_star_mul_self_eq_norm_sq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma star_vecMul_conjTranspose (x : Fin 2 × Fin 2 → ℂ) :
    star x ᵥ* weylBellUnitaryᴴ = star (weylBellUnitary *ᵥ x) := by
  ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

private lemma re_inner_twoQubitWeyl_le_sup_weylBellEig (t : Fin 3 → ℝ)
    (v : EuclideanSpace ℂ (Fin 2 × Fin 2)) (hv : ‖v‖ = 1) :
    RCLike.re ⟪v, (twoQubitWeyl t).toEuclideanLin v⟫_ℂ ≤
      Finset.univ.sup' Finset.univ_nonempty (weylBellEig t) := by
  let x : Fin 2 × Fin 2 → ℂ := v.ofLp
  let w : Fin 4 → ℂ := weylBellUnitary *ᵥ x
  have hnorm_v : ∑ p : Fin 2 × Fin 2, ‖x p‖ ^ 2 = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rwa [EuclideanSpace.norm_sq_eq] at hsq
  have hw_dot : star w ⬝ᵥ w = star x ⬝ᵥ x := by
    calc
      star w ⬝ᵥ w = (star x ᵥ* weylBellUnitaryᴴ) ⬝ᵥ (weylBellUnitary *ᵥ x) := by
        rw [star_vecMul_conjTranspose]
      _ = star x ⬝ᵥ (weylBellUnitaryᴴ *ᵥ (weylBellUnitary *ᵥ x)) := by
        rw [← Matrix.dotProduct_mulVec (star x) weylBellUnitaryᴴ (weylBellUnitary *ᵥ x)]
      _ = star x ⬝ᵥ x := by
        rw [Matrix.mulVec_mulVec, weylBellUnitary_conjTranspose_mul_self, Matrix.one_mulVec]
  have hw_sum : ∑ k : Fin 4, ‖w k‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hw_dot
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self_eq_norm_sq] at hre
    rwa [hnorm_v] at hre
  have hinner :
      ⟪v, (twoQubitWeyl t).toEuclideanLin v⟫_ℂ =
        star w ⬝ᵥ (Matrix.diagonal (fun k : Fin 4 ↦ (weylBellEig t k : ℂ)) *ᵥ w) := by
    have hl : ⟪v, (twoQubitWeyl t).toEuclideanLin v⟫_ℂ = star x ⬝ᵥ (twoQubitWeyl t *ᵥ x) := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, x, mul_comm]
    rw [hl, twoQubitWeyl_eq_conjTranspose_mul_diagonal t, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      star_vecMul_conjTranspose]
  have hre_inner :
      RCLike.re ⟪v, (twoQubitWeyl t).toEuclideanLin v⟫_ℂ =
        ∑ k : Fin 4, weylBellEig t k * ‖w k‖ ^ 2 := by
    rw [hinner]
    simp only [RCLike.re_eq_complex_re, dotProduct, Matrix.mulVec_diagonal, map_sum,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      (star (w k) * ((weylBellEig t k : ℂ) * w k)).re
          = ((weylBellEig t k : ℂ) * (star (w k) * w k)).re := by ring_nf
      _ = weylBellEig t k * (star (w k) * w k).re := Complex.re_ofReal_mul _ _
      _ = weylBellEig t k * ‖w k‖ ^ 2 := by rw [re_star_mul_self_eq_norm_sq]
  let c := Finset.univ.sup' Finset.univ_nonempty (weylBellEig t)
  rw [hre_inner]
  calc
    ∑ k : Fin 4, weylBellEig t k * ‖w k‖ ^ 2
        ≤ ∑ k : Fin 4, c * ‖w k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (weylBellEig t) (Finset.mem_univ k))
            (sq_nonneg _)
    _ = c * ∑ k : Fin 4, ‖w k‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = c := by rw [hw_sum, mul_one]

/-- **Unconditional Exact Variational FEF of Two-Qubit Weyl Operators**: for every
$t \in \mathbb{R}^3$, the fully entangled fraction of `twoQubitWeyl t` equals the maximum of its
four Bell eigenvalues `weylBellEig t`. -/
theorem fullyEntangledFraction_twoQubitWeyl (t : Fin 3 → ℝ) :
    (twoQubitWeyl t).fullyEntangledFraction =
      Finset.univ.sup' Finset.univ_nonempty (weylBellEig t) := by
  refine Matrix.fullyEntangledFraction_eq_of_le_of_exists (fun U ↦ ?_) ?_
  · rw [Matrix.re_trace_localUnitaryBellProj_mul]
    exact re_inner_twoQubitWeyl_le_sup_weylBellEig t (Matrix.localUnitaryBellVec U)
      (Matrix.norm_localUnitaryBellVec U)
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (weylBellEig t)
    exact ⟨weylBellLocalUnitary k, by rw [re_trace_weylBellLocalUnitary, ← hk]⟩

private lemma odd_sign_octants_of_prod_nonpos {a b c : ℝ} (h : a * b * c ≤ 0) :
    (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0) ∨ (0 ≤ a ∧ 0 ≤ b ∧ c ≤ 0) ∨
      (0 ≤ a ∧ b ≤ 0 ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ 0 ≤ b ∧ 0 ≤ c) := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    rcases le_total c 0 with hc | hc
  · exact Or.inl ⟨ha, hb, hc⟩
  · have h0 : a * b * c = 0 :=
      le_antisymm h (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb) hc)
    rcases mul_eq_zero.mp h0 with hab | rfl
    · rcases mul_eq_zero.mp hab with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨le_rfl, hb, hc⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ha, le_rfl, hc⟩))
    · exact Or.inl ⟨ha, hb, le_rfl⟩
  · have h0 : a * b * c = 0 := by
      nlinarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hc) hb]
    rcases mul_eq_zero.mp h0 with hab | rfl
    · rcases mul_eq_zero.mp hab with rfl | rfl
      · exact Or.inr (Or.inl ⟨le_rfl, hb, hc⟩)
      · exact Or.inl ⟨ha, le_rfl, hc⟩
    · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, le_rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hc⟩))
  · have h0 : a * b * c = 0 := by
      nlinarith [mul_nonneg ha (mul_nonneg_of_nonpos_of_nonpos hb hc)]
    rcases mul_eq_zero.mp h0 with hab | rfl
    · rcases mul_eq_zero.mp hab with rfl | rfl
      · exact Or.inl ⟨le_rfl, hb, hc⟩
      · exact Or.inr (Or.inl ⟨ha, le_rfl, hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, le_rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))
  · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)
  · have h0 : a * b * c = 0 := le_antisymm h (mul_nonneg (mul_nonneg ha hb) hc)
    rcases mul_eq_zero.mp h0 with hab | rfl
    · rcases mul_eq_zero.mp hab with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨le_rfl, hb, hc⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨ha, le_rfl, hc⟩))
    · exact Or.inr (Or.inl ⟨ha, hb, le_rfl⟩)

/-- Closed-form FEF of `twoQubitWeyl t` when $t_0 t_1 t_2 \le 0$:
$FEF(\rho_2^{\mathrm{weyl}}(t)) = \frac{1}{4}(1 + |t_0| + |t_1| + |t_2|)$. -/
theorem fullyEntangledFraction_twoQubitWeyl_of_prod_nonpos {t : Fin 3 → ℝ}
    (hprod : t 0 * t 1 * t 2 ≤ 0) :
    (twoQubitWeyl t).fullyEntangledFraction = (1 + |t 0| + |t 1| + |t 2|) / 4 := by
  rw [fullyEntangledFraction_twoQubitWeyl]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro k _
    fin_cases k <;> simp <;>
      linarith [neg_abs_le (t 0), le_abs_self (t 0), neg_abs_le (t 1), le_abs_self (t 1),
        neg_abs_le (t 2), le_abs_self (t 2)]
  · have hk (k : Fin 4) := Finset.le_sup' (weylBellEig t) (Finset.mem_univ k)
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
    simp only [weylBellEig_zero, weylBellEig_one, weylBellEig_two, weylBellEig_three]
      at h0 h1 h2 h3
    rcases odd_sign_octants_of_prod_nonpos hprod with
      ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩
    · simp only [abs_of_nonpos ht0, abs_of_nonpos ht1, abs_of_nonpos ht2]; linarith
    · simp only [abs_of_nonneg ht0, abs_of_nonneg ht1, abs_of_nonpos ht2]; linarith
    · simp only [abs_of_nonneg ht0, abs_of_nonpos ht1, abs_of_nonneg ht2]; linarith
    · simp only [abs_of_nonpos ht0, abs_of_nonneg ht1, abs_of_nonneg ht2]; linarith

/-- Closed-form FEF of `twoQubitWeyl t` when $0 \le t_0 t_1 t_2$:
$FEF(\rho_2^{\mathrm{weyl}}(t)) = \frac{1}{4}\bigl(1 + |t_0| + |t_1| + |t_2| -
2\min(|t_0|, |t_1|, |t_2|)\bigr)$. -/
theorem fullyEntangledFraction_twoQubitWeyl_of_prod_nonneg {t : Fin 3 → ℝ}
    (hprod : 0 ≤ t 0 * t 1 * t 2) :
    (twoQubitWeyl t).fullyEntangledFraction =
      (1 + |t 0| + |t 1| + |t 2| - 2 * min |t 0| (min |t 1| |t 2|)) / 4 := by
  have hneg_prod : (-t 0) * (-t 1) * (-t 2) ≤ 0 := by linarith
  have hm0 : min |t 0| (min |t 1| |t 2|) ≤ |t 0| := min_le_left _ _
  have hm1 : min |t 0| (min |t 1| |t 2|) ≤ |t 1| := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : min |t 0| (min |t 1| |t 2|) ≤ |t 2| := (min_le_right _ _).trans (min_le_right _ _)
  have hm_cases :
      min |t 0| (min |t 1| |t 2|) = |t 0| ∨
      min |t 0| (min |t 1| |t 2|) = |t 1| ∨
      min |t 0| (min |t 1| |t 2|) = |t 2| := by
    rcases min_choice |t 0| (min |t 1| |t 2|) with h0 | h12
    · exact Or.inl h0
    · rcases min_choice |t 1| |t 2| with h1 | h2
      · exact Or.inr (Or.inl (h12.trans h1))
      · exact Or.inr (Or.inr (h12.trans h2))
  rw [fullyEntangledFraction_twoQubitWeyl]
  have hk (k : Fin 4) := Finset.le_sup' (weylBellEig t) (Finset.mem_univ k)
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  simp only [weylBellEig_zero, weylBellEig_one, weylBellEig_two, weylBellEig_three] at h0 h1 h2 h3
  have hub_aux {a b c m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hma : m ≤ a) (hmb : m ≤ b) (hmc : m ≤ c) :
      (1 - a - b - c) / 4 ≤ (1 + a + b + c - 2 * m) / 4 ∧
      (1 + a + b - c) / 4 ≤ (1 + a + b + c - 2 * m) / 4 ∧
      (1 + a - b + c) / 4 ≤ (1 + a + b + c - 2 * m) / 4 ∧
      (1 - a + b + c) / 4 ≤ (1 + a + b + c - 2 * m) / 4 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases odd_sign_octants_of_prod_nonpos hneg_prod with
    ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩
  · have ht0' : 0 ≤ t 0 := by linarith
    have ht1' : 0 ≤ t 1 := by linarith
    have ht2' : 0 ≤ t 2 := by linarith
    obtain ⟨b0, b1, b2, b3⟩ := hub_aux (abs_nonneg (t 0)) (abs_nonneg (t 1)) (abs_nonneg (t 2))
      hm0 hm1 hm2
    simp only [abs_of_nonneg ht0', abs_of_nonneg ht1', abs_of_nonneg ht2']
      at b0 b1 b2 b3 hm_cases ⊢
    refine le_antisymm ?_ (by rcases hm_cases with hc | hc | hc <;> linarith)
    rw [Finset.sup'_le_iff]; intro k _; fin_cases k <;> simp <;> linarith
  · have ht0' : t 0 ≤ 0 := by linarith
    have ht1' : t 1 ≤ 0 := by linarith
    have ht2' : 0 ≤ t 2 := by linarith
    obtain ⟨b0, b1, b2, b3⟩ := hub_aux (abs_nonneg (t 0)) (abs_nonneg (t 1)) (abs_nonneg (t 2))
      hm0 hm1 hm2
    simp only [abs_of_nonpos ht0', abs_of_nonpos ht1', abs_of_nonneg ht2']
      at b0 b1 b2 b3 hm_cases ⊢
    refine le_antisymm ?_ (by rcases hm_cases with hc | hc | hc <;> linarith)
    rw [Finset.sup'_le_iff]; intro k _; fin_cases k <;> simp <;> linarith
  · have ht0' : t 0 ≤ 0 := by linarith
    have ht1' : 0 ≤ t 1 := by linarith
    have ht2' : t 2 ≤ 0 := by linarith
    obtain ⟨b0, b1, b2, b3⟩ := hub_aux (abs_nonneg (t 0)) (abs_nonneg (t 1)) (abs_nonneg (t 2))
      hm0 hm1 hm2
    simp only [abs_of_nonpos ht0', abs_of_nonneg ht1', abs_of_nonpos ht2']
      at b0 b1 b2 b3 hm_cases ⊢
    refine le_antisymm ?_ (by rcases hm_cases with hc | hc | hc <;> linarith)
    rw [Finset.sup'_le_iff]; intro k _; fin_cases k <;> simp <;> linarith
  · have ht0' : 0 ≤ t 0 := by linarith
    have ht1' : t 1 ≤ 0 := by linarith
    have ht2' : t 2 ≤ 0 := by linarith
    obtain ⟨b0, b1, b2, b3⟩ := hub_aux (abs_nonneg (t 0)) (abs_nonneg (t 1)) (abs_nonneg (t 2))
      hm0 hm1 hm2
    simp only [abs_of_nonneg ht0', abs_of_nonpos ht1', abs_of_nonpos ht2']
      at b0 b1 b2 b3 hm_cases ⊢
    refine le_antisymm ?_ (by rcases hm_cases with hc | hc | hc <;> linarith)
    rw [Finset.sup'_le_iff]; intro k _; fin_cases k <;> simp <;> linarith

/-! ### 3. Genuine-Carrier Discrepancy Proofs (`sn-article.tex:429, 433, 437, 485, 751`) -/

/-- The unscaled Weyl $\alpha$-CQKE display expression omitting the $\frac{1}{4}$ eigenvalue
normalization factor. -/
def weylUnscaledCQKEDisplay (α : ℝ) (t : Fin 3 → ℝ) : ℝ :=
  (2 * α)⁻¹ *
    (((t 0 + t 1 + t 2 - 1) ^ (1 - α) - (t 0 + t 1 + t 2 - 1) ^ (1 + α)) +
      ((t 0 + t 1 - t 2 + 1) ^ (1 - α) - (t 0 + t 1 - t 2 + 1) ^ (1 + α)) +
      ((t 0 - t 1 + t 2 + 1) ^ (1 - α) - (t 0 - t 1 + t 2 + 1) ^ (1 + α)) +
      ((-t 0 + t 1 + t 2 + 1) ^ (1 - α) - (-t 0 + t 1 + t 2 + 1) ^ (1 + α)) -
      2 * ((2⁻¹ : ℝ) ^ (1 - α) - (2⁻¹ : ℝ) ^ (1 + α)))

/-- Definitional expansion of `weylUnscaledCQKEDisplay`. -/
theorem weylUnscaledCQKEDisplay_def (α : ℝ) (t : Fin 3 → ℝ) :
    weylUnscaledCQKEDisplay α t =
      (2 * α)⁻¹ *
        (((t 0 + t 1 + t 2 - 1) ^ (1 - α) - (t 0 + t 1 + t 2 - 1) ^ (1 + α)) +
          ((t 0 + t 1 - t 2 + 1) ^ (1 - α) - (t 0 + t 1 - t 2 + 1) ^ (1 + α)) +
          ((t 0 - t 1 + t 2 + 1) ^ (1 - α) - (t 0 - t 1 + t 2 + 1) ^ (1 + α)) +
          ((-t 0 + t 1 + t 2 + 1) ^ (1 - α) - (-t 0 + t 1 + t 2 + 1) ^ (1 + α)) -
          2 * ((2⁻¹ : ℝ) ^ (1 - α) - (2⁻¹ : ℝ) ^ (1 + α))) := by rfl

private lemma rpow_half_eq_sqrt (x : ℝ) : x ^ ((1 : ℝ) - 2⁻¹) = Real.sqrt x := by
  rw [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private lemma rpow_three_halves_of_pos {x : ℝ} (hx : 0 < x) :
    x ^ ((1 : ℝ) + 2⁻¹) = x * Real.sqrt x := by
  rw [Real.rpow_add hx, Real.rpow_one, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private lemma two_mul_kaniadakisKernel_half_eq_sqrt_half :
    2 * InformationTheory.kaniadakisKernel (2⁻¹) (2⁻¹) = Real.sqrt (2⁻¹) := by
  rw [InformationTheory.kaniadakisKernel_of_pos (2⁻¹) (by norm_num), rpow_half_eq_sqrt,
    rpow_three_halves_of_pos (by norm_num)]
  ring

/-- **Counterexample to the Unscaled Weyl CQKE Display**: at $t = (\frac{1}{3}, \frac{1}{3},
\frac{1}{3})$ and $\alpha = \frac{1}{2}$, `twoQubitWeyl t` is a valid density matrix in the
nonnegative octant with `0 < Matrix.condKaniadakisEntropy (2⁻¹) (twoQubitWeyl t)`, whereas all four
eigenvalue arguments in `weylUnscaledCQKEDisplay` are nonnegative ($0$ and $\frac{4}{3}$) and both
`weylUnscaledCQKEDisplay` and the unscaled kernel sum
$\sum_k \hat{K}_\alpha(4\lambda_k) - 2\hat{K}_\alpha(\frac{1}{2})$ are strictly negative. -/
theorem counterexample_twoQubitWeyl_unscaled_cqke :
    let t : Fin 3 → ℝ := fun _ ↦ (3 : ℝ)⁻¹
    (twoQubitWeyl t).IsDensityMatrix ∧
    (∀ i : Fin 3, 0 ≤ t i) ∧
    0 < Matrix.condKaniadakisEntropy (2⁻¹) (twoQubitWeyl t) ∧
    weylUnscaledCQKEDisplay (2⁻¹) t < 0 ∧
    (∑ k : Fin 4, InformationTheory.kaniadakisKernel (2⁻¹) (4 * weylBellEig t k)) -
        2 * InformationTheory.kaniadakisKernel (2⁻¹) (2⁻¹) < 0 ∧
    Matrix.condKaniadakisEntropy (2⁻¹) (twoQubitWeyl t) ≠ weylUnscaledCQKEDisplay (2⁻¹) t := by
  intro t
  have hdm : (twoQubitWeyl t).IsDensityMatrix := by
    rw [isDensityMatrix_twoQubitWeyl_iff]; intro k; fin_cases k <;> norm_num [weylBellEig, t]
  have hk3 : InformationTheory.kaniadakisKernel (2⁻¹) (3⁻¹) = (2 / 3 : ℝ) * Real.sqrt (3⁻¹) := by
    rw [InformationTheory.kaniadakisKernel_of_pos (2⁻¹) (by norm_num), rpow_half_eq_sqrt,
      rpow_three_halves_of_pos (by norm_num)]
    ring
  have hsqrt_pos : 0 < Real.sqrt (2⁻¹) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt43_pos : 0 < Real.sqrt (4 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt_2sqrt3 : Real.sqrt (2⁻¹) < 2 * Real.sqrt (3⁻¹) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hcqke_pos : 0 < Matrix.condKaniadakisEntropy (2⁻¹) (twoQubitWeyl t) := by
    rw [condKaniadakisEntropy_twoQubitWeyl hdm (by norm_num), Fin.sum_univ_four]
    simp only [t, weylBellEig_zero, weylBellEig_one, weylBellEig_two, weylBellEig_three]
    have h0 : (1 - (3 : ℝ)⁻¹ - (3 : ℝ)⁻¹ - (3 : ℝ)⁻¹) / 4 = 0 := by norm_num
    have h1 : (1 + (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹ - (3 : ℝ)⁻¹) / 4 = 3⁻¹ := by norm_num
    have h2 : (1 + (3 : ℝ)⁻¹ - (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹) / 4 = 3⁻¹ := by norm_num
    have h3 : (1 - (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹) / 4 = 3⁻¹ := by norm_num
    rw [h0, h1, h2, h3, InformationTheory.kaniadakisKernel_zero, hk3,
      two_mul_kaniadakisKernel_half_eq_sqrt_half]
    linarith
  have hk43 :
      (4 / 3 : ℝ) ^ ((1 : ℝ) - 2⁻¹) - (4 / 3 : ℝ) ^ ((1 : ℝ) + 2⁻¹) =
        -(3⁻¹ : ℝ) * Real.sqrt (4 / 3) := by
    rw [rpow_half_eq_sqrt, rpow_three_halves_of_pos (by norm_num)]
    ring
  have hunscaled_eq :
      weylUnscaledCQKEDisplay (2⁻¹) t = -(Real.sqrt (4 / 3) + Real.sqrt (2⁻¹)) := by
    rw [weylUnscaledCQKEDisplay_def]
    have hs0 : t 0 + t 1 + t 2 - 1 = 0 := by norm_num [t]
    have hs1 : t 0 + t 1 - t 2 + 1 = 4 / 3 := by norm_num [t]
    have hs2 : t 0 - t 1 + t 2 + 1 = 4 / 3 := by norm_num [t]
    have hs3 : -t 0 + t 1 + t 2 + 1 = 4 / 3 := by norm_num [t]
    rw [hs0, hs1, hs2, hs3, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), hk43]
    have hdiff := two_mul_kaniadakisKernel_half_eq_sqrt_half
    rw [InformationTheory.kaniadakisKernel_of_pos (2⁻¹) (by norm_num)] at hdiff
    linarith
  have hkern43 :
      InformationTheory.kaniadakisKernel (2⁻¹) (4 / 3) = -(3⁻¹ : ℝ) * Real.sqrt (4 / 3) := by
    rw [InformationTheory.kaniadakisKernel_of_pos (2⁻¹) (by norm_num), hk43]
  have hkern_unscaled :
      (∑ k : Fin 4, InformationTheory.kaniadakisKernel (2⁻¹) (4 * weylBellEig t k)) -
          2 * InformationTheory.kaniadakisKernel (2⁻¹) (2⁻¹) =
        -(Real.sqrt (4 / 3) + Real.sqrt (2⁻¹)) := by
    rw [Fin.sum_univ_four, two_mul_kaniadakisKernel_half_eq_sqrt_half]
    simp only [t, weylBellEig_zero, weylBellEig_one, weylBellEig_two, weylBellEig_three]
    have h0 : 4 * ((1 - (3 : ℝ)⁻¹ - (3 : ℝ)⁻¹ - (3 : ℝ)⁻¹) / 4) = 0 := by norm_num
    have h1 : 4 * ((1 + (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹ - (3 : ℝ)⁻¹) / 4) = 4 / 3 := by norm_num
    have h2 : 4 * ((1 + (3 : ℝ)⁻¹ - (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹) / 4) = 4 / 3 := by norm_num
    have h3 : 4 * ((1 - (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹) / 4) = 4 / 3 := by norm_num
    rw [h0, h1, h2, h3, InformationTheory.kaniadakisKernel_zero, hkern43]
    linarith
  exact ⟨hdm, fun _ ↦ by norm_num [t], hcqke_pos, by linarith, by linarith, by linarith⟩

/-- **Counterexample to the Unrestricted Positive-Octant FEF Formula**: at the isotropic triplet
state $t = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$, `twoQubitWeyl t` is a genuine density matrix
with $t_i \ge 0$ and $FEF(\rho_2^{\mathrm{weyl}}(t)) = \frac{1}{3} \neq \frac{1}{2} =
\frac{1}{4}(1 + |t_0| + |t_1| + |t_2|)$. -/
theorem counterexample_twoQubitWeyl_positive_octant_fef :
    let t : Fin 3 → ℝ := fun _ ↦ (3 : ℝ)⁻¹
    (twoQubitWeyl t).IsDensityMatrix ∧
    (∀ i : Fin 3, 0 ≤ t i) ∧
    (twoQubitWeyl t).fullyEntangledFraction = 3⁻¹ ∧
    (1 + |t 0| + |t 1| + |t 2|) / 4 = 2⁻¹ ∧
    (twoQubitWeyl t).fullyEntangledFraction ≠ (1 + |t 0| + |t 1| + |t 2|) / 4 := by
  intro t
  have hdm : (twoQubitWeyl t).IsDensityMatrix := by
    rw [isDensityMatrix_twoQubitWeyl_iff]; intro k; fin_cases k <;> norm_num [weylBellEig, t]
  have hFEF : (twoQubitWeyl t).fullyEntangledFraction = 3⁻¹ := by
    rw [fullyEntangledFraction_twoQubitWeyl_of_prod_nonneg (by norm_num [t])]
    simp [t, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]; norm_num
  have hdisp : (1 + |t 0| + |t 1| + |t 2|) / 4 = 2⁻¹ := by
    simp [t, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]; norm_num
  exact ⟨hdm, fun _ ↦ by norm_num [t], hFEF, hdisp, by rw [hFEF, hdisp]; norm_num⟩

private lemma eigenvalues_twoQubitWeyl_le_fef {t : Fin 3 → ℝ}
    (hH : (twoQubitWeyl t).IsHermitian) (p : Fin 2 × Fin 2) :
    hH.eigenvalues p ≤ (twoQubitWeyl t).fullyEntangledFraction := by
  let v : EuclideanSpace ℂ (Fin 2 × Fin 2) := hH.eigenvectorBasis p
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 p
  have hv_eig : (twoQubitWeyl t).toEuclideanLin v = (hH.eigenvalues p : ℂ) • v :=
    Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hH p
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
  have hre : RCLike.re ⟪v, (twoQubitWeyl t).toEuclideanLin v⟫_ℂ = hH.eigenvalues p := by
    rw [hv_eig, inner_smul_right, hvv, mul_one]; simp
  rw [← hre, fullyEntangledFraction_twoQubitWeyl]
  exact re_inner_twoQubitWeyl_le_sup_weylBellEig t v hv_norm

/-- **Universal Nonnegativity of $\alpha$-CQKE on the Nonnegative Weyl Octant**: for every
two-qubit Weyl density matrix `twoQubitWeyl t` with $t_i \ge 0$ ($i = 0, 1, 2$) and every
$\alpha \ge 0$, `0 ≤ Matrix.condKaniadakisEntropy α (twoQubitWeyl t)`. In particular, negative
$\alpha$-CQKE is strictly impossible on the nonnegative correlation octant. -/
theorem condKaniadakisEntropy_twoQubitWeyl_nonneg_of_nonneg {t : Fin 3 → ℝ}
    (ht : (twoQubitWeyl t).IsDensityMatrix) (hnonneg : ∀ i : Fin 3, 0 ≤ t i) {α : ℝ}
    (hα : 0 ≤ α) :
    0 ≤ Matrix.condKaniadakisEntropy α (twoQubitWeyl t) := by
  have heig0 : 0 ≤ (1 - t 0 - t 1 - t 2) / 4 := (isDensityMatrix_twoQubitWeyl_iff.mp ht) 0
  have ht0 := hnonneg 0; have ht1 := hnonneg 1; have ht2 := hnonneg 2
  have hfef_le : (twoQubitWeyl t).fullyEntangledFraction ≤ 2⁻¹ := by
    rw [fullyEntangledFraction_twoQubitWeyl, Finset.sup'_le_iff]
    intro k _; fin_cases k <;> simp <;> linarith
  refine ht.condKaniadakisEntropy_nonneg_of_eigenvalues_le ?_ hα fun p ↦ ?_
  · simp
  · simpa using (eigenvalues_twoQubitWeyl_le_fef ht.isHermitian p).trans hfef_le

/-! ### 4. Repaired Theorem 3 (`sn-article.tex:437-455`) & Anisotropic Inhabitation Witness -/

/-- On the negative-correlation octant $t_i \le 0$, the singlet eigenvalue `weylBellEig t 0`
equals `(twoQubitWeyl t).fullyEntangledFraction = (1 + |t 0| + |t 1| + |t 2|) / 4`. -/
theorem weylBellEig_zero_eq_fef_of_nonpos {t : Fin 3 → ℝ} (hneg_oct : ∀ i : Fin 3, t i ≤ 0) :
    weylBellEig t 0 = (twoQubitWeyl t).fullyEntangledFraction := by
  have hprod : t 0 * t 1 * t 2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (hneg_oct 0) (hneg_oct 1)) (hneg_oct 2)
  rw [fullyEntangledFraction_twoQubitWeyl_of_prod_nonpos hprod, weylBellEig_zero,
    abs_of_nonpos (hneg_oct 0), abs_of_nonpos (hneg_oct 1), abs_of_nonpos (hneg_oct 2)]
  ring

/-- On the negative-correlation octant $t_i \le 0$,
`weylBellEig t 1 = (1 + |t 2|) / 2 - (twoQubitWeyl t).fullyEntangledFraction`. -/
theorem weylBellEig_one_eq_of_nonpos {t : Fin 3 → ℝ} (hneg_oct : ∀ i : Fin 3, t i ≤ 0) :
    weylBellEig t 1 = (1 + |t 2|) / 2 - (twoQubitWeyl t).fullyEntangledFraction := by
  rw [← weylBellEig_zero_eq_fef_of_nonpos hneg_oct, weylBellEig_one, weylBellEig_zero,
    abs_of_nonpos (hneg_oct 2)]
  ring

/-- On the negative-correlation octant $t_i \le 0$,
`weylBellEig t 2 = (1 + |t 1|) / 2 - (twoQubitWeyl t).fullyEntangledFraction`. -/
theorem weylBellEig_two_eq_of_nonpos {t : Fin 3 → ℝ} (hneg_oct : ∀ i : Fin 3, t i ≤ 0) :
    weylBellEig t 2 = (1 + |t 1|) / 2 - (twoQubitWeyl t).fullyEntangledFraction := by
  rw [← weylBellEig_zero_eq_fef_of_nonpos hneg_oct, weylBellEig_two, weylBellEig_zero,
    abs_of_nonpos (hneg_oct 1)]
  ring

/-- On the negative-correlation octant $t_i \le 0$,
`weylBellEig t 3 = (1 + |t 0|) / 2 - (twoQubitWeyl t).fullyEntangledFraction`. -/
theorem weylBellEig_three_eq_of_nonpos {t : Fin 3 → ℝ} (hneg_oct : ∀ i : Fin 3, t i ≤ 0) :
    weylBellEig t 3 = (1 + |t 0|) / 2 - (twoQubitWeyl t).fullyEntangledFraction := by
  rw [← weylBellEig_zero_eq_fef_of_nonpos hneg_oct, weylBellEig_three, weylBellEig_zero,
    abs_of_nonpos (hneg_oct 0)]
  ring

/-- **Exact Equivalence Form of Repaired Implicit FEF Bound**: for any negative-correlation
two-qubit Weyl density matrix ($t_i \le 0$) and $\alpha > 0$, negative conditional Kaniadakis
$\alpha$-entropy is equivalent to the rescaled implicit FEF inequality. -/
theorem theorem3_repaired_twoQubitWeyl_fef_bound_iff {t : Fin 3 → ℝ}
    (ht : (twoQubitWeyl t).IsDensityMatrix) (hneg_oct : ∀ i : Fin 3, t i ≤ 0) {α : ℝ}
    (hα : 0 < α) :
    Matrix.condKaniadakisEntropy α (twoQubitWeyl t) < 0 ↔
      InformationTheory.kaniadakisKernel α (twoQubitWeyl t).fullyEntangledFraction +
        ∑ i : Fin 3, InformationTheory.kaniadakisKernel α
          ((1 + |t i|) / 2 - (twoQubitWeyl t).fullyEntangledFraction) <
        2 * InformationTheory.kaniadakisKernel α (2⁻¹) := by
  rw [condKaniadakisEntropy_twoQubitWeyl ht hα.ne']
  have hpos : 0 < (2 * α)⁻¹ := inv_pos.mpr (mul_pos two_pos hα)
  have hsum :
      ∑ k : Fin 4, InformationTheory.kaniadakisKernel α (weylBellEig t k) =
        InformationTheory.kaniadakisKernel α (twoQubitWeyl t).fullyEntangledFraction +
          ∑ i : Fin 3, InformationTheory.kaniadakisKernel α
            ((1 + |t i|) / 2 - (twoQubitWeyl t).fullyEntangledFraction) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_three, weylBellEig_zero_eq_fef_of_nonpos hneg_oct,
      weylBellEig_one_eq_of_nonpos hneg_oct, weylBellEig_two_eq_of_nonpos hneg_oct,
      weylBellEig_three_eq_of_nonpos hneg_oct]
    ring
  rw [hsum]
  exact ⟨fun h ↦ sub_lt_zero.mp (pos_iff_neg_of_mul_neg h |>.mp hpos),
    fun h ↦ mul_neg_of_pos_of_neg hpos (sub_lt_zero.mpr h)⟩

/-- **Repaired Implicit FEF Bound for Negative-Correlation Two-Qubit Weyl States**: if
`twoQubitWeyl t` is a density matrix with $t_i \le 0$, $\alpha > 0$, and negative $\alpha$-CQKE,
then its FEF satisfies
$\hat{K}_\alpha(FEF) + \sum_{i=0}^2 \hat{K}_\alpha\bigl(\frac{1 + |t_i|}{2} - FEF\bigr) <
2\hat{K}_\alpha(\frac{1}{2})$. -/
theorem theorem3_repaired_twoQubitWeyl_fef_bound {t : Fin 3 → ℝ}
    (ht : (twoQubitWeyl t).IsDensityMatrix) (hneg_oct : ∀ i : Fin 3, t i ≤ 0) {α : ℝ}
    (hα : 0 < α) (hneg : Matrix.condKaniadakisEntropy α (twoQubitWeyl t) < 0) :
    InformationTheory.kaniadakisKernel α (twoQubitWeyl t).fullyEntangledFraction +
      ∑ i : Fin 3, InformationTheory.kaniadakisKernel α
        ((1 + |t i|) / 2 - (twoQubitWeyl t).fullyEntangledFraction) <
      2 * InformationTheory.kaniadakisKernel α (2⁻¹) :=
  (theorem3_repaired_twoQubitWeyl_fef_bound_iff ht hneg_oct hα).mp hneg

/-- Strictly anisotropic negative-correlation Weyl parameter vector
`![-26569 / 27225, -26575 / 27225, -27215 / 27225]` built from the Pythagorean quadruple
$164^2 + 18^2 + 2^2 + 1^2 = 27225 = 165^2$, whose Bell eigenvalues are exact rational squares. -/
def anisoWeylParam : Fin 3 → ℝ :=
  ![-26569 / 27225, -26575 / 27225, -27215 / 27225]

/-- Definitional expansion of `anisoWeylParam`. -/
theorem anisoWeylParam_def :
    anisoWeylParam = ![-26569 / 27225, -26575 / 27225, -27215 / 27225] := by rfl

private lemma weylBellEig_anisoWeylParam :
    weylBellEig anisoWeylParam 0 = (164 / 165 : ℝ) ^ 2 ∧
    weylBellEig anisoWeylParam 1 = (18 / 165 : ℝ) ^ 2 ∧
    weylBellEig anisoWeylParam 2 = (2 / 165 : ℝ) ^ 2 ∧
    weylBellEig anisoWeylParam 3 = (1 / 165 : ℝ) ^ 2 := by
  simp only [weylBellEig, anisoWeylParam_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.tail_cons, Matrix.head_cons]
  norm_num

private lemma kaniadakisKernel_half_sq {r : ℝ} (hr : 0 < r) :
    InformationTheory.kaniadakisKernel (2⁻¹) (r ^ 2) = r - r ^ 3 := by
  rw [InformationTheory.kaniadakisKernel_of_pos (2⁻¹) (sq_pos_of_pos hr), rpow_half_eq_sqrt,
    rpow_three_halves_of_pos (sq_pos_of_pos hr), Real.sqrt_sq hr.le]
  ring

private lemma isDensityMatrix_anisoWeylParam :
    (twoQubitWeyl anisoWeylParam).IsDensityMatrix := by
  rw [isDensityMatrix_twoQubitWeyl_iff]
  intro k; fin_cases k <;> simp [anisoWeylParam_def] <;> norm_num

private lemma half_lt_two_mul_kaniadakisKernel_half :
    (2⁻¹ : ℝ) < 2 * InformationTheory.kaniadakisKernel (2⁻¹) (2⁻¹) := by
  rw [two_mul_kaniadakisKernel_half_eq_sqrt_half]
  conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma condKaniadakisEntropy_anisoWeylParam_neg :
    Matrix.condKaniadakisEntropy (2⁻¹) (twoQubitWeyl anisoWeylParam) < 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := weylBellEig_anisoWeylParam
  rw [condKaniadakisEntropy_twoQubitWeyl isDensityMatrix_anisoWeylParam (by norm_num),
    Fin.sum_univ_four, h0, h1, h2, h3,
    kaniadakisKernel_half_sq (by norm_num), kaniadakisKernel_half_sq (by norm_num),
    kaniadakisKernel_half_sq (by norm_num), kaniadakisKernel_half_sq (by norm_num)]
  have hsum_lt : ((164 / 165 : ℝ) - (164 / 165) ^ 3) + ((18 / 165) - (18 / 165) ^ 3) +
      ((2 / 165) - (2 / 165) ^ 3) + ((1 / 165) - (1 / 165) ^ 3) < 2⁻¹ := by norm_num
  linarith [half_lt_two_mul_kaniadakisKernel_half]

/-- **Strictly Anisotropic Intended-Domain Inhabitation Witness**: `anisoWeylParam` has pairwise
distinct strictly negative correlation components ($t_0 \neq t_1$, $t_1 \neq t_2$,
$t_0 \neq t_2$), yields a genuine full-rank density matrix `twoQubitWeyl anisoWeylParam`, and has
strictly negative $\alpha$-CQKE at $\alpha = \frac{1}{2}$. -/
theorem exists_anisotropic_twoQubitWeyl_condKaniadakisEntropy_neg :
    (twoQubitWeyl anisoWeylParam).IsDensityMatrix ∧
    (∀ i : Fin 3, anisoWeylParam i < 0) ∧
    Function.Injective anisoWeylParam ∧
    Matrix.condKaniadakisEntropy (2⁻¹) (twoQubitWeyl anisoWeylParam) < 0 := by
  refine ⟨isDensityMatrix_anisoWeylParam, ?_, ?_, condKaniadakisEntropy_anisoWeylParam_neg⟩
  · intro i; fin_cases i <;> simp [anisoWeylParam_def] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [anisoWeylParam_def] at hij ⊢

/-! ### 5. Exception Region 2 & Repaired Theorem 4 (`sn-article.tex:457-501`, `872-883`) -/

/-- Auxiliary Weyl exception threshold $\theta(t) = \max\{2(1 - t_0), 2(1 - t_1), 2(1 - t_2)\}$.
-/
def weylExceptionTheta (t : Fin 3 → ℝ) : ℝ :=
  max (2 * (1 - t 0)) (max (2 * (1 - t 1)) (2 * (1 - t 2)))

/-- Definitional expansion of `weylExceptionTheta`. -/
theorem weylExceptionTheta_def (t : Fin 3 → ℝ) :
    weylExceptionTheta t = max (2 * (1 - t 0)) (max (2 * (1 - t 1)) (2 * (1 - t 2))) := by rfl

/-- The three unscaled sub-dominant Weyl expressions
$(-t_0 + t_1 + t_2 + 1,\; t_0 - t_1 + t_2 + 1,\; t_0 + t_1 - t_2 + 1)$. -/
def weylUnscaledSubEig (t : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-t 0 + t 1 + t 2 + 1, t 0 - t 1 + t 2 + 1, t 0 + t 1 - t 2 + 1]

/-- Definitional expansion of `weylUnscaledSubEig`. -/
theorem weylUnscaledSubEig_def (t : Fin 3 → ℝ) :
    weylUnscaledSubEig t =
      ![-t 0 + t 1 + t 2 + 1, t 0 - t 1 + t 2 + 1, t 0 + t 1 - t 2 + 1] := by rfl

/-- Literal transcription of the Weyl coordinate exception sets $\tilde{J}_i$ defined by
intersecting $J_i$ (requiring $\hat{K}_\alpha'(u_i) > 0$) with $J_i'$ (requiring
$\hat{K}_\alpha'(u_i) = 0$). -/
def weylExceptionRegion2Literal (α : ℝ) (t : Fin 3 → ℝ) (i : Fin 3) : Set ℝ :=
  {s : ℝ |
    let u := weylUnscaledSubEig (Function.update t i s) i
    let θ := weylExceptionTheta (Function.update t i s)
    (u ∈ Set.Icc 0 u ∧
      InformationTheory.kaniadakisKernel α u = InformationTheory.kaniadakisKernel α θ ∧
      0 < deriv (InformationTheory.kaniadakisKernel α) u) ∧
    (u ∈ Set.Icc 0 u ∧
      deriv (InformationTheory.kaniadakisKernel α) u = 0)}

/-- Definitional expansion of `weylExceptionRegion2Literal`. -/
theorem weylExceptionRegion2Literal_def (α : ℝ) (t : Fin 3 → ℝ) (i : Fin 3) :
    weylExceptionRegion2Literal α t i =
      {s : ℝ |
        let u := weylUnscaledSubEig (Function.update t i s) i
        let θ := weylExceptionTheta (Function.update t i s)
        (u ∈ Set.Icc 0 u ∧
          InformationTheory.kaniadakisKernel α u = InformationTheory.kaniadakisKernel α θ ∧
          0 < deriv (InformationTheory.kaniadakisKernel α) u) ∧
        (u ∈ Set.Icc 0 u ∧
          deriv (InformationTheory.kaniadakisKernel α) u = 0)} := by rfl

/-- The literal intersection $\tilde{J}_i = \{s \mid u_i \in J_i \cap J_i'\}$ is identically empty
for all $\alpha$, $t$, and $i$ because $0 < \hat{K}_\alpha'(u_i)$ and $\hat{K}_\alpha'(u_i) = 0$
are mutually exclusive. -/
@[simp, grind =]
theorem weylExceptionRegion2Literal_eq_empty (α : ℝ) (t : Fin 3 → ℝ) (i : Fin 3) :
    weylExceptionRegion2Literal α t i = ∅ := by
  ext s
  simp only [weylExceptionRegion2Literal_def, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, _, hpos⟩, ⟨_, hzero⟩⟩
  linarith

private lemma kaniadakisKernel_half_le_of_le_sq {x r : ℝ} (hr : 0 ≤ r) (hx : x ≤ r ^ 2) :
    InformationTheory.kaniadakisKernel (2⁻¹) x ≤ r := by
  rcases le_or_gt x 0 with hx0 | hx_pos
  · rw [InformationTheory.kaniadakisKernel_of_nonpos (2⁻¹) hx0]; exact hr
  · rw [InformationTheory.kaniadakisKernel_of_pos (2⁻¹) hx_pos, rpow_half_eq_sqrt]
    have h1 : Real.sqrt x ≤ r := by rw [← Real.sqrt_sq hr]; exact Real.sqrt_le_sqrt hx
    have h2 : 0 ≤ x ^ ((1 : ℝ) + 2⁻¹) := Real.rpow_nonneg hx_pos.le _
    linarith

/-- **Anisotropic Negative-Octant Counterexample Refuting Non-Usefulness**: at `anisoWeylParam`
and $\alpha = \frac{1}{2} \in (0, 1)$, `twoQubitWeyl anisoWeylParam` is a strictly anisotropic
negative-correlation density matrix with strictly negative $\alpha$-CQKE satisfying both the
unscaled implicit bound $\sum_i \hat{K}_\alpha(2(1 - |t_i|)) < 2\hat{K}_\alpha(\frac{1}{2})$ and
the rescaled bound $\sum_i \hat{K}_\alpha(\frac{1 - |t_i|}{2}) < 2\hat{K}_\alpha(\frac{1}{2})$
while avoiding `weylExceptionRegion2Literal`, yet `IsTeleportationUseful (twoQubitWeyl
anisoWeylParam)` holds ($FEF = \frac{26896}{27225} > \frac{1}{2}$). -/
theorem counterexample_twoQubitWeyl_theorem4_negative_octant :
    (twoQubitWeyl anisoWeylParam).IsDensityMatrix ∧
    (∀ i : Fin 3, anisoWeylParam i < 0) ∧
    Function.Injective anisoWeylParam ∧
    Matrix.condKaniadakisEntropy (2⁻¹) (twoQubitWeyl anisoWeylParam) < 0 ∧
    (∀ i : Fin 3,
      |anisoWeylParam i| ∉
        weylExceptionRegion2Literal (2⁻¹) (fun j ↦ |anisoWeylParam j|) i) ∧
    (∑ i : Fin 3,
        InformationTheory.kaniadakisKernel (2⁻¹) (2 * (1 - |anisoWeylParam i|))) <
      2 * InformationTheory.kaniadakisKernel (2⁻¹) (2⁻¹) ∧
    (∑ i : Fin 3,
        InformationTheory.kaniadakisKernel (2⁻¹) ((1 - |anisoWeylParam i|) / 2)) <
      2 * InformationTheory.kaniadakisKernel (2⁻¹) (2⁻¹) ∧
    IsTeleportationUseful (twoQubitWeyl anisoWeylParam) := by
  obtain ⟨hdm, hlt0, hinj, hcqke⟩ := exists_anisotropic_twoQubitWeyl_condKaniadakisEntropy_neg
  have hhalf_lt := half_lt_two_mul_kaniadakisKernel_half
  have hu0 : InformationTheory.kaniadakisKernel (2⁻¹) (2 * (1 - |anisoWeylParam 0|)) ≤
      37 / 165 := kaniadakisKernel_half_le_of_le_sq (by norm_num)
    (by simp [anisoWeylParam_def]; norm_num)
  have hu1 : InformationTheory.kaniadakisKernel (2⁻¹) (2 * (1 - |anisoWeylParam 1|)) ≤
      37 / 165 := kaniadakisKernel_half_le_of_le_sq (by norm_num)
    (by simp [anisoWeylParam_def]; norm_num)
  have hu2 : InformationTheory.kaniadakisKernel (2⁻¹) (2 * (1 - |anisoWeylParam 2|)) ≤
      5 / 165 := kaniadakisKernel_half_le_of_le_sq (by norm_num)
    (by simp [anisoWeylParam_def]; norm_num)
  have hr0 : InformationTheory.kaniadakisKernel (2⁻¹) ((1 - |anisoWeylParam 0|) / 2) ≤
      19 / 165 := kaniadakisKernel_half_le_of_le_sq (by norm_num)
    (by simp [anisoWeylParam_def]; norm_num)
  have hr1 : InformationTheory.kaniadakisKernel (2⁻¹) ((1 - |anisoWeylParam 1|) / 2) ≤
      19 / 165 := kaniadakisKernel_half_le_of_le_sq (by norm_num)
    (by simp [anisoWeylParam_def]; norm_num)
  have hr2 : InformationTheory.kaniadakisKernel (2⁻¹) ((1 - |anisoWeylParam 2|) / 2) ≤
      3 / 165 := kaniadakisKernel_half_le_of_le_sq (by norm_num)
    (by simp [anisoWeylParam_def]; norm_num)
  have huseful : IsTeleportationUseful (twoQubitWeyl anisoWeylParam) := by
    rw [isTeleportationUseful_fin_two_iff,
      ← weylBellEig_zero_eq_fef_of_nonpos (fun i ↦ (hlt0 i).le),
      weylBellEig_anisoWeylParam.1]
    norm_num
  refine ⟨hdm, hlt0, hinj, hcqke, fun i ↦ by simp, ?_, ?_, huseful⟩
  · rw [Fin.sum_univ_three]; linarith
  · rw [Fin.sum_univ_three]; linarith

/-- **Repaired Teleportation Usefulness Theorem for General Two-Qubit Weyl States**: for **every**
two-qubit Weyl density matrix `twoQubitWeyl t` (with arbitrary correlation signs on
$t \in \mathbb{R}^3$) and every $\alpha > 0$, if `Matrix.condKaniadakisEntropy α (twoQubitWeyl t)
< 0`, then `IsTeleportationUseful (twoQubitWeyl t)` ($FEF(\rho_2^{\mathrm{weyl}}(t)) >
\frac{1}{2}$), and in particular `twoQubitWeyl t` is entangled. -/
theorem theorem4_repaired_twoQubitWeyl_isTeleportationUseful {t : Fin 3 → ℝ}
    (ht : (twoQubitWeyl t).IsDensityMatrix) {α : ℝ} (hα : 0 < α)
    (hneg : Matrix.condKaniadakisEntropy α (twoQubitWeyl t) < 0) :
    IsTeleportationUseful (twoQubitWeyl t) := by
  rw [isTeleportationUseful_fin_two_iff]
  by_contra hnot_gt
  push Not at hnot_gt
  have hnonneg : 0 ≤ Matrix.condKaniadakisEntropy α (twoQubitWeyl t) := by
    refine ht.condKaniadakisEntropy_nonneg_of_eigenvalues_le ?_ hα.le fun p ↦ ?_
    · simp
    · simpa using (eigenvalues_twoQubitWeyl_le_fef ht.isHermitian p).trans hnot_gt
  linarith

/-- **Repaired Teleportation Kernel Bound for General Two-Qubit Weyl States**: for every two-qubit
Weyl density matrix `twoQubitWeyl t` and every $\alpha \in (0, 1)$, negative $\alpha$-CQKE implies
$\hat{K}_\alpha(FEF(\rho_2^{\mathrm{weyl}}(t))) < \hat{K}_\alpha(\frac{1}{2})$. -/
theorem theorem4_repaired_twoQubitWeyl_kernel_lt_half {t : Fin 3 → ℝ}
    (ht : (twoQubitWeyl t).IsDensityMatrix) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (twoQubitWeyl t) < 0) :
    InformationTheory.kaniadakisKernel α (twoQubitWeyl t).fullyEntangledFraction <
      InformationTheory.kaniadakisKernel α (2⁻¹) := by
  have hgt : (2⁻¹ : ℝ) < (twoQubitWeyl t).fullyEntangledFraction :=
    isTeleportationUseful_fin_two_iff.mp
      (theorem4_repaired_twoQubitWeyl_isTeleportationUseful ht hα.1 hneg)
  exact InformationTheory.strictAntiOn_kaniadakisKernel_Ici_half hα (Set.mem_Ici.mpr le_rfl)
    hgt.le hgt

end Papers.arxiv_2510_07241

end

end
