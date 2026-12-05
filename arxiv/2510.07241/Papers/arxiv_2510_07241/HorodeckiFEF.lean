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
public import TauCeti.RepresentationTheory.SU2.Adjoint
import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Section 2.4: Horodecki's Two-Qubit Fully Entangled Fraction Formula (Eq. 17)

This module formalizes Section 2.4 (`sn-article.tex:277-291`, Equation (17)) of Narayan S Iyer and
Shraddha Sharma, *Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit
bounds*, `arXiv:2510.07241v1` (`sn-article.tex`).

## Main declarations

- `bellDiagSign`: the correlation tensor $\mathrm{diag}(1, -1, 1) \in O^-(3)$ of
  $|\psi_2^+\rangle\langle\psi_2^+|$.
- `re_trace_localUnitaryBellProj_mul_eq_correlationTensor` and
  `fullyEntangledFraction_eq_sSup_orthogonal_det_neg_one`: exact variational characterization
  $FEF(\rho) = \sup_{O \in O^-(3)} \frac{1}{4}\bigl(1 + \mathrm{Tr}(O T)\bigr)$.
- `fullyEntangledFraction_eq_correlationTensor_trace_sqrt_of_det_nonpos`: Horodecki's closed-form
  formula $FEF(\rho) = \frac{1}{4}\bigl(1 + \mathrm{Tr}\sqrt{T^\top T}\bigr)$ (eq. 17) when
  $\det T \le 0$.
- `exists_twoQubit_isDensityMatrix_fullyEntangledFraction_ne_trace_sqrt`: genuine density-matrix
  counterexample showing eq. (17) fails when $\det T > 0$ ($\rho = \mathrm{blochFanoTwoQubit}\ 0\
  0\ (\frac{1}{3} I_3)$ has $\det T = \frac{1}{27} > 0$ and $FEF = \frac{1}{3} \neq \frac{1}{2}$).

All results in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07241

open scoped BigOperators ComplexOrder Kronecker Matrix

/-- The diagonal reflection matrix $\mathrm{diag}(1, -1, 1) \in O^-(3)$, which is the correlation
tensor of the canonical two-qubit maximally entangled state $|\psi_2^+\rangle\langle\psi_2^+|$. -/
def bellDiagSign : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1, 1]

/-- Definitional expansion of `bellDiagSign`. -/
theorem bellDiagSign_def : bellDiagSign = Matrix.diagonal ![1, -1, 1] := by rfl

private lemma mem_orthogonalGroup_fin_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} :
    M ∈ Matrix.orthogonalGroup n ℝ ↔ Mᵀ * M = 1 ∧ M * Mᵀ = 1 := by
  constructor
  · intro hM
    exact ⟨by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using Matrix.mem_unitaryGroup_iff'.mp hM,
      by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using Matrix.mem_unitaryGroup_iff.mp hM⟩
  · rintro ⟨_, hMMT⟩
    exact Matrix.mem_unitaryGroup_iff.mpr
      (by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hMMT)

private lemma transpose_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M ∈ Matrix.orthogonalGroup n ℝ) :
    Mᵀ ∈ Matrix.orthogonalGroup n ℝ := by
  obtain ⟨h1, h2⟩ := mem_orthogonalGroup_fin_iff.mp hM
  exact mem_orthogonalGroup_fin_iff.mpr ⟨by simpa using h2, by simpa using h1⟩

private lemma det_eq_one_or_neg_one_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M ∈ Matrix.orthogonalGroup n ℝ) : M.det = 1 ∨ M.det = -1 := by
  have hsq : M.det ^ 2 = 1 := by
    have := congrArg Matrix.det (mem_orthogonalGroup_fin_iff.mp hM).1
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using this
  exact sq_eq_one_iff.mp hsq

private lemma bellDiagSign_transpose : bellDiagSignᵀ = bellDiagSign := by
  rw [bellDiagSign_def, Matrix.diagonal_transpose]

private lemma bellDiagSign_mul_self : bellDiagSign * bellDiagSign = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bellDiagSign_def]

private lemma bellDiagSign_mem_orthogonalGroup :
    bellDiagSign ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  mem_orthogonalGroup_fin_iff.mpr
    ⟨by rw [bellDiagSign_transpose, bellDiagSign_mul_self],
      by rw [bellDiagSign_transpose, bellDiagSign_mul_self]⟩

private lemma det_bellDiagSign : bellDiagSign.det = -1 := by
  rw [bellDiagSign_def, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num

private lemma conjTranspose_kronecker_complex_hor {m n : Type*} (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]

private lemma one_fin_two_prod_eq_kronecker :
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
  by_cases h1 : r₁ = s₁ <;> by_cases h2 : r₂ = s₂ <;> simp [Matrix.one_apply, h1, h2]

private lemma sum_kronecker_left_hor {ι m n : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ)
    (B : Matrix n n ℂ) : (∑ k ∈ s, f k) ⊗ₖ B = ∑ k ∈ s, (f k ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma maxEntangledProj_fin_two_eq_blochFano :
    Matrix.maxEntangledProj (Fin 2) = blochFanoTwoQubit 0 0 bellDiagSign := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [Matrix.maxEntangledProj_apply, blochFanoTwoQubit_def, bellDiagSign_def,
      Fin.sum_univ_three, pauliBasis_zero, pauliBasis_one, pauliBasis_two,
      TauCeti.pauli_apply] <;>
    norm_num

private lemma localUnitaryBellProj_eq_blochFano (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.localUnitaryBellProj U =
      blochFanoTwoQubit 0 0 (TauCeti.pauliRotation U * bellDiagSign) := by
  have hU_unit : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hrot (k : Fin 3) :
      U.1 * pauliBasis k * U.1ᴴ =
        ∑ i : Fin 3, (TauCeti.pauliRotation U i k : ℂ) • pauliBasis i := by
    have hp := TauCeti.pauli_pauliRotation_mulVec (U := U) (Pi.single k 1)
    rw [pauli_eq_sum_pauliBasis, Matrix.mulVec_single_one, Matrix.star_eq_conjTranspose,
      ← pauliBasis_def] at hp
    exact hp.symm
  rw [Matrix.localUnitaryBellProj_def, maxEntangledProj_fin_two_eq_blochFano,
    blochFanoTwoQubit_def, blochFanoTwoQubit_def]
  simp only [map_zero, Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  have h1 :
      (U.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * 1 *
          (U.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = 1 := by
    rw [Matrix.mul_one, one_fin_two_prod_eq_kronecker, conjTranspose_kronecker_complex_hor,
      ← Matrix.mul_kronecker_mul, hU_unit, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [h1]
  congr 1
  have hdiag :
      (∑ x : Fin 3, ∑ y : Fin 3,
          (bellDiagSign x y : ℂ) •
            ((U.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (pauliBasis x ⊗ₖ pauliBasis y) *
              (U.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ)) =
        ∑ k : Fin 3, (bellDiagSign k k : ℂ) •
          ((U.1 * pauliBasis k * U.1ᴴ) ⊗ₖ pauliBasis k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [conjTranspose_kronecker_complex_hor, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    · intro y _ hy
      have h0 : bellDiagSign k y = 0 := by simp [bellDiagSign_def, hy.symm]
      simp [h0]
    · simp
  rw [hdiag]
  simp_rw [hrot, sum_kronecker_left_hor, Matrix.smul_kronecker, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul_entry :
      (TauCeti.pauliRotation U * bellDiagSign) i j =
        bellDiagSign j j * TauCeti.pauliRotation U i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · ring
    · intro k _ hk
      have h0 : bellDiagSign k j = 0 := by simp [bellDiagSign_def, hk]
      simp [h0]
    · simp
  rw [hmul_entry]; push_cast; rfl

/-- **Two-Qubit Bell Overlap Identity**: for any Hermitian trace-$1$ two-qubit matrix $\rho$ and
local unitary $U \in U(2)$, $\mathrm{Re}\,\mathrm{Tr}(|\psi_U\rangle\langle\psi_U|\,\rho) =
\frac{1}{4}\bigl(1 + \mathrm{Tr}(\mathrm{bellDiagSign} \cdot R(U)^\top \cdot T)\bigr)$. -/
theorem re_trace_localUnitaryBellProj_mul_eq_correlationTensor
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hH : ρ.IsHermitian) (htr : ρ.trace = 1)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    RCLike.re ((Matrix.localUnitaryBellProj U * ρ).trace) = (4 : ℝ)⁻¹ *
      (1 + (bellDiagSign * (TauCeti.pauliRotation U)ᵀ * correlationTensor ρ).trace) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.pauliRotation U * bellDiagSign
  let σ := blochFanoTwoQubit (blochVecA ρ) (blochVecB ρ) (correlationTensor ρ)
  conv_lhs => rw [eq_blochFanoTwoQubit hH htr, localUnitaryBellProj_eq_blochFano U]
  change RCLike.re ((blochFanoTwoQubit 0 0 M * σ).trace) = _
  rw [blochFanoTwoQubit_def 0 0 M]
  simp only [map_zero, Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero, Matrix.smul_mul,
    Matrix.add_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum,
    Matrix.one_mul, σ, trace_blochFanoTwoQubit]
  have hre_term (i j : Fin 3) :
      RCLike.re (((M i j : ℂ) • ((pauliBasis i ⊗ₖ pauliBasis j) *
        blochFanoTwoQubit (blochVecA ρ) (blochVecB ρ) (correlationTensor ρ)).trace)) =
        M i j * correlationTensor ρ i j := by
    rw [smul_eq_mul, show RCLike.re (((M i j : ℂ) * ((pauliBasis i ⊗ₖ pauliBasis j) *
      blochFanoTwoQubit (blochVecA ρ) (blochVecB ρ) (correlationTensor ρ)).trace)) =
      M i j * RCLike.re (((pauliBasis i ⊗ₖ pauliBasis j) *
        blochFanoTwoQubit (blochVecA ρ) (blochVecB ρ) (correlationTensor ρ)).trace) by simp,
      ← correlationTensor_apply, correlationTensor_blochFanoTwoQubit]
  have h4 (z : ℂ) : RCLike.re ((4 : ℂ)⁻¹ • z) = (4 : ℝ)⁻¹ * RCLike.re z := by
    rw [smul_eq_mul, show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num]; simp
  rw [h4, map_add, RCLike.one_re, map_sum]
  congr 1; congr 1
  simp_rw [map_sum, hre_term]
  have hMT : Mᵀ = bellDiagSign * (TauCeti.pauliRotation U)ᵀ := by
    rw [Matrix.transpose_mul, bellDiagSign_transpose]
  rw [← hMT, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]; rw [Finset.sum_comm]

/-- **Exact $O^-(3)$ Variational Characterization of Two-Qubit FEF**: for any Hermitian trace-$1$
two-qubit matrix $\rho$, $FEF(\rho)$ equals the supremum of $\frac{1}{4}(1 + \mathrm{Tr}(O T))$
over all orthogonal matrices $O \in O(3)$ of determinant $-1$. -/
theorem fullyEntangledFraction_eq_sSup_orthogonal_det_neg_one
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ρ.fullyEntangledFraction =
      sSup ((fun O : {M : Matrix (Fin 3) (Fin 3) ℝ //
          M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.det = -1} ↦
        (4 : ℝ)⁻¹ * (1 + (O.1 * correlationTensor ρ).trace)) '' Set.univ) := by
  rw [Matrix.fullyEntangledFraction_def]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨⟨bellDiagSign * (TauCeti.pauliRotation U)ᵀ,
      Submonoid.mul_mem _ bellDiagSign_mem_orthogonalGroup
        (transpose_mem_orthogonalGroup (TauCeti.pauliRotation_mem_orthogonalGroup (U := U))),
      by rw [Matrix.det_mul, det_bellDiagSign, Matrix.det_transpose,
        TauCeti.det_pauliRotation (U := U), mul_one]⟩,
      (re_trace_localUnitaryBellProj_mul_eq_correlationTensor hH htr U).symm⟩
  · rintro ⟨⟨M, hM_orth, hM_det⟩, rfl⟩
    have hSO_orth : bellDiagSign * M ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ bellDiagSign_mem_orthogonalGroup hM_orth
    have hSO_det : (bellDiagSign * M).det = 1 := by
      rw [Matrix.det_mul, det_bellDiagSign, hM_det]; norm_num
    obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective
      ⟨(bellDiagSign * M)ᵀ, Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨transpose_mem_orthogonalGroup hSO_orth, by rw [Matrix.det_transpose, hSO_det]⟩⟩
    let U : Matrix.unitaryGroup (Fin 2) ℂ :=
      Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g
    have hrot : TauCeti.pauliRotation U = (bellDiagSign * M)ᵀ := by
      have h1 := TauCeti.SU2.coe_toSO3 g; rw [hg] at h1; exact h1.symm
    have hM_eq : bellDiagSign * (TauCeti.pauliRotation U)ᵀ = M := by
      rw [hrot, Matrix.transpose_transpose, ← Matrix.mul_assoc, bellDiagSign_mul_self,
        Matrix.one_mul]
    exact ⟨U, by rw [re_trace_localUnitaryBellProj_mul_eq_correlationTensor hH htr U, hM_eq]⟩

private lemma diag_le_one_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i : n) : Q i i ≤ 1 := by
  have hrow : ∑ j : n, Q i j ^ 2 = 1 := by
    have := congrArg (fun M ↦ M i i) (mem_orthogonalGroup_fin_iff.mp hQ).2
    simpa [Matrix.mul_apply, sq] using this
  have hsq : Q i i ^ 2 ≤ 1 := by
    rw [← hrow]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (Q i j)) (Finset.mem_univ i)
  nlinarith

private lemma fullSVD_sigmaMatrix_eq_diagonal (D : Matrix.FullSVD 3 3) :
    D.sigmaMatrix = Matrix.diagonal (fun i : Fin 3 ↦ D.s ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.FullSVD.sigmaMatrix_apply]; rfl

private lemma trace_cfc_sqrt_transpose_mul_self_eq_sum_svd (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (cfc Real.sqrt (Tᵀ * T)).trace =
      ∑ i : Fin 3, (Matrix.canonicalFullSVD T).s ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩ := by
  let D := Matrix.canonicalFullSVD T
  let s : Fin 3 → ℝ := fun i ↦ D.s ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩
  obtain ⟨hU, hV, hs0, _, hT⟩ := (Matrix.FullSVD.isFullSVD_iff D T).mp
    (Matrix.isFullSVD_canonicalFullSVD T)
  have hUTU : D.Uᵀ * D.U = 1 := (mem_orthogonalGroup_fin_iff.mp hU).1
  have hTT : Tᵀ * T = D.V * Matrix.diagonal (fun i : Fin 3 ↦ s i * s i) * D.Vᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hT, Matrix.FullSVD.eval_def,
      fullSVD_sigmaMatrix_eq_diagonal D, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have hassoc : D.V * (Matrix.diagonal s * D.Uᵀ) * (D.U * Matrix.diagonal s * D.Vᵀ) =
        D.V * (Matrix.diagonal s * (D.Uᵀ * D.U) * Matrix.diagonal s) * D.Vᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hUTU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hVT : D.Vᴴ * D.V = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact (mem_orthogonalGroup_fin_iff.mp hV).1
  rw [hTT, Matrix.cfc_conj_of_conjTranspose_mul_self (𝕜 := ℝ) hVT Real.sqrt_zero _,
    Matrix.trace_conj_of_conjTranspose_mul_self (𝕜 := ℝ) hVT]
  let Msq : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun i : Fin 3 ↦ s i * s i)
  have hMsq : Msq.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  have hdiag_i (i : Fin 3) : (cfc Real.sqrt Msq) i i = s i := by
    let ei : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single i 1)
    have hei : Matrix.toEuclideanLin Msq ei = (s i * s i : ℝ) • ei := by
      ext j; simp [Matrix.toLpLin_apply, ei, Msq]
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp i)
      (hMsq.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.sqrt hei)
    refine Eq.trans (by simpa [Matrix.toLpLin_apply, ei, Matrix.mulVec_single_one] using hi) ?_
    exact Real.sqrt_mul_self (hs0 ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩)
  rw [Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ hdiag_i i

/-- **Horodecki's Two-Qubit FEF Formula ($\det T \le 0$, Equation (17))**: for any Hermitian
trace-$1$ two-qubit matrix $\rho$ whose correlation tensor $T$ satisfies $\det T \le 0$,
$FEF(\rho) = \frac{1}{4}\bigl(1 + \mathrm{Tr}\sqrt{T^\top T}\bigr)$. -/
theorem fullyEntangledFraction_eq_correlationTensor_trace_sqrt_of_det_nonpos
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hH : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hdet : (correlationTensor ρ).det ≤ 0) :
    ρ.fullyEntangledFraction =
      (4 : ℝ)⁻¹ * (1 + (cfc Real.sqrt ((correlationTensor ρ)ᵀ * correlationTensor ρ)).trace) := by
  let T := correlationTensor ρ
  let D := Matrix.canonicalFullSVD T
  let s : Fin 3 → ℝ := fun i ↦ D.s ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩
  obtain ⟨hU, hV, hs0_raw, hanti, hT⟩ := (Matrix.FullSVD.isFullSVD_iff D T).mp
    (Matrix.isFullSVD_canonicalFullSVD T)
  have hs0 (i : Fin 3) : 0 ≤ s i := hs0_raw ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩
  have hT_diag : T = D.U * Matrix.diagonal s * D.Vᵀ := by
    rw [hT, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal D]
  rw [trace_cfc_sqrt_transpose_mul_self_eq_sum_svd T,
    fullyEntangledFraction_eq_sSup_orthogonal_det_neg_one hH htr]
  change _ = (4 : ℝ)⁻¹ * (1 + ∑ i : Fin 3, s i)
  have hub :
      ∀ O : {M : Matrix (Fin 3) (Fin 3) ℝ // M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.det = -1},
        (4 : ℝ)⁻¹ * (1 + (O.1 * T).trace) ≤ (4 : ℝ)⁻¹ * (1 + ∑ i : Fin 3, s i) := by
    intro O
    have hQ : D.Vᵀ * O.1 * D.U ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_orthogonalGroup hV) O.2.1) hU
    have htr_OT : (O.1 * T).trace = ∑ i : Fin 3, (D.Vᵀ * O.1 * D.U) i i * s i := by
      rw [hT_diag, show O.1 * (D.U * Matrix.diagonal s * D.Vᵀ) =
        (O.1 * D.U * Matrix.diagonal s) * D.Vᵀ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    have hle_sum : (O.1 * T).trace ≤ ∑ i : Fin 3, s i := by
      rw [htr_OT]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [diag_le_one_of_mem_orthogonalGroup hQ i, hs0 i]
    linarith
  have hattain :
      ∃ O : {M : Matrix (Fin 3) (Fin 3) ℝ // M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.det = -1},
        (4 : ℝ)⁻¹ * (1 + (O.1 * T).trace) = (4 : ℝ)⁻¹ * (1 + ∑ i : Fin 3, s i) := by
    let O₀ : Matrix (Fin 3) (Fin 3) ℝ := D.V * D.Uᵀ
    have hO₀_orth : O₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ hV (transpose_mem_orthogonalGroup hU)
    have hUTU : D.Uᵀ * D.U = 1 := (mem_orthogonalGroup_fin_iff.mp hU).1
    have hVTV : D.Vᴴ * D.V = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (mem_orthogonalGroup_fin_iff.mp hV).1
    rcases det_eq_one_or_neg_one_of_orthogonal hO₀_orth with hdet1 | hdet_neg
    · have hUV_det : D.U.det * D.V.det = 1 := by
        simpa [O₀, Matrix.det_mul, Matrix.det_transpose, mul_comm] using hdet1
      have hprod_nonpos : s 0 * s 1 * s 2 ≤ 0 := by
        have hT_nonpos : T.det ≤ 0 := hdet
        have hT_det : T.det = (D.U.det * D.V.det) * (s 0 * s 1 * s 2) := by
          rw [hT_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
            Fin.prod_univ_three]; ring
        rw [hUV_det, one_mul] at hT_det; linarith
      have hprod_zero : s 0 * s 1 * s 2 = 0 :=
        le_antisymm hprod_nonpos (mul_nonneg (mul_nonneg (hs0 0) (hs0 1)) (hs0 2))
      have hs2_zero : s 2 = 0 := by
        rcases mul_eq_zero.mp hprod_zero with h01 | h2
        · rcases mul_eq_zero.mp h01 with h0 | h1
          · have hle : s 2 ≤ s 0 :=
              hanti (by decide : (⟨0, by decide⟩ : Fin (min 3 3)) ≤ ⟨2, by decide⟩)
            linarith [hs0 2]
          · have hle : s 2 ≤ s 1 :=
              hanti (by decide : (⟨1, by decide⟩ : Fin (min 3 3)) ≤ ⟨2, by decide⟩)
            linarith [hs0 2]
        · exact h2
      let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
      have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
        refine mem_orthogonalGroup_fin_iff.mpr ⟨?_, ?_⟩ <;>
          (ext i j; fin_cases i <;> fin_cases j <;> simp [J])
      have hJ_det : J.det = -1 := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
      let O₁ : Matrix (Fin 3) (Fin 3) ℝ := D.V * J * D.Uᵀ
      have hO₁_orth : O₁ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
        Submonoid.mul_mem _ (Submonoid.mul_mem _ hV hJ_orth) (transpose_mem_orthogonalGroup hU)
      have hO₁_det : O₁.det = -1 := by
        calc
          O₁.det = (D.U.det * D.V.det) * J.det := by
            simp only [O₁, Matrix.det_mul, Matrix.det_transpose]; ring
          _ = -1 := by rw [hUV_det, hJ_det, one_mul]
      refine ⟨⟨O₁, hO₁_orth, hO₁_det⟩, ?_⟩
      have htr_O₁ : (O₁ * T).trace = ∑ i : Fin 3, s i := by
        rw [hT_diag]
        have hcalc : O₁ * (D.U * Matrix.diagonal s * D.Vᵀ) =
            D.V * (J * Matrix.diagonal s) * D.Vᴴ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
          simp only [O₁, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc D.Uᵀ D.U, hUTU, Matrix.one_mul]
        rw [hcalc, Matrix.trace_conj_of_conjTranspose_mul_self (𝕜 := ℝ) hVTV]
        simp [J, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three,
          hs2_zero]
      rw [htr_O₁]
    · refine ⟨⟨O₀, hO₀_orth, hdet_neg⟩, ?_⟩
      have htr_O₀ : (O₀ * T).trace = ∑ i : Fin 3, s i := by
        rw [hT_diag]
        have hcalc : O₀ * (D.U * Matrix.diagonal s * D.Vᵀ) =
            D.V * Matrix.diagonal s * D.Vᴴ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
          simp only [O₀, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc D.Uᵀ D.U, hUTU, Matrix.one_mul]
        rw [hcalc, Matrix.trace_conj_of_conjTranspose_mul_self (𝕜 := ℝ) hVTV,
          Matrix.trace_diagonal]
      rw [htr_O₀]
  obtain ⟨O_star, hO_star⟩ := hattain
  refine le_antisymm (csSup_le ⟨_, ⟨O_star, trivial, rfl⟩⟩
    (by rintro _ ⟨O, _, rfl⟩; exact hub O)) ?_
  rw [← hO_star]
  exact le_csSup ⟨(4 : ℝ)⁻¹ * (1 + ∑ i : Fin 3, s i), by rintro _ ⟨O, _, rfl⟩; exact hub O⟩
    ⟨O_star, trivial, rfl⟩

private lemma trace_le_one_of_orthogonal_det_neg_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : M.det = -1) : M.trace ≤ 1 := by
  have hMTM : Mᵀ * M = 1 := (mem_orthogonalGroup_fin_iff.mp hM).1
  have hdet_add_one : (M + 1).det = 0 := by
    have h1 : (Mᵀ * (M + 1)).det = (M + 1)ᵀ.det := by
      rw [Matrix.mul_add, hMTM, Matrix.mul_one, Matrix.transpose_add, Matrix.transpose_one,
        add_comm]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, hdet] at h1
    linarith
  obtain ⟨w, hw0, hMw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_add_one
  have hMw : M *ᵥ w = -w :=
    eq_neg_of_add_eq_zero_left (by simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hMw0)
  have hnorm_pos : 0 < w ⬝ᵥ w := by
    have hnonneg : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
    rcases hnonneg.eq_or_lt with hzero | hpos
    · exfalso; apply hw0
      have hw00 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      have hw01 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      have hw02 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      ext i; fin_cases i <;> assumption
    · simpa [dotProduct, Fin.sum_univ_three, sq] using hpos
  let v : Fin 3 → ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹ • w
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hdot_smul : v ⬝ᵥ v = ((Real.sqrt (w ⬝ᵥ w))⁻¹) ^ 2 * (w ⬝ᵥ w) := by
      simp only [v, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdot_smul, inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  have hMv : M *ᵥ v = -v := by simp [v, Matrix.mulVec_smul, hMw]
  let H : Matrix (Fin 3) (Fin 3) ℝ := 1 - (2 : ℝ) • Matrix.vecMulVec v v
  have hnonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (M i j - H i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hM_sq : ∑ i : Fin 3, ∑ j : Fin 3, M i j ^ 2 = 3 := by
    have htr1 : (Mᵀ * M).trace = 3 := by rw [hMTM]; simp
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three] at htr1 ⊢
    nlinarith
  have hvv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv_norm
  have hH_sq : ∑ i : Fin 3, ∑ j : Fin 3, H i j ^ 2 = 3 := by
    simp only [H, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    norm_num; nlinarith [hvv]
  have hMH : ∑ i : Fin 3, ∑ j : Fin 3, M i j * H i j = M.trace + 2 := by
    have h0 : M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2 = -v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hMv 0
    have h1 : M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2 = -v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hMv 1
    have h2 : M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2 = -v 2 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hMv 2
    simp only [H, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    norm_num; linear_combination -(2 * v 0) * h0 - (2 * v 1) * h1 - (2 * v 2) * h2 + 2 * hvv
  have hexpand :
      ∑ i : Fin 3, ∑ j : Fin 3, (M i j - H i j) ^ 2 =
        (∑ i : Fin 3, ∑ j : Fin 3, M i j ^ 2) + (∑ i : Fin 3, ∑ j : Fin 3, H i j ^ 2) -
          2 * ∑ i : Fin 3, ∑ j : Fin 3, M i j * H i j := by
    simp only [Fin.sum_univ_three]; ring
  linarith

/-- **Counterexample to Horodecki's Trace-Sqrt Formula ($\det T > 0$)**: the isotropic symmetric
triplet state $\rho = \mathrm{blochFanoTwoQubit}\ 0\ 0\ (\frac{1}{3} I_3)$ is a two-qubit density
matrix with $\det T = \frac{1}{27} > 0$ and $FEF(\rho) = \frac{1}{3} \neq \frac{1}{2} =
\frac{1}{4}(1 + \mathrm{Tr}\sqrt{T^\top T})$. -/
theorem exists_twoQubit_isDensityMatrix_fullyEntangledFraction_ne_trace_sqrt :
    ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix ∧
      0 < (correlationTensor ρ).det ∧
      ρ.fullyEntangledFraction = 3⁻¹ ∧
      (4 : ℝ)⁻¹ * (1 + (cfc Real.sqrt ((correlationTensor ρ)ᵀ * correlationTensor ρ)).trace) =
        2⁻¹ ∧
      ρ.fullyEntangledFraction ≠ (4 : ℝ)⁻¹ *
        (1 + (cfc Real.sqrt ((correlationTensor ρ)ᵀ * correlationTensor ρ)).trace) := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := (3⁻¹ : ℝ) • 1
  let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := blochFanoTwoQubit 0 0 T
  have hρ_herm : ρ.IsHermitian := isHermitian_blochFanoTwoQubit 0 0 T
  have hρ_tr : ρ.trace = 1 := trace_blochFanoTwoQubit 0 0 T
  have hρ_psd : ρ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hρ_herm, fun x ↦ ?_⟩
    let s : ℂ := x (0, 1) + x (1, 0)
    have hquad :
        star x ⬝ᵥ (ρ *ᵥ x) =
          (3 : ℂ)⁻¹ * (star (x (0, 0)) * x (0, 0) + star (x (1, 1)) * x (1, 1)) +
            (6 : ℂ)⁻¹ * (star s * s) := by
      simp [ρ, T, blochFanoTwoQubit_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fin.sum_univ_three, pauliBasis_zero, pauliBasis_one, pauliBasis_two, TauCeti.pauli_apply,
        s]; ring
    rw [hquad]
    have h3 : (0 : ℂ) ≤ (3 : ℂ)⁻¹ := by
      rw [← RCLike.ofReal_ofNat (K := ℂ) 3, ← RCLike.ofReal_inv, RCLike.ofReal_nonneg]; norm_num
    have h6 : (0 : ℂ) ≤ (6 : ℂ)⁻¹ := by
      rw [← RCLike.ofReal_ofNat (K := ℂ) 6, ← RCLike.ofReal_inv, RCLike.ofReal_nonneg]; norm_num
    exact add_nonneg
      (mul_nonneg h3 (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)))
      (mul_nonneg h6 (star_mul_self_nonneg s))
  have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hρ_psd, hρ_tr⟩
  have hT_eq : correlationTensor ρ = T := correlationTensor_blochFanoTwoQubit 0 0 T
  have hdet_pos : 0 < (correlationTensor ρ).det := by rw [hT_eq]; simp [T]
  have hFEF : ρ.fullyEntangledFraction = 3⁻¹ := by
    rw [fullyEntangledFraction_eq_sSup_orthogonal_det_neg_one hρ_herm hρ_tr, hT_eq]
    have hub :
        ∀ O : {M : Matrix (Fin 3) (Fin 3) ℝ // M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.det = -1},
          (4 : ℝ)⁻¹ * (1 + (O.1 * T).trace) ≤ 3⁻¹ := by
      intro O
      have htrO : (O.1 * T).trace = 3⁻¹ * O.1.trace := by simp [T, Matrix.trace_smul]
      linarith [trace_le_one_of_orthogonal_det_neg_one O.2.1 O.2.2]
    let O_bell :
        {M : Matrix (Fin 3) (Fin 3) ℝ // M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.det = -1} :=
      ⟨bellDiagSign, bellDiagSign_mem_orthogonalGroup, det_bellDiagSign⟩
    have hattain : (4 : ℝ)⁻¹ * (1 + (O_bell.1 * T).trace) = 3⁻¹ := by
      simp [O_bell, T, bellDiagSign_def, Matrix.trace_smul, Matrix.trace_diagonal,
        Fin.sum_univ_three]; norm_num
    refine le_antisymm (csSup_le ⟨_, ⟨O_bell, trivial, rfl⟩⟩
      (by rintro _ ⟨O, _, rfl⟩; exact hub O)) ?_
    rw [← hattain]
    exact le_csSup ⟨3⁻¹, by rintro _ ⟨O, _, rfl⟩; exact hub O⟩ ⟨O_bell, trivial, rfl⟩
  have hsqrt :
      (4 : ℝ)⁻¹ * (1 + (cfc Real.sqrt ((correlationTensor ρ)ᵀ * correlationTensor ρ)).trace) =
        2⁻¹ := by
    rw [hT_eq]
    have hTT : Tᵀ * T = algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) (9⁻¹ : ℝ) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [T] <;> norm_num
    rw [hTT, cfc_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    have hs9 : Real.sqrt (9⁻¹ : ℝ) = 3⁻¹ := by
      rw [show (9⁻¹ : ℝ) = (3⁻¹ : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs9]; norm_num
  exact ⟨ρ, hρ_dm, hdet_pos, hFEF, hsqrt, by rw [hFEF, hsqrt]; norm_num⟩

end Papers.arxiv_2510_07241

end

end
