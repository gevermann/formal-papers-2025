module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Papers.arxiv_2512_14871.Blocks
public import Papers.arxiv_2512_14871.SylvesterBlocks
public import Papers.arxiv_2512_14871.ToeplitzDefs
public import TauCeti.Analysis.Matrix.Exponential.Block

/-!
# Normal-Form Skew-Symmetry, Sylvester Transition Matrices, and Generic Isotropy Splitting

Skew-symmetry of the canonical normal-form blocks `K_m(λ)` and `L_n`, complex orthogonality of
`±exp(M)` for skew-symmetric `M`, invertibility, Jordan/exponential similarity identities, and Gram
matrices `(S_α⁻¹)ᵀ S_α⁻¹` for the transition matrices `S_α = R_α P_α` (`(4.16)`, `(4.22)`,
`(4.33)`, `(4.36)`, `(4.37)`), together with Proposition 2.1(1)&(2) for
`arXiv:2512.14871v1`.

## Main declarations

- `Papers.arxiv_2512_14871.isSkewSymm_skewCanonicalPair`,
  `Papers.arxiv_2512_14871.isSkewSymm_skewOddBlock`,
  `Papers.arxiv_2512_14871.exp_mem_orthogonalGroup_of_isSkewSymm`,
  `Papers.arxiv_2512_14871.neg_exp_mem_orthogonalGroup_of_isSkewSymm`: skew-symmetry and
  orthogonality of normal-form blocks.
- `Papers.arxiv_2512_14871.isUnit_det_sylvesterS`, `Papers.arxiv_2512_14871.sylvesterS_inv`,
  `Papers.arxiv_2512_14871.sylvesterS_even_conj_jordanPair`,
  `Papers.arxiv_2512_14871.sylvesterS_odd_conj_jordanZero`,
  `Papers.arxiv_2512_14871.sylvesterS_even_conj_exp_jordanPair`,
  `Papers.arxiv_2512_14871.sylvesterS_odd_conj_exp_jordanZero`: transition similarities `(4.16)`
  and `(4.33)`.
- `Papers.arxiv_2512_14871.sylvesterS_inv_transpose_mul_inv`,
  `Papers.arxiv_2512_14871.sylvesterS_even_gram`,
  `Papers.arxiv_2512_14871.sylvesterS_odd_gram`: Gram identities `(4.22)`, `(4.36)`, `(4.37)`.
- `Papers.arxiv_2512_14871.isotropySubgroup_blockDiag_equiv`,
  `Papers.arxiv_2512_14871.prop_stabs11_skew`, `Papers.arxiv_2512_14871.prop_stabs11_orth`,
  `Papers.arxiv_2512_14871.mem_isotropySubgroup_skewCanonicalPair_one_iff`,
  `Papers.arxiv_2512_14871.mem_isotropySubgroup_rotBlock_iff`: Proposition 2.1(1)&(2).

## Source correspondence

- Proposition 2.1.
- Equations `(4.16)`, `(4.22)`, `(4.33)`, `(4.36)`, `(4.37)`.

## Source notes

- None in this module.
-/

public section

open scoped Matrix ComplexOrder Function

namespace Papers.arxiv_2512_14871

open Matrix

/-! ### 1. Skew-symmetry of normal-form blocks and orthogonality of `±exp` -/

/-- `M_m` (`skewSubdiagBlock m`) is skew-symmetric. -/
theorem isSkewSymm_skewSubdiagBlock (m : ℕ) : IsSkewSymm (skewSubdiagBlock m) := by
  rw [isSkewSymm_iff]; ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewSubdiagBlock_apply]
  split_ifs <;> first | omega | ring

/-- `N_m(z)` (`skewAntiBlock m z`) is complex symmetric. -/
@[simp]
theorem skewAntiBlock_transpose (m : ℕ) (z : ℂ) :
    (skewAntiBlock m z)ᵀ = skewAntiBlock m z := by
  ext j k; rw [Matrix.transpose_apply, skewAntiBlock_apply, skewAntiBlock_apply,
    add_comm (k : ℕ) (j : ℕ)]

/-- `K_m(z)` (`skewCanonicalPair m z`) is skew-symmetric. -/
theorem isSkewSymm_skewCanonicalPair (m : ℕ) (z : ℂ) :
    IsSkewSymm (skewCanonicalPair m z) := by
  rw [isSkewSymm_iff]; ext u v
  obtain ⟨p, rfl⟩ := (twoMulFinEquiv m).surjective u
  obtain ⟨q, rfl⟩ := (twoMulFinEquiv m).surjective v
  rw [Matrix.transpose_apply, Matrix.neg_apply, skewCanonicalPair_twoMulFinEquiv_apply,
    skewCanonicalPair_twoMulFinEquiv_apply]
  have hM := (isSkewSymm_iff _).mp (isSkewSymm_skewSubdiagBlock m)
  rcases p with j | j <;> rcases q with k | k
  · exact congr_fun (congr_fun hM j) k
  · change (-skewAntiBlock m z) k j = -(skewAntiBlock m z j k)
    rw [Matrix.neg_apply, ← Matrix.transpose_apply (skewAntiBlock m z), skewAntiBlock_transpose]
  · change skewAntiBlock m z k j = -((-skewAntiBlock m z) j k)
    rw [Matrix.neg_apply, neg_neg, ← Matrix.transpose_apply (skewAntiBlock m z),
      skewAntiBlock_transpose]
  · change (-skewSubdiagBlock m) k j = -((-skewSubdiagBlock m) j k)
    rw [Matrix.neg_apply, Matrix.neg_apply, neg_neg, ← Matrix.transpose_apply (skewSubdiagBlock m),
      hM, Matrix.neg_apply, neg_neg]

/-- `L_n` (`skewOddBlock n`) is skew-symmetric. -/
theorem isSkewSymm_skewOddBlock (n : ℕ) : IsSkewSymm (skewOddBlock n) := by
  rw [isSkewSymm_iff]; ext j k
  rw [Matrix.transpose_apply, Matrix.neg_apply, skewOddBlock_apply, skewOddBlock_apply,
    add_comm (k : ℕ) (j : ℕ), neg_add]
  congr 1 <;> (split_ifs <;> first | omega | ring)

/-- If `M` is complex skew-symmetric, `NormedSpace.exp M` lies in `O_n(ℂ)`. -/
theorem exp_mem_orthogonalGroup_of_isSkewSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsSkewSymm M) : NormedSpace.exp M ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, (isSkewSymm_iff M).mp hM,
    ← Matrix.exp_add_of_commute M (-M) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

/-- If `M` is complex skew-symmetric, `-NormedSpace.exp M` lies in `O_n(ℂ)`. -/
theorem neg_exp_mem_orthogonalGroup_of_isSkewSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsSkewSymm M) : -NormedSpace.exp M ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, neg_mul_neg,
    ← Matrix.mem_orthogonalGroup_iff]
  exact exp_mem_orthogonalGroup_of_isSkewSymm hM

/-! ### 2. Sylvester transition matrices `P_α`, `R_α`, `S_α` and similarity identities -/

private theorem antiDiagBlock_eq_reversal (α : ℕ) {R : Type*} [Zero R] [One R] :
    (antiDiagBlock α : Matrix (Fin α) (Fin α) R) = PaperLib.Matrix.reversal α R := by
  ext j k; simp [PaperLib.Matrix.reversal_apply]

/-- `E_α` (`antiDiagBlock α`) is symmetric. -/
@[simp]
theorem antiDiagBlock_transpose (α : ℕ) {R : Type*} [Zero R] [One R] :
    (antiDiagBlock α : Matrix (Fin α) (Fin α) R)ᵀ = antiDiagBlock α := by
  rw [antiDiagBlock_eq_reversal, PaperLib.Matrix.reversal_transpose]

/-- `E_α` is an involution (`E_α * E_α = 1`). -/
@[simp]
theorem antiDiagBlock_mul_self (α : ℕ) {R : Type*} [Semiring R] :
    (antiDiagBlock α : Matrix (Fin α) (Fin α) R) * antiDiagBlock α = 1 := by
  rw [antiDiagBlock_eq_reversal, PaperLib.Matrix.reversal_mul_self]

/-- `F_α` (`altSignDiag α`) is symmetric. -/
@[simp]
theorem altSignDiag_transpose (α : ℕ) {R : Type*} [Ring R] :
    (altSignDiag α : Matrix (Fin α) (Fin α) R)ᵀ = altSignDiag α := by
  rw [altSignDiag_def, Matrix.diagonal_transpose]

/-- `F_α` is an involution (`F_α * F_α = 1`). -/
@[simp]
theorem altSignDiag_mul_self (α : ℕ) {R : Type*} [Ring R] :
    (altSignDiag α : Matrix (Fin α) (Fin α) R) * altSignDiag α = 1 := by
  rw [altSignDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with k
  rw [← pow_add, show (k : ℕ) + 1 + ((k : ℕ) + 1) = 2 * ((k : ℕ) + 1) by ring, pow_mul,
    neg_one_sq, one_pow]

/-- `P_α` (`sylvesterP α`) is symmetric. -/
@[simp]
theorem sylvesterP_transpose (α : ℕ) : (sylvesterP α)ᵀ = sylvesterP α := by
  rw [sylvesterP_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, antiDiagBlock_transpose]

private theorem inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul]
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 2⁻¹ := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [h, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- Explicit right-inverse identity `(1 / √2) (I + i E_α) * (1 / √2) (I - i E_α) = 1`. -/
theorem sylvesterP_mul_conj (α : ℕ) :
    sylvesterP α * (((1 / Real.sqrt 2 : ℝ) : ℂ) •
      ((1 : Matrix (Fin α) (Fin α) ℂ) - Complex.I • antiDiagBlock α)) = 1 := by
  rw [sylvesterP_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
  have hprod : ((1 : Matrix (Fin α) (Fin α) ℂ) + Complex.I • antiDiagBlock α) *
      ((1 : Matrix (Fin α) (Fin α) ℂ) - Complex.I • antiDiagBlock α) = (2 : ℂ) • 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I, antiDiagBlock_mul_self]
    ext j k; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; ring
  rw [hprod, smul_smul]; norm_num

/-- `sylvesterP α` is a unit in `Matrix (Fin α) (Fin α) ℂ`. -/
theorem isUnit_sylvesterP (α : ℕ) : IsUnit (sylvesterP α) := by
  refine isUnit_iff_exists.mpr ⟨((1 / Real.sqrt 2 : ℝ) : ℂ) •
    ((1 : Matrix (Fin α) (Fin α) ℂ) - Complex.I • antiDiagBlock α), sylvesterP_mul_conj α, ?_⟩
  have h := congrArg Matrix.transpose (sylvesterP_mul_conj α)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, sylvesterP_transpose, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    antiDiagBlock_transpose] at h

/-- `det (sylvesterP α)` is a unit. -/
theorem isUnit_det_sylvesterP (α : ℕ) : IsUnit (sylvesterP α).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sylvesterP α)

/-- Explicit inverse formula `(sylvesterP α)⁻¹ = (1 / √2) (I - i E_α)`. -/
theorem sylvesterP_inv (α : ℕ) :
    (sylvesterP α)⁻¹ = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      ((1 : Matrix (Fin α) (Fin α) ℂ) - Complex.I • antiDiagBlock α) :=
  Matrix.inv_eq_right_inv (sylvesterP_mul_conj α)

/-- `R_α` (`sylvesterR α`) is symmetric. -/
@[simp]
theorem sylvesterR_transpose (α : ℕ) : (sylvesterR α)ᵀ = sylvesterR α := by
  rw [sylvesterR_def, Matrix.diagonal_transpose]

/-- `R_α` is an involution (`R_α * R_α = 1`). -/
@[simp]
theorem sylvesterR_mul_self (α : ℕ) : sylvesterR α * sylvesterR α = 1 := by
  rw [sylvesterR_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with k; split_ifs
  · norm_num
  · rw [← pow_add, show _ + _ = 2 * ((k : ℕ) - (α + 1) / 2 + 1) by ring, pow_mul, neg_one_sq,
      one_pow]

/-- `sylvesterR α` is a unit. -/
theorem isUnit_sylvesterR (α : ℕ) : IsUnit (sylvesterR α) :=
  isUnit_iff_exists_inv.mpr ⟨sylvesterR α, sylvesterR_mul_self α⟩

/-- `det (sylvesterR α)` is a unit. -/
theorem isUnit_det_sylvesterR (α : ℕ) : IsUnit (sylvesterR α).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sylvesterR α)

/-- `(sylvesterR α)⁻¹ = sylvesterR α`. -/
@[simp]
theorem sylvesterR_inv (α : ℕ) : (sylvesterR α)⁻¹ = sylvesterR α :=
  Matrix.inv_eq_right_inv (sylvesterR_mul_self α)

/-- `sylvesterS α` is a unit. -/
theorem isUnit_sylvesterS (α : ℕ) : IsUnit (sylvesterS α) := by
  rw [sylvesterS_def]; exact (isUnit_sylvesterR α).mul (isUnit_sylvesterP α)

/-- `det (sylvesterS α)` is a unit. -/
theorem isUnit_det_sylvesterS (α : ℕ) : IsUnit (sylvesterS α).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sylvesterS α)

/-- Explicit inverse `(sylvesterS α)⁻¹ = (sylvesterP α)⁻¹ * sylvesterR α`. -/
theorem sylvesterS_inv (α : ℕ) : (sylvesterS α)⁻¹ = (sylvesterP α)⁻¹ * sylvesterR α := by
  apply Matrix.inv_eq_right_inv
  rw [sylvesterS_def, Matrix.mul_assoc, ← Matrix.mul_assoc (sylvesterP α),
    Matrix.mul_nonsing_inv _ (isUnit_det_sylvesterP α), Matrix.one_mul, sylvesterR_mul_self]

private theorem val_twoMulFinEquiv_inl (m : ℕ) (j : Fin m) :
    (twoMulFinEquiv m (Sum.inl j) : ℕ) = (j : ℕ) := by
  change (finCongr (by omega : m + m = 2 * m) (finSumFinEquiv (Sum.inl j)) : ℕ) = (j : ℕ)
  simp [finSumFinEquiv_apply_left]

private theorem val_twoMulFinEquiv_inr (m : ℕ) (j : Fin m) :
    (twoMulFinEquiv m (Sum.inr j) : ℕ) = m + (j : ℕ) := by
  change (finCongr (by omega : m + m = 2 * m) (finSumFinEquiv (Sum.inr j)) : ℕ) = m + (j : ℕ)
  simp [finSumFinEquiv_apply_right]; omega

private theorem sylvesterR_even_eq (m : ℕ) :
    sylvesterR (2 * m) =
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 (altSignDiag m)).submatrix
        (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm := by
  ext u v
  obtain ⟨p, rfl⟩ := (twoMulFinEquiv m).surjective u
  obtain ⟨q, rfl⟩ := (twoMulFinEquiv m).surjective v
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, sylvesterR_apply]
  have hm : (2 * m + 1) / 2 = m := by omega
  rcases p with j | j <;> rcases q with k | k
  · simp [hm, (twoMulFinEquiv m).injective.eq_iff, val_twoMulFinEquiv_inl, j.2, Matrix.one_apply]
  · simp [(twoMulFinEquiv m).injective.eq_iff]
  · simp [(twoMulFinEquiv m).injective.eq_iff]
  · simp [hm, (twoMulFinEquiv m).injective.eq_iff, val_twoMulFinEquiv_inr,
      show ¬ (m + (j : ℕ) < m) by omega]

private theorem antiDiagBlock_even_eq (m : ℕ) :
    (antiDiagBlock (2 * m) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) =
      (Matrix.fromBlocks 0 (antiDiagBlock m) (antiDiagBlock m) 0).submatrix
        (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm := by
  ext u v
  obtain ⟨p, rfl⟩ := (twoMulFinEquiv m).surjective u
  obtain ⟨q, rfl⟩ := (twoMulFinEquiv m).surjective v
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, antiDiagBlock_apply]
  rcases p with j | j <;> rcases q with k | k
  · have hne : (twoMulFinEquiv m (Sum.inl j)).rev ≠ twoMulFinEquiv m (Sum.inl k) := fun h => by
      have hv := congrArg Fin.val h
      rw [Fin.val_rev, val_twoMulFinEquiv_inl, val_twoMulFinEquiv_inl] at hv
      have := j.2; have := k.2; omega
    simp [hne]
  · simp only [Matrix.fromBlocks_apply₁₂, antiDiagBlock_apply]
    have hiff : (twoMulFinEquiv m (Sum.inl j)).rev = twoMulFinEquiv m (Sum.inr k) ↔ j.rev = k := by
      simp only [Fin.ext_iff, Fin.val_rev, val_twoMulFinEquiv_inl, val_twoMulFinEquiv_inr]
      have := j.2; have := k.2; omega
    simp [hiff]
  · simp only [Matrix.fromBlocks_apply₂₁, antiDiagBlock_apply]
    have hiff : (twoMulFinEquiv m (Sum.inr j)).rev = twoMulFinEquiv m (Sum.inl k) ↔ j.rev = k := by
      simp only [Fin.ext_iff, Fin.val_rev, val_twoMulFinEquiv_inr, val_twoMulFinEquiv_inl]
      have := j.2; have := k.2; omega
    simp [hiff]
  · have hne : (twoMulFinEquiv m (Sum.inr j)).rev ≠ twoMulFinEquiv m (Sum.inr k) := fun h => by
      have hv := congrArg Fin.val h
      rw [Fin.val_rev, val_twoMulFinEquiv_inr, val_twoMulFinEquiv_inr] at hv
      have := j.2; have := k.2; omega
    simp [hne]

private theorem skewSubdiag_sub_mul_skewAnti (m : ℕ) (z : ℂ) :
    skewSubdiagBlock m - Complex.I • (antiDiagBlock m * skewAntiBlock m z) = jordanBlock m z := by
  ext j k
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, antiDiagBlock_eq_reversal,
    PaperLib.Matrix.reversal_mul_apply, skewSubdiagBlock_apply, skewAntiBlock_apply,
    jordanBlock_apply]
  simp only [Fin.ext_iff]
  have := Fin.val_rev j; have := j.2; have := k.2
  split_ifs <;> first | omega | norm_num [Complex.ext_iff]

private theorem antiDiag_conj_skewAnti (m : ℕ) (z : ℂ) :
    antiDiagBlock m * skewAntiBlock m z * antiDiagBlock m = skewAntiBlock m z := by
  rw [antiDiagBlock_eq_reversal, PaperLib.Matrix.reversal_mul_mul_reversal]
  ext j k; simp only [Matrix.submatrix_apply, skewAntiBlock_apply, Fin.val_rev]
  have h1 : m - (j + 1) + (m - (k + 1)) + 1 = m ↔ (j : ℕ) + (k : ℕ) + 1 = m := by
    have := j.2; have := k.2; omega
  have h2 : (m - (j + 1) + (m - (k + 1)) + 2 = m ∨ m - (j + 1) + (m - (k + 1)) = m) ↔
      ((j : ℕ) + (k : ℕ) + 2 = m ∨ (j : ℕ) + (k : ℕ) = m) := by
    have := j.2; have := k.2; omega
  simp only [h1, h2]

private theorem antiDiag_mul_skewSubdiag (m : ℕ) :
    (antiDiagBlock m : Matrix (Fin m) (Fin m) ℂ) * skewSubdiagBlock m =
      -(skewSubdiagBlock m * antiDiagBlock m) := by
  ext j k
  rw [Matrix.neg_apply, antiDiagBlock_eq_reversal, PaperLib.Matrix.reversal_mul_apply,
    PaperLib.Matrix.mul_reversal_apply, skewSubdiagBlock_apply, skewSubdiagBlock_apply]
  have := Fin.val_rev j; have := Fin.val_rev k; have := j.2; have := k.2
  split_ifs <;> first | omega | ring

private theorem altSignDiag_conj_jordanBlock (m : ℕ) (z : ℂ) :
    altSignDiag m * jordanBlock m (-z) * altSignDiag m = -jordanBlock m z := by
  rw [altSignDiag_def]
  ext j k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, jordanBlock_apply,
    jordanBlock_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, show ¬ ((j : ℕ) = (j : ℕ) + 1) by omega, add_zero]
    calc (-1 : ℂ) ^ ((j : ℕ) + 1) * -z * (-1) ^ ((j : ℕ) + 1)
        = ((-1 : ℂ) ^ 2) ^ ((j : ℕ) + 1) * (-z) := by
          rw [← pow_mul, mul_comm 2, pow_mul]; ring
      _ = -z := by norm_num
  · by_cases hs : (k : ℕ) = (j : ℕ) + 1
    · simp only [hjk, hs, ↓reduceIte, zero_add]
      calc (-1 : ℂ) ^ ((j : ℕ) + 1) * 1 * (-1) ^ ((j : ℕ) + 1 + 1)
          = -(((-1 : ℂ) ^ 2) ^ ((j : ℕ) + 1)) := by
            rw [← pow_mul, mul_comm 2, pow_mul, pow_succ]; ring
        _ = -1 := by norm_num
    · simp [hjk, hs]

/-- Even-size transition similarity `(4.16)`: `S_{2m}⁻¹ (J_m(z) ⊕ J_m(-z)) S_{2m}`
equals `K_m(z)` (`skewCanonicalPair m z`). -/
theorem sylvesterS_even_conj_jordanPair (m : ℕ) (z : ℂ) :
    (sylvesterS (2 * m))⁻¹ *
      ((Matrix.fromBlocks (jordanBlock m z) 0 0 (jordanBlock m (-z))).submatrix
        (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm) *
      sylvesterS (2 * m) = skewCanonicalPair m z := by
  set Jpair := (Matrix.fromBlocks (jordanBlock m z) 0 0 (jordanBlock m (-z))).submatrix
    (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm
  suffices hcomm : sylvesterS (2 * m) * skewCanonicalPair m z = Jpair * sylvesterS (2 * m) by
    calc (sylvesterS (2 * m))⁻¹ * Jpair * sylvesterS (2 * m)
        = (sylvesterS (2 * m))⁻¹ * (Jpair * sylvesterS (2 * m)) := by rw [Matrix.mul_assoc]
      _ = (sylvesterS (2 * m))⁻¹ * (sylvesterS (2 * m) * skewCanonicalPair m z) := by rw [← hcomm]
      _ = skewCanonicalPair m z := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_sylvesterS _),
            Matrix.one_mul]
  rw [sylvesterS_def, sylvesterP_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]; congr 1
  have hP1 : (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) + Complex.I • antiDiagBlock (2 * m) =
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (Complex.I • antiDiagBlock m)
        (Complex.I • antiDiagBlock m) 1).submatrix
          (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm := by
    rw [antiDiagBlock_even_eq]
    ext u v; obtain ⟨p, rfl⟩ := (twoMulFinEquiv m).surjective u
    obtain ⟨q, rfl⟩ := (twoMulFinEquiv m).surjective v
    rcases p with j | j <;> rcases q with k | k <;>
      simp [Matrix.one_apply, (twoMulFinEquiv m).injective.eq_iff]
  rw [sylvesterR_even_eq, hP1, skewCanonicalPair_def]
  simp only [Jpair, Matrix.submatrix_mul_equiv]; congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    add_zero, zero_add]
  have h11 : skewSubdiagBlock m + (Complex.I • antiDiagBlock m) * (-skewAntiBlock m z) =
      jordanBlock m z := by
    rw [Matrix.mul_neg, Matrix.smul_mul, ← sub_eq_add_neg]; exact skewSubdiag_sub_mul_skewAnti m z
  have h12_sub : skewAntiBlock m z - Complex.I • (antiDiagBlock m * skewSubdiagBlock m) =
      jordanBlock m z * (Complex.I • antiDiagBlock m) := by
    rw [← skewSubdiag_sub_mul_skewAnti m z, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I, antiDiag_conj_skewAnti, antiDiag_mul_skewSubdiag]
    ext j k; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have h12 : skewAntiBlock m z + (Complex.I • antiDiagBlock m) * (-skewSubdiagBlock m) =
      jordanBlock m z * (Complex.I • antiDiagBlock m) := by
    rw [Matrix.mul_neg, Matrix.smul_mul, ← sub_eq_add_neg]; exact h12_sub
  have hF1 : altSignDiag m * (jordanBlock m (-z) * altSignDiag m) = -jordanBlock m z := by
    rw [← Matrix.mul_assoc, altSignDiag_conj_jordanBlock]
  have h21 : altSignDiag m * (Complex.I • antiDiagBlock m) * skewSubdiagBlock m +
      altSignDiag m * (-skewAntiBlock m z) =
      jordanBlock m (-z) * (altSignDiag m * (Complex.I • antiDiagBlock m)) := by
    calc altSignDiag m * (Complex.I • antiDiagBlock m) * skewSubdiagBlock m +
          altSignDiag m * (-skewAntiBlock m z)
        = -(altSignDiag m * (skewAntiBlock m z -
            Complex.I • (antiDiagBlock m * skewSubdiagBlock m))) := by
          simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
            Matrix.mul_assoc]; abel
      _ = -(altSignDiag m * (jordanBlock m z * (Complex.I • antiDiagBlock m))) := by rw [h12_sub]
      _ = altSignDiag m * (-jordanBlock m z) * (Complex.I • antiDiagBlock m) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = jordanBlock m (-z) * (altSignDiag m * (Complex.I • antiDiagBlock m)) := by
          rw [← hF1]; simp only [← Matrix.mul_assoc, altSignDiag_mul_self, Matrix.one_mul]
  have h22 : altSignDiag m * (Complex.I • antiDiagBlock m) * skewAntiBlock m z +
      altSignDiag m * (-skewSubdiagBlock m) = jordanBlock m (-z) * altSignDiag m := by
    calc altSignDiag m * (Complex.I • antiDiagBlock m) * skewAntiBlock m z +
          altSignDiag m * (-skewSubdiagBlock m)
        = altSignDiag m * (-(skewSubdiagBlock m -
            Complex.I • (antiDiagBlock m * skewAntiBlock m z))) := by
          simp only [neg_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg,
            Matrix.mul_assoc]; abel
      _ = altSignDiag m * (-jordanBlock m z) := by rw [skewSubdiag_sub_mul_skewAnti]
      _ = jordanBlock m (-z) * altSignDiag m := by
          rw [← hF1, ← Matrix.mul_assoc, altSignDiag_mul_self, Matrix.one_mul]
  rw [h11, h12, h21, h22]

private theorem sylvesterR_odd_conj_jordanZero_apply {m : ℕ} (hm : 0 < m)
    (j k : Fin (2 * m - 1)) :
    (sylvesterR (2 * m - 1) * jordanBlock (2 * m - 1) 0 * sylvesterR (2 * m - 1)) j k =
      if (k : ℕ) = (j : ℕ) + 1 then (if (j : ℕ) + 1 < m then 1 else -1) else 0 := by
  have hhalf : (2 * m - 1 + 1) / 2 = m := by omega
  rw [sylvesterR_def, Matrix.mul_diagonal, Matrix.diagonal_mul, jordanBlock_apply]
  simp only [hhalf, ite_self, zero_add]
  by_cases hs : (k : ℕ) = (j : ℕ) + 1
  · simp only [hs, ↓reduceIte, mul_one]
    by_cases hj1 : (j : ℕ) + 1 < m
    · simp [hj1, show (j : ℕ) < m by omega]
    · by_cases hj : (j : ℕ) < m
      · simp [hj, show (j : ℕ) + 1 = m by omega]
      · simp only [hj1, hj, ↓reduceIte]
        have hexp : ((j : ℕ) - m + 1) + ((j : ℕ) + 1 - m + 1) = 2 * ((j : ℕ) - m + 1) + 1 := by
          omega
        rw [← pow_add, hexp, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  · simp [hs]

/-- Odd-size transition similarity `(4.16)`: for `0 < m`,
`S_{2m-1}⁻¹ J_{2m-1}(0) S_{2m-1} = L_{2m-1}` (`skewOddBlock (2 * m - 1)`). -/
theorem sylvesterS_odd_conj_jordanZero {m : ℕ} (hm : 0 < m) :
    (sylvesterS (2 * m - 1))⁻¹ * jordanBlock (2 * m - 1) 0 * sylvesterS (2 * m - 1) =
      skewOddBlock (2 * m - 1) := by
  let n := 2 * m - 1
  suffices hcomm : sylvesterS n * skewOddBlock n = jordanBlock n 0 * sylvesterS n by
    calc (sylvesterS n)⁻¹ * jordanBlock n 0 * sylvesterS n
        = (sylvesterS n)⁻¹ * (jordanBlock n 0 * sylvesterS n) := by rw [Matrix.mul_assoc]
      _ = (sylvesterS n)⁻¹ * (sylvesterS n * skewOddBlock n) := by rw [← hcomm]
      _ = skewOddBlock n := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_sylvesterS _),
            Matrix.one_mul]
  suffices hP : ((1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • antiDiagBlock n) * skewOddBlock n =
      (sylvesterR n * jordanBlock n 0 * sylvesterR n) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • antiDiagBlock n) by
    rw [sylvesterS_def, sylvesterP_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    congr 1; rw [Matrix.mul_assoc]
    calc sylvesterR n * ((1 + Complex.I • antiDiagBlock n) * skewOddBlock n)
        = sylvesterR n * ((sylvesterR n * jordanBlock n 0 * sylvesterR n) *
            (1 + Complex.I • antiDiagBlock n)) := by rw [hP]
      _ = jordanBlock n 0 * (sylvesterR n * (1 + Complex.I • antiDiagBlock n)) := by
          simp only [← Matrix.mul_assoc, sylvesterR_mul_self, Matrix.one_mul]
  ext j k
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, antiDiagBlock_eq_reversal, PaperLib.Matrix.reversal_mul_apply,
    PaperLib.Matrix.mul_reversal_apply, skewOddBlock_apply, skewOddBlock_apply,
    sylvesterR_odd_conj_jordanZero_apply hm, sylvesterR_odd_conj_jordanZero_apply hm]
  have hhalf : (2 * m - 1 + 1) / 2 = m := by omega
  dsimp only [n]; simp only [hhalf]
  have hjv : (j.rev : ℕ) = 2 * m - 2 - (j : ℕ) := by rw [Fin.val_rev]; dsimp [n]; omega
  have hkv : (k.rev : ℕ) = 2 * m - 2 - (k : ℕ) := by rw [Fin.val_rev]; dsimp [n]; omega
  have := j.2; have := k.2; dsimp only [n] at this ‹(j : ℕ) < n›
  have hpart1 :
      (if (k : ℕ) = (j : ℕ) + 1 then if (j : ℕ) + 1 < m then (1 / 2 : ℂ) else -(1 / 2)
       else if (j : ℕ) = (k : ℕ) + 1 then if (k : ℕ) + 1 < m then -(1 / 2) else 1 / 2 else 0) +
      Complex.I *
        (if (j.rev : ℕ) + (k : ℕ) + 2 = 2 * m - 1 ∨ (j.rev : ℕ) + (k : ℕ) = 2 * m - 1 then
          if (j.rev : ℕ) < (k : ℕ) then Complex.I / 2
          else if (k : ℕ) < (j.rev : ℕ) then -(Complex.I / 2) else 0 else 0) =
      (if (k : ℕ) = (j : ℕ) + 1 then if (j : ℕ) + 1 < m then (1 : ℂ) else -1 else 0) := by
    rw [hjv]; split_ifs <;> first | omega | norm_num [Complex.ext_iff]
  have hpart2 :
      (if (j : ℕ) + (k : ℕ) + 2 = 2 * m - 1 ∨ (j : ℕ) + (k : ℕ) = 2 * m - 1 then
        if (j : ℕ) < (k : ℕ) then Complex.I / 2
        else if (k : ℕ) < (j : ℕ) then -(Complex.I / 2) else 0 else 0) +
      Complex.I *
        (if (k : ℕ) = (j.rev : ℕ) + 1 then if (j.rev : ℕ) + 1 < m then (1 / 2 : ℂ) else -(1 / 2)
         else if (j.rev : ℕ) = (k : ℕ) + 1 then
           if (k : ℕ) + 1 < m then -(1 / 2) else 1 / 2 else 0) =
      Complex.I *
        (if (k.rev : ℕ) = (j : ℕ) + 1 then if (j : ℕ) + 1 < m then (1 : ℂ) else -1 else 0) := by
    rw [hjv, hkv]; split_ifs <;> first | omega | ring
  linear_combination hpart1 + hpart2

private theorem submatrix_equiv_pow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix n n ℂ) (k : ℕ) :
    (A.submatrix e e) ^ k = (A ^ k).submatrix e e := by
  induction k with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]

private theorem exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix n n ℂ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  have htsum : ∀ f : ℕ → Matrix n n ℂ, (∑' k, f k).submatrix e e = ∑' k, (f k).submatrix e e :=
    fun f => Function.LeftInverse.map_tsum f
      (g := Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm)
      (continuous_id.matrix_reindex e.symm e.symm)
      (g' := Matrix.reindexLinearEquiv ℂ ℂ e e) (continuous_id.matrix_reindex e e)
      (fun B => by ext; simp)
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]; dsimp only
  rw [htsum]; refine tsum_congr fun k => ?_
  ext i j; simp [submatrix_equiv_pow]

/-- Exponential version of `(4.33)` (`\label{SRP2}`, even case): `S_{2m}⁻¹ (exp(J_m(z)) ⊕
exp(J_m(-z))) S_{2m} = exp(K_m(z))`. -/
theorem sylvesterS_even_conj_exp_jordanPair (m : ℕ) (z : ℂ) :
    (sylvesterS (2 * m))⁻¹ *
      ((Matrix.fromBlocks (NormedSpace.exp (jordanBlock m z)) 0 0
          (NormedSpace.exp (jordanBlock m (-z)))).submatrix
        (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm) *
      sylvesterS (2 * m) = NormedSpace.exp (skewCanonicalPair m z) := by
  rw [← Matrix.exp_fromBlocks_diagonal, ← exp_submatrix_equiv,
    ← Matrix.exp_conj' _ _ (isUnit_sylvesterS (2 * m)), sylvesterS_even_conj_jordanPair]

/-- Exponential version of `(4.33)` (`\label{SRP2}`, odd case): for `0 < m`,
`S_{2m-1}⁻¹ exp(J_{2m-1}(0)) S_{2m-1} = exp(L_{2m-1})`. -/
theorem sylvesterS_odd_conj_exp_jordanZero {m : ℕ} (hm : 0 < m) :
    (sylvesterS (2 * m - 1))⁻¹ * NormedSpace.exp (jordanBlock (2 * m - 1) 0) *
      sylvesterS (2 * m - 1) = NormedSpace.exp (skewOddBlock (2 * m - 1)) := by
  rw [← Matrix.exp_conj' _ _ (isUnit_sylvesterS (2 * m - 1)), sylvesterS_odd_conj_jordanZero hm]

/-! ### 3. Gram matrices `((sylvesterS α)⁻¹)ᵀ * (sylvesterS α)⁻¹` (`(4.22)`, `(4.36)`, `(4.37)`) -/

/-- Gram identity `((sylvesterP α)⁻¹)ᵀ * (sylvesterP α)⁻¹ = -i • E_α`. -/
theorem sylvesterP_inv_transpose_mul_inv (α : ℕ) :
    ((sylvesterP α)⁻¹)ᵀ * (sylvesterP α)⁻¹ =
      -Complex.I • (antiDiagBlock α : Matrix (Fin α) (Fin α) ℂ) := by
  rw [sylvesterP_inv, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, antiDiagBlock_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self]
  have hsq : ((1 : Matrix (Fin α) (Fin α) ℂ) - Complex.I • antiDiagBlock α) *
      ((1 : Matrix (Fin α) (Fin α) ℂ) - Complex.I • antiDiagBlock α) =
      ((-2 * Complex.I) : ℂ) • (antiDiagBlock α : Matrix (Fin α) (Fin α) ℂ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I, antiDiagBlock_mul_self]
    ext j k; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
  rw [hsq, smul_smul]; congr 1; ring

/-- General Gram identity `((sylvesterS α)⁻¹)ᵀ * (sylvesterS α)⁻¹ = -i • (R_α * E_α * R_α)`. -/
theorem sylvesterS_inv_transpose_mul_inv (α : ℕ) :
    ((sylvesterS α)⁻¹)ᵀ * (sylvesterS α)⁻¹ =
      -Complex.I •
        (sylvesterR α * (antiDiagBlock α : Matrix (Fin α) (Fin α) ℂ) * sylvesterR α) := by
  rw [sylvesterS_inv, Matrix.transpose_mul, sylvesterR_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((sylvesterP α)⁻¹)ᵀ, sylvesterP_inv_transpose_mul_inv,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private theorem neg_one_pow_eq_of_add_eq_two_mul {a b k : ℕ} (h : a + b = 2 * k) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have hprod : (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = 1 := by
    rw [← pow_add, h, pow_mul, neg_one_sq, one_pow]
  have hsq : (-1 : ℂ) ^ b * (-1 : ℂ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination hprod * (-1 : ℂ) ^ b - (-1 : ℂ) ^ a * hsq

private theorem altSignDiag_mul_antiDiagBlock (m : ℕ) :
    (altSignDiag m : Matrix (Fin m) (Fin m) ℂ) * antiDiagBlock m =
      ((-1 : ℂ) ^ (m - 1)) • (antiDiagBlock m * altSignDiag m) := by
  rw [altSignDiag_def]; ext j k
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
    antiDiagBlock_apply]
  by_cases h : j.rev = k
  · subst h; simp only [↓reduceIte, mul_one, one_mul, Fin.val_rev, ← pow_add]
    exact neg_one_pow_eq_of_add_eq_two_mul (k := m) (by have := j.2; omega)
  · simp [h]

/-- Even Gram identity `(4.22)` & `(4.36)` (`α = 2 * m`): block form of
`((sylvesterS (2 * m))⁻¹)ᵀ * (sylvesterS (2 * m))⁻¹`. -/
theorem sylvesterS_even_gram (m : ℕ) :
    ((sylvesterS (2 * m))⁻¹)ᵀ * (sylvesterS (2 * m))⁻¹ =
      -Complex.I • ((Matrix.fromBlocks (antiDiagBlock m : Matrix (Fin m) (Fin m) ℂ) 0 0
          (antiDiagBlock m) *
        Matrix.fromBlocks 0 (altSignDiag m) (((-1 : ℂ) ^ (m - 1)) • altSignDiag m) 0).submatrix
          (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm) := by
  rw [sylvesterS_inv_transpose_mul_inv, sylvesterR_even_eq, antiDiagBlock_even_eq]; congr 1
  simp only [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul,
    smul_zero, altSignDiag_mul_antiDiagBlock]

/-- Odd Gram identity `(4.37)` (`α = 2 * m - 1`, `0 < m`): explicit form of
`((sylvesterS (2 * m - 1))⁻¹)ᵀ * (sylvesterS (2 * m - 1))⁻¹`. -/
theorem sylvesterS_odd_gram {m : ℕ} (hm : 0 < m) :
    ((sylvesterS (2 * m - 1))⁻¹)ᵀ * (sylvesterS (2 * m - 1))⁻¹ =
      (-Complex.I * (-1 : ℂ) ^ m) •
        ((antiDiagBlock (2 * m - 1) : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) ℂ) *
          altSignDiag (2 * m - 1)) := by
  rw [sylvesterS_inv_transpose_mul_inv, ← smul_smul]; congr 1
  rw [sylvesterR_def, altSignDiag_def]; ext j k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, antiDiagBlock_apply]
  have hhalf : (2 * m - 1 + 1) / 2 = m := by omega
  simp only [hhalf]
  by_cases h : j.rev = k
  · subst h; simp only [↓reduceIte, mul_one, one_mul, Fin.val_rev, ← pow_add]
    have := j.2
    have hnk : 2 * m - 1 - ((j : ℕ) + 1) = 2 * m - 2 - (j : ℕ) := by omega
    rw [hnk]
    by_cases hj : (j : ℕ) < m
    · by_cases hk : 2 * m - 2 - (j : ℕ) < m
      · simp only [hj, hk, ↓reduceIte, mul_one]; rw [← pow_zero (-1 : ℂ)]
        exact neg_one_pow_eq_of_add_eq_two_mul (k := m) (by omega)
      · simp only [hj, hk, ↓reduceIte, one_mul]
        exact neg_one_pow_eq_of_add_eq_two_mul (k := 2 * m - 1 - (j : ℕ)) (by omega)
    · have hk : 2 * m - 2 - (j : ℕ) < m := by omega
      simp only [hj, hk, ↓reduceIte, mul_one]
      exact neg_one_pow_eq_of_add_eq_two_mul (k := m) (by omega)
  · simp [h]

/-! ### 4. Proposition 2.1(1)&(2): block-diagonal decoupling and `SO_2(ℂ)` isotropy -/

/-- `blockDiagFin Qpart` lies in `O_n(ℂ)` iff every block `Qpart j` lies in `O_{dims j}(ℂ)`. -/
theorem blockDiagFin_mem_orthogonalGroup_iff {n : ℕ} {dims : Fin n → ℕ}
    (Qpart : ∀ j : Fin n, Matrix (Fin (dims j)) (Fin (dims j)) ℂ) :
    blockDiagFin Qpart ∈ Matrix.orthogonalGroup (Fin (sumDims dims)) ℂ ↔
      ∀ j : Fin n, Qpart j ∈ Matrix.orthogonalGroup (Fin (dims j)) ℂ := by
  simp only [Matrix.mem_orthogonalGroup_iff, blockDiagFin_transpose, blockDiagFin_mul,
    ← blockDiagFin_one (dims := dims) (R := ℂ)]
  constructor
  · intro h j; rw [blockDiagFin_eq_blockMatrixFin, blockDiagFin_eq_blockMatrixFin] at h
    simpa using blockMatrixFin_ext h j j
  · intro h; congr 1; funext j; exact h j

/-- Block-diagonal decoupling of `isotropySubgroup` for blocks with pairwise disjoint spectra. -/
theorem mem_isotropySubgroup_blockDiag_iff {n : ℕ} {dims : Fin n → ℕ}
    (Mpart : ∀ j : Fin n, Matrix (Fin (dims j)) (Fin (dims j)) ℂ) (S : Fin n → Set ℂ)
    (hspec : ∀ j : Fin n, HasTriangularSpectrumWithin (Mpart j) (S j))
    (hdisj : Pairwise (Disjoint on S))
    (Q : Matrix.orthogonalGroup (Fin (sumDims dims)) ℂ) :
    Q ∈ isotropySubgroup (blockDiagFin Mpart) ↔
      ∃ Qpart : ∀ j : Fin n, isotropySubgroup (Mpart j),
        (Q : Matrix (Fin (sumDims dims)) (Fin (sumDims dims)) ℂ) =
          blockDiagFin (fun j => (Qpart j : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) := by
  rw [mem_isotropySubgroup_iff_commute]; constructor
  · intro hcomm
    let Qblk := fun r s : Fin n =>
      Matrix.of fun a b => (Q : Matrix _ _ ℂ) (blockFinEquiv dims ⟨r, a⟩)
        (blockFinEquiv dims ⟨s, b⟩)
    have hQ : (Q : Matrix _ _ ℂ) = blockMatrixFin Qblk := eq_blockMatrixFin_extract _
    rw [hQ, blockDiagFin_mul_blockMatrixFin, blockMatrixFin_mul_blockDiagFin] at hcomm
    have hdiag_eq : (Q : Matrix _ _ ℂ) = blockDiagFin (fun j => Qblk j j) := by
      rw [hQ, blockDiagFin_eq_blockMatrixFin]; congr 1; funext r s
      by_cases hrs : r = s
      · subst hrs; simp
      · simp only [hrs, ↓reduceDIte]
        exact intertwine_eq_zero_of_disjoint_triangular_spectrum (hspec r) (hspec s) (hdisj hrs)
          (blockMatrixFin_ext hcomm r s)
    have horth : ∀ j, Qblk j j ∈ Matrix.orthogonalGroup (Fin (dims j)) ℂ :=
      (blockDiagFin_mem_orthogonalGroup_iff _).mp (hdiag_eq ▸ Q.2)
    exact ⟨fun j => ⟨⟨Qblk j j, horth j⟩,
      (mem_isotropySubgroup_iff_commute _ _).mpr (blockMatrixFin_ext hcomm j j)⟩, hdiag_eq⟩
  · rintro ⟨Qpart, hQ⟩; rw [hQ, blockDiagFin_mul, blockDiagFin_mul]; congr 1; funext j
    exact (mem_isotropySubgroup_iff_commute _ (Qpart j).1).mp (Qpart j).2

/-- Canonical group isomorphism `Σ_{⨁_j M_j} ≃* ∏_j Σ_{M_j}` for pairwise disjoint spectra. -/
noncomputable def isotropySubgroup_blockDiag_equiv {n : ℕ} {dims : Fin n → ℕ}
    (Mpart : ∀ j : Fin n, Matrix (Fin (dims j)) (Fin (dims j)) ℂ) (S : Fin n → Set ℂ)
    (hspec : ∀ j : Fin n, HasTriangularSpectrumWithin (Mpart j) (S j))
    (hdisj : Pairwise (Disjoint on S)) :
    isotropySubgroup (blockDiagFin Mpart) ≃* ∀ j : Fin n, isotropySubgroup (Mpart j) := by
  let emb : (∀ j : Fin n, isotropySubgroup (Mpart j)) →* isotropySubgroup (blockDiagFin Mpart) :=
    { toFun := fun Qpart =>
        ⟨⟨blockDiagFin (fun j => (Qpart j : Matrix _ _ ℂ)),
          (blockDiagFin_mem_orthogonalGroup_iff _).mpr fun j => (Qpart j).1.2⟩,
          (mem_isotropySubgroup_blockDiag_iff Mpart S hspec hdisj _).mpr ⟨Qpart, rfl⟩⟩
      map_one' := Subtype.ext <| Subtype.ext <| by simp
      map_mul' := fun Q₁ Q₂ => Subtype.ext <| Subtype.ext <| by
        simp only [Subgroup.coe_mul, Submonoid.coe_mul, Pi.mul_apply]
        exact (blockDiagFin_mul _ _).symm }
  refine (MulEquiv.ofBijective emb ⟨fun Q₁ Q₂ h => funext fun j => Subtype.ext <| Subtype.ext ?_,
    fun Q => ?_⟩).symm
  · have hm := congrArg Subtype.val (congrArg Subtype.val h)
    dsimp only [emb, MonoidHom.coe_mk, OneHom.coe_mk] at hm
    rw [blockDiagFin_eq_blockMatrixFin, blockDiagFin_eq_blockMatrixFin] at hm
    simpa using blockMatrixFin_ext hm j j
  · obtain ⟨Qpart, hQ⟩ := (mem_isotropySubgroup_blockDiag_iff Mpart S hspec hdisj Q.1).mp Q.2
    exact ⟨Qpart, Subtype.ext (Subtype.ext hQ.symm)⟩

/-- Proposition 2.1(1), part 1: block-diagonal splitting of `Σ_M` when each
`M_j` has spectrum contained in `{λ_j, -λ_j}` with `λ_i ≠ ±λ_j` for `i ≠ j`. -/
noncomputable def prop_stabs11_skew {k : ℕ} {dims : Fin k → ℕ}
    (Mpart : ∀ j : Fin k, Matrix (Fin (dims j)) (Fin (dims j)) ℂ) (lam : Fin k → ℂ)
    (hspec : ∀ j : Fin k, HasTriangularSpectrumWithin (Mpart j) {lam j, -lam j})
    (hdistinct : ∀ ⦃i j : Fin k⦄, i ≠ j → lam i ≠ lam j ∧ lam i ≠ -lam j) :
    isotropySubgroup (blockDiagFin Mpart) ≃* ∀ j : Fin k, isotropySubgroup (Mpart j) :=
  isotropySubgroup_blockDiag_equiv Mpart (fun j => {lam j, -lam j}) hspec fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases hdistinct hij with ⟨hne, hneg⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with h | h
    · exact hne h
    · exact hneg h
    · exact hneg (neg_eq_iff_eq_neg.mp h)
    · exact hne (neg_inj.mp h)

/-- Proposition 2.1(2), part 1: block-diagonal splitting of `Σ_M` when each
`M_j` has spectrum contained in `{λ_j, λ_j⁻¹}` with `λ_i ≠ λ_j` and `λ_i ≠ λ_j⁻¹` for `i ≠ j`. -/
noncomputable def prop_stabs11_orth {k : ℕ} {dims : Fin k → ℕ}
    (Mpart : ∀ j : Fin k, Matrix (Fin (dims j)) (Fin (dims j)) ℂ) (lam : Fin k → ℂ)
    (hspec : ∀ j : Fin k, HasTriangularSpectrumWithin (Mpart j) {lam j, (lam j)⁻¹})
    (hdistinct : ∀ ⦃i j : Fin k⦄, i ≠ j → lam i ≠ lam j ∧ lam i ≠ (lam j)⁻¹) :
    isotropySubgroup (blockDiagFin Mpart) ≃* ∀ j : Fin k, isotropySubgroup (Mpart j) :=
  isotropySubgroup_blockDiag_equiv Mpart (fun j => {lam j, (lam j)⁻¹}) hspec fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases hdistinct hij with ⟨hne, hinv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with h | h
    · exact hne h
    · exact hinv h
    · exact hinv (by rw [← h, inv_inv])
    · exact hne (inv_inj.mp h)

/-- Monotonicity of `HasTriangularSpectrumWithin` in the target set `S`. -/
theorem hasTriangularSpectrumWithin_mono {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} {S₁ S₂ : Set ℂ}
    (h : HasTriangularSpectrumWithin M S₁) (hsub : S₁ ⊆ S₂) :
    HasTriangularSpectrumWithin M S₂ := by
  rw [hasTriangularSpectrumWithin_def] at h ⊢
  rcases h with ⟨U, T, hU, hM, hT, hd⟩; exact ⟨U, T, hU, hM, hT, fun i => hsub (hd i)⟩

/-- `K_m(z)` has triangular spectrum within `{z, -z}`. -/
theorem hasTriangularSpectrumWithin_skewCanonicalPair (m : ℕ) (z : ℂ) :
    HasTriangularSpectrumWithin (skewCanonicalPair m z) {z, -z} := by
  rw [hasTriangularSpectrumWithin_def]
  refine ⟨sylvesterS (2 * m),
    (Matrix.fromBlocks (jordanBlock m z) 0 0 (jordanBlock m (-z))).submatrix
      (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm,
    isUnit_det_sylvesterS (2 * m), sylvesterS_even_conj_jordanPair m z, ?_, ?_⟩
  · intro u v huv
    obtain ⟨p, rfl⟩ := (twoMulFinEquiv m).surjective u
    obtain ⟨q, rfl⟩ := (twoMulFinEquiv m).surjective v
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases p with i | i <;> rcases q with j | j
    · rw [Fin.lt_def, val_twoMulFinEquiv_inl, val_twoMulFinEquiv_inl] at huv
      simp [jordanBlock_apply, show i ≠ j from fun h => by subst h; omega,
        show ¬ ((j : ℕ) = (i : ℕ) + 1) by omega]
    · rw [Fin.lt_def, val_twoMulFinEquiv_inl, val_twoMulFinEquiv_inr] at huv
      have := i.2; omega
    · rfl
    · rw [Fin.lt_def, val_twoMulFinEquiv_inr, val_twoMulFinEquiv_inr] at huv
      simp [jordanBlock_apply, show i ≠ j from fun h => by subst h; omega,
        show ¬ ((j : ℕ) = (i : ℕ) + 1) by omega]
  · intro u
    obtain ⟨p, rfl⟩ := (twoMulFinEquiv m).surjective u
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases p with i | i <;> simp [jordanBlock_apply]

/-- For `0 < m`, `L_{2m-1}` (`skewOddBlock (2 * m - 1)`) has triangular spectrum within `{0}`. -/
theorem hasTriangularSpectrumWithin_skewOddBlock {m : ℕ} (hm : 0 < m) :
    HasTriangularSpectrumWithin (skewOddBlock (2 * m - 1)) {0} :=
  (hasTriangularSpectrumWithin_def _ _).mpr
    ⟨sylvesterS (2 * m - 1), jordanBlock (2 * m - 1) 0, isUnit_det_sylvesterS _,
      sylvesterS_odd_conj_jordanZero hm,
      fun i j hij => by
        simp [jordanBlock_apply, show i ≠ j from ne_of_gt hij,
          show ¬ ((j : ℕ) = (i : ℕ) + 1) by omega],
      fun i => by simp [jordanBlock_apply]⟩

/-- Proposition 2.1(1), part 2: for `lam ≠ 0`, the isotropy subgroup of
`K_1(lam) = [[0, i lam], [-i lam, 0]]` in `O_2(ℂ)` equals `SO_2(ℂ)`. -/
theorem mem_isotropySubgroup_skewCanonicalPair_one_iff {lam : ℂ} (hlam : lam ≠ 0)
    (Q : Matrix.orthogonalGroup (Fin 2) ℂ) :
    Q ∈ isotropySubgroup (skewCanonicalPair 1 lam) ↔
      (Q : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℂ := by
  let K : Matrix (Fin 2) (Fin 2) ℂ := skewCanonicalPair 1 lam
  have h0_eq : (0 : Fin 2) = twoMulFinEquiv 1 (Sum.inl 0) :=
    Fin.ext (val_twoMulFinEquiv_inl 1 0).symm
  have h1_eq : (1 : Fin 2) = twoMulFinEquiv 1 (Sum.inr 0) :=
    Fin.ext (val_twoMulFinEquiv_inr 1 0).symm
  have hK00 : K 0 0 = 0 := by
    dsimp [K]; rw [h0_eq, skewCanonicalPair_twoMulFinEquiv_apply]; simp
  have hK01 : K 0 1 = Complex.I * lam := by
    dsimp [K]; rw [h0_eq, h1_eq, skewCanonicalPair_twoMulFinEquiv_apply]; simp
  have hK10 : K 1 0 = -(Complex.I * lam) := by
    dsimp [K]; rw [h1_eq, h0_eq, skewCanonicalPair_twoMulFinEquiv_apply]; simp
  have hK11 : K 1 1 = 0 := by
    dsimp [K]; rw [h1_eq, skewCanonicalPair_twoMulFinEquiv_apply]; simp
  have hc : Complex.I * lam ≠ 0 := mul_ne_zero Complex.I_ne_zero hlam
  rw [mem_isotropySubgroup_iff_commute, Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  change K * (Q : Matrix (Fin 2) (Fin 2) ℂ) = (Q : Matrix (Fin 2) (Fin 2) ℂ) * K ↔ _
  have hQorth := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℂ).mp Q.2) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    ↓reduceIte, ← sq] at hQorth
  constructor
  · intro hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    have h01 := congr_fun (congr_fun hcomm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hK00, hK01, hK10, hK11, zero_mul, mul_zero,
      zero_add, add_zero] at h00 h01
    refine ⟨?_, ?_, hQorth⟩
    · apply mul_left_cancel₀ hc; linear_combination -h01
    · apply mul_left_cancel₀ hc; linear_combination h00
  · rintro ⟨hd, hbc, _⟩
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, hK00, hK01, hK10, hK11, hd, hbc] <;> ring

/-- Canonical `2 × 2` complex rotation block `[[cos φ, sin φ], [-sin φ, cos φ]]` in Prop 2.1(2). -/
noncomputable def rotBlock (φ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.cos φ, Complex.sin φ], ![-Complex.sin φ, Complex.cos φ]]

/-- Explicit matrix presentation of `rotBlock φ`. -/
theorem rotBlock_def (φ : ℂ) :
    rotBlock φ = Matrix.of ![![Complex.cos φ, Complex.sin φ], ![-Complex.sin φ, Complex.cos φ]] :=
  by rfl

/-- `rotBlock φ` belongs to `SO_2(ℂ)`. -/
theorem rotBlock_mem_specialOrthogonalGroup (φ : ℂ) :
    rotBlock φ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  exact ⟨rfl, by simp [rotBlock], by simp [rotBlock]⟩

/-- `rotBlock φ` has triangular spectrum within `{exp(i φ), exp(i φ)⁻¹}`. -/
theorem hasTriangularSpectrumWithin_rotBlock (φ : ℂ) :
    HasTriangularSpectrumWithin (rotBlock φ)
      {Complex.exp (Complex.I * φ), (Complex.exp (Complex.I * φ))⁻¹} := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; Complex.I, 1]
  let V : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • !![1, -Complex.I; -Complex.I, 1]
  have hUV : U * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  have hVU : V * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  have hV_det : IsUnit V.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_iff_exists_inv.mpr ⟨U, hVU⟩)
  have hV_inv : V⁻¹ = U := Matrix.inv_eq_right_inv hVU
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![Complex.exp (Complex.I * φ), (Complex.exp (Complex.I * φ))⁻¹]
  have hexp_pos : Complex.exp (Complex.I * φ) = Complex.cos φ + Complex.I * Complex.sin φ := by
    rw [mul_comm, Complex.exp_mul_I]; ring
  have hexp_neg : (Complex.exp (Complex.I * φ))⁻¹ = Complex.cos φ - Complex.I * Complex.sin φ := by
    rw [← Complex.exp_neg, show -(Complex.I * φ) = (-φ) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]; ring
  have hcomm : rotBlock φ * U = U * T := by
    ext i j; simp only [U, T, rotBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j
    · simp [hexp_pos]; ring
    · simp [hexp_neg]; linear_combination Complex.sin φ * Complex.I_sq
    · simp [hexp_pos]; linear_combination (-Complex.sin φ) * Complex.I_sq
    · simp [hexp_neg]; ring
  rw [hasTriangularSpectrumWithin_def]
  refine ⟨V, T, hV_det, ?_, ?_, ?_⟩
  · rw [hV_inv, ← hcomm, Matrix.mul_assoc, hUV, Matrix.mul_one]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [T] at hij ⊢
  · intro i; fin_cases i <;> simp [T]

/-- Proposition 2.1(2), part 2: for `φ ∉ π ℤ`, the isotropy subgroup of
`rotBlock φ` in `O_2(ℂ)` equals `SO_2(ℂ)`. -/
theorem mem_isotropySubgroup_rotBlock_iff {φ : ℂ} (hφ : ∀ k : ℤ, φ ≠ k * Real.pi)
    (Q : Matrix.orthogonalGroup (Fin 2) ℂ) :
    Q ∈ isotropySubgroup (rotBlock φ) ↔
      (Q : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℂ := by
  have hsin : Complex.sin φ ≠ 0 := fun hs => by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs; exact hφ k hk
  rw [mem_isotropySubgroup_iff_commute, Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  have hQorth := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℂ).mp Q.2) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    ↓reduceIte, ← sq] at hQorth
  constructor
  · intro hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    have h01 := congr_fun (congr_fun hcomm 0) 1
    simp only [rotBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
    refine ⟨?_, ?_, hQorth⟩
    · apply mul_left_cancel₀ hsin; linear_combination -h01
    · apply mul_left_cancel₀ hsin; linear_combination h00
  · rintro ⟨hd, hbc, _⟩
    ext i j; simp only [rotBlock, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hd, hbc] <;> ring

end Papers.arxiv_2512_14871
