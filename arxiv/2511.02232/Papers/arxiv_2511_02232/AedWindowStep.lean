module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhigang Jia, Meiyue Shao, Yanjun Shao, "On
   Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue
   Problem", arXiv:2511.02232, https://arxiv.org/abs/2511.02232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02232.SchurReordering

/-!
# Quaternion Aggressive Early Deflation: Window Schur Decomposition, Deflation, and Bubble-Up

This module formalizes the single-step building blocks of the quaternion aggressive early deflation
(AED) procedure in Section 4.2 of Jia, Shao, and Shao (`arXiv:2511.02232`) in Lean with standard
axioms:

1. **Unreduced upper Hessenberg matrices and block-diagonal unitary embeddings**:
   `IsUnreducedUpperHessenberg` characterizes upper Hessenberg matrices with nonzero first
   subdiagonal entries; `embedTrailingUnitary p w U` ($\mathrm{diag}(I_p, U)$) and
   `embedLeadingUnitary u d Q` ($\mathrm{diag}(Q, I_d)$) embed unitary transformations into the
   trailing AED window and leading undeflatable submatrix.
2. **Stage 1 — Schur decomposition of the AED window**:
   Given an upper Hessenberg matrix $H \in \mathbb{H}^{(p + w) \times (p + w)}$, computing a
   unitary quaternion Schur decomposition $H_{2,2} = U_w T_w U_w^{\mathsf{H}}$ of the trailing
   $w \times w$ AED window and conjugating $H$ by $\mathrm{diag}(I_p, U_w)$ preserves the leading
   $p \times p$ Hessenberg block, transforms the window into quaternion Schur form $T_w$, and
   turns the subdiagonal coupling entry $\beta = H_{p, p - 1}$ into a spike vector
   $s = \beta \cdot U_w(0, \cdot) \in \mathbb{H}^w$.
3. **Stage 2 single steps — spike deflation and adjacent-swap bubble-up**:
   - Truncating the bottom spike entry $s_{w-1}$ to zero (`deflateBottomSpike`) incurs Frobenius
     backward perturbation $\|s_{w-1}\|$, preserves `IsAedSpikeSchurForm p (w - 1)` on the leading
     $(p + w - 1) \times (p + w - 1)$ submatrix, and decouples the trailing diagonal entry
     $\lambda \in \mathbb{C}_+$ as an exact right eigenvalue of the perturbed matrix.
   - Repeatedly applying the computational adjacent swap transformation `algSwapAdjacent`
     (`exists_aed_bubbleUp_bottom`) bubbles an undeflatable bottom diagonal entry up to the
     top-left of the active window while leaving the leading $p \times p$ block invariant and
     preserving `IsAedSpikeSchurForm`.

## Main declarations

* `Papers.arxiv_2511_02232.IsUnreducedUpperHessenberg`: unreduced upper Hessenberg predicate.
* `Papers.arxiv_2511_02232.embedTrailingUnitary`,
  `Papers.arxiv_2511_02232.embedLeadingUnitary`,
  `Papers.arxiv_2511_02232.embedTrailingUnitary_mem_unitary`,
  `Papers.arxiv_2511_02232.embedLeadingUnitary_mem_unitary`: block-diagonal unitary embeddings
  $\mathrm{diag}(I_p, U_w)$ and $\mathrm{diag}(Q_u, I_d)$.
* `Papers.arxiv_2511_02232.IsAedSpikeSchurForm`, `Papers.arxiv_2511_02232.aedSpikeVec`,
  `Papers.arxiv_2511_02232.exists_aed_stageOne`: Stage 1 Schur decomposition of the trailing
  AED window and spike formation.
* `Papers.arxiv_2511_02232.deflateBottomSpike`,
  `Papers.arxiv_2511_02232.frobNorm_sub_deflateBottomSpike`,
  `Papers.arxiv_2511_02232.deflateBottomSpike_last_row_zero`,
  `Papers.arxiv_2511_02232.isAedSpikeSchurForm_leading_of_deflateBottomSpike`,
  `Papers.arxiv_2511_02232.mem_rightEigenvalues_last_of_deflateBottomSpike`,
  `Papers.arxiv_2511_02232.exists_aed_bubbleUp_bottom`: Stage 2 spike truncation, exact
  Frobenius error, eigenvalue decoupling, and adjacent-swap bubble-up.

## Source correspondence

* `allinone.tex`, Section 4.2 (`\label{subsec:AED}`,
  lines 681–750):
  - Unreduced upper Hessenberg input (line 686): `IsUnreducedUpperHessenberg`.
  - Stage 1, Schur decomposition of the trailing $n_{\mathrm{win}} \times n_{\mathrm{win}}$ AED
    window and spike generation (lines 690–696):
    `embedTrailingUnitary`, `IsAedSpikeSchurForm`, `aedSpikeVec`, `exists_aed_stageOne`.
  - Stage 2 single steps, convergence truncation and bubble-up via Algorithm 5 (lines 698–707):
    `deflateBottomSpike`, `frobNorm_sub_deflateBottomSpike`,
    `mem_rightEigenvalues_last_of_deflateBottomSpike`, `exists_aed_bubbleUp_bottom`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2511_02232

/-! ### 1. Unreduced upper Hessenberg matrices and block-diagonal unitary embeddings -/

/-- A square quaternion matrix `H` is **unreduced upper Hessenberg** if it is upper Hessenberg
(`H i j = 0` whenever `j + 1 < i`) and every first subdiagonal entry `H (k + 1) k` is nonzero. -/
def IsUnreducedUpperHessenberg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) : Prop :=
  H.IsUpperHessenberg ∧ ∀ (k : ℕ) (hk : k + 1 < n), H ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ ≠ 0

/-- Defining formula for `IsUnreducedUpperHessenberg`. -/
theorem isUnreducedUpperHessenberg_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsUnreducedUpperHessenberg H =
      (H.IsUpperHessenberg ∧
        ∀ (k : ℕ) (hk : k + 1 < n), H ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ ≠ 0) := by
  rfl

/-- Equivalence characterization of `IsUnreducedUpperHessenberg`. -/
@[simp, grind =]
theorem isUnreducedUpperHessenberg_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsUnreducedUpperHessenberg H ↔
      H.IsUpperHessenberg ∧
        ∀ (k : ℕ) (hk : k + 1 < n), H ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ ≠ 0 := by
  rfl

/-- Block-diagonal embedding $\mathrm{diag}(I_p, U) \in M_{p + w}(\mathbb{H})$ acting as the
identity on the leading `p` indices and as `U` on the trailing `w` indices. -/
def embedTrailingUnitary (p w : ℕ) (U : Matrix (Fin w) (Fin w) ℍ[ℝ]) :
    Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    if hi : i.val < p then
      if hj : j.val < p then if i = j then 1 else 0 else 0
    else
      if hj : j.val < p then 0 else U ⟨i.val - p, by omega⟩ ⟨j.val - p, by omega⟩

/-- Defining formula for `embedTrailingUnitary`. -/
theorem embedTrailingUnitary_def (p w : ℕ) (U : Matrix (Fin w) (Fin w) ℍ[ℝ]) :
    embedTrailingUnitary p w U =
      Matrix.of fun i j ↦
        if hi : i.val < p then
          if hj : j.val < p then if i = j then 1 else 0 else 0
        else
          if hj : j.val < p then 0 else U ⟨i.val - p, by omega⟩ ⟨j.val - p, by omega⟩ := by
  rfl

/-- Leading-block entry of `embedTrailingUnitary`. -/
@[simp, grind =]
theorem embedTrailingUnitary_castAdd_castAdd (p w : ℕ) (U : Matrix (Fin w) (Fin w) ℍ[ℝ])
    (i j : Fin p) :
    embedTrailingUnitary p w U (Fin.castAdd w i) (Fin.castAdd w j) =
      (1 : Matrix (Fin p) (Fin p) ℍ[ℝ]) i j := by
  simp [embedTrailingUnitary_def, i.isLt, j.isLt, Matrix.one_apply]

/-- Upper-right block of `embedTrailingUnitary` is zero. -/
@[simp, grind =]
theorem embedTrailingUnitary_castAdd_natAdd (p w : ℕ) (U : Matrix (Fin w) (Fin w) ℍ[ℝ])
    (i : Fin p) (j : Fin w) :
    embedTrailingUnitary p w U (Fin.castAdd w i) (Fin.natAdd p j) = 0 := by
  simp [embedTrailingUnitary_def, i.isLt]

/-- Lower-left block of `embedTrailingUnitary` is zero. -/
@[simp, grind =]
theorem embedTrailingUnitary_natAdd_castAdd (p w : ℕ) (U : Matrix (Fin w) (Fin w) ℍ[ℝ])
    (i : Fin w) (j : Fin p) :
    embedTrailingUnitary p w U (Fin.natAdd p i) (Fin.castAdd w j) = 0 := by
  simp [embedTrailingUnitary_def, j.isLt]

/-- Trailing-block entry of `embedTrailingUnitary` equals `U`. -/
@[simp, grind =]
theorem embedTrailingUnitary_natAdd_natAdd (p w : ℕ) (U : Matrix (Fin w) (Fin w) ℍ[ℝ])
    (i j : Fin w) :
    embedTrailingUnitary p w U (Fin.natAdd p i) (Fin.natAdd p j) = U i j := by
  simp [embedTrailingUnitary_def]

/-- `embedTrailingUnitary` commutes with conjugate transpose. -/
theorem embedTrailingUnitary_conjTranspose (p w : ℕ) (U : Matrix (Fin w) (Fin w) ℍ[ℝ]) :
    (embedTrailingUnitary p w U)ᴴ = embedTrailingUnitary p w Uᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hi : i.val < p <;> by_cases hj : j.val < p
  all_goals
    simp only [embedTrailingUnitary_def, Matrix.conjTranspose_apply, Matrix.of_apply,
      hi, hj, ↓reduceDIte, star_zero]
  · by_cases hij : i = j <;> simp [hij, eq_comm]

private theorem sum_fin_add_split (p w : ℕ) (f : Fin (p + w) → ℍ[ℝ]) :
    ∑ k : Fin (p + w), f k =
      (∑ i : Fin p, f (Fin.castAdd w i)) + (∑ j : Fin w, f (Fin.natAdd p j)) := by
  rw [← Fin.sum_univ_add]

/-- `embedTrailingUnitary` preserves matrix multiplication. -/
theorem embedTrailingUnitary_mul (p w : ℕ) (U₁ U₂ : Matrix (Fin w) (Fin w) ℍ[ℝ]) :
    embedTrailingUnitary p w U₁ * embedTrailingUnitary p w U₂ =
      embedTrailingUnitary p w (U₁ * U₂) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, sum_fin_add_split]
  by_cases hi : i.val < p <;> by_cases hj : j.val < p
  · have hi' : i = Fin.castAdd w ⟨i.val, hi⟩ := by ext; simp
    have hj' : j = Fin.castAdd w ⟨j.val, hj⟩ := by ext; simp
    rw [hi', hj']
    simp only [embedTrailingUnitary_castAdd_castAdd, embedTrailingUnitary_castAdd_natAdd,
      embedTrailingUnitary_natAdd_castAdd, mul_zero, Finset.sum_const_zero, add_zero]
    simp [Matrix.one_apply]
  · have hi' : i = Fin.castAdd w ⟨i.val, hi⟩ := by ext; simp
    have hj' : j = Fin.natAdd p ⟨j.val - p, by omega⟩ := by ext; simp; omega
    rw [hi', hj']
    simp only [embedTrailingUnitary_castAdd_castAdd, embedTrailingUnitary_castAdd_natAdd,
      embedTrailingUnitary_natAdd_natAdd, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · have hi' : i = Fin.natAdd p ⟨i.val - p, by omega⟩ := by ext; simp; omega
    have hj' : j = Fin.castAdd w ⟨j.val, hj⟩ := by ext; simp
    rw [hi', hj']
    simp only [embedTrailingUnitary_natAdd_castAdd, embedTrailingUnitary_natAdd_natAdd,
      embedTrailingUnitary_castAdd_castAdd, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · have hi' : i = Fin.natAdd p ⟨i.val - p, by omega⟩ := by ext; simp; omega
    have hj' : j = Fin.natAdd p ⟨j.val - p, by omega⟩ := by ext; simp; omega
    rw [hi', hj']
    simp only [embedTrailingUnitary_natAdd_castAdd, embedTrailingUnitary_castAdd_natAdd,
      embedTrailingUnitary_natAdd_natAdd, mul_zero, Finset.sum_const_zero, zero_add,
      Matrix.mul_apply]

/-- `embedTrailingUnitary p w 1 = 1`. -/
theorem embedTrailingUnitary_one (p w : ℕ) :
    embedTrailingUnitary p w 1 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hi : i.val < p <;> by_cases hj : j.val < p
  · simp [embedTrailingUnitary_def, hi, hj, Matrix.one_apply]
  · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [embedTrailingUnitary_def, hi, hj, Matrix.one_apply, hne]
  · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    simp [embedTrailingUnitary_def, hi, hj, Matrix.one_apply, hne]
  · simp only [embedTrailingUnitary_def, hi, hj, ↓reduceDIte, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val - p, by omega⟩ : Fin w) ≠ ⟨j.val - p, by omega⟩ := fun h ↦
        hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      simp [hij, hne]

/-- If `U` is unitary, then `embedTrailingUnitary p w U` is unitary. -/
theorem embedTrailingUnitary_mem_unitary (p w : ℕ) {U : Matrix (Fin w) (Fin w) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin w) (Fin w) ℍ[ℝ])) :
    embedTrailingUnitary p w U ∈ unitary (Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [embedTrailingUnitary_conjTranspose, embedTrailingUnitary_mul, embedTrailingUnitary_mul,
    hU.1, hU.2, embedTrailingUnitary_one]
  exact ⟨rfl, rfl⟩

/-- Block-diagonal embedding $\mathrm{diag}(Q, I_d) \in M_{u + d}(\mathbb{H})$ acting as `Q` on
the leading `u` indices and as the identity on the trailing `d` indices. -/
def embedLeadingUnitary (u d : ℕ) (Q : Matrix (Fin u) (Fin u) ℍ[ℝ]) :
    Matrix (Fin (u + d)) (Fin (u + d)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    if hi : i.val < u then
      if hj : j.val < u then Q ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val < u then 0 else if i = j then 1 else 0

/-- Defining formula for `embedLeadingUnitary`. -/
theorem embedLeadingUnitary_def (u d : ℕ) (Q : Matrix (Fin u) (Fin u) ℍ[ℝ]) :
    embedLeadingUnitary u d Q =
      Matrix.of fun i j ↦
        if hi : i.val < u then
          if hj : j.val < u then Q ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else
          if j.val < u then 0 else if i = j then 1 else 0 := by
  rfl

/-- Leading-block entry of `embedLeadingUnitary` equals `Q`. -/
@[simp, grind =]
theorem embedLeadingUnitary_castAdd_castAdd (u d : ℕ) (Q : Matrix (Fin u) (Fin u) ℍ[ℝ])
    (i j : Fin u) :
    embedLeadingUnitary u d Q (Fin.castAdd d i) (Fin.castAdd d j) = Q i j := by
  simp [embedLeadingUnitary_def, i.isLt, j.isLt]

/-- Upper-right block of `embedLeadingUnitary` is zero. -/
@[simp, grind =]
theorem embedLeadingUnitary_castAdd_natAdd (u d : ℕ) (Q : Matrix (Fin u) (Fin u) ℍ[ℝ])
    (i : Fin u) (j : Fin d) :
    embedLeadingUnitary u d Q (Fin.castAdd d i) (Fin.natAdd u j) = 0 := by
  simp [embedLeadingUnitary_def, i.isLt]

/-- Lower-left block of `embedLeadingUnitary` is zero. -/
@[simp, grind =]
theorem embedLeadingUnitary_natAdd_castAdd (u d : ℕ) (Q : Matrix (Fin u) (Fin u) ℍ[ℝ])
    (i : Fin d) (j : Fin u) :
    embedLeadingUnitary u d Q (Fin.natAdd u i) (Fin.castAdd d j) = 0 := by
  simp [embedLeadingUnitary_def, j.isLt]

/-- Trailing-block entry of `embedLeadingUnitary` is the identity. -/
@[simp, grind =]
theorem embedLeadingUnitary_natAdd_natAdd (u d : ℕ) (Q : Matrix (Fin u) (Fin u) ℍ[ℝ])
    (i j : Fin d) :
    embedLeadingUnitary u d Q (Fin.natAdd u i) (Fin.natAdd u j) =
      (1 : Matrix (Fin d) (Fin d) ℍ[ℝ]) i j := by
  simp [embedLeadingUnitary_def, Matrix.one_apply]

/-- `embedLeadingUnitary` commutes with conjugate transpose. -/
theorem embedLeadingUnitary_conjTranspose (u d : ℕ) (Q : Matrix (Fin u) (Fin u) ℍ[ℝ]) :
    (embedLeadingUnitary u d Q)ᴴ = embedLeadingUnitary u d Qᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hi : i.val < u <;> by_cases hj : j.val < u <;> by_cases hij : i = j <;>
    simp [embedLeadingUnitary_def, Matrix.conjTranspose_apply, hi, hj, hij, eq_comm]

/-- `embedLeadingUnitary` preserves matrix multiplication. -/
theorem embedLeadingUnitary_mul (u d : ℕ) (Q₁ Q₂ : Matrix (Fin u) (Fin u) ℍ[ℝ]) :
    embedLeadingUnitary u d Q₁ * embedLeadingUnitary u d Q₂ =
      embedLeadingUnitary u d (Q₁ * Q₂) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, sum_fin_add_split]
  by_cases hi : i.val < u <;> by_cases hj : j.val < u
  · have hi' : i = Fin.castAdd d ⟨i.val, hi⟩ := by ext; simp
    have hj' : j = Fin.castAdd d ⟨j.val, hj⟩ := by ext; simp
    rw [hi', hj']
    simp only [embedLeadingUnitary_castAdd_castAdd, embedLeadingUnitary_castAdd_natAdd,
      embedLeadingUnitary_natAdd_castAdd, mul_zero, Finset.sum_const_zero, add_zero,
      Matrix.mul_apply]
  · have hi' : i = Fin.castAdd d ⟨i.val, hi⟩ := by ext; simp
    have hj' : j = Fin.natAdd u ⟨j.val - u, by omega⟩ := by ext; simp; omega
    rw [hi', hj']
    simp only [embedLeadingUnitary_castAdd_castAdd, embedLeadingUnitary_castAdd_natAdd,
      embedLeadingUnitary_natAdd_natAdd, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · have hi' : i = Fin.natAdd u ⟨i.val - u, by omega⟩ := by ext; simp; omega
    have hj' : j = Fin.castAdd d ⟨j.val, hj⟩ := by ext; simp
    rw [hi', hj']
    simp only [embedLeadingUnitary_natAdd_castAdd, embedLeadingUnitary_natAdd_natAdd,
      embedLeadingUnitary_castAdd_castAdd, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · have hi' : i = Fin.natAdd u ⟨i.val - u, by omega⟩ := by ext; simp; omega
    have hj' : j = Fin.natAdd u ⟨j.val - u, by omega⟩ := by ext; simp; omega
    rw [hi', hj']
    simp only [embedLeadingUnitary_natAdd_castAdd, embedLeadingUnitary_castAdd_natAdd,
      embedLeadingUnitary_natAdd_natAdd, mul_zero, Finset.sum_const_zero, zero_add]
    simp [Matrix.one_apply]

/-- `embedLeadingUnitary u d 1 = 1`. -/
theorem embedLeadingUnitary_one (u d : ℕ) :
    embedLeadingUnitary u d 1 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hi : i.val < u <;> by_cases hj : j.val < u
  · simp only [embedLeadingUnitary_def, hi, hj, ↓reduceDIte, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val, hi⟩ : Fin u) ≠ ⟨j.val, hj⟩ := fun h ↦
        hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
      simp [hij, hne]
  · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [embedLeadingUnitary_def, hi, hj, Matrix.one_apply, hne]
  · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    simp [embedLeadingUnitary_def, hi, hj, Matrix.one_apply, hne]
  · simp [embedLeadingUnitary_def, hi, hj, Matrix.one_apply]

/-- If `Q` is unitary, then `embedLeadingUnitary u d Q` is unitary. -/
theorem embedLeadingUnitary_mem_unitary (u d : ℕ) {Q : Matrix (Fin u) (Fin u) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin u) (Fin u) ℍ[ℝ])) :
    embedLeadingUnitary u d Q ∈ unitary (Matrix (Fin (u + d)) (Fin (u + d)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hQ ⊢
  rw [embedLeadingUnitary_conjTranspose, embedLeadingUnitary_mul, embedLeadingUnitary_mul,
    hQ.1, hQ.2, embedLeadingUnitary_one]
  exact ⟨rfl, rfl⟩

/-! ### 2. AED spike-Schur form and Stage 1 window Schur decomposition -/

/-- A matrix `M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]` is in **AED spike-Schur form** with
leading Hessenberg size `p` and active AED window size `w` if:
1. the trailing `w × w` window `M.submatrix (Fin.natAdd p) (Fin.natAdd p)` satisfies
   `IsQuatSchurForm`,
2. all lower-left entries `M (Fin.natAdd p r) (Fin.castAdd w c)` vanish whenever `c.val + 1 < p`
   (leaving only the vertical "spike" column `c = p - 1` when `0 < p`). -/
def IsAedSpikeSchurForm (p w : ℕ) (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) : Prop :=
  IsQuatSchurForm (M.submatrix (Fin.natAdd p) (Fin.natAdd p)) ∧
    ∀ (r : Fin w) (c : Fin p), c.val + 1 < p → M (Fin.natAdd p r) (Fin.castAdd w c) = 0

/-- Defining formula for `IsAedSpikeSchurForm`. -/
theorem isAedSpikeSchurForm_def (p w : ℕ) (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) :
    IsAedSpikeSchurForm p w M =
      (IsQuatSchurForm (M.submatrix (Fin.natAdd p) (Fin.natAdd p)) ∧
        ∀ (r : Fin w) (c : Fin p), c.val + 1 < p → M (Fin.natAdd p r) (Fin.castAdd w c) = 0) := by
  rfl

/-- Equivalence characterization of `IsAedSpikeSchurForm`. -/
@[simp, grind =]
theorem isAedSpikeSchurForm_iff (p w : ℕ) (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) :
    IsAedSpikeSchurForm p w M ↔
      IsQuatSchurForm (M.submatrix (Fin.natAdd p) (Fin.natAdd p)) ∧
        ∀ (r : Fin w) (c : Fin p), c.val + 1 < p → M (Fin.natAdd p r) (Fin.castAdd w c) = 0 := by
  rfl

/-- Spike vector $s \in \mathbb{H}^w$ extracted from column `p - 1` of the lower-left block of `M`
(zero when `p = 0`). -/
def aedSpikeVec (p w : ℕ) (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) : Fin w → ℍ[ℝ] :=
  if hp : 0 < p then
    fun r ↦ M (Fin.natAdd p r) (Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
  else
    0

/-- Defining formula for `aedSpikeVec`. -/
theorem aedSpikeVec_def (p w : ℕ) (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) :
    aedSpikeVec p w M =
      if hp : 0 < p then
        fun r ↦ M (Fin.natAdd p r) (Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩)
      else 0 := by
  rfl

/-- Entry formula for `aedSpikeVec` when `0 < p`. -/
theorem aedSpikeVec_apply_of_pos {p w : ℕ} (hp : 0 < p)
    (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) (r : Fin w) :
    aedSpikeVec p w M r =
      M (Fin.natAdd p r) (Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) := by
  simp [aedSpikeVec_def, hp]

/-- **Stage 1 of quaternion AED (window Schur decomposition and spike creation)**:
given any upper Hessenberg matrix `H : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]`, there exists a
unitary matrix `U_w : Matrix (Fin w) (Fin w) ℍ[ℝ]` such that conjugating `H` by
`Q₁ = embedTrailingUnitary p w U_w` leaves the leading `p × p` Hessenberg block unchanged,
places the trailing `w × w` AED window into `IsQuatSchurForm`, produces an AED spike-Schur matrix
`H₁ = Q₁ᴴ * H * Q₁`, and generates the spike `aedSpikeVec p w H₁ r = star (U_w 0 r) * β` where
`β` is the subdiagonal entry at `(p, p - 1)` (when `0 < p` and `0 < w`). -/
theorem exists_aed_stageOne (p w : ℕ) {H : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]}
    (hH : H.IsUpperHessenberg) :
    ∃ U_w : Matrix (Fin w) (Fin w) ℍ[ℝ],
      U_w ∈ unitary (Matrix (Fin w) (Fin w) ℍ[ℝ]) ∧
      let Q₁ := embedTrailingUnitary p w U_w
      let H₁ := Q₁ᴴ * H * Q₁
      Q₁ ∈ unitary (Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) ∧
      H₁.submatrix (Fin.castAdd w) (Fin.castAdd w) = H.submatrix (Fin.castAdd w) (Fin.castAdd w) ∧
      IsAedSpikeSchurForm p w H₁ ∧
      ∀ (hp : 0 < p) (hw : 0 < w) (r : Fin w),
        aedSpikeVec p w H₁ r =
          star (U_w ⟨0, hw⟩ r) *
            H (Fin.natAdd p ⟨0, hw⟩) (Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) := by
  obtain ⟨U_w, T_w, hU_w, hT_w, hH22⟩ :=
    exists_quatSchurForm (H.submatrix (Fin.natAdd p) (Fin.natAdd p))
  obtain ⟨hU_l, hU_r⟩ := Unitary.mem_iff.mp hU_w
  rw [Matrix.star_eq_conjTranspose] at hU_l hU_r
  have hQ₁_u := embedTrailingUnitary_mem_unitary p w hU_w
  have hQ₁_H : (embedTrailingUnitary p w U_w)ᴴ = embedTrailingUnitary p w U_wᴴ :=
    embedTrailingUnitary_conjTranspose p w U_w
  refine ⟨U_w, hU_w, hQ₁_u, ?_, ⟨?_, ?_⟩, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, hQ₁_H]
    simp_rw [sum_fin_add_split]
    simp [Matrix.one_apply]
  · have hsub :
        ((embedTrailingUnitary p w U_w)ᴴ * H * embedTrailingUnitary p w U_w).submatrix
          (Fin.natAdd p) (Fin.natAdd p) = T_w := by
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, hQ₁_H]
      simp_rw [sum_fin_add_split]
      simp only [embedTrailingUnitary_natAdd_castAdd, zero_mul, Finset.sum_const_zero, zero_add,
        embedTrailingUnitary_natAdd_natAdd, embedTrailingUnitary_castAdd_natAdd, mul_zero]
      have hT_rs : (U_wᴴ * H.submatrix (Fin.natAdd p) (Fin.natAdd p) * U_w) r s = T_w r s := by
        calc
          (U_wᴴ * H.submatrix (Fin.natAdd p) (Fin.natAdd p) * U_w) r s =
              (U_wᴴ * (U_w * T_w * U_wᴴ) * U_w) r s := by rw [hH22]
          _ = ((U_wᴴ * U_w) * T_w * (U_wᴴ * U_w)) r s := by simp only [Matrix.mul_assoc]
          _ = T_w r s := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
      simpa [Matrix.mul_apply] using hT_rs
    rwa [hsub]
  · intro r c hc
    simp only [Matrix.mul_apply, hQ₁_H]
    simp_rw [sum_fin_add_split]
    simp only [embedTrailingUnitary_natAdd_castAdd, zero_mul, Finset.sum_const_zero, zero_add,
      embedTrailingUnitary_natAdd_natAdd, embedTrailingUnitary_castAdd_castAdd, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hlt : (Fin.castAdd w c).val + 1 < (Fin.natAdd p k).val := by simp; omega
    rw [Matrix.isUpperHessenberg_fin_iff.mp hH (Fin.natAdd p k) (Fin.castAdd w c) hlt, mul_zero]
  · intro hp hw r
    rw [aedSpikeVec_apply_of_pos hp]
    simp only [Matrix.mul_apply, hQ₁_H]
    simp_rw [sum_fin_add_split]
    simp only [embedTrailingUnitary_natAdd_castAdd, zero_mul, Finset.sum_const_zero, zero_add,
      embedTrailingUnitary_natAdd_natAdd, embedTrailingUnitary_castAdd_castAdd, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single ⟨0, hw⟩]
    · simp [Matrix.conjTranspose_apply]
    · intro k _ hk
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
      have hlt : (Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩).val + 1 <
          (Fin.natAdd p k).val := by simp; omega
      rw [Matrix.isUpperHessenberg_fin_iff.mp hH (Fin.natAdd p k)
        (Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) hlt, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### 3. Stage 2: Spike deflation, Frobenius perturbation bound, and bubble-up reordering -/

/-- Truncates the bottom entry `(Fin.natAdd p ⟨w - 1, _⟩, Fin.castAdd w ⟨p - 1, _⟩)` of the AED
spike to zero (leaving `M` unchanged when `p = 0`). -/
def deflateBottomSpike (p w : ℕ) (hw : 0 < w)
    (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) :
    Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ] :=
  if hp : 0 < p then
    let rLast : Fin (p + w) := Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
    let cSpike : Fin (p + w) := Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
    Matrix.of fun i j ↦ if i = rLast ∧ j = cSpike then 0 else M i j
  else
    M

/-- Defining formula for `deflateBottomSpike`. -/
theorem deflateBottomSpike_def (p w : ℕ) (hw : 0 < w)
    (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) :
    deflateBottomSpike p w hw M =
      if hp : 0 < p then
        let rLast : Fin (p + w) := Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
        let cSpike : Fin (p + w) := Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
        Matrix.of fun i j ↦ if i = rLast ∧ j = cSpike then 0 else M i j
      else M := by
  rfl

/-- Exact Frobenius norm of the perturbation `M - deflateBottomSpike p w hw M` equals the norm
of the truncated bottom spike entry `‖aedSpikeVec p w M ⟨w - 1, _⟩‖`. -/
theorem frobNorm_sub_deflateBottomSpike (p w : ℕ) (hw : 0 < w)
    (M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]) :
    (M - deflateBottomSpike p w hw M).quatFrobNorm =
      ‖aedSpikeVec p w M ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩‖ := by
  by_cases hp : 0 < p
  · let rLast : Fin (p + w) := Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
    let cSpike : Fin (p + w) := Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
    have hdiff : M - deflateBottomSpike p w hw M =
        Matrix.of fun i j ↦
          if i = rLast ∧ j = cSpike then aedSpikeVec p w M ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
          else 0 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.sub_apply, deflateBottomSpike_def, hp, ↓reduceDIte, Matrix.of_apply,
        aedSpikeVec_apply_of_pos hp]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; exact sub_zero _
      · exact sub_self _
    rw [hdiff, Matrix.quatFrobNorm_def, Finset.sum_eq_single rLast]
    · rw [Finset.sum_eq_single cSpike]
      · simp [Real.sqrt_sq (norm_nonneg _)]
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [deflateBottomSpike_def, aedSpikeVec_def, hp, Matrix.quatFrobNorm_zero]

/-- After truncating the bottom spike entry of an `IsAedSpikeSchurForm p w M` matrix (`0 < w`),
the entire last row `rLast` of `M' = deflateBottomSpike p w hw M` vanishes off the diagonal. -/
theorem deflateBottomSpike_last_row_zero {p w : ℕ} (hw : 0 < w)
    {M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]} (hM : IsAedSpikeSchurForm p w M)
    {j : Fin (p + w)} (hj : j ≠ Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩) :
    deflateBottomSpike p w hw M (Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩) j = 0 := by
  let rLast : Fin (p + w) := Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
  by_cases hjp : j.val < p
  · have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hjp
    simp only [deflateBottomSpike_def, hp, ↓reduceDIte, Matrix.of_apply, true_and]
    by_cases hj_last : j.val = p - 1
    · have hj_eq : j = Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := by ext; simp [hj_last]
      simp [hj_eq]
    · have hj_ne : j ≠ Fin.castAdd w ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := fun h ↦
        hj_last (by have hv := congrArg Fin.val h; simpa using hv)
      simp only [hj_ne, ↓reduceIte]
      have hj_cast : j = Fin.castAdd w ⟨j.val, hjp⟩ := by ext; simp
      rw [hj_cast]
      exact hM.2 ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ ⟨j.val, hjp⟩ (by dsimp; omega)
  · have hM'_eq : deflateBottomSpike p w hw M rLast j = M rLast j := by
      by_cases hp : 0 < p
      · simp only [deflateBottomSpike_def, hp, ↓reduceDIte, Matrix.of_apply]
        split_ifs with h
        · exfalso
          have hv := congrArg Fin.val h.2
          simp at hv
          omega
        · rfl
      · simp [deflateBottomSpike_def, hp]
    rw [hM'_eq]
    have hj_nat : j = Fin.natAdd p ⟨j.val - p, by omega⟩ := by ext; simp; omega
    rw [hj_nat]
    have hlt : (⟨j.val - p, by omega⟩ : Fin w) < ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ := by
      simp only [Fin.lt_def]
      have hne_val : j.val ≠ p + (w - 1) := fun h ↦ hj (Fin.ext (by simp [h]))
      omega
    exact hM.1.isUpperTriangular hlt

/-- Truncating the bottom spike entry preserves `IsAedSpikeSchurForm p (w - 1)` on the leading
`(p + (w - 1)) × (p + (w - 1))` principal submatrix. -/
theorem isAedSpikeSchurForm_leading_of_deflateBottomSpike {p w : ℕ} (hw : 0 < w)
    {M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]} (hM : IsAedSpikeSchurForm p w M) :
    IsAedSpikeSchurForm p (w - 1)
      ((deflateBottomSpike p w hw M).submatrix
        (Fin.castLE (by omega)) (Fin.castLE (by omega))) := by
  let rLast : Fin (p + w) := Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
  have hM'_eq : ∀ i j : Fin (p + (w - 1)),
      deflateBottomSpike p w hw M (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) =
        M (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) := by
    intro i j
    by_cases hp : 0 < p
    · simp only [deflateBottomSpike_def, hp, ↓reduceDIte, Matrix.of_apply]
      split_ifs with h
      · exfalso
        have hv := congrArg Fin.val h.1
        simp at hv
        omega
      · rfl
    · simp [deflateBottomSpike_def, hp]
  refine ⟨?_, ?_⟩
  · have hsub_eq :
        ((deflateBottomSpike p w hw M).submatrix (Fin.castLE (by omega))
            (Fin.castLE (by omega))).submatrix (Fin.natAdd p) (Fin.natAdd p) =
          (M.submatrix (Fin.natAdd p) (Fin.natAdd p)).submatrix
            (Fin.castLE (Nat.sub_le w 1)) (Fin.castLE (Nat.sub_le w 1)) := by
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.submatrix_apply]
      rw [hM'_eq]
      congr 1
    rw [hsub_eq]
    exact hM.1.submatrix_castLE (Nat.sub_le w 1)
  · intro r c hc
    simp only [Matrix.submatrix_apply]
    rw [hM'_eq]
    have hr_eq : Fin.castLE (by omega) (Fin.natAdd p r) =
        Fin.natAdd p (Fin.castLE (Nat.sub_le w 1) r) := by ext; simp
    have hc_eq : Fin.castLE (by omega) (Fin.castAdd (w - 1) c) = Fin.castAdd w c := by ext; simp
    rw [hr_eq, hc_eq]
    exact hM.2 _ c hc

private def finPredSumOneEquiv (m : ℕ) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
  invFun := Fin.lastCases (Sum.inr 0) Sum.inl
  left_inv x := by
    rcases x with i | j
    · simp
    · fin_cases j; simp
  right_inv k := by
    refine Fin.lastCases ?_ ?_ k <;> simp

/-- **Exact eigenvalue decoupling upon bottom spike truncation**: for `0 < w` and
`IsAedSpikeSchurForm p w M`, the trailing diagonal entry
`λ = M (Fin.natAdd p ⟨w - 1, _⟩) (Fin.natAdd p ⟨w - 1, _⟩)` lies in `ℂ₊` and is an exact right
eigenvalue of `deflateBottomSpike p w hw M` (and hence also a complex eigenvalue of its complex
adjoint `(deflateBottomSpike p w hw M).quatToComplex`). -/
theorem mem_rightEigenvalues_last_of_deflateBottomSpike {p w : ℕ} (hw : 0 < w)
    {M : Matrix (Fin (p + w)) (Fin (p + w)) ℍ[ℝ]} (hM : IsAedSpikeSchurForm p w M) :
    let M' := deflateBottomSpike p w hw M
    let rLast : Fin (p + w) := Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
    IsStandardComplex (M' rLast rLast) ∧
      M' rLast rLast ∈ M'.rightEigenvalues ∧
      (M'.quatToComplex).charpoly.IsRoot (Quaternion.cFst (M' rLast rLast)) := by
  let rLast : Fin (p + w) := Fin.natAdd p ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
  let M' := deflateBottomSpike p w hw M
  have hM'_diag : M' rLast rLast = M rLast rLast := by
    by_cases hp : 0 < p
    · simp only [M', deflateBottomSpike_def, hp, ↓reduceDIte, Matrix.of_apply]
      split_ifs with h
      · exfalso
        have hv := congrArg Fin.val h.2
        simp [rLast] at hv
        omega
      · rfl
    · simp [M', deflateBottomSpike_def, hp]
  have hstd : IsStandardComplex (M' rLast rLast) := by
    rw [hM'_diag]
    exact hM.1.isStandardComplex_diag ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
  let z₀ : ℂ := Quaternion.cFst (M' rLast rLast)
  have hz₀_coe : (z₀ : ℍ[ℝ]) = M' rLast rLast := coeComplex_cFst_of_isStandardComplex hstd
  have hdim : (p + w - 1) + 1 = p + w := by omega
  let e : Fin (p + w - 1) ⊕ Fin 1 ≃ Fin (p + w) :=
    (finPredSumOneEquiv (p + w - 1)).trans (finCongr hdim)
  have he_last : e (Sum.inr 0) = rLast := by
    ext; simp [e, finPredSumOneEquiv, rLast]; omega
  let B₁₁ : Matrix (Fin (p + w - 1)) (Fin (p + w - 1)) ℍ[ℝ] :=
    (Matrix.reindex e.symm e.symm M').submatrix Sum.inl Sum.inl
  let B₁₂ : Matrix (Fin (p + w - 1)) (Fin 1) ℍ[ℝ] :=
    (Matrix.reindex e.symm e.symm M').submatrix Sum.inl Sum.inr
  let B₂₂ : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ (z₀ : ℍ[ℝ])
  have hM're : Matrix.reindex e.symm e.symm M' = Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂ := by
    refine Matrix.ext fun r s ↦ ?_
    rcases r with i | i <;> rcases s with j | j
    · rfl
    · rfl
    · fin_cases i
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, Matrix.submatrix_apply]
      have h0 : e (Sum.inr ⟨0, Nat.zero_lt_one⟩) = rLast := he_last
      rw [h0]
      refine deflateBottomSpike_last_row_zero hw hM fun h ↦ ?_
      have hv := congrArg Fin.val h
      simp [e, finPredSumOneEquiv] at hv
      omega
    · fin_cases i; fin_cases j
      simp [Matrix.reindex_apply, he_last, B₂₂, hz₀_coe]
  have hchar_re :
      M'.quatToComplex.charpoly = (Matrix.reindex e.symm e.symm M').quatToComplex.charpoly := by
    rw [Matrix.quatToComplex_reindex, Matrix.charpoly_reindex]
  have hroot : M'.quatToComplex.charpoly.IsRoot z₀ := by
    rw [hchar_re, hM're]
    have hcomm := Matrix.reindex_sumSumSumComm_quatToComplex_fromBlocks B₁₁ B₁₂ 0 B₂₂
    rw [← Matrix.charpoly_reindex
        (Equiv.sumSumSumComm (Fin (p + w - 1)) (Fin 1) (Fin (p + w - 1)) (Fin 1)),
      hcomm, Matrix.quatToComplex_zero, Matrix.charpoly_fromBlocks_zero₂₁,
      Polynomial.IsRoot.def, Polynomial.eval_mul]
    obtain ⟨z, hz_im, hz_eq⟩ := (isStandardComplex_iff _).mp hstd
    have hz_eq' : (z₀ : ℍ[ℝ]) = (z : ℍ[ℝ]) := hz₀_coe.trans hz_eq
    have hzz : z₀ = z := by simpa using congrArg Quaternion.cFst hz_eq'
    have hstd_z₀ : IsStandardComplex (z₀ : ℍ[ℝ]) :=
      (isStandardComplex_iff _).mpr ⟨z₀, hzz ▸ hz_im, rfl⟩
    have hB₂₂_schur : IsQuatSchurForm B₂₂ := by
      rw [isQuatSchurForm_iff]
      refine ⟨fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _), ?_⟩
      intro i; fin_cases i
      simpa [B₂₂] using hstd_z₀
    have hB₂₂_eig : (z₀ : ℍ[ℝ]) ∈ B₂₂.rightEigenvalues := by
      rw [mem_rightEigenvalues_of_isQuatSchurForm_iff hB₂₂_schur hstd_z₀]
      exact ⟨0, by simp only [B₂₂, Matrix.of_apply]⟩
    have hB₂₂_root : B₂₂.quatToComplex.charpoly.IsRoot z₀ :=
      (Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly B₂₂ z₀).mp hB₂₂_eig
    rw [Polynomial.IsRoot.def] at hB₂₂_root
    simp [hB₂₂_root]
  have hmem_eig : M' rLast rLast ∈ M'.rightEigenvalues := by
    rw [← hz₀_coe, Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly]
    exact hroot
  exact ⟨hstd, hmem_eig, hroot⟩

/-- **Stage 2b bubble-up of an undeflatable AED window eigenvalue**:
given `M : Matrix (Fin (p + (m + 1))) (Fin (p + (m + 1))) ℍ[ℝ]` in `IsAedSpikeSchurForm p (m + 1)`,
repeatedly applying `algSwapAdjacent` bubbles the bottom window entry at `p + m` up to the
top-left of the active window `p + 0` via a unitary product `Q_bub` of embedded adjacent swaps,
acting as the identity on all rows and columns `< p`, leaving the leading `p × p` block invariant,
preserving `IsAedSpikeSchurForm p (m + 1)`, and shifting the remaining `m` window diagonal entries
down by one slot. -/
theorem exists_aed_bubbleUp_bottom (p m : ℕ)
    {M : Matrix (Fin (p + (m + 1))) (Fin (p + (m + 1))) ℍ[ℝ]}
    (hM : IsAedSpikeSchurForm p (m + 1) M) :
    ∃ Q_bub : Matrix (Fin (p + (m + 1))) (Fin (p + (m + 1))) ℍ[ℝ],
      IsAdjacentSwapProduct Q_bub ∧
      Q_bub ∈ unitary (Matrix (Fin (p + (m + 1))) (Fin (p + (m + 1))) ℍ[ℝ]) ∧
      (∀ i j : Fin (p + (m + 1)), i.val < p ∨ j.val < p → Q_bub i j = if i = j then 1 else 0) ∧
      (Q_bubᴴ * M * Q_bub).submatrix (Fin.castAdd (m + 1)) (Fin.castAdd (m + 1)) =
        M.submatrix (Fin.castAdd (m + 1)) (Fin.castAdd (m + 1)) ∧
      IsAedSpikeSchurForm p (m + 1) (Q_bubᴴ * M * Q_bub) ∧
      (Q_bubᴴ * M * Q_bub) (Fin.natAdd p ⟨0, Nat.zero_lt_succ m⟩)
          (Fin.natAdd p ⟨0, Nat.zero_lt_succ m⟩) =
        M (Fin.natAdd p ⟨m, Nat.lt_succ_self m⟩) (Fin.natAdd p ⟨m, Nat.lt_succ_self m⟩) ∧
      ∀ j : Fin m,
        (Q_bubᴴ * M * Q_bub) (Fin.natAdd p j.succ) (Fin.natAdd p j.succ) =
          M (Fin.natAdd p j.castSucc) (Fin.natAdd p j.castSucc) := by
  induction m with
  | zero =>
    refine ⟨1, IsAdjacentSwapProduct.one, one_mem _,
      fun i j _ ↦ by simp [Matrix.one_apply], by simp, by simpa using hM,
      by simp, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    let k : Fin (p + (m + 2)) := Fin.natAdd p ⟨m, by omega⟩
    have hk : k.val + 1 < p + (m + 2) := by simp [k]; omega
    let G_last := algSwapAdjacent M k hk
    let M₁ := G_lastᴴ * M * G_last
    have hG_last_def : G_last = embedAdjacentTwoByTwo k hk
        (algSwapGivens (Matrix.of ![![M k k, M k ⟨k.val + 1, hk⟩],
          ![M ⟨k.val + 1, hk⟩ k, M ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩]])) :=
      algSwapAdjacent_def M k hk
    have hM₁_lead : M₁.submatrix (Fin.castAdd (m + 2)) (Fin.castAdd (m + 2)) =
        M.submatrix (Fin.castAdd (m + 2)) (Fin.castAdd (m + 2)) := by
      refine Matrix.ext fun i j ↦ ?_
      have hi : Fin.castAdd (m + 2) i ∉ ({k, ⟨k.val + 1, hk⟩} : Set (Fin (p + (m + 2)))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ by have hv := congrArg Fin.val h; simp [k] at hv; omega,
               fun h ↦ by have hv := congrArg Fin.val h; simp [k] at hv; omega⟩
      have hj : Fin.castAdd (m + 2) j ∉ ({k, ⟨k.val + 1, hk⟩} : Set (Fin (p + (m + 2)))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ by have hv := congrArg Fin.val h; simp [k] at hv; omega,
               fun h ↦ by have hv := congrArg Fin.val h; simp [k] at hv; omega⟩
      simp only [Matrix.submatrix_apply, M₁, G_last, hG_last_def]
      exact conj_embedAdjacentTwoByTwo_apply_of_notMem k hk _ M hi hj
    have hM₁_spike : ∀ (r : Fin (m + 2)) (c : Fin p),
        c.val + 1 < p → M₁ (Fin.natAdd p r) (Fin.castAdd (m + 2) c) = 0 := by
      intro r c hc
      have hc_not : Fin.castAdd (m + 2) c ∉ ({k, ⟨k.val + 1, hk⟩} : Set (Fin (p + (m + 2)))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ by have hv := congrArg Fin.val h; simp [k] at hv; omega,
               fun h ↦ by have hv := congrArg Fin.val h; simp [k] at hv; omega⟩
      by_cases hr_not : Fin.natAdd p r ∉ ({k, ⟨k.val + 1, hk⟩} : Set (Fin (p + (m + 2))))
      · simp only [M₁, G_last, hG_last_def]
        rw [conj_embedAdjacentTwoByTwo_apply_of_notMem k hk _ M hr_not hc_not]
        exact hM.2 r c hc
      · have hcols := conj_embedAdjacentTwoByTwo_col_zero_of_notMem k hk
          (algSwapGivens (Matrix.of ![![M k k, M k ⟨k.val + 1, hk⟩],
            ![M ⟨k.val + 1, hk⟩ k, M ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩]])) M hc_not
          ⟨by have hk_eq : k = Fin.natAdd p ⟨m, by omega⟩ := rfl
              rw [hk_eq]; exact hM.2 ⟨m, by omega⟩ c hc,
           by have hk₁_eq : (⟨k.val + 1, hk⟩ : Fin (p + (m + 2))) =
                Fin.natAdd p ⟨m + 1, by omega⟩ := by ext; simp [k]; omega
              rw [hk₁_eq]; exact hM.2 ⟨m + 1, by omega⟩ c hc⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hr_not
        simp only [M₁, G_last, hG_last_def]
        rcases hr_not with hr0 | hr1
        · rw [hr0]; exact hcols.1
        · rw [hr1]; exact hcols.2
    have hM₁_win_conj :
        M₁.submatrix (Fin.natAdd p) (Fin.natAdd p) =
          (algSwapAdjacent (M.submatrix (Fin.natAdd p) (Fin.natAdd p)) ⟨m, by omega⟩
              (by dsimp; omega))ᴴ *
            (M.submatrix (Fin.natAdd p) (Fin.natAdd p)) *
            algSwapAdjacent (M.submatrix (Fin.natAdd p) (Fin.natAdd p)) ⟨m, by omega⟩
              (by dsimp; omega) := by
      let W := M.submatrix (Fin.natAdd p) (Fin.natAdd p)
      let g2 := algSwapGivens (Matrix.of ![![W ⟨m, by omega⟩ ⟨m, by omega⟩,
        W ⟨m, by omega⟩ ⟨m + 1, by omega⟩],
        ![W ⟨m + 1, by omega⟩ ⟨m, by omega⟩, W ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩]])
      have hg2_eq : algSwapGivens (Matrix.of ![![M k k, M k ⟨k.val + 1, hk⟩],
          ![M ⟨k.val + 1, hk⟩ k, M ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩]]) = g2 := by
        congr 1
      have hadj_W : algSwapAdjacent W ⟨m, by omega⟩ (by dsimp; omega) =
          embedAdjacentTwoByTwo ⟨m, by omega⟩ _ g2 :=
        algSwapAdjacent_def W ⟨m, by omega⟩ (by dsimp; omega)
      rw [hadj_W]
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.submatrix_apply, M₁, G_last, hG_last_def, hg2_eq,
        embedAdjacentTwoByTwo_conjTranspose, Matrix.mul_apply]
      rw [sum_fin_add_split]
      have hzero_right : ∀ i : Fin p,
          embedAdjacentTwoByTwo k hk g2 (Fin.castAdd (m + 2) i) (Fin.natAdd p s) = 0 := by
        intro i
        have hi_ne : Fin.castAdd (m + 2) i ≠ k := fun h ↦ by
          have hv := congrArg Fin.val h; simp [k] at hv; omega
        have hi_ne₁ : Fin.castAdd (m + 2) i ≠ ⟨k.val + 1, hk⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp [k] at hv; omega
        rw [(embedAdjacentTwoByTwo_apply_of_ne k hk g2 hi_ne hi_ne₁ (Fin.natAdd p s)).1,
          Matrix.one_apply_ne (fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; omega)]
      rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hzero_right i, mul_zero]), zero_add]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hright_u : embedAdjacentTwoByTwo k hk g2 (Fin.natAdd p u) (Fin.natAdd p s) =
          embedAdjacentTwoByTwo ⟨m, by omega⟩ (by dsimp; omega) g2 u s := by
        simp only [embedAdjacentTwoByTwo_def, Matrix.of_apply]
        have heq1 : (Fin.natAdd p u = k) ↔ (u = ⟨m, by omega⟩) := by
          simp [Fin.ext_iff, k]
        have heq2 : (Fin.natAdd p u = ⟨k.val + 1, hk⟩) ↔
            (u = ⟨m + 1, by omega⟩) := by
          simp [Fin.ext_iff, k]; omega
        have heq3 : (Fin.natAdd p s = k) ↔ (s = ⟨m, by omega⟩) := by
          simp [Fin.ext_iff, k]
        have heq4 : (Fin.natAdd p s = ⟨k.val + 1, hk⟩) ↔
            (s = ⟨m + 1, by omega⟩) := by
          simp [Fin.ext_iff, k]; omega
        have heq5 : (Fin.natAdd p u = Fin.natAdd p s) ↔ (u = s) := by
          simp [Fin.ext_iff]
        simp only [heq1, heq2, heq3, heq4, heq5]
      rw [hright_u]
      congr 1
      rw [sum_fin_add_split]
      have hzero_left : ∀ i : Fin p,
          embedAdjacentTwoByTwo k hk g2ᴴ (Fin.natAdd p r) (Fin.castAdd (m + 2) i) = 0 := by
        intro i
        have hi_ne : Fin.castAdd (m + 2) i ≠ k := fun h ↦ by
          have hv := congrArg Fin.val h; simp [k] at hv; omega
        have hi_ne₁ : Fin.castAdd (m + 2) i ≠ ⟨k.val + 1, hk⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp [k] at hv; omega
        rw [(embedAdjacentTwoByTwo_apply_of_ne k hk g2ᴴ hi_ne hi_ne₁ (Fin.natAdd p r)).2,
          Matrix.one_apply_ne (fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; omega)]
      rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hzero_left i, zero_mul]), zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hleft_v : embedAdjacentTwoByTwo k hk g2ᴴ (Fin.natAdd p r) (Fin.natAdd p v) =
          embedAdjacentTwoByTwo ⟨m, by omega⟩ (by dsimp; omega) g2ᴴ r v := by
        simp only [embedAdjacentTwoByTwo_def, Matrix.of_apply]
        have heq1 : (Fin.natAdd p r = k) ↔ (r = ⟨m, by omega⟩) := by
          simp [Fin.ext_iff, k]
        have heq2 : (Fin.natAdd p r = ⟨k.val + 1, hk⟩) ↔
            (r = ⟨m + 1, by omega⟩) := by
          simp [Fin.ext_iff, k]; omega
        have heq3 : (Fin.natAdd p v = k) ↔ (v = ⟨m, by omega⟩) := by
          simp [Fin.ext_iff, k]
        have heq4 : (Fin.natAdd p v = ⟨k.val + 1, hk⟩) ↔
            (v = ⟨m + 1, by omega⟩) := by
          simp [Fin.ext_iff, k]; omega
        have heq5 : (Fin.natAdd p r = Fin.natAdd p v) ↔ (r = v) := by
          simp [Fin.ext_iff]
        simp only [heq1, heq2, heq3, heq4, heq5]
      rw [hleft_v]
    obtain ⟨hW₁_schur, hW₁_m, hW₁_m1, hW₁_other⟩ :=
      conj_algSwapAdjacent_isQuatSchurForm hM.1 ⟨m, by omega⟩ (by dsimp; omega)
    have hM₁_schur : IsAedSpikeSchurForm p (m + 2) M₁ := by
      refine ⟨?_, hM₁_spike⟩
      rw [hM₁_win_conj]
      exact hW₁_schur
    have hdim_sub : p + (m + 1) + 1 = p + (m + 2) := by omega
    let e_sub : Fin (p + (m + 1) + 1) ≃ Fin (p + (m + 2)) := finCongr hdim_sub
    let M₁_lead : Matrix (Fin (p + (m + 1))) (Fin (p + (m + 1))) ℍ[ℝ] :=
      M₁.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
    have hM₁_lead_spike : IsAedSpikeSchurForm p (m + 1) M₁_lead := by
      refine ⟨?_, ?_⟩
      · have hsub_eq : M₁_lead.submatrix (Fin.natAdd p) (Fin.natAdd p) =
            (M₁.submatrix (Fin.natAdd p) (Fin.natAdd p)).submatrix
              (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by
          refine Matrix.ext fun r s ↦ ?_
          simp only [M₁_lead, Matrix.submatrix_apply]
          congr 1
        rw [hsub_eq]
        exact hM₁_schur.1.submatrix_castLE (by omega)
      · intro r c hc
        simp only [M₁_lead, Matrix.submatrix_apply]
        have hr_eq : Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 2)) (Fin.natAdd p r) =
            Fin.natAdd p (Fin.castLE (by omega : m + 1 ≤ m + 2) r) := by ext; simp
        have hc_eq : Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 2)) (Fin.castAdd (m + 1) c) =
            Fin.castAdd (m + 2) c := by ext; simp
        rw [hr_eq, hc_eq]
        exact hM₁_schur.2 _ c hc
    obtain ⟨Q_ih, hQ_ih_prod, hQ_ih_u, hQ_ih_fix, hQ_ih_lead, hQ_ih_spike, hQ_ih_0, hQ_ih_shift⟩ :=
      ih hM₁_lead_spike
    let Q_ih_ext : Matrix (Fin (p + (m + 2))) (Fin (p + (m + 2))) ℍ[ℝ] :=
      Matrix.reindex e_sub e_sub (embedLeadingUnitary (p + (m + 1)) 1 Q_ih)
    have hQ_ih_ext_prod : IsAdjacentSwapProduct Q_ih_ext := by
      have hlift : ∀ R : Matrix (Fin (p + (m + 1))) (Fin (p + (m + 1))) ℍ[ℝ],
          IsAdjacentSwapProduct R →
            IsAdjacentSwapProduct
              (Matrix.reindex e_sub e_sub (embedLeadingUnitary (p + (m + 1)) 1 R)) := by
        intro R hR
        induction hR with
        | one =>
          have h1 : Matrix.reindex e_sub e_sub (embedLeadingUnitary (p + (m + 1)) 1 1) = 1 := by
            rw [embedLeadingUnitary_one]
            refine Matrix.ext fun a b ↦ ?_
            simp [Matrix.reindex_apply, Matrix.one_apply]
          rw [h1]
          exact IsAdjacentSwapProduct.one
        | @mul_adjacent R₀ r hr G hG _ ihR =>
          have hmul_eq :
              Matrix.reindex e_sub e_sub
                  (embedLeadingUnitary (p + (m + 1)) 1 (R₀ * embedAdjacentTwoByTwo r hr G)) =
                Matrix.reindex e_sub e_sub (embedLeadingUnitary (p + (m + 1)) 1 R₀) *
                  embedAdjacentTwoByTwo ⟨r.val, by omega⟩ (by dsimp; omega) G := by
            rw [← embedLeadingUnitary_mul]
            refine Matrix.ext fun a b ↦ ?_
            rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
              ← Equiv.sum_comp e_sub.symm, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            simp only [Matrix.reindex_apply]
            congr 1
            have hes_val : ∀ y : Fin (p + (m + 2)), (e_sub.symm y).val = y.val := fun _ ↦ rfl
            have hz_lt : z.val < p + (m + 2) := z.isLt
            have hb_lt : b.val < p + (m + 2) := b.isLt
            by_cases hz_last : z.val = p + (m + 1)
            · by_cases hb_last : b.val = p + (m + 1)
              · have hz_eq : e_sub.symm z = Fin.natAdd (p + (m + 1)) 0 := by
                  ext; simp [hes_val]; omega
                have hb_eq : e_sub.symm b = Fin.natAdd (p + (m + 1)) 0 := by
                  ext; simp [hes_val]; omega
                have hzb : z = b := Fin.ext (hz_last.trans hb_last.symm)
                rw [hz_eq, hb_eq, embedLeadingUnitary_natAdd_natAdd, Matrix.one_apply_eq,
                  hzb, (embedAdjacentTwoByTwo_apply_of_ne ⟨r.val, by omega⟩ (by dsimp; omega) G
                    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
                    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) b).1,
                  Matrix.one_apply_eq]
              · have hz_eq : e_sub.symm z = Fin.natAdd (p + (m + 1)) 0 := by
                  ext; simp [hes_val]; omega
                have hb_eq : e_sub.symm b = Fin.castAdd 1 ⟨b.val, by omega⟩ := by
                  ext; simp [hes_val]
                have hzb : z ≠ b := fun h ↦ hb_last (h ▸ hz_last)
                rw [hz_eq, hb_eq, embedLeadingUnitary_natAdd_castAdd,
                  (embedAdjacentTwoByTwo_apply_of_ne ⟨r.val, by omega⟩ (by dsimp; omega) G
                    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
                    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) b).1,
                  Matrix.one_apply_ne hzb]
            · by_cases hb_last : b.val = p + (m + 1)
              · have hz_eq : e_sub.symm z = Fin.castAdd 1 ⟨z.val, by omega⟩ := by
                  ext; simp [hes_val]
                have hb_eq : e_sub.symm b = Fin.natAdd (p + (m + 1)) 0 := by
                  ext; simp [hes_val]; omega
                have hzb : z ≠ b := fun h ↦ hz_last (h.symm ▸ hb_last)
                rw [hz_eq, hb_eq, embedLeadingUnitary_castAdd_natAdd,
                  (embedAdjacentTwoByTwo_apply_of_ne ⟨r.val, by omega⟩ (by dsimp; omega) G
                    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
                    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) z).2,
                  Matrix.one_apply_ne hzb]
              · have hz_eq : e_sub.symm z = Fin.castAdd 1 ⟨z.val, by omega⟩ := by
                  ext; simp [hes_val]
                have hb_eq : e_sub.symm b = Fin.castAdd 1 ⟨b.val, by omega⟩ := by
                  ext; simp [hes_val]
                rw [hz_eq, hb_eq, embedLeadingUnitary_castAdd_castAdd]
                simp only [embedAdjacentTwoByTwo_def, Matrix.of_apply, Fin.ext_iff]
          rw [hmul_eq]
          exact IsAdjacentSwapProduct.mul_adjacent (by dsimp; omega) hG ihR
      exact hlift Q_ih hQ_ih_prod
    let Q_bub : Matrix (Fin (p + (m + 1 + 1))) (Fin (p + (m + 1 + 1))) ℍ[ℝ] := G_last * Q_ih_ext
    have hQ_bub_prod : IsAdjacentSwapProduct Q_bub := by
      have hG_last_prod : IsAdjacentSwapProduct G_last := by
        rw [hG_last_def]
        simpa using IsAdjacentSwapProduct.mul_adjacent hk (algSwapGivens_mem_unitary _)
          IsAdjacentSwapProduct.one
      exact hG_last_prod.mul hQ_ih_ext_prod
    have hQ_bub_fix : ∀ i j : Fin (p + (m + 1 + 1)),
        i.val < p ∨ j.val < p → Q_bub i j = if i = j then 1 else 0 := by
      have hG_fix : ∀ i j : Fin (p + (m + 1 + 1)),
          i.val < p ∨ j.val < p → G_last i j = if i = j then 1 else 0 := by
        intro i j hij
        rw [hG_last_def]
        rcases hij with hi | hj
        · have hi0 : i ≠ k := fun h ↦ by have hv := congrArg Fin.val h; simp [k] at hv; omega
          have hi1 : i ≠ ⟨k.val + 1, hk⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; simp [k] at hv; omega
          rw [(embedAdjacentTwoByTwo_apply_of_ne k hk _ hi0 hi1 j).1, Matrix.one_apply]
        · have hj0 : j ≠ k := fun h ↦ by have hv := congrArg Fin.val h; simp [k] at hv; omega
          have hj1 : j ≠ ⟨k.val + 1, hk⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; simp [k] at hv; omega
          rw [(embedAdjacentTwoByTwo_apply_of_ne k hk _ hj0 hj1 i).2, Matrix.one_apply]
      have hQ_ext_fix : ∀ i j : Fin (p + (m + 1 + 1)),
          i.val < p ∨ j.val < p → Q_ih_ext i j = if i = j then 1 else 0 := by
        have hes_val : ∀ y : Fin (p + (m + 2)), (e_sub.symm y).val = y.val := fun _ ↦ rfl
        intro i j hij
        have hi_lt : i.val < p + (m + 2) := i.isLt
        have hj_lt : j.val < p + (m + 2) := j.isLt
        simp only [Q_ih_ext, Matrix.reindex_apply, Matrix.submatrix_apply]
        by_cases hi_last : i.val = p + (m + 1)
        · have hi_eq : e_sub.symm i = Fin.natAdd (p + (m + 1)) 0 := by
            ext; simp [hes_val, hi_last]
          rcases hij with hi | hj
          · omega
          · have hj_eq : e_sub.symm j = Fin.castAdd 1 ⟨j.val, by omega⟩ := by
              ext; simp [hes_val]
            have hij_ne : i ≠ j := fun h ↦ by subst h; omega
            rw [hi_eq, hj_eq, embedLeadingUnitary_natAdd_castAdd]
            simp [hij_ne]
        · by_cases hj_last : j.val = p + (m + 1)
          · have hj_eq : e_sub.symm j = Fin.natAdd (p + (m + 1)) 0 := by
              ext; simp [hes_val, hj_last]
            rcases hij with hi | hj
            · have hi_eq : e_sub.symm i = Fin.castAdd 1 ⟨i.val, by omega⟩ := by
                ext; simp [hes_val]
              have hij_ne : i ≠ j := fun h ↦ by subst h; omega
              rw [hi_eq, hj_eq, embedLeadingUnitary_castAdd_natAdd]
              simp [hij_ne]
            · omega
          · have hi_eq : e_sub.symm i = Fin.castAdd 1 ⟨i.val, by omega⟩ := by
              ext; simp [hes_val]
            have hj_eq : e_sub.symm j = Fin.castAdd 1 ⟨j.val, by omega⟩ := by
              ext; simp [hes_val]
            rw [hi_eq, hj_eq, embedLeadingUnitary_castAdd_castAdd, hQ_ih_fix _ _ hij]
            simp [Fin.ext_iff]
      intro i j hij
      simp only [Q_bub, Matrix.mul_apply]
      rcases hij with hi | hj
      · rw [Finset.sum_eq_single i]
        · rw [hG_fix i i (Or.inl hi)]
          simp only [↓reduceIte, one_mul, hQ_ext_fix i j (Or.inl hi)]
        · intro r _ hr
          rw [hG_fix i r (Or.inl hi)]
          simp [hr.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_single j]
        · rw [hQ_ext_fix j j (Or.inr hj)]
          simp only [↓reduceIte, mul_one, hG_fix i j (Or.inr hj)]
        · intro r _ hr
          rw [hQ_ext_fix r j (Or.inr hj)]
          simp [hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    have hconj_eq : Q_bubᴴ * M * Q_bub = Q_ih_extᴴ * M₁ * Q_ih_ext := by
      simp only [Q_bub, M₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hQ_ih_ext_conj :
        (Q_ih_extᴴ * M₁ * Q_ih_ext).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) =
          Q_ihᴴ * M₁_lead * Q_ih := by
      have he_val : ∀ x : Fin (p + (m + 1) + 1), (e_sub x).val = x.val := fun _ ↦ rfl
      have hes_val : ∀ y : Fin (p + (m + 2)), (e_sub.symm y).val = y.val := fun _ ↦ rfl
      have hsum_e : ∀ f : Fin (p + (m + 2)) → ℍ[ℝ],
          ∑ x : Fin (p + (m + 2)), f x = ∑ y : Fin (p + (m + 1) + 1), f (e_sub y) :=
        fun f ↦ (Equiv.sum_comp e_sub f).symm
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Q_ih_ext, Matrix.conjTranspose_apply,
        Matrix.reindex_apply]
      rw [hsum_e]
      have hi_eq : e_sub.symm (Fin.castLE (by omega) i) = Fin.castAdd 1 i := by
        ext; simp [hes_val]
      have hj_eq : e_sub.symm (Fin.castLE (by omega) j) = Fin.castAdd 1 j := by
        ext; simp [hes_val]
      simp only [Equiv.symm_apply_apply, hi_eq, hj_eq]
      rw [sum_fin_add_split]
      simp only [embedLeadingUnitary_natAdd_castAdd, mul_zero, Finset.sum_const_zero, add_zero,
        embedLeadingUnitary_castAdd_castAdd]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hsum_e, sum_fin_add_split]
      simp only [Equiv.symm_apply_apply, embedLeadingUnitary_natAdd_castAdd, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero, embedLeadingUnitary_castAdd_castAdd]
      congr 1
    have hQ_ih_ext_last_row : ∀ (j : Fin (p + (m + 2))), (p ≤ j.val ∨ j.val + 1 < p) →
        (Q_ih_extᴴ * M₁ * Q_ih_ext) (Fin.last (p + (m + 1))) j =
          if j = Fin.last (p + (m + 1)) then
            M₁ (Fin.last (p + (m + 1))) (Fin.last (p + (m + 1)))
          else 0 := by
      have he_val : ∀ x : Fin (p + (m + 1) + 1), (e_sub x).val = x.val := fun _ ↦ rfl
      have hes_val : ∀ y : Fin (p + (m + 2)), (e_sub.symm y).val = y.val := fun _ ↦ rfl
      have hsum_e : ∀ f : Fin (p + (m + 2)) → ℍ[ℝ],
          ∑ x : Fin (p + (m + 2)), f x = ∑ y : Fin (p + (m + 1) + 1), f (e_sub y) :=
        fun f ↦ (Equiv.sum_comp e_sub f).symm
      intro j hj_dom
      simp only [Matrix.mul_apply, Q_ih_ext, Matrix.conjTranspose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      have hlast_eq : e_sub.symm (Fin.last (p + (m + 1))) = Fin.natAdd (p + (m + 1)) 0 := by
        ext; simp [hes_val]
      have h0_eq : e_sub (Fin.natAdd (p + (m + 1)) 0) = Fin.last (p + (m + 1)) := by
        ext; simp [he_val]
      rw [hsum_e]
      simp only [Equiv.symm_apply_apply, hlast_eq]
      by_cases hj_last : j = Fin.last (p + (m + 1))
      · rw [hj_last]
        simp only [↓reduceIte, hlast_eq]
        rw [sum_fin_add_split (p := p + (m + 1)) (w := 1)]
        simp only [embedLeadingUnitary_castAdd_natAdd, mul_zero,
          Finset.sum_const_zero, zero_add, embedLeadingUnitary_natAdd_natAdd, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, mul_one, h0_eq]
        rw [hsum_e, sum_fin_add_split (p := p + (m + 1)) (w := 1)]
        simp only [Equiv.symm_apply_apply, embedLeadingUnitary_castAdd_natAdd, star_zero, zero_mul,
          Finset.sum_const_zero, zero_add, embedLeadingUnitary_natAdd_natAdd, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, star_one, one_mul, h0_eq]
      · simp only [hj_last, ↓reduceIte]
        have hj_lt_bound : j.val < p + (m + 1) := by
          have hv : j.val ≠ p + (m + 1) := fun h ↦ hj_last (Fin.ext h)
          omega
        have hj_cast : e_sub.symm j = Fin.castAdd 1 ⟨j.val, hj_lt_bound⟩ := by
          ext; simp [hes_val]
        rw [hj_cast, sum_fin_add_split]
        simp only [embedLeadingUnitary_natAdd_castAdd, mul_zero, Finset.sum_const_zero, add_zero,
          embedLeadingUnitary_castAdd_castAdd]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hsp : s.val < p
        · rw [hQ_ih_fix s ⟨j.val, hj_lt_bound⟩ (Or.inl hsp)]
          by_cases hsj : s = ⟨j.val, hj_lt_bound⟩
          · subst hsj
            simp only [↓reduceIte, mul_one]
            rcases hj_dom with hj_ge | hj_spike
            · exfalso; dsimp at hsp; omega
            · rw [hsum_e, sum_fin_add_split]
              simp only [Equiv.symm_apply_apply, embedLeadingUnitary_castAdd_natAdd, star_zero,
                zero_mul, Finset.sum_const_zero, zero_add, embedLeadingUnitary_natAdd_natAdd,
                Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq,
                star_one, one_mul, h0_eq]
              have hlast_nat : Fin.last (p + (m + 1)) =
                  Fin.natAdd p (⟨m + 1, by omega⟩ : Fin (m + 2)) := by ext; simp
              have he_spike : e_sub (Fin.castAdd 1 ⟨j.val, hj_lt_bound⟩) =
                  Fin.castAdd (m + 2) ⟨j.val, by omega⟩ := by ext; simp [he_val]
              rw [hlast_nat, he_spike]
              exact hM₁_spike ⟨m + 1, by omega⟩ ⟨j.val, by omega⟩ (by dsimp; omega)
          · simp [hsj]
        · have hs_eq : e_sub (Fin.castAdd 1 s) =
              Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 1 + 1)) s := by
            ext; simp [he_val]
          rw [hs_eq]
          have hsum_zero :
              (∑ x : Fin (p + (m + 1 + 1)),
                star (embedLeadingUnitary (p + (m + 1)) 1 Q_ih (e_sub.symm x)
                  (Fin.natAdd (p + (m + 1)) 0)) *
                  M₁ x (Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 1 + 1)) s)) = 0 := by
            rw [hsum_e, sum_fin_add_split]
            simp only [Equiv.symm_apply_apply, embedLeadingUnitary_castAdd_natAdd, star_zero,
              zero_mul, Finset.sum_const_zero, zero_add, embedLeadingUnitary_natAdd_natAdd,
              Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq,
              star_one, one_mul, h0_eq]
            have hlast_nat : Fin.last (p + (m + 1)) =
                Fin.natAdd p (⟨m + 1, by omega⟩ : Fin (m + 2)) := by ext; simp
            have hcast_s : Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 1 + 1)) s =
                Fin.natAdd p ⟨s.val - p, by omega⟩ := by ext; simp; omega
            rw [hlast_nat, hcast_s]
            exact hM₁_schur.1.isUpperTriangular (by simp only [Fin.lt_def]; dsimp; omega)
          rw [hsum_zero, zero_mul]
    refine ⟨Q_bub, hQ_bub_prod, hQ_bub_prod.mem_unitary, hQ_bub_fix, ?_, ?_, ?_, ?_⟩
    · rw [hconj_eq]
      refine Matrix.ext fun i j ↦ ?_
      have hi_le : Fin.castAdd (m + 2) i = Fin.castLE (by omega) (Fin.castAdd (m + 1) i) := by
        ext; simp
      have hj_le : Fin.castAdd (m + 2) j = Fin.castLE (by omega) (Fin.castAdd (m + 1) j) := by
        ext; simp
      simp only [Matrix.submatrix_apply]
      have h1 := congr_fun₂ hQ_ih_ext_conj (Fin.castAdd (m + 1) i) (Fin.castAdd (m + 1) j)
      have h2 := congr_fun₂ hQ_ih_lead i j
      have h3 := congr_fun₂ hM₁_lead i j
      simp only [Matrix.submatrix_apply] at h1 h2 h3
      rw [hi_le, hj_le, h1, h2]
      exact h3
    · rw [hconj_eq, isAedSpikeSchurForm_iff]
      refine ⟨?_, ?_⟩
      · rw [isQuatSchurForm_iff]
        refine ⟨?_, ?_⟩
        · intro r s hsr
          have hsr_val : s.val < r.val := hsr
          have hr_lt : r.val < m + 2 := r.isLt
          have hs_lt : s.val < m + 2 := s.isLt
          by_cases hr_last : r.val = m + 1
          · have hrow := hQ_ih_ext_last_row (Fin.natAdd p s) (Or.inl (by simp))
            have hnat_r : Fin.natAdd p r = Fin.last (p + (m + 1)) := by
              ext; simp [hr_last]
            have hnat_s_ne : Fin.natAdd p s ≠ Fin.last (p + (m + 1)) := fun h ↦ by
              have hv : p + s.val = p + (m + 1) := congrArg Fin.val h
              omega
            simp only [Matrix.submatrix_apply, hnat_r, hnat_s_ne, ↓reduceIte] at hrow ⊢
            exact hrow
          · have hr_eq : Fin.natAdd p r =
                Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 1 + 1))
                  (Fin.natAdd p ⟨r.val, by omega⟩) := by ext; simp
            have hs_eq : Fin.natAdd p s =
                Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 1 + 1))
                  (Fin.natAdd p ⟨s.val, by omega⟩) := by ext; simp
            simp only [Matrix.submatrix_apply, hr_eq] at hsr ⊢
            rw [hs_eq]
            have h1 := congr_fun₂ hQ_ih_ext_conj (Fin.natAdd p ⟨r.val, by omega⟩)
              (Fin.natAdd p ⟨s.val, by omega⟩)
            simp only [Matrix.submatrix_apply] at h1
            rw [h1]
            exact hQ_ih_spike.1.isUpperTriangular (by change s.val < r.val; exact hsr_val)
        · intro r
          have hr_lt : r.val < m + 2 := r.isLt
          by_cases hr_last : r.val = m + 1
          · have hrow := hQ_ih_ext_last_row (Fin.natAdd p r) (Or.inl (by simp))
            have hnat_r : Fin.natAdd p r = Fin.last (p + (m + 1)) := by
              ext; simp [hr_last]
            simp only [Matrix.submatrix_apply, hnat_r, ↓reduceIte] at hrow ⊢
            rw [hrow]
            have hlast_nat : Fin.last (p + (m + 1)) =
                Fin.natAdd p (⟨m + 1, by omega⟩ : Fin (m + 2)) := by ext; simp
            rw [hlast_nat]
            exact hM₁_schur.1.isStandardComplex_diag ⟨m + 1, by omega⟩
          · have hr_eq : Fin.natAdd p r =
                Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 2))
                  (Fin.natAdd p ⟨r.val, by omega⟩) := by ext; simp
            simp only [Matrix.submatrix_apply, hr_eq]
            have h1 := congr_fun₂ hQ_ih_ext_conj (Fin.natAdd p ⟨r.val, by omega⟩)
              (Fin.natAdd p ⟨r.val, by omega⟩)
            simp only [Matrix.submatrix_apply] at h1
            rw [h1]
            exact hQ_ih_spike.1.isStandardComplex_diag ⟨r.val, by omega⟩
      · intro r c hc
        have hr_lt : r.val < m + 2 := r.isLt
        by_cases hr_last : r.val = m + 1
        · change (Q_ih_extᴴ * M₁ * Q_ih_ext) (Fin.natAdd p r) (Fin.castAdd (m + 2) c) = 0
          have hrow := hQ_ih_ext_last_row (Fin.castAdd (m + 2) c) (Or.inr (by simp; omega))
          have hnat_r : Fin.natAdd p r = Fin.last (p + (m + 1)) := by
            ext; simp [hr_last]
          have hc_ne : Fin.castAdd (m + 2) c ≠ Fin.last (p + (m + 1)) := fun h ↦ by
            have hv := congrArg Fin.val h
            simp at hv
            omega
          simp only [hnat_r, hc_ne, ↓reduceIte] at hrow ⊢
          exact hrow
        · have hr_eq : Fin.natAdd p r =
              Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 2))
                (Fin.natAdd p ⟨r.val, by omega⟩) := by ext; simp
          have hc_eq : Fin.castAdd (m + 2) c =
              Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 2))
                (Fin.castAdd (m + 1) c) := by ext; simp
          rw [hr_eq, hc_eq]
          have h1 := congr_fun₂ hQ_ih_ext_conj (Fin.natAdd p ⟨r.val, by omega⟩)
            (Fin.castAdd (m + 1) c)
          simp only [Matrix.submatrix_apply] at h1
          rw [h1]
          exact hQ_ih_spike.2 ⟨r.val, by omega⟩ c hc
    · rw [hconj_eq]
      have h0_eq : Fin.natAdd p (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) =
          Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 2))
            (Fin.natAdd p ⟨0, Nat.zero_lt_succ m⟩) := by ext; simp
      rw [h0_eq]
      have h1 := congr_fun₂ hQ_ih_ext_conj (Fin.natAdd p ⟨0, Nat.zero_lt_succ m⟩)
        (Fin.natAdd p ⟨0, Nat.zero_lt_succ m⟩)
      simp only [Matrix.submatrix_apply] at h1
      rw [h1, hQ_ih_0]
      simp only [M₁_lead, Matrix.submatrix_apply]
      have hm_eq : Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 1 + 1))
          (Fin.natAdd p ⟨m, Nat.lt_succ_self m⟩) =
          (Fin.natAdd p ⟨m, by omega⟩ : Fin (p + (m + 1 + 1))) := by ext; simp
      rw [hm_eq]
      have hw := congr_fun₂ hM₁_win_conj ⟨m, by omega⟩ ⟨m, by omega⟩
      simp only [Matrix.submatrix_apply] at hw
      rw [hw]
      exact hW₁_m
    · intro j
      have hj_lt : j.val < m + 1 := j.isLt
      rw [hconj_eq]
      by_cases hj_last : j.val = m
      · have hj_eq : Fin.natAdd p j.succ = Fin.last (p + (m + 1)) := by
          ext; simp [hj_last]
        rw [hj_eq, hQ_ih_ext_last_row _ (Or.inl (by simp))]
        simp only [↓reduceIte]
        have hlast_nat : Fin.last (p + (m + 1)) =
            Fin.natAdd p (⟨m + 1, by omega⟩ : Fin (m + 2)) := by ext; simp
        have hj_cast : j.castSucc = ⟨m, by omega⟩ := Fin.ext hj_last
        rw [hlast_nat, hj_cast]
        have hw := congr_fun₂ hM₁_win_conj ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩
        simp only [Matrix.submatrix_apply] at hw
        rw [hw]
        exact hW₁_m1
      · have hj_eq : Fin.natAdd p j.succ =
            Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 2))
              (Fin.natAdd p (⟨j.val, by omega⟩ : Fin m).succ) := by
          ext; simp
        rw [hj_eq]
        have h1 := congr_fun₂ hQ_ih_ext_conj
          (Fin.natAdd p (⟨j.val, by omega⟩ : Fin m).succ)
          (Fin.natAdd p (⟨j.val, by omega⟩ : Fin m).succ)
        simp only [Matrix.submatrix_apply] at h1
        rw [h1, hQ_ih_shift ⟨j.val, by omega⟩]
        simp only [M₁_lead, Matrix.submatrix_apply]
        have hcast_eq : Fin.castLE (by omega : p + (m + 1) ≤ p + (m + 1 + 1))
            (Fin.natAdd p (⟨j.val, by omega⟩ : Fin m).castSucc) =
            (Fin.natAdd p ⟨j.val, by omega⟩ : Fin (p + (m + 1 + 1))) := by ext; simp
        rw [hcast_eq]
        have hw := congr_fun₂ hM₁_win_conj ⟨j.val, by omega⟩ ⟨j.val, by omega⟩
        simp only [Matrix.submatrix_apply] at hw
        rw [hw]
        exact hW₁_other ⟨j.val, by omega⟩ (by simp [Fin.ext_iff, hj_last])
          (by simp [Fin.ext_iff]; omega)

end Papers.arxiv_2511_02232
