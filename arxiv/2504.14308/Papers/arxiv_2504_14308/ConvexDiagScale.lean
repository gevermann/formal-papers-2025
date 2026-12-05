module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Jianzhou Liu, Wenlong Zeng, "The
   Schur complements for $SDD_{1}$ matrices and their application to linear complementarity
   problems", arXiv:2504.14308, https://arxiv.org/abs/2504.14308. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import Papers.arxiv_2504_14308.InverseNormBound

/-!
# $B_1$-Matrices and Convex Diagonal Scaling of $\mathrm{SDD}_1$ Matrices

This module formalizes the $B_1$-matrix decomposition, Peña's $P$-matrix inclusion, convex diagonal
scaling $I - D + D A$ of $\mathrm{SDD}_1$ matrices (Theorem 5.1, `\label{Theorem 6.1}`), and the
rank-one Sherman–Morrison resolvent reduction from Section 5 (`\label{section.5}`, lines 1265–1406)
of Yang Hu, Jianzhou Liu, and Wenlong Zeng, *The Schur complements for $SDD_1$ matrices and their
application to linear complementarity problems* (`arXiv:2504.14308v1`).

## Main declarations

* `b1RowMax`, `b1ShiftMatrix`, `b1MainMatrix`, `IsB1Matrix`, `isB1Matrix_def`, `isB1Matrix_iff`,
  `IsB1Matrix.isNonsingularMMatrix_b1MainMatrix`, `IsB1Matrix.isPMatrix`,
  `IsB1Matrix.unique_isLCPSolution`.
* `convexDiagScale`, `convexDiagScale_eq_add_diagonal_mul_b1ShiftMatrix`,
  `domRowSet_subset_domRowSet_convexDiagScale`, `nondomRowSet_convexDiagScale_subset`,
  `sdd1DomMargin_convexDiagScale_ge`, `isSDD1_convexDiagScale`,
  `isSSDD1_convexDiagScale_domRowSet`.
* `inv_one_add_constCols_eq`, `isUnit_convexDiagScale_of_isB1Matrix`,
  `linfty_opNorm_inv_convexDiagScale_le_card_sub_one_mul`.

## Source correspondence

* $B_1$-matrix decomposition (`b1RowMax`, `b1ShiftMatrix`, `b1MainMatrix`, `IsB1Matrix`) and
  Peña's $P$-matrix inclusion (`IsB1Matrix.isPMatrix`, `IsB1Matrix.unique_isLCPSolution`):
  Section 5, lines 1267–1304, of `SDD1_matrices_and_prior_construction_of_Schur_complements.tex`
  (`arXiv:2504.14308v1`).
* Convex diagonal scaling $B = I - D + D A$ (`convexDiagScale`, `eq 6.3`) and $\mathrm{SDD}_1$
  invariance (`isSDD1_convexDiagScale`, `isSSDD1_convexDiagScale_domRowSet`): Section 5,
  Theorem 5.1 (`\label{Theorem 6.1}`, lines 1343–1349).
* Rank-one Sherman–Morrison resolvent reduction (`inv_one_add_constCols_eq`,
  `linfty_opNorm_inv_convexDiagScale_le_card_sub_one_mul`): Section 5, line 1394.
-/

@[expose] public section

open Matrix
open scoped Matrix NNReal

namespace Papers.arxiv_2504_14308

/-! ### 1. $B_1$-matrices and Peña's $P$-matrix inclusion -/

section B1Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row-wise off-diagonal positive cap $r_i(M) = \max\{0, \max_{j \neq i} M_{ij}\}$ of a
real square matrix `M`. -/
def b1RowMax (M : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (Finset.univ.erase i).fold max 0 fun j ↦ M i j

/-- Definitional expansion of `b1RowMax`. -/
theorem b1RowMax_def (M : Matrix ι ι ℝ) (i : ι) :
    b1RowMax M i = (Finset.univ.erase i).fold max 0 fun j ↦ M i j := rfl

/-- `b1RowMax M i` is always nonnegative. -/
theorem b1RowMax_nonneg (M : Matrix ι ι ℝ) (i : ι) : 0 ≤ b1RowMax M i := by
  rw [b1RowMax_def]
  refine Finset.induction_on (Finset.univ.erase i) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.fold_insert ha]
  exact le_max_of_le_right ih

/-- Every off-diagonal entry `M i j` (`j ≠ i`) is bounded above by `b1RowMax M i`. -/
theorem le_b1RowMax_of_ne (M : Matrix ι ι ℝ) {i j : ι} (hji : j ≠ i) :
    M i j ≤ b1RowMax M i := by
  rw [b1RowMax_def]
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  suffices ∀ s : Finset ι, j ∈ s → M i j ≤ s.fold max 0 fun k ↦ M i k from
    this (Finset.univ.erase i) hmem
  intro s
  induction s using Finset.induction_on with
  | empty => intro hm; simp at hm
  | @insert a t ha ih =>
    intro hm
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hms)

/-- Any nonnegative upper bound on all off-diagonal entries of row `i` bounds `b1RowMax M i`. -/
theorem b1RowMax_le_of_forall {M : Matrix ι ι ℝ} {i : ι} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ j ≠ i, M i j ≤ c) : b1RowMax M i ≤ c := by
  rw [b1RowMax_def]
  suffices ∀ s : Finset ι, s ⊆ Finset.univ.erase i → (s.fold max 0 fun k ↦ M i k) ≤ c from
    this (Finset.univ.erase i) (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [hc0]
  | @insert a t ha ih =>
    intro hsub'
    rw [Finset.fold_insert ha]
    refine max_le (hc a (Finset.mem_erase.mp (hsub' (Finset.mem_insert_self a t))).1) ?_
    exact ih fun x hx ↦ hsub' (Finset.mem_insert_of_mem hx)

/-- `b1RowMax M i = 0` if and only if every off-diagonal entry in row `i` is nonpositive. -/
theorem b1RowMax_eq_zero_iff {M : Matrix ι ι ℝ} {i : ι} :
    b1RowMax M i = 0 ↔ ∀ j ≠ i, M i j ≤ 0 :=
  ⟨fun h0 _ hji ↦ h0 ▸ le_b1RowMax_of_ne M hji,
    fun hle ↦ le_antisymm (b1RowMax_le_of_forall le_rfl hle) (b1RowMax_nonneg M i)⟩

/-- The constant-row shift matrix $C_{ij} = r_i(M)$ in Peña's decomposition $M = A + C$. -/
def b1ShiftMatrix (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i _ ↦ b1RowMax M i

/-- Definitional expansion of `b1ShiftMatrix`. -/
theorem b1ShiftMatrix_def (M : Matrix ι ι ℝ) :
    b1ShiftMatrix M = Matrix.of fun i _ ↦ b1RowMax M i := rfl

@[simp, grind =]
theorem b1ShiftMatrix_apply (M : Matrix ι ι ℝ) (i j : ι) :
    b1ShiftMatrix M i j = b1RowMax M i := rfl

/-- `b1ShiftMatrix M` is entrywise nonnegative. -/
theorem b1ShiftMatrix_isEntrywiseNonneg (M : Matrix ι ι ℝ) :
    (b1ShiftMatrix M).IsEntrywiseNonneg := fun i _ ↦ b1RowMax_nonneg M i

/-- `b1ShiftMatrix M = 0` if and only if `M` is a Z-matrix. -/
theorem b1ShiftMatrix_eq_zero_iff_isZMatrix (M : Matrix ι ι ℝ) :
    b1ShiftMatrix M = 0 ↔ M.IsZMatrix := by
  rw [isZMatrix_iff]
  constructor
  · intro h0 i j hij
    have hr0 : b1RowMax M i = 0 := by simpa using congrFun (congrFun h0 i) j
    exact (b1RowMax_eq_zero_iff.mp hr0) j hij.symm
  · intro hZ
    ext i j
    simp only [b1ShiftMatrix_apply, Matrix.zero_apply]
    exact b1RowMax_eq_zero_iff.mpr fun _ hki ↦ hZ hki.symm

/-- The $\mathrm{SDD}_1$ part $A_{ij} = M_{ij} - r_i(M)$ in Peña's decomposition $M = A + C$. -/
def b1MainMatrix (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  M - b1ShiftMatrix M

/-- Definitional expansion of `b1MainMatrix`. -/
theorem b1MainMatrix_def (M : Matrix ι ι ℝ) : b1MainMatrix M = M - b1ShiftMatrix M := rfl

@[simp, grind =]
theorem b1MainMatrix_apply (M : Matrix ι ι ℝ) (i j : ι) :
    b1MainMatrix M i j = M i j - b1RowMax M i := rfl

/-- Peña's additive decomposition `M = b1MainMatrix M + b1ShiftMatrix M`. -/
theorem b1MainMatrix_add_b1ShiftMatrix (M : Matrix ι ι ℝ) :
    b1MainMatrix M + b1ShiftMatrix M = M :=
  sub_add_cancel M (b1ShiftMatrix M)

/-- `b1MainMatrix M` is always a Z-matrix. -/
theorem b1MainMatrix_isZMatrix (M : Matrix ι ι ℝ) : (b1MainMatrix M).IsZMatrix :=
  isZMatrix_iff.mpr fun _ _ hij ↦ sub_nonpos.mpr (le_b1RowMax_of_ne M hij.symm)

/-- When `M` is a Z-matrix, `b1MainMatrix M = M`. -/
theorem b1MainMatrix_eq_self_of_isZMatrix {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix) :
    b1MainMatrix M = M := by
  rw [b1MainMatrix_def, (b1ShiftMatrix_eq_zero_iff_isZMatrix M).mpr hZ, sub_zero]

/-- A real square matrix `M` is a **$B_1$-matrix** if its main part `A = b1MainMatrix M` is an
$\mathrm{SDD}_1$ matrix and every diagonal entry `A i i` is strictly positive. -/
def IsB1Matrix (M : Matrix ι ι ℝ) : Prop :=
  IsSDD1 (b1MainMatrix M) ∧ ∀ i : ι, 0 < b1MainMatrix M i i

/-- Definitional expansion of `IsB1Matrix`. -/
theorem isB1Matrix_def (M : Matrix ι ι ℝ) :
    IsB1Matrix M ↔ IsSDD1 (b1MainMatrix M) ∧ ∀ i : ι, 0 < b1MainMatrix M i i := Iff.rfl

/-- Logical equivalence unfolding `IsB1Matrix`. -/
theorem isB1Matrix_iff {M : Matrix ι ι ℝ} :
    IsB1Matrix M ↔ IsSDD1 (b1MainMatrix M) ∧ ∀ i : ι, 0 < b1MainMatrix M i i := Iff.rfl

/-- The main part `b1MainMatrix M` of a $B_1$-matrix is an $\mathrm{SDD}_1$ matrix. -/
theorem IsB1Matrix.isSDD1_b1MainMatrix {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) :
    IsSDD1 (b1MainMatrix M) := hM.1

/-- Every diagonal entry of `b1MainMatrix M` for a $B_1$-matrix `M` is strictly positive. -/
theorem IsB1Matrix.diag_b1MainMatrix_pos {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) (i : ι) :
    0 < b1MainMatrix M i i := hM.2 i

/-- Every diagonal entry of a $B_1$-matrix `M` is strictly positive. -/
theorem IsB1Matrix.diag_pos {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) (i : ι) : 0 < M i i := by
  have h1 : 0 < M i i - b1RowMax M i := hM.2 i
  have h2 : 0 ≤ b1RowMax M i := b1RowMax_nonneg M i
  linarith

/-- The main part `b1MainMatrix M` of a $B_1$-matrix is a nonsingular M-matrix. -/
theorem IsB1Matrix.isNonsingularMMatrix_b1MainMatrix {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) :
    (b1MainMatrix M).IsNonsingularMMatrix := by
  have hZ : (b1MainMatrix M).IsZMatrix := b1MainMatrix_isZMatrix M
  have hP : (b1MainMatrix M).IsPMatrix := isPMatrix_of_isSDD1_of_diag_pos hM.1 hM.2
  exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩

private lemma det_one_add_constCols {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ℝ) :
    (1 + Matrix.of (fun i _ : κ ↦ v i)).det = 1 + ∑ k : κ, v k := by
  let U : Matrix κ κ ℝ := Matrix.of fun i _ ↦ v i
  have hdet_diag : (U + diagonal (fun _ : κ ↦ (1 : ℝ))).det =
      ∑ s : Finset κ, (∏ _ ∈ s, (1 : ℝ)) * U.principalMinor sᶜ :=
    Matrix.det_add_diagonal U (fun _ ↦ (1 : ℝ))
  have hcomm : (1 + U) = U + diagonal (fun _ : κ ↦ (1 : ℝ)) := by
    rw [diagonal_one, add_comm]
  rw [hcomm, hdet_diag]
  have hterm : ∀ s : Finset κ,
      (∏ _ ∈ s, (1 : ℝ)) * U.principalMinor sᶜ =
        if s = Finset.univ then 1 else if (sᶜ).card = 1 then ∑ k ∈ sᶜ, v k else 0 := by
    intro s
    simp only [Finset.prod_const_one, one_mul]
    by_cases huniv : s = Finset.univ
    · subst huniv
      simp [principalMinor_def]
    · rw [ite_eq_right huniv]
      by_cases hc1 : (sᶜ).card = 1
      · rw [ite_eq_left hc1]
        obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hc1
        let hunq : Unique ↥(sᶜ) :=
          ⟨⟨⟨k, hk_eq ▸ Finset.mem_singleton_self k⟩⟩, fun x ↦ Subtype.ext
            (Finset.mem_singleton.mp (hk_eq ▸ x.2))⟩
        rw [principalMinor_def, Matrix.det_apply, @Finset.univ_unique _ _ hunq]
        generalize hsc : sᶜ = t at hk_eq
        subst hk_eq
        simp [U]
      · rw [ite_eq_right hc1]
        have hne : (sᶜ).Nonempty := Finset.nonempty_iff_ne_empty.mpr
          fun hemp ↦ huniv (by
            ext x
            have hx : x ∉ sᶜ := by simp [hemp]
            simpa using hx)
        have hpos : 0 < (sᶜ).card := Finset.card_pos.mpr hne
        have htwo : 2 ≤ (sᶜ).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two htwo)
        rw [principalMinor_def]
        exact Matrix.det_zero_of_column_eq (i := ⟨a, ha⟩) (j := ⟨b, hb⟩)
          (by simpa using hab) fun _ ↦ rfl
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ
    (fun s : Finset κ ↦
      if s = Finset.univ then 1 else if (sᶜ).card = 1 then ∑ k ∈ sᶜ, v k else 0)
    (Finset.mem_univ Finset.univ)]
  simp only [↓reduceIte]
  congr 1
  have hsum_erase : (∑ s ∈ Finset.univ.erase Finset.univ,
      if s = Finset.univ then (1 : ℝ) else if (sᶜ).card = 1 then ∑ k ∈ sᶜ, v k else 0) =
      ∑ s ∈ Finset.univ.erase Finset.univ with (sᶜ).card = 1, ∑ k ∈ sᶜ, v k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hs).1]
  rw [hsum_erase]
  refine (Finset.sum_bij (fun (k : κ) (_ : k ∈ Finset.univ) ↦ ({k} : Finset κ)ᶜ)
    ?_ ?_ ?_ ?_).symm
  · intro k _
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
    intro hcompl
    have hmem : k ∈ ({k} : Finset κ)ᶜ := hcompl ▸ Finset.mem_univ k
    simp at hmem
  · intro k₁ _ k₂ _ heq
    exact Finset.singleton_inj.mp (compl_inj_iff.mp heq)
  · intro s hs
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
    refine ⟨k, Finset.mem_univ k, compl_inj_iff.mp ?_⟩
    rw [compl_compl, hk]
  · intro k _
    simp

/-- Every $B_1$-matrix is a $P$-matrix. -/
theorem IsB1Matrix.isPMatrix {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) : M.IsPMatrix := by
  intro s _
  let A : Matrix ι ι ℝ := b1MainMatrix M
  have hAs : (submatrixBlock A s s).IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hM.isNonsingularMMatrix_b1MainMatrix.isZMatrix.submatrix_of_injective Subtype.val_injective,
        hM.isNonsingularMMatrix_b1MainMatrix.isPMatrix.submatrix_injective Subtype.val_injective⟩
  let u : ↥s → ℝ := fun r ↦ b1RowMax M r.1
  let v : ↥s → ℝ := (submatrixBlock A s s)⁻¹ *ᵥ u
  have hMs : submatrixBlock M s s =
      (submatrixBlock A s s) * (1 + Matrix.of fun i _ : ↥s ↦ v i) := by
    ext i j
    have hmul_row : ((submatrixBlock A s s) *ᵥ v) i = u i := by
      simp [v, mulVec_mulVec, mul_nonsing_inv _ hAs.det_ne_zero.isUnit]
    have hprod : ((submatrixBlock A s s) * Matrix.of fun a _ : ↥s ↦ v a) i j =
        ((submatrixBlock A s s) *ᵥ v) i := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, hprod, hmul_row]
    simp [A, u, submatrixBlock_apply, b1MainMatrix_apply]
  have hv_nn : ∀ i : ↥s, 0 ≤ v i := fun i ↦
    hAs.inv_isEntrywiseNonneg.mulVec_nonneg (fun r ↦ b1RowMax_nonneg M r.1) i
  have hdet_eq : M.principalMinor s = (submatrixBlock A s s).det * (1 + ∑ k : ↥s, v k) := by
    rw [principalMinor_def]
    change (submatrixBlock M s s).det = _
    rw [hMs, Matrix.det_mul, det_one_add_constCols]
  rw [hdet_eq]
  have hsum_nn : 0 ≤ ∑ k : ↥s, v k := Finset.sum_nonneg fun k _ ↦ hv_nn k
  exact mul_pos hAs.det_pos (by linarith)

/-- Every linear complementarity problem `LCP(M, q)` with a $B_1$-matrix `M` has at most one
solution. -/
theorem IsB1Matrix.unique_isLCPSolution {M : Matrix ι ι ℝ} (hM : IsB1Matrix M) (q : ι → ℝ) :
    Subsingleton {x : ι → ℝ // Complementarity.IsLCPSolution M q x} :=
  ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦
    Subtype.ext (Complementarity.subsingleton_isLCPSolution_of_isPMatrix hM.isPMatrix q hx hy)⟩

end B1Matrix

/-! ### 2. Convex diagonal scaling of $\mathrm{SDD}_1$ matrices (Theorem 5.1) -/

section ConvexDiagScale

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The convex diagonal scaling $I - D + D A$ where $D = \mathrm{diag}(d_i)$ for
$d : \iota \to \mathbb{R}$. -/
def convexDiagScale (A : Matrix ι ι 𝕜) (d : ι → ℝ) : Matrix ι ι 𝕜 :=
  1 - diagonal (fun i ↦ (d i : 𝕜)) + diagonal (fun i ↦ (d i : 𝕜)) * A

/-- Definitional expansion of `convexDiagScale`. -/
theorem convexDiagScale_def (A : Matrix ι ι 𝕜) (d : ι → ℝ) :
    convexDiagScale A d =
      1 - diagonal (fun i ↦ (d i : 𝕜)) + diagonal (fun i ↦ (d i : 𝕜)) * A := rfl

@[simp, grind =]
theorem convexDiagScale_apply_same (A : Matrix ι ι 𝕜) (d : ι → ℝ) (i : ι) :
    convexDiagScale A d i i = (1 - d i : ℝ) + (d i : 𝕜) * A i i := by
  simp [convexDiagScale_def, sub_eq_add_neg]

@[simp, grind =]
theorem convexDiagScale_apply_ne (A : Matrix ι ι 𝕜) (d : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    convexDiagScale A d i j = (d i : 𝕜) * A i j := by
  simp [convexDiagScale_def, hij]

/-- Off-diagonal entry norms under `convexDiagScale` for `d i ∈ [0, 1]`. -/
theorem norm_convexDiagScale_apply_ne (A : Matrix ι ι 𝕜) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) {i j : ι} (hij : i ≠ j) :
    ‖convexDiagScale A d i j‖ = d i * ‖A i j‖ := by
  rw [convexDiagScale_apply_ne A d hij, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hd i).1]

/-- Off-diagonal row sums scale by `d i` under `convexDiagScale`. -/
theorem offDiagRowSum_convexDiagScale (A : Matrix ι ι 𝕜) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (convexDiagScale A d).offDiagRowSum i = d i * A.offDiagRowSum i := by
  rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦
    norm_convexDiagScale_apply_ne A hd (Finset.mem_erase.mp hj).1.symm

/-- Subset-restricted off-diagonal row sums scale by `d i` under `convexDiagScale`. -/
theorem subsetOffDiagRowSum_convexDiagScale (A : Matrix ι ι 𝕜) {d : ι → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) (i : ι) :
    subsetOffDiagRowSum (convexDiagScale A d) S i = d i * subsetOffDiagRowSum A S i := by
  rw [subsetOffDiagRowSum_def, subsetOffDiagRowSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦
    norm_convexDiagScale_apply_ne A hd (Finset.mem_erase.mp hj).1.symm

/-- For a matrix `A` with real positive diagonal entries and `d i ∈ [0, 1]`, each diagonal entry of
`convexDiagScale A d` is real, strictly positive, and lies in `[min 1 ‖A i i‖, max 1 ‖A i i‖]`. -/
theorem convexDiagScale_diag_pos {A : Matrix ι ι 𝕜}
    (hdiag_re : ∀ i, 0 < RCLike.re (A i i)) (hdiag_im : ∀ i, RCLike.im (A i i) = 0)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    0 < RCLike.re (convexDiagScale A d i i) ∧
    RCLike.im (convexDiagScale A d i i) = 0 ∧
    ‖convexDiagScale A d i i‖ = 1 - d i + d i * ‖A i i‖ ∧
    min 1 ‖A i i‖ ≤ ‖convexDiagScale A d i i‖ ∧
    ‖convexDiagScale A d i i‖ ≤ max 1 ‖A i i‖ := by
  have hA_eq : A i i = (RCLike.re (A i i) : 𝕜) := by
    apply RCLike.ext
    · simp
    · simp [hdiag_im i]
  have hA_norm : ‖A i i‖ = RCLike.re (A i i) := by
    rw [hA_eq, RCLike.norm_ofReal, abs_of_pos (hdiag_re i), RCLike.ofReal_re]
  have hB_eq : convexDiagScale A d i i = ((1 - d i + d i * ‖A i i‖ : ℝ) : 𝕜) := by
    rw [convexDiagScale_apply_same]
    nth_rw 1 [hA_eq]
    rw [hA_norm]
    push_cast
    ring
  have hB_pos : 0 < 1 - d i + d i * ‖A i i‖ := by
    simpa [mul_comm (d i)] using one_sub_add_mul_pos (hA_norm ▸ hdiag_re i) (hd i)
  have hB_norm : ‖convexDiagScale A d i i‖ = 1 - d i + d i * ‖A i i‖ := by
    rw [hB_eq, RCLike.norm_ofReal, abs_of_pos hB_pos]
  refine ⟨?_, ?_, hB_norm, ?_, ?_⟩
  · rw [hB_eq, RCLike.ofReal_re]
    exact hB_pos
  · rw [hB_eq, RCLike.ofReal_im]
  · rw [hB_norm, min_comm, mul_comm (d i)]
    exact min_le_one_sub_add_mul (γ := ‖A i i‖) (hd i)
  · rw [hB_norm, max_comm, mul_comm (d i)]
    exact one_sub_add_mul_le_max (γ := ‖A i i‖) (hd i)

/-- Convex diagonal scaling preserves strict row diagonal dominance on every row in
`domRowSet A`, so $N_2(A) \subseteq N_2(I - D + D A)$. -/
theorem domRowSet_subset_domRowSet_convexDiagScale {A : Matrix ι ι 𝕜}
    (hdiag_re : ∀ i, 0 < RCLike.re (A i i)) (hdiag_im : ∀ i, RCLike.im (A i i) = 0)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    domRowSet A ⊆ domRowSet (convexDiagScale A d) := by
  intro i hi
  rw [mem_domRowSet, offDiagRowSum_convexDiagScale A hd i]
  obtain ⟨_, _, hB_norm, _, _⟩ := convexDiagScale_diag_pos hdiag_re hdiag_im hd i
  rw [hB_norm]
  have hmargin : 0 < A.rowDomMargin i := rowDomMargin_pos_of_mem_domRowSet hi
  have hmin_pos : 0 < min (A.rowDomMargin i) 1 := lt_min hmargin zero_lt_one
  have hinterp := min_le_one_sub_add_mul (γ := A.rowDomMargin i) (hd i)
  rw [rowDomMargin_def] at hmin_pos hinterp
  have hring : 1 - d i + (‖A i i‖ - A.offDiagRowSum i) * d i =
      (1 - d i + d i * ‖A i i‖) - d i * A.offDiagRowSum i := by ring
  linarith

/-- The non-diagonally dominant row set shrinks under convex diagonal scaling:
$N_1(I - D + D A) \subseteq N_1(A)$. -/
theorem nondomRowSet_convexDiagScale_subset {A : Matrix ι ι 𝕜}
    (hdiag_re : ∀ i, 0 < RCLike.re (A i i)) (hdiag_im : ∀ i, RCLike.im (A i i) = 0)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    nondomRowSet (convexDiagScale A d) ⊆ nondomRowSet A := by
  rw [← compl_domRowSet, ← compl_domRowSet]
  exact Finset.compl_subset_compl.mpr
    (domRowSet_subset_domRowSet_convexDiagScale hdiag_re hdiag_im hd)

/-- For a matrix `A` with real positive diagonal entries and `d i ∈ [0, 1]`, the $D_1$-dominance
margin of `B = convexDiagScale A d` satisfies `min 1 (sdd1DomMargin A i) ≤ sdd1DomMargin B i`. -/
theorem sdd1DomMargin_convexDiagScale_ge {A : Matrix ι ι 𝕜}
    (hdiag_re : ∀ i, 0 < RCLike.re (A i i)) (hdiag_im : ∀ i, RCLike.im (A i i) = 0)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    min 1 (sdd1DomMargin A i) ≤ sdd1DomMargin (convexDiagScale A d) i := by
  let B := convexDiagScale A d
  have hB_diag : ∀ k, ‖B k k‖ = 1 - d k + d k * ‖A k k‖ := fun k ↦
    (convexDiagScale_diag_pos hdiag_re hdiag_im hd k).2.2.1
  have hP_le : sdd1RowSum B i ≤
      subsetOffDiagRowSum B (nondomRowSet A) i + subsetScaledRowSum B (domRowSet A) i := by
    simpa [B, compl_domRowSet] using
      sdd1RowSum_le_of_subset_domRowSet
        (domRowSet_subset_domRowSet_convexDiagScale hdiag_re hdiag_im hd) i
  have hR1 : subsetOffDiagRowSum B (nondomRowSet A) i =
      d i * subsetOffDiagRowSum A (nondomRowSet A) i :=
    subsetOffDiagRowSum_convexDiagScale A hd (nondomRowSet A) i
  have hQ2_le : subsetScaledRowSum B (domRowSet A) i ≤
      d i * subsetScaledRowSum A (domRowSet A) i := by
    rw [subsetScaledRowSum_def, subsetScaledRowSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_dom : j ∈ domRowSet A := (Finset.mem_erase.mp hj).2
    have hA_jj_pos : 0 < ‖A j j‖ := norm_diag_pos_of_mem_domRowSet hj_dom
    have hR_j_nn : 0 ≤ A.offDiagRowSum j := A.offDiagRowSum_nonneg j
    have hB_ij : ‖B i j‖ = d i * ‖A i j‖ :=
      norm_convexDiagScale_apply_ne A hd (Finset.mem_erase.mp hj).1.symm
    have hB_Rj : B.offDiagRowSum j = d j * A.offDiagRowSum j :=
      offDiagRowSum_convexDiagScale A hd j
    have hfrac : B.offDiagRowSum j / ‖B j j‖ ≤ A.offDiagRowSum j / ‖A j j‖ := by
      rw [hB_Rj, hB_diag j]
      simpa [mul_comm (d j)] using mul_div_one_sub_add_mul_le hA_jj_pos hR_j_nn (hd j)
    rw [hB_ij]
    calc d i * ‖A i j‖ * (B.offDiagRowSum j / ‖B j j‖)
        = (d i * ‖A i j‖) * (B.offDiagRowSum j / ‖B j j‖) := rfl
      _ ≤ (d i * ‖A i j‖) * (A.offDiagRowSum j / ‖A j j‖) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg (hd i).1 (norm_nonneg _))
      _ = d i * (‖A i j‖ * (A.offDiagRowSum j / ‖A j j‖)) := by ring
  have hPB_le : sdd1RowSum B i ≤ d i * sdd1RowSum A i := by
    have hdist : d i * sdd1RowSum A i =
        d i * subsetOffDiagRowSum A (nondomRowSet A) i +
          d i * subsetScaledRowSum A (domRowSet A) i := by
      rw [sdd1RowSum_def A i]
      ring
    linarith
  have hinterp := min_le_one_sub_add_mul (γ := sdd1DomMargin A i) (hd i)
  rw [min_comm] at hinterp
  change min 1 (sdd1DomMargin A i) ≤ ‖B i i‖ - sdd1RowSum B i
  rw [hB_diag i, sdd1DomMargin_def A i]
  rw [sdd1DomMargin_def A i] at hinterp
  have hring : 1 - d i + (‖A i i‖ - sdd1RowSum A i) * d i =
      (1 - d i + d i * ‖A i i‖) - d i * sdd1RowSum A i := by ring
  linarith

/-- `convexDiagScale A d` is an $\mathrm{SDD}_1$ matrix whenever `A` is $\mathrm{SDD}_1$ with real
positive diagonal entries and `d i ∈ [0, 1]`. -/
theorem isSDD1_convexDiagScale {A : Matrix ι ι 𝕜} (hA : IsSDD1 A)
    (hdiag_re : ∀ i, 0 < RCLike.re (A i i)) (hdiag_im : ∀ i, RCLike.im (A i i) = 0)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    IsSDD1 (convexDiagScale A d) := by
  rw [isSDD1_iff_sdd1DomMargin_pos]
  intro i
  exact (lt_min zero_lt_one (sdd1DomMargin_pos_of_isSDD1 hA i)).trans_le
    (sdd1DomMargin_convexDiagScale_ge hdiag_re hdiag_im hd i)

/-- On any nonempty finite index type, `convexDiagScale A d` is an $N_2(A)$-$\mathrm{SDD}_1$
matrix whenever `A` is $\mathrm{SDD}_1$ with real positive diagonal entries and `d i ∈ [0, 1]`. -/
theorem isSSDD1_convexDiagScale_domRowSet [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : IsSDD1 A)
    (hdiag_re : ∀ i, 0 < RCLike.re (A i i)) (hdiag_im : ∀ i, RCLike.im (A i i) = 0)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    IsSSDD1 (convexDiagScale A d) (domRowSet A) := by
  refine ⟨domRowSet_nonempty_of_isSDD1 hA,
    domRowSet_subset_domRowSet_convexDiagScale hdiag_re hdiag_im hd, fun i ↦ ?_⟩
  let B := convexDiagScale A d
  have hB_diag : ∀ k, ‖B k k‖ = 1 - d k + d k * ‖A k k‖ := fun k ↦
    (convexDiagScale_diag_pos hdiag_re hdiag_im hd k).2.2.1
  have hR1 : subsetOffDiagRowSum B (domRowSet A)ᶜ i =
      d i * subsetOffDiagRowSum A (nondomRowSet A) i := by
    rw [compl_domRowSet]
    exact subsetOffDiagRowSum_convexDiagScale A hd (nondomRowSet A) i
  have hQ2_le : subsetScaledRowSum B (domRowSet A) i ≤
      d i * subsetScaledRowSum A (domRowSet A) i := by
    rw [subsetScaledRowSum_def, subsetScaledRowSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_dom : j ∈ domRowSet A := (Finset.mem_erase.mp hj).2
    have hA_jj_pos : 0 < ‖A j j‖ := norm_diag_pos_of_mem_domRowSet hj_dom
    have hB_ij : ‖B i j‖ = d i * ‖A i j‖ :=
      norm_convexDiagScale_apply_ne A hd (Finset.mem_erase.mp hj).1.symm
    have hB_Rj : B.offDiagRowSum j = d j * A.offDiagRowSum j :=
      offDiagRowSum_convexDiagScale A hd j
    have hfrac : B.offDiagRowSum j / ‖B j j‖ ≤ A.offDiagRowSum j / ‖A j j‖ := by
      rw [hB_Rj, hB_diag j]
      simpa [mul_comm (d j)] using
        mul_div_one_sub_add_mul_le hA_jj_pos (A.offDiagRowSum_nonneg j) (hd j)
    rw [hB_ij]
    calc (d i * ‖A i j‖) * (B.offDiagRowSum j / ‖B j j‖)
        ≤ (d i * ‖A i j‖) * (A.offDiagRowSum j / ‖A j j‖) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg (hd i).1 (norm_nonneg _))
      _ = d i * (‖A i j‖ * (A.offDiagRowSum j / ‖A j j‖)) := by ring
  have hss_le : ssdd1RowSum B (domRowSet A) i ≤ d i * sdd1RowSum A i := by
    rw [ssdd1RowSum_def, sdd1RowSum_def]
    linarith
  have hinterp := min_le_one_sub_add_mul (γ := sdd1DomMargin A i) (hd i)
  rw [min_comm] at hinterp
  have hmargin_pos : 0 < min 1 (sdd1DomMargin A i) :=
    lt_min zero_lt_one (sdd1DomMargin_pos_of_isSDD1 hA i)
  rw [sdd1DomMargin_def A i] at hinterp hmargin_pos
  have hring : 1 - d i + (‖A i i‖ - sdd1RowSum A i) * d i =
      (1 - d i + d i * ‖A i i‖) - d i * sdd1RowSum A i := by ring
  change ssdd1RowSum B (domRowSet A) i < ‖B i i‖
  rw [hB_diag i]
  linarith

end ConvexDiagScale

/-! ### 3. Rank-one Sherman–Morrison resolvent reduction -/

section RankOneResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting identity `I - D + D M = (I - D + D A) + D C` for the $B_1$-matrix decomposition
$M = A + C$. -/
theorem convexDiagScale_eq_add_diagonal_mul_b1ShiftMatrix (M : Matrix ι ι ℝ) (d : ι → ℝ) :
    convexDiagScale M d =
      convexDiagScale (b1MainMatrix M) d + diagonal d * b1ShiftMatrix M := by
  have hM : M = b1MainMatrix M + b1ShiftMatrix M := (b1MainMatrix_add_b1ShiftMatrix M).symm
  simp only [convexDiagScale_def, RCLike.ofReal_real_eq_id, id_eq]
  nth_rw 1 [hM]
  rw [Matrix.mul_add, add_assoc]

/-- Explicit Sherman–Morrison inverse of `1 + U` where `U` has identical columns `v ≥ 0`. -/
theorem inv_one_add_constCols_eq {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    let U : Matrix ι ι ℝ := Matrix.of fun i _ ↦ v i
    let s : ℝ := ∑ k : ι, v k
    (1 + U) * (1 - (1 + s)⁻¹ • U) = 1 ∧ (1 - (1 + s)⁻¹ • U) * (1 + U) = 1 := by
  intro U s
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ hv k
  have h1s_ne : 1 + s ≠ 0 := by linarith
  have hU_sq : U * U = s • U := by
    ext i j
    simp only [U, Matrix.mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (v i),
      ← Finset.sum_mul, s]
  refine ⟨?_, ?_⟩
  · ext i j
    have hsq_ij : (U * U) i j = s * U i j := by
      simpa using congrFun (congrFun hU_sq i) j
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, hsq_ij, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp [h1s_ne]
    ring
  · ext i j
    have hsq_ij : (U * U) i j = s * U i j := by
      simpa using congrFun (congrFun hU_sq i) j
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, hsq_ij, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp [h1s_ne]
    ring

private lemma linfty_opNorm_inv_one_add_constCols_le {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hcard : 2 ≤ Fintype.card ι) :
    open scoped Matrix.Norms.Operator in
    ‖(1 + Matrix.of (fun i _ : ι ↦ v i))⁻¹‖ ≤ (Fintype.card ι : ℝ) - 1 := by
  open scoped Matrix.Norms.Operator in
  let U : Matrix ι ι ℝ := Matrix.of fun i _ ↦ v i
  let s : ℝ := ∑ k : ι, v k
  let V : Matrix ι ι ℝ := 1 - (1 + s)⁻¹ • U
  obtain ⟨hUV, hVU⟩ := inv_one_add_constCols_eq hv
  have hinv_eq : (1 + U)⁻¹ = V := inv_eq_right_inv hUV
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ hv k
  have h1s_pos : 0 < 1 + s := by linarith
  have hn_ge : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hcard
  have hbound0 : 0 ≤ (Fintype.card ι : ℝ) - 1 := by linarith
  rw [hinv_eq, linfty_opNorm_def]
  have hsup : (Finset.univ : Finset ι).sup (fun i ↦ ∑ j : ι, ‖V i j‖₊) ≤
      ⟨(Fintype.card ι : ℝ) - 1, hbound0⟩ := by
    refine Finset.sup_le fun i _ ↦ Subtype.coe_le_coe.mp ?_
    have hcoe : ((∑ j : ι, ‖V i j‖₊ : ℝ≥0) : ℝ) = ∑ j : ι, ‖V i j‖ := by
      simp [NNReal.coe_sum]
    refine hcoe.trans_le ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖V i j‖) (Finset.mem_univ i)]
    have hvi_le : v i ≤ 1 + s := by
      have hle_s : v i ≤ s := Finset.single_le_sum (fun k _ ↦ hv k) (Finset.mem_univ i)
      linarith
    have hratio_nn : 0 ≤ (1 + s)⁻¹ * v i := mul_nonneg (inv_nonneg.mpr h1s_pos.le) (hv i)
    have hratio_le : (1 + s)⁻¹ * v i ≤ 1 := by
      rw [inv_mul_eq_div, div_le_one h1s_pos]
      exact hvi_le
    have hdiag : ‖V i i‖ = 1 - (1 + s)⁻¹ * v i := by
      have hval : V i i = 1 - (1 + s)⁻¹ * v i := by
        simp [V, U]
      rw [hval, Real.norm_of_nonneg (by linarith)]
    have hoff : (∑ j ∈ Finset.univ.erase i, ‖V i j‖) =
        ((Fintype.card ι : ℝ) - 1) * ((1 + s)⁻¹ * v i) := by
      have hcongr : (∑ j ∈ Finset.univ.erase i, ‖V i j‖) =
          ∑ _ ∈ Finset.univ.erase i, (1 + s)⁻¹ * v i := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hval : V i j = -((1 + s)⁻¹ * v i) := by
          simp [V, U, hji]
        rw [hval, norm_neg, Real.norm_of_nonneg hratio_nn]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    rw [hdiag, hoff]
    nlinarith
  exact_mod_cast hsup

/-- Rank-one Sherman–Morrison reduction for a $B_1$-matrix `M`: for `2 ≤ Fintype.card ι` and
`d i ∈ [0, 1]`, `‖(I - D + D M)⁻¹‖ ≤ (|ι| - 1) * ‖(I - D + D A)⁻¹‖`. -/
theorem linfty_opNorm_inv_convexDiagScale_le_card_sub_one_mul {M : Matrix ι ι ℝ} (hM : IsB1Matrix M)
    (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    open scoped Matrix.Norms.Operator in
    ‖(convexDiagScale M d)⁻¹‖ ≤
      ((Fintype.card ι : ℝ) - 1) * ‖(convexDiagScale (b1MainMatrix M) d)⁻¹‖ := by
  open scoped Matrix.Norms.Operator in
  let A := b1MainMatrix M
  let B := convexDiagScale A d
  let T := diagonal d * b1ShiftMatrix M
  have hB_sdd1 : IsSDD1 B :=
    isSDD1_convexDiagScale hM.1 (fun i ↦ hM.2 i) (fun _ ↦ by simp) hd
  have hB_diag_pos : ∀ i, 0 < B i i := fun i ↦
    (convexDiagScale_diag_pos (𝕜 := ℝ) (fun j ↦ hM.2 j) (fun _ ↦ by simp) hd i).1
  have hB_Z : B.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    change convexDiagScale A d i j ≤ 0
    rw [convexDiagScale_apply_ne A d hij, RCLike.ofReal_real_eq_id, id_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (hd i).1
      ((isZMatrix_iff.mp (b1MainMatrix_isZMatrix M)) hij)
  have hB_M : B.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hB_Z, isPMatrix_of_isSDD1_of_diag_pos hB_sdd1 hB_diag_pos⟩
  let u : ι → ℝ := fun i ↦ d i * b1RowMax M i
  let v : ι → ℝ := B⁻¹ *ᵥ u
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦
    hB_M.inv_isEntrywiseNonneg.mulVec_nonneg (fun k ↦ mul_nonneg (hd k).1 (b1RowMax_nonneg M k)) i
  let U : Matrix ι ι ℝ := Matrix.of fun i _ ↦ v i
  have hT_eq : T = B * U := by
    ext i j
    have hmul_row : (B *ᵥ v) i = u i := by
      simp [v, mulVec_mulVec, mul_nonsing_inv _ hB_M.det_ne_zero.isUnit]
    have hprod : (B * U) i j = (B *ᵥ v) i := by
      simp [U, Matrix.mul_apply, mulVec, dotProduct]
    rw [hprod, hmul_row]
    simp [T, u, Matrix.diagonal_mul]
  have hsplit_eq : convexDiagScale M d = B * (1 + U) := by
    rw [convexDiagScale_eq_add_diagonal_mul_b1ShiftMatrix]
    change B + T = B * (1 + U)
    rw [Matrix.mul_add, Matrix.mul_one, hT_eq]
  obtain ⟨hUV, hVU⟩ := inv_one_add_constCols_eq hv_nn
  have h1U_unit : IsUnit (1 + U) :=
    ⟨⟨1 + U, 1 - (1 + ∑ k : ι, v k)⁻¹ • U, hUV, hVU⟩, rfl⟩
  have hinv_eq : (convexDiagScale M d)⁻¹ = (1 + U)⁻¹ * B⁻¹ := by
    rw [hsplit_eq, Matrix.mul_inv_rev]
  rw [hinv_eq]
  calc ‖(1 + U)⁻¹ * B⁻¹‖
      ≤ ‖(1 + U)⁻¹‖ * ‖B⁻¹‖ := norm_mul_le _ _
    _ ≤ ((Fintype.card ι : ℝ) - 1) * ‖B⁻¹‖ :=
        mul_le_mul_of_nonneg_right (linfty_opNorm_inv_one_add_constCols_le hv_nn hcard)
          (norm_nonneg _)


/-- For any $B_1$-matrix `M` and `d i ∈ [0, 1]`, `convexDiagScale M d = I - D + D M` is a unit. -/
theorem isUnit_convexDiagScale_of_isB1Matrix {M : Matrix ι ι ℝ} (hM : IsB1Matrix M)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (convexDiagScale M d) := by
  let A := b1MainMatrix M
  let B := convexDiagScale A d
  have hB_sdd1 : IsSDD1 B :=
    isSDD1_convexDiagScale hM.1 (fun i ↦ hM.2 i) (fun _ ↦ by simp) hd
  have hB_diag_pos : ∀ i, 0 < B i i := fun i ↦
    (convexDiagScale_diag_pos (𝕜 := ℝ) (fun j ↦ hM.2 j) (fun _ ↦ by simp) hd i).1
  have hB_Z : B.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    change convexDiagScale A d i j ≤ 0
    rw [convexDiagScale_apply_ne A d hij, RCLike.ofReal_real_eq_id, id_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (hd i).1
      ((isZMatrix_iff.mp (b1MainMatrix_isZMatrix M)) hij)
  have hB_M : B.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hB_Z, isPMatrix_of_isSDD1_of_diag_pos hB_sdd1 hB_diag_pos⟩
  let u : ι → ℝ := fun i ↦ d i * b1RowMax M i
  let v : ι → ℝ := B⁻¹ *ᵥ u
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦
    hB_M.inv_isEntrywiseNonneg.mulVec_nonneg (fun k ↦ mul_nonneg (hd k).1 (b1RowMax_nonneg M k)) i
  let U : Matrix ι ι ℝ := Matrix.of fun i _ ↦ v i
  have hT_eq : diagonal d * b1ShiftMatrix M = B * U := by
    ext i j
    have hmul_row : (B *ᵥ v) i = u i := by
      simp [v, mulVec_mulVec, mul_nonsing_inv _ hB_M.det_ne_zero.isUnit]
    have hprod : (B * U) i j = (B *ᵥ v) i := by
      simp [U, Matrix.mul_apply, mulVec, dotProduct]
    rw [hprod, hmul_row]
    simp [u, Matrix.diagonal_mul]
  have hsplit_eq : convexDiagScale M d = B * (1 + U) := by
    rw [convexDiagScale_eq_add_diagonal_mul_b1ShiftMatrix, Matrix.mul_add, Matrix.mul_one, hT_eq]
  obtain ⟨hUV, hVU⟩ := inv_one_add_constCols_eq hv_nn
  exact hsplit_eq ▸ hB_M.isUnit.mul ⟨⟨1 + U, 1 - (1 + ∑ k : ι, v k)⁻¹ • U, hUV, hVU⟩, rfl⟩

end RankOneResolvent

end Papers.arxiv_2504_14308
