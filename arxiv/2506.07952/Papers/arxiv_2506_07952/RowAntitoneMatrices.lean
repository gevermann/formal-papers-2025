module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Row Non-Increasing Matrices, Permutations, and the `Θ` Bijection (`arXiv:2506.07952`)

Formalization of row non-increasing real, `[0, 1]`, and `{0, 1}` matrices
(`ℝ_↓^{n×m}`, `[0,1]_↓^{n×m}`, `{0,1}_↓^{n×m}`), non-increasing and row-stable permutations
(`Tuple.sortDesc`), the canonical bijection `Θ : {0,1}_↓^{n×m} ↔ [0 : m]^n` (`eq:ThetaBijection`),
and chain vectors `y^r` (`def: cts-extension`) from George Orfanides, Tim Hoheisel, and Marwa El
Halabi, *Discrete and Continuous Difference of Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **Row non-increasing matrices**: `Papers.arxiv_2506_07952.IsRowAntitone`,
  `Papers.arxiv_2506_07952.rowAntitoneMat`, `Papers.arxiv_2506_07952.rowAntitoneUnitMat`,
  `Papers.arxiv_2506_07952.rowAntitoneBinMat`, convexity, closedness, and compactness.
- **Flat indexing & row-stable permutations**: `Papers.arxiv_2506_07952.matIdx`,
  `Papers.arxiv_2506_07952.matFlat`, `Papers.arxiv_2506_07952.IsNonIncreasingPerm`,
  `Papers.arxiv_2506_07952.IsRowStablePerm`, `Papers.arxiv_2506_07952.canonicalPerm`,
  `Papers.arxiv_2506_07952.isNonIncreasingPerm_canonicalPerm`,
  `Papers.arxiv_2506_07952.isRowStablePerm_canonicalPerm`,
  `Papers.arxiv_2506_07952.isRowStablePerm_fin_one`.
- **Bijection `Θ` & chain vectors**: `Papers.arxiv_2506_07952.thetaMap`,
  `Papers.arxiv_2506_07952.thetaInv`, `Papers.arxiv_2506_07952.thetaEquiv`,
  `Papers.arxiv_2506_07952.chainVec`, `Papers.arxiv_2506_07952.matFlat_thetaInv_chainVec`,
  `Papers.arxiv_2506_07952.isNonIncreasingPerm_thetaInv_chainVec`,
  `Papers.arxiv_2506_07952.exists_common_rowStable_perm_of_le`.

## Source correspondence

- `preliminaries.tex` (lines 17–22, 111–160) & `DSMinIntegerLattice.tex` (lines 211–212, 280):
  all declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

open scoped Matrix Matrix.Norms.Frobenius

section RowAntitoneSets

/-- A matrix `X : Matrix (Fin n) (Fin m) ℝ` is row non-increasing (`X_{i, j} ≥ X_{i, j+1}`) iff
every row `X i` is `Antitone`. -/
def IsRowAntitone {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ i : Fin n, Antitone (X i)

theorem isRowAntitone_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    IsRowAntitone X = ∀ i : Fin n, Antitone (X i) := rfl

@[simp, grind =]
theorem isRowAntitone_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    IsRowAntitone X ↔ ∀ i : Fin n, ∀ ⦃j₁ j₂ : Fin m⦄, j₁ ≤ j₂ → X i j₂ ≤ X i j₁ := Iff.rfl

/-- Adjacent-column characterization of `IsRowAntitone`. -/
theorem isRowAntitone_iff_succ {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    IsRowAntitone X ↔
      ∀ (i : Fin n) (j : ℕ) (hj : j + 1 < m), X i ⟨j + 1, hj⟩ ≤ X i ⟨j, by omega⟩ := by
  rw [isRowAntitone_iff]
  refine ⟨fun h i j hj ↦ h i (Fin.mk_le_mk.2 (Nat.le_succ j)),
    fun h i ↦ antitone_iff_forall_lt.2 ?_⟩
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a < b at hab
  induction b with
  | zero => omega
  | succ k ih =>
    have hstep : X i ⟨k + 1, hb⟩ ≤ X i ⟨k, by omega⟩ := h i k hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hlt | rfl
    · exact hstep.trans (ih (by omega) hlt)
    · exact hstep

/-- Every `n × 1` matrix (`k = 2`) is automatically row non-increasing. -/
theorem isRowAntitone_fin_one {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℝ) : IsRowAntitone X := by
  intro i j₁ j₂ _
  rw [Subsingleton.elim j₁ j₂]

/-- The zero matrix is row non-increasing. -/
theorem isRowAntitone_zero (n m : ℕ) : IsRowAntitone (0 : Matrix (Fin n) (Fin m) ℝ) :=
  fun _ _ _ _ ↦ le_rfl

/-- Sum of two row non-increasing matrices is row non-increasing. -/
theorem IsRowAntitone.add {n m : ℕ} {X Y : Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRowAntitone X) (hY : IsRowAntitone Y) : IsRowAntitone (X + Y) :=
  fun i _ _ h ↦ add_le_add (hX i h) (hY i h)

/-- Nonnegative scalar multiple of a row non-increasing matrix is row non-increasing. -/
theorem IsRowAntitone.smul_nonneg {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRowAntitone X) {c : ℝ} (hc : 0 ≤ c) : IsRowAntitone (c • X) :=
  fun i _ _ h ↦ mul_le_mul_of_nonneg_left (hX i h) hc

/-- The set `ℝ_↓^{n×m}` of row non-increasing real matrices. -/
def rowAntitoneMat (n m : ℕ) : Set (Matrix (Fin n) (Fin m) ℝ) :=
  {X | IsRowAntitone X}

/-- The set `[0, 1]_↓^{n×m}` of row non-increasing matrices with entries in `[0, 1]`. -/
def rowAntitoneUnitMat (n m : ℕ) : Set (Matrix (Fin n) (Fin m) ℝ) :=
  {X | IsRowAntitone X ∧ ∀ i j, X i j ∈ Set.Icc (0 : ℝ) 1}

/-- The set `{0, 1}_↓^{n×m}` of row non-increasing binary matrices. -/
def rowAntitoneBinMat (n m : ℕ) : Set (Matrix (Fin n) (Fin m) ℝ) :=
  {X | IsRowAntitone X ∧ ∀ i j, X i j ∈ ({0, 1} : Set ℝ)}

theorem rowAntitoneMat_def (n m : ℕ) : rowAntitoneMat n m = {X | IsRowAntitone X} := rfl

@[simp, grind =]
theorem mem_rowAntitoneMat_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    X ∈ rowAntitoneMat n m ↔ IsRowAntitone X := Iff.rfl

theorem rowAntitoneUnitMat_def (n m : ℕ) :
    rowAntitoneUnitMat n m = {X | IsRowAntitone X ∧ ∀ i j, X i j ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_rowAntitoneUnitMat_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    X ∈ rowAntitoneUnitMat n m ↔ IsRowAntitone X ∧ ∀ i j, X i j ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

theorem rowAntitoneBinMat_def (n m : ℕ) :
    rowAntitoneBinMat n m = {X | IsRowAntitone X ∧ ∀ i j, X i j ∈ ({0, 1} : Set ℝ)} := rfl

@[simp, grind =]
theorem mem_rowAntitoneBinMat_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    X ∈ rowAntitoneBinMat n m ↔ IsRowAntitone X ∧ ∀ i j, X i j ∈ ({0, 1} : Set ℝ) := Iff.rfl

theorem rowAntitoneUnitMat_subset_rowAntitoneMat (n m : ℕ) :
    rowAntitoneUnitMat n m ⊆ rowAntitoneMat n m := fun _ h ↦ h.1

theorem rowAntitoneBinMat_subset_rowAntitoneUnitMat (n m : ℕ) :
    rowAntitoneBinMat n m ⊆ rowAntitoneUnitMat n m := fun _ ⟨h1, h2⟩ ↦
  ⟨h1, fun i j ↦ by rcases h2 i j with h | h <;> simp_all⟩

theorem zero_mem_rowAntitoneMat (n m : ℕ) : (0 : Matrix (Fin n) (Fin m) ℝ) ∈ rowAntitoneMat n m :=
  isRowAntitone_zero n m

theorem zero_mem_rowAntitoneBinMat (n m : ℕ) :
    (0 : Matrix (Fin n) (Fin m) ℝ) ∈ rowAntitoneBinMat n m :=
  ⟨isRowAntitone_zero n m, fun _ _ ↦ Or.inl rfl⟩

theorem zero_mem_rowAntitoneUnitMat (n m : ℕ) :
    (0 : Matrix (Fin n) (Fin m) ℝ) ∈ rowAntitoneUnitMat n m :=
  rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (zero_mem_rowAntitoneBinMat n m)

/-- Convexity of `rowAntitoneMat n m`. -/
theorem convex_rowAntitoneMat (n m : ℕ) : Convex ℝ (rowAntitoneMat n m) :=
  fun _ hX _ hY _ _ ha hb _ ↦ (hX.smul_nonneg ha).add (hY.smul_nonneg hb)

/-- Convexity of `rowAntitoneUnitMat n m`. -/
theorem convex_rowAntitoneUnitMat (n m : ℕ) : Convex ℝ (rowAntitoneUnitMat n m) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul_nonneg ha).add (hY.1.smul_nonneg hb), fun i j ↦ ?_⟩
  exact convex_Icc (0 : ℝ) 1 (hX.2 i j) (hY.2 i j) ha hb hab

/-- Entry evaluation on `Matrix (Fin n) (Fin m) ℝ` is continuous under the Frobenius norm. -/
theorem continuous_matrix_apply {n m : ℕ} (i : Fin n) (j : Fin m) :
    Continuous (fun X : Matrix (Fin n) (Fin m) ℝ ↦ X i j) := by
  have hlip : LipschitzWith 1 (fun X : Matrix (Fin n) (Fin m) ℝ ↦ X i j) :=
    lipschitzWith_iff_dist_le_mul.2 fun X Y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact Matrix.norm_apply_le_frobenius_norm (X - Y) i j
  exact hlip.continuous

/-- Closedness of `rowAntitoneMat n m` in the Frobenius norm topology. -/
theorem isClosed_rowAntitoneMat (n m : ℕ) : IsClosed (rowAntitoneMat n m) := by
  have heq : rowAntitoneMat n m =
      ⋂ i : Fin n, ⋂ j₁ : Fin m, ⋂ j₂ : Fin m, ⋂ _ : j₁ ≤ j₂,
        {X : Matrix (Fin n) (Fin m) ℝ | X i j₂ ≤ X i j₁} := by
    ext X; simp [mem_rowAntitoneMat_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j₁ ↦ isClosed_iInter fun j₂ ↦
    isClosed_iInter fun _ ↦
      isClosed_le (continuous_matrix_apply i j₂) (continuous_matrix_apply i j₁)

/-- Closedness of `rowAntitoneUnitMat n m` in the Frobenius norm topology. -/
theorem isClosed_rowAntitoneUnitMat (n m : ℕ) : IsClosed (rowAntitoneUnitMat n m) := by
  have heq : rowAntitoneUnitMat n m = rowAntitoneMat n m ∩
      ⋂ i : Fin n, ⋂ j : Fin m,
        ({X : Matrix (Fin n) (Fin m) ℝ | 0 ≤ X i j} ∩
          {X : Matrix (Fin n) (Fin m) ℝ | X i j ≤ 1}) := by
    ext X; simp [mem_rowAntitoneUnitMat_iff, Set.mem_Icc]
  rw [heq]
  exact (isClosed_rowAntitoneMat n m).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      (isClosed_le continuous_const (continuous_matrix_apply i j)).inter
        (isClosed_le (continuous_matrix_apply i j) continuous_const))

/-- Boundedness of `rowAntitoneUnitMat n m` in the Frobenius norm. -/
theorem isBounded_rowAntitoneUnitMat (n m : ℕ) :
    Bornology.IsBounded (rowAntitoneUnitMat n m) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨√((n * m : ℕ) : ℝ), fun X hX ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt ?_
  have hle : ∀ i : Fin n, ∀ j : Fin m, ‖X i j‖ ^ (2 : ℝ) ≤ 1 := fun i j ↦ by
    have hmem := hX.2 i j
    have hnorm : ‖X i j‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
    have hsq : ‖X i j‖ ^ (2 : ℕ) ≤ (1 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simpa [Real.rpow_two] using hsq
  calc ∑ i : Fin n, ∑ j : Fin m, ‖X i j‖ ^ (2 : ℝ)
      ≤ ∑ _i : Fin n, ∑ _j : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
    _ = ((n * m : ℕ) : ℝ) := by simp [Nat.cast_mul]

/-- Compactness of `rowAntitoneUnitMat n m` (`[0, 1]_↓^{n×m}`) in the Frobenius norm topology. -/
theorem isCompact_rowAntitoneUnitMat (n m : ℕ) : IsCompact (rowAntitoneUnitMat n m) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_rowAntitoneUnitMat n m)
    (isBounded_rowAntitoneUnitMat n m)

end RowAntitoneSets

section FlatIndexAndPermutations

/-- Canonical row-major bijection `(Fin (n * m)) → Fin n × Fin m`:
`finProdFinEquiv.symm r = (i, j)` where `r = j + m * i`. -/
def matIdx {n m : ℕ} (r : Fin (n * m)) : Fin n × Fin m :=
  finProdFinEquiv.symm r

theorem matIdx_def {n m : ℕ} (r : Fin (n * m)) : matIdx r = finProdFinEquiv.symm r := rfl

@[simp]
theorem matIdx_finProdFinEquiv {n m : ℕ} (p : Fin n × Fin m) :
    matIdx (finProdFinEquiv p) = p :=
  finProdFinEquiv.symm_apply_apply p

@[simp]
theorem finProdFinEquiv_matIdx {n m : ℕ} (r : Fin (n * m)) :
    finProdFinEquiv (matIdx r) = r :=
  finProdFinEquiv.apply_symm_apply r

/-- Within any fixed row `i`, `r₁ ≤ r₂ ↔ (matIdx r₁).2 ≤ (matIdx r₂).2`. -/
theorem matIdx_le_iff_snd_le {n m : ℕ} {r₁ r₂ : Fin (n * m)}
    (hrow : (matIdx r₁).1 = (matIdx r₂).1) :
    r₁ ≤ r₂ ↔ (matIdx r₁).2 ≤ (matIdx r₂).2 := by
  have h1 : (r₁ : ℕ) = ((matIdx r₁).2 : ℕ) + m * ((matIdx r₁).1 : ℕ) :=
    (congrArg Fin.val (finProdFinEquiv_matIdx r₁)).symm
  have h2 : (r₂ : ℕ) = ((matIdx r₂).2 : ℕ) + m * ((matIdx r₂).1 : ℕ) :=
    (congrArg Fin.val (finProdFinEquiv_matIdx r₂)).symm
  have hr : ((matIdx r₁).1 : ℕ) = ((matIdx r₂).1 : ℕ) := congrArg Fin.val hrow
  rw [hr] at h1
  simp only [Fin.le_def]; omega

/-- Flattened vector of matrix entries ordered by `matIdx`. -/
def matFlat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (r : Fin (n * m)) : ℝ :=
  X (matIdx r).1 (matIdx r).2

theorem matFlat_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (r : Fin (n * m)) :
    matFlat X r = X (matIdx r).1 (matIdx r).2 := rfl

@[simp]
theorem matFlat_finProdFinEquiv {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    matFlat X (finProdFinEquiv (i, j)) = X i j := by
  simp [matFlat_def]

/-- `σ : Equiv.Perm (Fin (n * m))` is a non-increasing permutation of `X` iff
`matFlat X ∘ σ` is antitone. -/
def IsNonIncreasingPerm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin (n * m))) : Prop :=
  Antitone (matFlat X ∘ σ)

theorem isNonIncreasingPerm_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin (n * m))) :
    IsNonIncreasingPerm X σ = Antitone (matFlat X ∘ σ) := rfl

@[simp, grind =]
theorem isNonIncreasingPerm_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin (n * m))) :
    IsNonIncreasingPerm X σ ↔ Antitone (matFlat X ∘ σ) := Iff.rfl

theorem isNonIncreasingPerm_add {n m : ℕ} {X Y : Matrix (Fin n) (Fin m) ℝ}
    {σ : Equiv.Perm (Fin (n * m))} (hX : IsNonIncreasingPerm X σ)
    (hY : IsNonIncreasingPerm Y σ) : IsNonIncreasingPerm (X + Y) σ := by
  intro r₁ r₂ hle
  simp only [Function.comp_apply, matFlat_def, Matrix.add_apply]
  exact add_le_add (hX hle) (hY hle)

theorem isNonIncreasingPerm_smul_nonneg {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {σ : Equiv.Perm (Fin (n * m))} (hX : IsNonIncreasingPerm X σ) {c : ℝ} (hc : 0 ≤ c) :
    IsNonIncreasingPerm (c • X) σ := by
  intro r₁ r₂ hle
  simp only [Function.comp_apply, matFlat_def, Matrix.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hX hle) hc

/-- `σ : Equiv.Perm (Fin (n * m))` is row-stable iff equal-row positions appear in strictly
increasing column order (`preliminaries.tex:22`). -/
def IsRowStablePerm {n m : ℕ} (σ : Equiv.Perm (Fin (n * m))) : Prop :=
  ∀ r₁ r₂ : Fin (n * m), r₁ < r₂ →
    (matIdx (σ r₁)).1 = (matIdx (σ r₂)).1 → (matIdx (σ r₁)).2 < (matIdx (σ r₂)).2

theorem isRowStablePerm_def {n m : ℕ} (σ : Equiv.Perm (Fin (n * m))) :
    IsRowStablePerm σ =
      (∀ r₁ r₂ : Fin (n * m), r₁ < r₂ →
        (matIdx (σ r₁)).1 = (matIdx (σ r₂)).1 → (matIdx (σ r₁)).2 < (matIdx (σ r₂)).2) := rfl

@[simp, grind =]
theorem isRowStablePerm_iff {n m : ℕ} (σ : Equiv.Perm (Fin (n * m))) :
    IsRowStablePerm σ ↔
      ∀ r₁ r₂ : Fin (n * m), r₁ < r₂ →
        (matIdx (σ r₁)).1 = (matIdx (σ r₂)).1 → (matIdx (σ r₁)).2 < (matIdx (σ r₂)).2 := Iff.rfl

/-- On `n × 1` matrices (`k = 2`), every permutation is automatically row-stable
(`DSMinIntegerLattice.tex:280`). -/
theorem isRowStablePerm_fin_one {n : ℕ} (σ : Equiv.Perm (Fin (n * 1))) : IsRowStablePerm σ := by
  intro r₁ r₂ hlt hrow
  have hcol : (matIdx (σ r₁)).2 = (matIdx (σ r₂)).2 := Subsingleton.elim _ _
  have heq : matIdx (σ r₁) = matIdx (σ r₂) := Prod.ext hrow hcol
  have hinj : r₁ = r₂ := σ.injective (finProdFinEquiv.symm.injective heq)
  exact absurd hinj hlt.ne

/-- For a row-stable permutation, order of steps within any fixed row equals column order. -/
theorem isRowStablePerm_le_iff {n m : ℕ} {σ : Equiv.Perm (Fin (n * m))} (hσ : IsRowStablePerm σ)
    {r₁ r₂ : Fin (n * m)} (hrow : (matIdx (σ r₁)).1 = (matIdx (σ r₂)).1) :
    r₁ ≤ r₂ ↔ (matIdx (σ r₁)).2 ≤ (matIdx (σ r₂)).2 := by
  constructor
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hσ r₁ r₂ hlt hrow).le
  · intro hcol
    rcases lt_or_ge r₁ r₂ with hlt | hle
    · exact hlt.le
    · rcases eq_or_lt_of_le hle with rfl | hgt
      · exact le_rfl
      · exact absurd hcol (not_le_of_gt (hσ r₂ r₁ hgt hrow.symm))

/-- Canonical stable descending sort permutation of `X` via `Tuple.sortDesc`. -/
noncomputable def canonicalPerm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Equiv.Perm (Fin (n * m)) :=
  Tuple.sortDesc (matFlat X)

theorem canonicalPerm_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    canonicalPerm X = Tuple.sortDesc (matFlat X) := rfl

theorem isNonIncreasingPerm_canonicalPerm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    IsNonIncreasingPerm X (canonicalPerm X) :=
  Tuple.antitone_sortDesc (matFlat X)

/-- If `X` is row non-increasing, its canonical descending sort `Tuple.sortDesc (matFlat X)` is
automatically row-stable. -/
theorem isRowStablePerm_canonicalPerm {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRowAntitone X) : IsRowStablePerm (canonicalPerm X) := by
  intro r₁ r₂ hlt hrow
  by_contra hnot
  have hle : (matIdx (canonicalPerm X r₂)).2 ≤ (matIdx (canonicalPerm X r₁)).2 := not_lt.1 hnot
  rcases eq_or_lt_of_le hle with hcol | hcol
  · have hinj : r₁ = r₂ := (canonicalPerm X).injective
      (finProdFinEquiv.symm.injective (Prod.ext hrow hcol.symm))
    exact hlt.ne hinj
  · have hval1 : matFlat X (canonicalPerm X r₁) ≤ matFlat X (canonicalPerm X r₂) := by
      simp only [matFlat_def]
      rw [← hrow]
      exact hX (matIdx (canonicalPerm X r₁)).1 hcol.le
    have hval2 : matFlat X (canonicalPerm X r₂) ≤ matFlat X (canonicalPerm X r₁) :=
      isNonIncreasingPerm_canonicalPerm X hlt.le
    have heq : matFlat X (canonicalPerm X r₁) = matFlat X (canonicalPerm X r₂) :=
      le_antisymm hval1 hval2
    have hstab : canonicalPerm X r₁ ≤ canonicalPerm X r₂ :=
      Tuple.isStable_sortDesc (matFlat X) hlt.le heq
    have hcol_le := (matIdx_le_iff_snd_le hrow).1 hstab
    exact (not_le_of_gt hcol) hcol_le

theorem exists_rowStable_nonIncreasingPerm {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRowAntitone X) :
    ∃ σ : Equiv.Perm (Fin (n * m)), IsNonIncreasingPerm X σ ∧ IsRowStablePerm σ :=
  ⟨canonicalPerm X, isNonIncreasingPerm_canonicalPerm X, isRowStablePerm_canonicalPerm hX⟩

end FlatIndexAndPermutations

section ThetaAndChain

/-- The map `Θ : {0, 1}_↓^{n×m} → [0 : m]^n` counting the ones in each row
(`eq:Theta`). -/
noncomputable def thetaMap {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) : Fin (m + 1) := by
  classical
  exact ⟨(Finset.univ.filter fun j : Fin m ↦ X i j = 1).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))⟩

/-- The inverse map `Θ⁻¹ : [0 : m]^n → {0, 1}_↓^{n×m}` placing `x i` leading ones in row `i`
(`eq:ThetaInv`). -/
def thetaInv {n m : ℕ} (x : Fin n → Fin (m + 1)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) < (x i : ℕ) then 1 else 0

theorem thetaInv_apply {n m : ℕ} (x : Fin n → Fin (m + 1)) (i : Fin n) (j : Fin m) :
    thetaInv x i j = if (j : ℕ) < (x i : ℕ) then 1 else 0 := rfl

theorem thetaInv_mem_rowAntitoneBinMat {n m : ℕ} (x : Fin n → Fin (m + 1)) :
    thetaInv x ∈ rowAntitoneBinMat n m := by
  refine ⟨fun i j₁ j₂ hij ↦ ?_, fun i j ↦ ?_⟩
  · simp only [thetaInv_apply]
    split_ifs with h2 h1 h1
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt (Fin.val_le_of_le hij) h2) h1
    · norm_num
    · exact le_rfl
  · simp only [thetaInv_apply]; split_ifs <;> simp

theorem thetaMap_thetaInv {n m : ℕ} (x : Fin n → Fin (m + 1)) :
    thetaMap (thetaInv x) = x := by
  classical
  ext i
  have hfilt : (Finset.univ.filter fun j : Fin m ↦ thetaInv x i j = 1) =
      Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < (x i : ℕ) := by
    ext j; simp [thetaInv_apply]
  change (Finset.univ.filter fun j : Fin m ↦ thetaInv x i j = 1).card = (x i : ℕ)
  rw [hfilt]
  have hmap : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < (x i : ℕ)) =
      (Finset.range (x i : ℕ)).attach.image fun k ↦
        ⟨k.1, lt_of_lt_of_le (Finset.mem_range.1 k.2) (Nat.le_of_lt_succ (x i).isLt)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Fin.ext_iff, Subtype.exists, Finset.mem_range]
    exact ⟨fun h ↦ ⟨j.1, h, rfl⟩, fun ⟨a, ha, hae⟩ ↦ hae ▸ ha⟩
  rw [hmap, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro ⟨a, _⟩ ⟨b, _⟩ hab
    exact Subtype.ext (congrArg Fin.val hab)

theorem thetaInv_apply_eq_one_iff {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X ∈ rowAntitoneBinMat n m) (i : Fin n) (j : Fin m) :
    X i j = 1 ↔ (j : ℕ) < (thetaMap X i : ℕ) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ X i k = 1
  have hS_down : ∀ {a b : Fin m}, a ≤ b → b ∈ S → a ∈ S := fun {a b} hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have hge : X i b ≤ X i a := hX.1 i hab
    have ha_bin : X i a = 0 ∨ X i a = 1 := by simpa using hX.2 i a
    rcases ha_bin with ha0 | ha1
    · rw [ha0, hb] at hge; norm_num at hge
    · exact ha1
  have hmem : ∀ j : Fin m, j ∈ S ↔ (j : ℕ) < S.card := fun j ↦ by
    have hs_eq : S = Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < S.card := by
      have hcard_lt : ∀ k : Fin m, k ∈ S → (k : ℕ) < S.card := fun k hk ↦ by
        have hsub : Finset.Iic k ⊆ S := fun a ha ↦ hS_down (Finset.mem_Iic.1 ha) hk
        have hle := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hle
        exact Nat.lt_of_succ_le hle
      refine Finset.eq_of_subset_of_card_le (fun k hk ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ k, hcard_lt k hk⟩) ?_
      have hle : S.card ≤ m := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
      have hcard_r : (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < S.card).card = S.card := by
        have hmap : (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < S.card) =
            (Finset.range S.card).attach.image fun k ↦
              ⟨k.1, lt_of_lt_of_le (Finset.mem_range.1 k.2) hle⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_range]
          exact ⟨fun h ↦ ⟨k.1, h, rfl⟩, fun ⟨a, ha, hae⟩ ↦ hae ▸ ha⟩
        rw [hmap, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro ⟨a, _⟩ ⟨b, _⟩ hab; exact Subtype.ext (congrArg Fin.val hab)
      exact hcard_r.le
    nth_rw 1 [hs_eq]
    simp
  simpa [S, thetaMap] using hmem j

theorem thetaInv_thetaMap {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X ∈ rowAntitoneBinMat n m) : thetaInv (thetaMap X) = X := by
  ext i j
  rw [thetaInv_apply]
  by_cases h1 : X i j = 1
  · have hlt : (j : ℕ) < (thetaMap X i : ℕ) := (thetaInv_apply_eq_one_iff hX i j).1 h1
    simp [hlt, h1]
  · have hnot : ¬ (j : ℕ) < (thetaMap X i : ℕ) := mt (thetaInv_apply_eq_one_iff hX i j).2 h1
    have hbin : X i j = 0 ∨ X i j = 1 := by simpa using hX.2 i j
    rcases hbin with h0 | h1'
    · simp [hnot, h0]
    · exact absurd h1' h1

/-- Row-sum formula `Θ(X)_i = ∑ j, X_{i, j} = (X *ᵥ 1)_i` on `{0, 1}_↓^{n×m}` (`eq:Theta`). -/
theorem thetaMap_coe_eq_mulVec_one {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X ∈ rowAntitoneBinMat n m) (i : Fin n) :
    (thetaMap X i : ℝ) = (X *ᵥ 1) i := by
  classical
  have hsum : (X *ᵥ 1) i = ∑ j : Fin m, X i j := by
    simp [Matrix.mulVec, dotProduct]
  rw [hsum]
  have hterm : ∀ j : Fin m, X i j = if X i j = 1 then (1 : ℝ) else 0 := fun j ↦ by
    have hbin : X i j = 0 ∨ X i j = 1 := by simpa using hX.2 i j
    rcases hbin with h0 | h1
    · simp [h0]
    · simp [h1]
  conv_rhs => arg 2; ext j; rw [hterm j]
  simp [thetaMap]

/-- Equivalence `Θ : {0, 1}_↓^{n×m} ≃ (Fin n → Fin (m + 1))`. -/
noncomputable def thetaEquiv (n m : ℕ) :
    {X : Matrix (Fin n) (Fin m) ℝ // X ∈ rowAntitoneBinMat n m} ≃ (Fin n → Fin (m + 1)) where
  toFun X := thetaMap X.1
  invFun x := ⟨thetaInv x, thetaInv_mem_rowAntitoneBinMat x⟩
  left_inv X := Subtype.ext (thetaInv_thetaMap X.2)
  right_inv x := thetaMap_thetaInv x

/-- `thetaInv` is order-preserving and order-reflecting entrywise:
`x ≤ y ↔ ∀ i j, thetaInv x i j ≤ thetaInv y i j`. -/
theorem thetaInv_le_iff {n m : ℕ} {x y : Fin n → Fin (m + 1)} :
    (∀ i j, thetaInv x i j ≤ thetaInv y i j) ↔ x ≤ y := by
  constructor
  · intro h i
    rw [← Fin.val_fin_le]; by_contra hnot
    have hlt : (y i : ℕ) < (x i : ℕ) := Nat.lt_of_not_le hnot
    let j : Fin m := ⟨(y i : ℕ), Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (x i).isLt)⟩
    have hj := h i j
    simp only [thetaInv_apply, j, Nat.lt_irrefl, ↓reduceIte, hlt] at hj
    norm_num at hj
  · intro h i j
    simp only [thetaInv_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 (Fin.val_le_of_le (h i))) h2
    · norm_num
    · exact le_rfl

/-- Chain vectors `y^0, ..., y^{nm} ∈ [0 : m]^n` generated by a permutation `σ`
(`def: cts-extension`). -/
noncomputable def chainVec {n m : ℕ} (σ : Equiv.Perm (Fin (n * m)))
    (r : Fin (n * m + 1)) (i : Fin n) : Fin (m + 1) := by
  classical
  have hle : (Finset.univ.filter fun s : Fin (n * m) ↦
      (s : ℕ) < (r : ℕ) ∧ (matIdx (σ s)).1 = i).card ≤ m := by
    have hsub : (Finset.univ.filter fun s : Fin (n * m) ↦
          (s : ℕ) < (r : ℕ) ∧ (matIdx (σ s)).1 = i) ⊆
        Finset.univ.filter fun s : Fin (n * m) ↦ (matIdx (σ s)).1 = i :=
      fun s hs ↦ Finset.mem_filter.2 ⟨Finset.mem_univ s, (Finset.mem_filter.1 hs).2.2⟩
    have hbij : (Finset.univ.filter fun s : Fin (n * m) ↦ (matIdx (σ s)).1 = i) =
        (Finset.univ : Finset (Fin m)).map
          ⟨fun j ↦ σ⁻¹ (finProdFinEquiv (i, j)), fun _ _ h ↦ by
            have := finProdFinEquiv.injective (σ.symm.injective h)
            exact (Prod.ext_iff.1 this).2⟩ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hs
        refine ⟨(matIdx (σ s)).2, ?_⟩
        change σ⁻¹ (finProdFinEquiv (i, (matIdx (σ s)).2)) = s
        rw [← hs, Prod.mk.eta, finProdFinEquiv_matIdx]; simp
      · rintro ⟨j, hj⟩
        change σ⁻¹ (finProdFinEquiv (i, j)) = s at hj
        rw [← hj]
        simp
    exact (Finset.card_le_card hsub).trans (by rw [hbij, Finset.card_map, Finset.card_fin])
  exact ⟨(Finset.univ.filter fun s : Fin (n * m) ↦
      (s : ℕ) < (r : ℕ) ∧ (matIdx (σ s)).1 = i).card, Nat.lt_succ_of_le hle⟩

theorem chainVec_zero {n m : ℕ} (σ : Equiv.Perm (Fin (n * m))) : chainVec σ 0 = 0 := by
  ext i; simp [chainVec]

theorem chainVec_last {n m : ℕ} (σ : Equiv.Perm (Fin (n * m))) :
    chainVec σ (Fin.last (n * m)) = fun _ ↦ Fin.last m := by
  classical
  ext i
  have hbij : (Finset.univ.filter fun s : Fin (n * m) ↦
        (s : ℕ) < ((Fin.last (n * m) : Fin (n * m + 1)) : ℕ) ∧ (matIdx (σ s)).1 = i) =
      (Finset.univ : Finset (Fin m)).map
        ⟨fun j ↦ σ⁻¹ (finProdFinEquiv (i, j)), fun _ _ h ↦
          (Prod.ext_iff.1 (finProdFinEquiv.injective (σ.symm.injective h))).2⟩ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, s.isLt,
      Finset.mem_map]
    refine ⟨fun hs ↦ ⟨(matIdx (σ s)).2, ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    · change σ⁻¹ (finProdFinEquiv (i, (matIdx (σ s)).2)) = s
      rw [← hs, Prod.mk.eta, finProdFinEquiv_matIdx]; simp
    · change σ⁻¹ (finProdFinEquiv (i, j)) = s at hj
      rw [← hj]
      simp
  rw [Fin.val_last]
  change (Finset.univ.filter fun s : Fin (n * m) ↦
    (s : ℕ) < ((Fin.last (n * m) : Fin (n * m + 1)) : ℕ) ∧ (matIdx (σ s)).1 = i).card = m
  rw [hbij, Finset.card_map, Finset.card_fin]

theorem chainVec_succ_val {n m : ℕ} (σ : Equiv.Perm (Fin (n * m))) (r : Fin (n * m)) (i : Fin n) :
    (chainVec σ r.succ i : ℕ) =
      (chainVec σ r.castSucc i : ℕ) + if i = (matIdx (σ r)).1 then 1 else 0 := by
  classical
  set A := Finset.univ.filter fun s : Fin (n * m) ↦ (s : ℕ) < r.1 ∧ (matIdx (σ s)).1 = i
  set B := Finset.univ.filter fun s : Fin (n * m) ↦ (s : ℕ) < r.1 + 1 ∧ (matIdx (σ s)).1 = i
  change B.card = A.card + if i = (matIdx (σ r)).1 then 1 else 0
  by_cases hi : i = (matIdx (σ r)).1
  · have hr_not : r ∉ A := by simp [A]
    have hB : B = insert r A := by
      ext s; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hs1, hs2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs1 with hlt | heq
        · exact Or.inr ⟨hlt, hs2⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hs1, hs2⟩)
        · exact ⟨Nat.lt_succ_self _, hi.symm⟩
        · exact ⟨Nat.lt_succ_of_lt hs1, hs2⟩
    simp only [hi, ↓reduceIte, hB, Finset.card_insert_of_notMem hr_not]
  · have hB : B = A := by
      ext s; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hs1, hs2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs1 with hlt | heq
        · exact ⟨hlt, hs2⟩
        · exact absurd (Fin.ext heq ▸ hs2.symm) hi
      · intro ⟨hs1, hs2⟩; exact ⟨Nat.lt_succ_of_lt hs1, hs2⟩
    simp only [hi, ↓reduceIte, hB, add_zero]

theorem chainVec_monotone {n m : ℕ} (σ : Equiv.Perm (Fin (n * m))) : Monotone (chainVec σ) := by
  intro r₁ r₂ hle i
  rw [← Fin.val_fin_le]
  classical
  change (Finset.univ.filter fun s : Fin (n * m) ↦
      (s : ℕ) < (r₁ : ℕ) ∧ (matIdx (σ s)).1 = i).card ≤
    (Finset.univ.filter fun s : Fin (n * m) ↦
      (s : ℕ) < (r₂ : ℕ) ∧ (matIdx (σ s)).1 = i).card
  exact Finset.card_le_card fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨lt_of_lt_of_le hs.1 (Fin.val_le_of_le hle), hs.2⟩

/-- For a row-stable permutation `σ`, the `q`-coordinate of step `r` equals the prefix count
`(chainVec σ r.castSucc p).1`. -/
theorem chainVec_castSucc_rowStable {n m : ℕ} {σ : Equiv.Perm (Fin (n * m))}
    (hσ : IsRowStablePerm σ) (r : Fin (n * m)) :
    (chainVec σ r.castSucc (matIdx (σ r)).1 : ℕ) = ((matIdx (σ r)).2 : ℕ) := by
  classical
  set i := (matIdx (σ r)).1
  set q := (matIdx (σ r)).2
  have hbij : (Finset.univ.filter fun s : Fin (n * m) ↦
        (s : ℕ) < r.1 ∧ (matIdx (σ s)).1 = i) =
      (Finset.range q.1).attach.image fun k ↦
        σ⁻¹ (finProdFinEquiv (i, ⟨k.1, lt_trans (Finset.mem_range.1 k.2) q.isLt⟩)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    constructor
    · rintro ⟨hs_lt, hs_row⟩
      have hcol_lt : (matIdx (σ s)).2 < q := hσ s r hs_lt hs_row
      refine ⟨(matIdx (σ s)).2.1, hcol_lt, ?_⟩
      rw [← hs_row, Prod.mk.eta, finProdFinEquiv_matIdx]; simp
    · rintro ⟨k, hk, rfl⟩
      have hklt : k < m := lt_trans hk q.isLt
      have hs_row : (matIdx (σ (σ⁻¹ (finProdFinEquiv (i, ⟨k, hklt⟩))))).1 = i := by simp
      refine ⟨?_, hs_row⟩
      have hcol : (matIdx (σ (σ⁻¹ (finProdFinEquiv (i, ⟨k, hklt⟩))))).2 < q := by
        simpa [q] using Fin.mk_lt_mk.2 hk
      by_contra hnot
      have hge : r ≤ σ⁻¹ (finProdFinEquiv (i, ⟨k, hklt⟩)) := not_lt.1 hnot
      have hle_col := (isRowStablePerm_le_iff hσ hs_row.symm).1 hge
      exact (not_le_of_gt hcol) hle_col
  change (Finset.univ.filter fun s : Fin (n * m) ↦
    (s : ℕ) < (r.castSucc : ℕ) ∧ (matIdx (σ s)).1 = i).card = q.1
  rw [show (r.castSucc : ℕ) = r.1 from rfl, hbij, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro ⟨a, _⟩ ⟨b, _⟩ hab
    have hprod := Prod.ext_iff.1 (finProdFinEquiv.injective (σ.symm.injective hab))
    exact Subtype.ext (congrArg Fin.val hprod.2)

/-- Key structural identity for row-stable permutations: evaluating `Θ⁻¹(y^r)` at `σ s` gives `1`
iff `s < r`. -/
theorem matFlat_thetaInv_chainVec {n m : ℕ} {σ : Equiv.Perm (Fin (n * m))}
    (hσ : IsRowStablePerm σ) (r : Fin (n * m + 1)) (s : Fin (n * m)) :
    matFlat (thetaInv (chainVec σ r)) (σ s) = if (s : ℕ) < (r : ℕ) then 1 else 0 := by
  rw [matFlat_def, thetaInv_apply]
  set i := (matIdx (σ s)).1
  have hval : ((matIdx (σ s)).2 : ℕ) = (chainVec σ s.castSucc i : ℕ) :=
    (chainVec_castSucc_rowStable hσ s).symm
  have hlt_iff : ((matIdx (σ s)).2 : ℕ) < (chainVec σ r i : ℕ) ↔ (s : ℕ) < (r : ℕ) := by
    rw [hval]
    constructor
    · intro hlt
      by_contra hnot
      have hrs : r ≤ s.castSucc := Fin.mk_le_mk.2 (not_lt.1 hnot)
      have hm := (chainVec_monotone σ hrs) i
      exact (not_le_of_gt hlt) hm
    · intro hlt
      have hsucc_le : s.succ ≤ r := Fin.mk_le_mk.2 hlt
      have h1 : (chainVec σ s.castSucc i : ℕ) + 1 = (chainVec σ s.succ i : ℕ) := by
        simp [chainVec_succ_val, show i = (matIdx (σ s)).1 from rfl]
      have hm : (chainVec σ s.succ i : ℕ) ≤ (chainVec σ r i : ℕ) := chainVec_monotone σ hsucc_le i
      omega
  by_cases h : (s : ℕ) < (r : ℕ)
  · simp only [h, ↓reduceIte, hlt_iff.2 h]
  · simp only [h, ↓reduceIte, hlt_iff.not.2 h]

/-- If `σ` is row-stable, `σ` is a non-increasing permutation for every `Θ⁻¹(y^r)`. -/
theorem isNonIncreasingPerm_thetaInv_chainVec {n m : ℕ} {σ : Equiv.Perm (Fin (n * m))}
    (hσ : IsRowStablePerm σ) (r : Fin (n * m + 1)) :
    IsNonIncreasingPerm (thetaInv (chainVec σ r)) σ := by
  intro s₁ s₂ hle
  simp only [Function.comp_apply, matFlat_thetaInv_chainVec hσ]
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (Fin.val_le_of_le hle) h2) h1
  · norm_num
  · exact le_rfl

/-- For entrywise comparable binary matrices `X ≤ Y` in `{0, 1}_↓^{n×m}`, there exists a common
row-stable non-increasing permutation `σ` of `X` and `Y`. -/
theorem exists_common_rowStable_perm_of_le {n m : ℕ} {X Y : Matrix (Fin n) (Fin m) ℝ}
    (hX : X ∈ rowAntitoneBinMat n m) (hY : Y ∈ rowAntitoneBinMat n m)
    (hXY : ∀ i j, X i j ≤ Y i j) :
    ∃ σ : Equiv.Perm (Fin (n * m)),
      IsNonIncreasingPerm X σ ∧ IsNonIncreasingPerm Y σ ∧ IsRowStablePerm σ := by
  let W := X + Y
  have hW_anti : IsRowAntitone W := hX.1.add hY.1
  let σ := canonicalPerm W
  have hσ_dec : IsNonIncreasingPerm W σ := isNonIncreasingPerm_canonicalPerm W
  have hσ_stab : IsRowStablePerm σ := isRowStablePerm_canonicalPerm hW_anti
  have hX_bin : ∀ i j, X i j = 0 ∨ X i j = 1 := fun i j ↦ by simpa using hX.2 i j
  have hY_bin : ∀ i j, Y i j = 0 ∨ Y i j = 1 := fun i j ↦ by simpa using hY.2 i j
  have hX_perm : IsNonIncreasingPerm X σ := by
    intro r₁ r₂ hle
    have hWle : matFlat W (σ r₂) ≤ matFlat W (σ r₁) := hσ_dec hle
    simp only [Function.comp_apply, matFlat_def]
    rcases hX_bin (matIdx (σ r₂)).1 (matIdx (σ r₂)).2 with h2 | h2
    · rw [h2]
      rcases hX_bin (matIdx (σ r₁)).1 (matIdx (σ r₁)).2 with h1 | h1
      · rw [h1]
      · rw [h1]; norm_num
    · have hY2 : Y (matIdx (σ r₂)).1 (matIdx (σ r₂)).2 = 1 := by
        have hy := hXY (matIdx (σ r₂)).1 (matIdx (σ r₂)).2
        rcases hY_bin (matIdx (σ r₂)).1 (matIdx (σ r₂)).2 with h0 | h1 <;> linarith
      have hW2 : matFlat W (σ r₂) = 2 := by simp [matFlat_def, W, h2, hY2]; norm_num
      have h1_le : X (matIdx (σ r₁)).1 (matIdx (σ r₁)).2 = 1 := by
        rcases hX_bin (matIdx (σ r₁)).1 (matIdx (σ r₁)).2 with h0 | h1
        · rcases hY_bin (matIdx (σ r₁)).1 (matIdx (σ r₁)).2 with hy0 | hy1
          · have : matFlat W (σ r₁) = 0 := by simp [matFlat_def, W, h0, hy0]
            linarith
          · have : matFlat W (σ r₁) = 1 := by simp [matFlat_def, W, h0, hy1]
            linarith
        · exact h1
      rw [h2, h1_le]
  have hY_perm : IsNonIncreasingPerm Y σ := by
    intro r₁ r₂ hle
    have hWle : matFlat W (σ r₂) ≤ matFlat W (σ r₁) := hσ_dec hle
    simp only [Function.comp_apply, matFlat_def]
    rcases hY_bin (matIdx (σ r₂)).1 (matIdx (σ r₂)).2 with h2 | h2
    · rw [h2]
      rcases hY_bin (matIdx (σ r₁)).1 (matIdx (σ r₁)).2 with h1 | h1
      · rw [h1]
      · rw [h1]; norm_num
    · have hW2 : 1 ≤ matFlat W (σ r₂) := by
        have hx0 : 0 ≤ X (matIdx (σ r₂)).1 (matIdx (σ r₂)).2 := by
          rcases hX_bin (matIdx (σ r₂)).1 (matIdx (σ r₂)).2 with h0 | h1
          · rw [h0]
          · rw [h1]; norm_num
        simp only [matFlat_def, W, Matrix.add_apply]; linarith
      rcases hY_bin (matIdx (σ r₁)).1 (matIdx (σ r₁)).2 with h1 | h1
      · have hx1 : X (matIdx (σ r₁)).1 (matIdx (σ r₁)).2 = 0 := by
          have := hXY (matIdx (σ r₁)).1 (matIdx (σ r₁)).2
          rcases hX_bin (matIdx (σ r₁)).1 (matIdx (σ r₁)).2 with h0 | h0' <;> linarith
        have hW1 : matFlat W (σ r₁) = 0 := by simp [matFlat_def, W, hx1, h1]
        linarith
      · rw [h2, h1]
  exact ⟨σ, hX_perm, hY_perm, hσ_stab⟩

end ThetaAndChain

end Papers.arxiv_2506_07952
