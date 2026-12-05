module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Liu, Rahul Mazumder, "MOSS:
   Multi-Objective Optimization for Stable Rule Sets", arXiv:2506.08030 (v2),
   https://arxiv.org/abs/2506.08030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2506_08030.Defs
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Integer Reformulation and Woodbury Evaluation for MOSS

Formalization of the binary integer reformulation of the ridge-regularized rule-set optimization
problem, the Woodbury active-support inversion formula, and the equivalence between the
mixed-integer and binary-integer MOSS programs, proved under standard Lean axioms.

## Main declarations

- **Gram matrix positivity and Woodbury inversion**:
  `gramMatrix_posDef`, `gramMatrix_isUnit`, `gramMatrix_eq_one_add_smul_submatrix`,
  `capacitanceMatrix`, `capacitanceMatrix_posDef`, `capacitanceMatrix_isUnit`,
  `gramMatrix_inv_woodbury`.
- **Primal ridge minimizer, completing the square, and binary reformulation**:
  `ridgeOptActive`, `ridgeOptWeights`, `ridgeOptWeights_mem_supportConstraintSet`,
  `toEuclideanLin_ridgeOptWeights`, `gramMatrix_inv_mulVec_eq_residual`,
  `inSampleLoss_woodbury_eval`, `ridgeLossObj_ridgeOptWeights`, `ridgeLossObj_eq_add_quad`,
  `inSampleLoss_le_ridgeLossObj`, `ridgeOptWeights_unique_min`,
  `proposition1_binary_reformulation`, `proposition1_sInf_eq`, `moss_mip_iff_bip`,
  `moss_mip_pair_iff_bip`.
- **Counterexample for the minus-sign variant**:
  `appendixA1_minus_sign_counterexample`.

## Source correspondence

- `KDD2025/MOSS_arxiv.tex` (`arXiv:2506.08030v2`), Sections 3.1.2 and 3.2.2, and Appendix A.1.
  See `README.md#formalization-notes` for formalization notes.
-/

public section

namespace Papers.arxiv_2506_08030

open scoped InnerProductSpace Matrix

noncomputable section

section LinearAlgebraHelpers

private lemma toEuclideanLin_apply_coord {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) (r : α) :
    A.toEuclideanLin x r = ∑ j : β, A r j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_one_apply {α : Type*} [Fintype α] [DecidableEq α]
    (x : EuclideanSpace ℝ α) :
    (1 : Matrix α α ℝ).toEuclideanLin x = x := by
  ext r
  rw [toEuclideanLin_apply_coord]
  simp [Matrix.one_apply]

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext r
  simp only [toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_left {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) (u : EuclideanSpace ℝ α) :
    ⟪A.toEuclideanLin x, u⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private def restrictActive {m : ℕ} (κ : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j ↦ v j.1

private lemma restrictActive_apply {m : ℕ} (κ : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (j : κ) :
    restrictActive κ v j = v j.1 := by
  rfl

private lemma eq_zero_of_notMem_activeSupport {m : ℕ} {z w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ supportConstraintSet z) {i : Fin m} (hi : i ∉ activeSupport z) :
    w i = 0 := by
  have hzi : z i = 0 := by
    by_contra hne
    exact hi (mem_activeSupport_iff.mpr hne)
  have hmul := mem_supportConstraintSet_iff.mp hw i
  simpa [hzi] using hmul

private lemma toEuclideanLin_eq_activeSubmatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (κ : Finset (Fin m)) {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i : Fin m, i ∉ κ → v i = 0) :
    M.toEuclideanLin v = (activeSubmatrix M κ).toEuclideanLin (restrictActive κ v) := by
  ext r
  rw [toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
  have hsub : ∑ i : Fin m, M r i * v i = ∑ i ∈ κ, M r i * v i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ κ) fun i _ hi ↦ ?_
    simp [hv i hi]
  rw [hsub, ← Finset.sum_coe_sort κ (fun i ↦ M r i * v i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [activeSubmatrix_apply, restrictActive_apply]

private lemma inner_eq_inner_restrictActive {m : ℕ} (κ : Finset (Fin m))
    {v₁ v₂ : EuclideanSpace ℝ (Fin m)} (hv₁ : ∀ i : Fin m, i ∉ κ → v₁ i = 0) :
    ⟪v₁, v₂⟫_ℝ = ⟪restrictActive κ v₁, restrictActive κ v₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsub : ∑ i : Fin m, v₂ i * v₁ i = ∑ i ∈ κ, v₂ i * v₁ i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ κ) fun i _ hi ↦ ?_
    simp [hv₁ i hi]
  rw [hsub, ← Finset.sum_coe_sort κ (fun i ↦ v₂ i * v₁ i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [restrictActive_apply, restrictActive_apply]

end LinearAlgebraHelpers

/-! ### Gram Matrix Positivity, Active-Support Factorization, and Woodbury Inversion -/

section GramAndWoodbury

/-- For `γ > 0` and any nonnegative selection vector `z ∈ nonnegOrthant m`, the Gram matrix
`gramMatrix M γ z = I_n + γ ∑_i z_i M_i M_iᵀ` is symmetric positive definite. -/
theorem gramMatrix_posDef {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ nonnegOrthant m) :
    (gramMatrix M γ z).PosDef := by
  rw [gramMatrix_def]
  have hsum :
      (∑ i : Fin m, z i • Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)).PosSemidef := by
    refine Finset.sum_induction _ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
    have hrank1 : (Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)).PosSemidef := by
      simpa [Pi.star_def, star_trivial] using
        Matrix.posSemidef_vecMulVec_self_star (fun r ↦ M r i)
    exact hrank1.smul (mem_nonnegOrthant_iff.mp hz i)
  exact (Matrix.PosDef.one (n := Fin n) (R := ℝ)).add_posSemidef (hsum.smul hγ.le)

/-- For `γ > 0` and any nonnegative selection vector `z ∈ nonnegOrthant m`, `gramMatrix M γ z`
is invertible (`IsUnit`). -/
theorem gramMatrix_isUnit {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ nonnegOrthant m) :
    IsUnit (gramMatrix M γ z) :=
  (gramMatrix_posDef M hγ hz).isUnit

/-- For a binary selection vector `z`, the Gram matrix factors through the active-column
submatrix `M_κ` (`κ = activeSupport z`) as `gramMatrix M γ z = 1 + γ • (M_κ * M_κᵀ)`. -/
theorem gramMatrix_eq_one_add_smul_submatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    gramMatrix M γ z =
      (1 : Matrix (Fin n) (Fin n) ℝ) +
        γ • (activeSubmatrix M (activeSupport z) * (activeSubmatrix M (activeSupport z))ᵀ) := by
  ext r s
  rw [gramMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 2
  have hsub :
      ∑ i : Fin m, z i * (M r i * M s i) = ∑ i ∈ activeSupport z, z i * (M r i * M s i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hzi : z i = 0 := by
      by_contra hne
      exact hi (mem_activeSupport_iff.mpr hne)
    simp [hzi]
  rw [hsub, ← Finset.sum_coe_sort (activeSupport z) (fun i ↦ z i * (M r i * M s i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjne : z j.1 ≠ 0 := mem_activeSupport_iff.mp j.2
  have hj1 : z j.1 = 1 := (isBinaryVec_iff.mp hz j.1).resolve_left hjne
  rw [hj1, one_mul, activeSubmatrix_apply, Matrix.transpose_apply, activeSubmatrix_apply]

/-- Active-support ridge capacitance matrix `γ⁻¹ • I_κ + M_κᵀ * M_κ` of dimension `|κ| × |κ|`. -/
def capacitanceMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) (κ : Finset (Fin m)) :
    Matrix κ κ ℝ :=
  γ⁻¹ • (1 : Matrix κ κ ℝ) + (activeSubmatrix M κ)ᵀ * activeSubmatrix M κ

/-- Definitional equation for `capacitanceMatrix`. -/
lemma capacitanceMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (κ : Finset (Fin m)) :
    capacitanceMatrix M γ κ =
      γ⁻¹ • (1 : Matrix κ κ ℝ) + (activeSubmatrix M κ)ᵀ * activeSubmatrix M κ := by
  rfl

/-- For `γ > 0`, the active-support capacitance matrix `γ⁻¹ • I_κ + M_κᵀ * M_κ` is symmetric
positive definite. -/
theorem capacitanceMatrix_posDef {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (κ : Finset (Fin m)) :
    (capacitanceMatrix M γ κ).PosDef := by
  rw [capacitanceMatrix_def]
  have h1 : (γ⁻¹ • (1 : Matrix κ κ ℝ)).PosDef :=
    (Matrix.PosDef.one (n := κ) (R := ℝ)).smul (inv_pos.mpr hγ)
  have h2 : ((activeSubmatrix M κ)ᵀ * activeSubmatrix M κ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (activeSubmatrix M κ)
  exact h1.add_posSemidef h2

/-- For `γ > 0`, the active-support capacitance matrix `capacitanceMatrix M γ κ` is invertible. -/
theorem capacitanceMatrix_isUnit {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (κ : Finset (Fin m)) :
    IsUnit (capacitanceMatrix M γ κ) :=
  (capacitanceMatrix_posDef M hγ κ).isUnit

/-- Woodbury inverse identity expressing `(gramMatrix M γ z)⁻¹` for a binary vector `z` and
`γ > 0` in terms of the inverse of the `|κ| × |κ|` capacitance matrix `capacitanceMatrix M γ κ`
on `κ = activeSupport z`. -/
theorem gramMatrix_inv_woodbury {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    (gramMatrix M γ z)⁻¹ =
      (1 : Matrix (Fin n) (Fin n) ℝ) -
        activeSubmatrix M (activeSupport z) *
          (capacitanceMatrix M γ (activeSupport z))⁻¹ *
          (activeSubmatrix M (activeSupport z))ᵀ := by
  set κ := activeSupport z
  set Mκ := activeSubmatrix M κ
  have hP : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  have hQ : (γ • (1 : Matrix κ κ ℝ)).PosDef := (Matrix.PosDef.one (n := κ) (R := ℝ)).smul hγ
  have hQinv : (γ • (1 : Matrix κ κ ℝ))⁻¹ = γ⁻¹ • (1 : Matrix κ κ ℝ) :=
    Matrix.inv_eq_right_inv (by simp [smul_smul, hγ.ne'])
  have hgram : gramMatrix M γ z =
      (1 : Matrix (Fin n) (Fin n) ℝ) + Mκ * (γ • (1 : Matrix κ κ ℝ)) * Mκᴴ := by
    rw [gramMatrix_eq_one_add_smul_submatrix M γ hz]
    simp [Mκ, κ, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul]
  have hW := hP.woodbury_inv_eq_sub' hQ Mκ
  rw [← hgram, hQinv, inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  simpa only [capacitanceMatrix_def, Mκ, κ] using hW

end GramAndWoodbury

/-! ### Primal Ridge Minimizer, Woodbury Evaluation, and Binary Reformulation -/

section PrimalMinimizerAndReformulation

/-- Optimal primal ridge weight vector restricted to the active index subset `κ`:
`(γ⁻¹ • I_κ + M_κᵀ * M_κ)⁻¹ *ᵥ (M_κᵀ *ᵥ y)`. -/
def ridgeOptActive {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (κ : Finset (Fin m)) : EuclideanSpace ℝ κ :=
  (capacitanceMatrix M γ κ)⁻¹.toEuclideanLin ((activeSubmatrix M κ)ᵀ.toEuclideanLin y)

/-- Definitional equation for `ridgeOptActive`. -/
lemma ridgeOptActive_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (κ : Finset (Fin m)) :
    ridgeOptActive M y γ κ =
      (capacitanceMatrix M γ κ)⁻¹.toEuclideanLin ((activeSubmatrix M κ)ᵀ.toEuclideanLin y) := by
  rfl

/-- Primal optimal ridge weight vector in `EuclideanSpace ℝ (Fin m)` obtained by extending
`ridgeOptActive M y γ (activeSupport z)` by zero outside `activeSupport z`. -/
def ridgeOptWeights {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    if hi : i ∈ activeSupport z then ridgeOptActive M y γ (activeSupport z) ⟨i, hi⟩ else 0

/-- Definitional equation for `ridgeOptWeights`. -/
lemma ridgeOptWeights_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    ridgeOptWeights M y γ z =
      WithLp.toLp 2 fun i ↦
        if hi : i ∈ activeSupport z then
          ridgeOptActive M y γ (activeSupport z) ⟨i, hi⟩
        else 0 := by
  rfl

/-- Coordinate evaluation of `ridgeOptWeights`. -/
@[simp]
lemma ridgeOptWeights_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ridgeOptWeights M y γ z i =
      if hi : i ∈ activeSupport z then
        ridgeOptActive M y γ (activeSupport z) ⟨i, hi⟩
      else 0 := by
  rfl

private lemma ridgeOptWeights_eq_zero_of_notMem {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m))
    {i : Fin m} (hi : i ∉ activeSupport z) :
    ridgeOptWeights M y γ z i = 0 := by
  simp [ridgeOptWeights_apply, hi]

private lemma restrictActive_ridgeOptWeights {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    restrictActive (activeSupport z) (ridgeOptWeights M y γ z) =
      ridgeOptActive M y γ (activeSupport z) := by
  ext j
  simp [restrictActive_apply, ridgeOptWeights_apply, j.2]

/-- For a binary selection vector `z`, `ridgeOptWeights M y γ z` satisfies the support constraint
`w_i (1 - z_i) = 0` for every coordinate `i`. -/
theorem ridgeOptWeights_mem_supportConstraintSet {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    ridgeOptWeights M y γ z ∈ supportConstraintSet z := by
  rw [mem_supportConstraintSet_iff]
  intro i
  by_cases hi : i ∈ activeSupport z
  · have hzi : z i = 1 := (isBinaryVec_iff.mp hz i).resolve_left (mem_activeSupport_iff.mp hi)
    simp [hzi]
  · simp [ridgeOptWeights_apply, hi]

/-- Applying `M` to `ridgeOptWeights M y γ z` agrees with applying the active submatrix `M_κ`
to `ridgeOptActive M y γ κ`. -/
theorem toEuclideanLin_ridgeOptWeights {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    M.toEuclideanLin (ridgeOptWeights M y γ z) =
      (activeSubmatrix M (activeSupport z)).toEuclideanLin
        (ridgeOptActive M y γ (activeSupport z)) := by
  rw [toEuclideanLin_eq_activeSubmatrix M (activeSupport z)
      (fun _ hi ↦ ridgeOptWeights_eq_zero_of_notMem M y γ z hi),
    restrictActive_ridgeOptWeights]

/-- For `γ > 0` and a binary vector `z`, applying `(gramMatrix M γ z)⁻¹` to `y` yields the
primal ridge residual `y - M w*(z)`. -/
theorem gramMatrix_inv_mulVec_eq_residual {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    (gramMatrix M γ z)⁻¹.toEuclideanLin y = y - M.toEuclideanLin (ridgeOptWeights M y γ z) := by
  rw [gramMatrix_inv_woodbury M hγ hz, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
    toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_ridgeOptWeights,
    ridgeOptActive_def]

/-- Efficient Woodbury evaluation of `inSampleLoss M y γ z` for `γ > 0` and binary `z` via the
`|κ| × |κ|` active-support ridge weights `ridgeOptWeights M y γ z`. -/
theorem inSampleLoss_woodbury_eval {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    inSampleLoss M y γ z =
      (1 / 2 : ℝ) * (‖y‖ ^ 2 - ⟪y, M.toEuclideanLin (ridgeOptWeights M y γ z)⟫_ℝ) := by
  rw [inSampleLoss_def, gramMatrix_inv_mulVec_eq_residual M y hγ hz, inner_sub_right,
    real_inner_self_eq_norm_sq]

private lemma ridgeOptWeights_first_order {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (z : EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin m)} (hv : ∀ i : Fin m, i ∉ activeSupport z → v i = 0) :
    ⟪M.toEuclideanLin (ridgeOptWeights M y γ z) - y, M.toEuclideanLin v⟫_ℝ +
      γ⁻¹ * ⟪ridgeOptWeights M y γ z, v⟫_ℝ = 0 := by
  set κ := activeSupport z
  set Mκ := activeSubmatrix M κ
  set C := capacitanceMatrix M γ κ
  set wκ := ridgeOptActive M y γ κ
  set vκ := restrictActive κ v
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp (capacitanceMatrix_isUnit M hγ κ)
  have hCw : C.toEuclideanLin wκ = Mκᵀ.toEuclideanLin y := by
    dsimp only [wκ]
    rw [ridgeOptActive_def, ← toEuclideanLin_mul_apply]
    dsimp only [C]
    rw [Matrix.mul_nonsing_inv (capacitanceMatrix M γ κ) hCdet, toEuclideanLin_one_apply]
  have hCexpand : C.toEuclideanLin wκ =
      γ⁻¹ • wκ + Mκᵀ.toEuclideanLin (Mκ.toEuclideanLin wκ) := by
    dsimp only [C]
    rw [capacitanceMatrix_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  have hgrad0 : Mκᵀ.toEuclideanLin (Mκ.toEuclideanLin wκ - y) + γ⁻¹ • wκ = 0 := by
    rw [map_sub]
    have hsum :
        γ⁻¹ • wκ + Mκᵀ.toEuclideanLin (Mκ.toEuclideanLin wκ) - Mκᵀ.toEuclideanLin y = 0 := by
      rw [← hCexpand, hCw, sub_self]
    calc Mκᵀ.toEuclideanLin (Mκ.toEuclideanLin wκ) - Mκᵀ.toEuclideanLin y + γ⁻¹ • wκ
        = γ⁻¹ • wκ + Mκᵀ.toEuclideanLin (Mκ.toEuclideanLin wκ) - Mκᵀ.toEuclideanLin y := by abel
      _ = 0 := hsum
  have hMw : M.toEuclideanLin (ridgeOptWeights M y γ z) = Mκ.toEuclideanLin wκ :=
    toEuclideanLin_ridgeOptWeights M y γ z
  have hMv : M.toEuclideanLin v = Mκ.toEuclideanLin vκ :=
    toEuclideanLin_eq_activeSubmatrix M κ hv
  have hwv : ⟪ridgeOptWeights M y γ z, v⟫_ℝ = ⟪wκ, vκ⟫_ℝ := by
    rw [inner_eq_inner_restrictActive κ
      (fun _ hi ↦ ridgeOptWeights_eq_zero_of_notMem M y γ z hi),
      restrictActive_ridgeOptWeights]
  rw [hMw, hMv, hwv, real_inner_comm (Mκ.toEuclideanLin vκ), inner_toEuclideanLin_left,
    real_inner_comm (Mκᵀ.toEuclideanLin (Mκ.toEuclideanLin wκ - y)), ← real_inner_smul_left,
    ← inner_add_left, hgrad0, inner_zero_left]

/-- Evaluating the primal ridge objective at `ridgeOptWeights M y γ z` recovers
`inSampleLoss M y γ z` for `γ > 0` and binary `z`. -/
theorem ridgeLossObj_ridgeOptWeights {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    ridgeLossObj M y γ (ridgeOptWeights M y γ z) = inSampleLoss M y γ z := by
  set wStar := ridgeOptWeights M y γ z
  have hfo : ⟪M.toEuclideanLin wStar - y, M.toEuclideanLin wStar⟫_ℝ +
      γ⁻¹ * ⟪wStar, wStar⟫_ℝ = 0 :=
    ridgeOptWeights_first_order M y hγ z
      (fun _ hi ↦ ridgeOptWeights_eq_zero_of_notMem M y γ z hi)
  have hfo' : ‖M.toEuclideanLin wStar‖ ^ 2 - ⟪y, M.toEuclideanLin wStar⟫_ℝ +
      γ⁻¹ * ‖wStar‖ ^ 2 = 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hfo
    exact hfo
  rw [ridgeLossObj_def, inSampleLoss_woodbury_eval M y hγ hz, norm_sub_sq_real]
  have hcoef : (1 / (2 * γ) : ℝ) = (1 / 2 : ℝ) * γ⁻¹ := by
    rw [one_div, mul_inv, one_div]
  rw [hcoef]
  linarith [hfo']

/-- Exact completing-the-square identity for the primal ridge objective on `supportConstraintSet z`:
for `γ > 0`, binary `z`, and `w ∈ supportConstraintSet z`, `ridgeLossObj M y γ w` exceeds
`inSampleLoss M y γ z` by `(1/2) ‖M (w - w*(z))‖² + (1/(2γ)) ‖w - w*(z)‖²`. -/
theorem ridgeLossObj_eq_add_quad {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z w : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) (hw : w ∈ supportConstraintSet z) :
    ridgeLossObj M y γ w =
      inSampleLoss M y γ z +
        (1 / 2 : ℝ) * ‖M.toEuclideanLin (w - ridgeOptWeights M y γ z)‖ ^ 2 +
        (1 / (2 * γ)) * ‖w - ridgeOptWeights M y γ z‖ ^ 2 := by
  set wStar := ridgeOptWeights M y γ z
  set δ := w - wStar
  have hδ_supp : ∀ i : Fin m, i ∉ activeSupport z → δ i = 0 := by
    intro i hi
    have hwi : w i = 0 := eq_zero_of_notMem_activeSupport hw hi
    have hwsi : wStar i = 0 := ridgeOptWeights_eq_zero_of_notMem M y γ z hi
    simp [δ, hwi, hwsi]
  have hfo := ridgeOptWeights_first_order M y hγ z hδ_supp
  have hw_eq : w = wStar + δ := by
    simp [δ]
  have hres : y - M.toEuclideanLin w = (y - M.toEuclideanLin wStar) - M.toEuclideanLin δ := by
    rw [hw_eq, map_add]
    abel
  have hcross : -⟪y - M.toEuclideanLin wStar, M.toEuclideanLin δ⟫_ℝ =
      ⟪M.toEuclideanLin wStar - y, M.toEuclideanLin δ⟫_ℝ := by
    have hneg : -(y - M.toEuclideanLin wStar) = M.toEuclideanLin wStar - y := by abel
    rw [← inner_neg_left, hneg]
  have hcoef : (1 / (2 * γ) : ℝ) * 2 = γ⁻¹ := by
    field_simp [hγ.ne']
  have hbase : ridgeLossObj M y γ wStar = inSampleLoss M y γ z :=
    ridgeLossObj_ridgeOptWeights M y hγ hz
  rw [← hbase, ridgeLossObj_def, ridgeLossObj_def, hres, norm_sub_sq_real]
  conv_lhs => rw [hw_eq, norm_add_sq_real]
  have hcross_term :
      (1 / 2 : ℝ) * (-2 * ⟪y - M.toEuclideanLin wStar, M.toEuclideanLin δ⟫_ℝ) +
        (1 / (2 * γ)) * (2 * ⟪wStar, δ⟫_ℝ) = 0 := by
    calc (1 / 2 : ℝ) * (-2 * ⟪y - M.toEuclideanLin wStar, M.toEuclideanLin δ⟫_ℝ) +
            (1 / (2 * γ)) * (2 * ⟪wStar, δ⟫_ℝ)
        = -⟪y - M.toEuclideanLin wStar, M.toEuclideanLin δ⟫_ℝ +
            ((1 / (2 * γ)) * 2) * ⟪wStar, δ⟫_ℝ := by ring
      _ = ⟪M.toEuclideanLin wStar - y, M.toEuclideanLin δ⟫_ℝ + γ⁻¹ * ⟪wStar, δ⟫_ℝ := by
          rw [hcross, hcoef]
      _ = 0 := hfo
  linarith [hcross_term]

/-- Lower bound: for `γ > 0`, binary `z`, and any feasible weight vector
`w ∈ supportConstraintSet z`, `inSampleLoss M y γ z ≤ ridgeLossObj M y γ w`. -/
theorem inSampleLoss_le_ridgeLossObj {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z w : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) (hw : w ∈ supportConstraintSet z) :
    inSampleLoss M y γ z ≤ ridgeLossObj M y γ w := by
  rw [ridgeLossObj_eq_add_quad M y hγ hz hw]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖M.toEuclideanLin (w - ridgeOptWeights M y γ z)‖ ^ 2 := by
    positivity
  have h2 : 0 ≤ (1 / (2 * γ)) * ‖w - ridgeOptWeights M y γ z‖ ^ 2 := by
    positivity
  linarith

/-- Uniqueness of the primal ridge minimizer on `supportConstraintSet z`: for `γ > 0`, binary `z`,
and `w ∈ supportConstraintSet z`, `ridgeLossObj M y γ w = inSampleLoss M y γ z` if and only if
`w = ridgeOptWeights M y γ z`. -/
theorem ridgeOptWeights_unique_min {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z w : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) (hw : w ∈ supportConstraintSet z) :
    ridgeLossObj M y γ w = inSampleLoss M y γ z ↔ w = ridgeOptWeights M y γ z := by
  constructor
  · intro heq
    rw [ridgeLossObj_eq_add_quad M y hγ hz hw] at heq
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖M.toEuclideanLin (w - ridgeOptWeights M y γ z)‖ ^ 2 := by
      positivity
    have h2 : 0 ≤ (1 / (2 * γ)) * ‖w - ridgeOptWeights M y γ z‖ ^ 2 := by
      positivity
    have hterm : (1 / (2 * γ)) * ‖w - ridgeOptWeights M y γ z‖ ^ 2 = 0 := by linarith
    have hc : (1 / (2 * γ) : ℝ) ≠ 0 := by positivity
    have hsq : ‖w - ridgeOptWeights M y γ z‖ ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hc
    have hnorm : ‖w - ridgeOptWeights M y γ z‖ = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    exact ridgeLossObj_ridgeOptWeights M y hγ hz

/-- Binary reformulation of the inner ridge minimization: for `γ > 0` and binary `z`,
`inSampleLoss M y γ z` is the least value of `ridgeLossObj M y γ` over `supportConstraintSet z`. -/
theorem proposition1_binary_reformulation {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    IsLeast (ridgeLossObj M y γ '' supportConstraintSet z) (inSampleLoss M y γ z) := by
  refine ⟨⟨ridgeOptWeights M y γ z, ridgeOptWeights_mem_supportConstraintSet M y γ hz,
    ridgeLossObj_ridgeOptWeights M y hγ hz⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact inSampleLoss_le_ridgeLossObj M y hγ hz hw

/-- Infimum form of the binary reformulation: for `γ > 0` and binary `z`,
`sInf (ridgeLossObj M y γ '' supportConstraintSet z) = inSampleLoss M y γ z`. -/
theorem proposition1_sInf_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) :
    sInf (ridgeLossObj M y γ '' supportConstraintSet z) = inSampleLoss M y γ z :=
  (proposition1_binary_reformulation M y hγ hz).csInf_eq

/-- Equivalence between minimizing `inSampleLoss M y γ` over `mossFeasibleSet π ε k` and
minimizing the mixed-integer primal objective `(w, z) ↦ ridgeLossObj M y γ w` over feasible
pairs `(w, z)` with `z ∈ mossFeasibleSet π ε k` and `w ∈ supportConstraintSet z`. -/
theorem moss_mip_iff_bip {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) {zStar : EuclideanSpace ℝ (Fin m)}
    (hzStar : zStar ∈ mossFeasibleSet π ε k) :
    IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) zStar ↔
      IsMinOn
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ridgeLossObj M y γ p.1)
        {p | p.2 ∈ mossFeasibleSet π ε k ∧ p.1 ∈ supportConstraintSet p.2}
        (ridgeOptWeights M y γ zStar, zStar) := by
  have hzStarBin : isBinaryVec zStar := (mem_sparsityFeasibleSet_iff.mp
    (mem_mossFeasibleSet_iff.mp hzStar).1).1
  have hvalStar : ridgeLossObj M y γ (ridgeOptWeights M y γ zStar) = inSampleLoss M y γ zStar :=
    ridgeLossObj_ridgeOptWeights M y hγ hzStarBin
  constructor
  · intro hmin p hp
    have hpBin : isBinaryVec p.2 := (mem_sparsityFeasibleSet_iff.mp
      (mem_mossFeasibleSet_iff.mp hp.1).1).1
    change ridgeLossObj M y γ (ridgeOptWeights M y γ zStar) ≤ ridgeLossObj M y γ p.1
    rw [hvalStar]
    exact (hmin hp.1).trans (inSampleLoss_le_ridgeLossObj M y hγ hpBin hp.2)
  · intro hmin z hz
    have hzBin : isBinaryVec z := (mem_sparsityFeasibleSet_iff.mp
      (mem_mossFeasibleSet_iff.mp hz).1).1
    have hp : (ridgeOptWeights M y γ z, z) ∈
        {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
          p.2 ∈ mossFeasibleSet π ε k ∧ p.1 ∈ supportConstraintSet p.2} :=
      ⟨hz, ridgeOptWeights_mem_supportConstraintSet M y γ hzBin⟩
    have hle := hmin hp
    change ridgeLossObj M y γ (ridgeOptWeights M y γ zStar) ≤
      ridgeLossObj M y γ (ridgeOptWeights M y γ z) at hle
    rwa [hvalStar, ridgeLossObj_ridgeOptWeights M y hγ hzBin] at hle

/-- Full optimal-pair characterization for the mixed-integer program: `(wStar, zStar)` is an
optimal feasible pair of the mixed-integer problem if and only if `zStar` is an optimal feasible
solution of the binary program and `wStar = ridgeOptWeights M y γ zStar`. -/
theorem moss_mip_pair_iff_bip {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) (wStar zStar : EuclideanSpace ℝ (Fin m)) :
    ((wStar, zStar) ∈ {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
        p.2 ∈ mossFeasibleSet π ε k ∧ p.1 ∈ supportConstraintSet p.2} ∧
      IsMinOn
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ ridgeLossObj M y γ p.1)
        {p | p.2 ∈ mossFeasibleSet π ε k ∧ p.1 ∈ supportConstraintSet p.2}
        (wStar, zStar)) ↔
      (zStar ∈ mossFeasibleSet π ε k ∧
        IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) zStar ∧
        wStar = ridgeOptWeights M y γ zStar) := by
  constructor
  · rintro ⟨⟨hzStar, hwStar⟩, hmin⟩
    have hzStarBin : isBinaryVec zStar := (mem_sparsityFeasibleSet_iff.mp
      (mem_mossFeasibleSet_iff.mp hzStar).1).1
    have hoptFeas : (ridgeOptWeights M y γ zStar, zStar) ∈
        {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) |
          p.2 ∈ mossFeasibleSet π ε k ∧ p.1 ∈ supportConstraintSet p.2} :=
      ⟨hzStar, ridgeOptWeights_mem_supportConstraintSet M y γ hzStarBin⟩
    have hle : ridgeLossObj M y γ wStar ≤ inSampleLoss M y γ zStar := by
      simpa [ridgeLossObj_ridgeOptWeights M y hγ hzStarBin] using hmin hoptFeas
    have hge : inSampleLoss M y γ zStar ≤ ridgeLossObj M y γ wStar :=
      inSampleLoss_le_ridgeLossObj M y hγ hzStarBin hwStar
    have hwEq : wStar = ridgeOptWeights M y γ zStar :=
      (ridgeOptWeights_unique_min M y hγ hzStarBin hwStar).mp (le_antisymm hle hge)
    refine ⟨hzStar, ?_, hwEq⟩
    rw [moss_mip_iff_bip M y hγ π ε k hzStar]
    simpa [hwEq] using hmin
  · rintro ⟨hzStar, hmin, rfl⟩
    have hzStarBin : isBinaryVec zStar := (mem_sparsityFeasibleSet_iff.mp
      (mem_mossFeasibleSet_iff.mp hzStar).1).1
    refine ⟨⟨hzStar, ridgeOptWeights_mem_supportConstraintSet M y γ hzStarBin⟩,
      (moss_mip_iff_bip M y hγ π ε k hzStar).mp hmin⟩

end PrimalMinimizerAndReformulation

/-! ### Counterexample for the Minus-Sign Variant -/

section MinusSignCounterexample

/-- Counterexample showing that replacing `+` with `-` in the capacitance matrix
`(γ⁻¹ • I - Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ y)` fails both invertibility and optimality: for `n = m = 1`,
`M = [[1]]`, `y = [1]`, and `z = [1]`, the minus-sign matrix is zero (hence singular) at `γ = 1`,
and at `γ = 1 / 2` it produces `wLit = [1]` with ridge loss `1`, strictly exceeding the true
minimum `1 / 3` achieved at `ridgeOptWeights M y (1 / 2) z = [1 / 3]`. -/
theorem appendixA1_minus_sign_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let C₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Mᵀ * M
    let C₂ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Mᵀ * M
    let wLit : EuclideanSpace ℝ (Fin 1) := C₂⁻¹.toEuclideanLin (Mᵀ.toEuclideanLin y)
    let wStar : EuclideanSpace ℝ (Fin 1) := ridgeOptWeights M y (1 / 2) z
    isBinaryVec z ∧
      C₁ = 0 ∧ ¬ IsUnit C₁ ∧
      wLit ∈ supportConstraintSet z ∧
      wLit 0 = 1 ∧
      wStar 0 = 1 / 3 ∧
      ridgeLossObj M y (1 / 2) wLit = 1 ∧
      inSampleLoss M y (1 / 2) z = 1 / 3 ∧
      ridgeLossObj M y (1 / 2) wStar = 1 / 3 ∧
      inSampleLoss M y (1 / 2) z < ridgeLossObj M y (1 / 2) wLit := by
  set M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  set z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  set C₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Mᵀ * M
  set C₂ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Mᵀ * M
  set wLit : EuclideanSpace ℝ (Fin 1) := C₂⁻¹.toEuclideanLin (Mᵀ.toEuclideanLin y)
  set wStar : EuclideanSpace ℝ (Fin 1) := ridgeOptWeights M y (1 / 2) z
  have hzBin : isBinaryVec z := by
    rw [isBinaryVec_iff]
    intro i
    fin_cases i
    right
    rfl
  have hC₁ : C₁ = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [C₁, M, Matrix.mul_apply]
  have hC₁_notUnit : ¬ IsUnit C₁ := by
    rw [hC₁]
    intro hU
    have hdet : IsUnit (0 : Matrix (Fin 1) (Fin 1) ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hU
    simp at hdet
  have hC₂ : C₂ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [C₂, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one, smul_eq_mul]
    norm_num
  have hwLit_eq : wLit = y := by
    ext i
    fin_cases i
    rw [show wLit = C₂⁻¹.toEuclideanLin (Mᵀ.toEuclideanLin y) from rfl, hC₂, inv_one,
      toEuclideanLin_one_apply, toEuclideanLin_apply_coord]
    simp [M, y]
  have hwLit_mem : wLit ∈ supportConstraintSet z := by
    rw [mem_supportConstraintSet_iff]
    intro i
    fin_cases i
    simp [z]
  have hwLit0 : wLit 0 = 1 := by
    rw [hwLit_eq]
  have hgram : gramMatrix M (1 / 2) z = (3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [gramMatrix_apply, Matrix.smul_apply, Matrix.one_apply_eq, Fin.sum_univ_one,
      smul_eq_mul, M, z, Matrix.of_apply]
    change (1 : ℝ) + (1 / 2 : ℝ) * ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ))) = (3 / 2 : ℝ) * 1
    norm_num
  have hgramInv : (gramMatrix M (1 / 2) z)⁻¹ =
      (2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_one,
      smul_eq_mul, ↓reduceIte]
    norm_num
  have hloss : inSampleLoss M y (1 / 2) z = 1 / 3 := by
    rw [inSampleLoss_def, hgramInv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]
    have hy : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [y]
    rw [hy]
    norm_num
  have hlossStar : ridgeLossObj M y (1 / 2) wStar = 1 / 3 := by
    rw [ridgeLossObj_ridgeOptWeights M y (by norm_num) hzBin, hloss]
  have hresStar : (gramMatrix M (1 / 2) z)⁻¹.toEuclideanLin y = y - M.toEuclideanLin wStar :=
    gramMatrix_inv_mulVec_eq_residual M y (by norm_num) hzBin
  have hwStar0 : wStar 0 = 1 / 3 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hresStar
    rw [hgramInv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply] at h0
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, toEuclideanLin_apply_coord,
      Fin.sum_univ_one, M, Matrix.of_apply] at h0
    have hy0 : y 0 = 1 := rfl
    rw [hy0] at h0
    linarith
  have hlossLit : ridgeLossObj M y (1 / 2) wLit = 1 := by
    rw [ridgeLossObj_def, hwLit_eq]
    have hMy : M.toEuclideanLin y = y := by
      ext i
      fin_cases i
      rw [toEuclideanLin_apply_coord]
      simp [M, y]
    have hy : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [y]
    rw [hMy, sub_self, norm_zero, hy]
    norm_num
  refine ⟨hzBin, hC₁, hC₁_notUnit, hwLit_mem, hwLit0, hwStar0, hlossLit, hloss, hlossStar, ?_⟩
  rw [hloss, hlossLit]
  norm_num

end MinusSignCounterexample

end

end Papers.arxiv_2506_08030
