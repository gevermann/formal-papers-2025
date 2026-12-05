module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indira Chatterji, Ariadna Fossas Tenas,
   Elise Raphael, "Under the hood of a carbon footprint calculator", arXiv:2501.06251,
   https://arxiv.org/abs/2501.06251. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Basic Input-Output Footprint Model

This module formalizes the closed-economy Leontief input-output model and consumer carbon
footprint attribution studied by Indira Chatterji, Ariadna Fossas Tenas, and Elise Raphael in
*Under the hood of a carbon footprint calculator* (`arXiv:2501.06251`), proved using
standard Lean axioms.

Given an $n$-sector closed economy with inter-sector transaction matrix
$C = (c_{ij}) \in M_n(\mathbb{R})$, final consumer demand vector $D = (d_1, \dots, d_n)$, added
value vector $V = (v_1, \dots, v_n)$, total sector output/input vector $T = (t_1, \dots, t_n)$,
and direct sector emission vector $E = (e_1, \dots, e_n)$, we formalize:

* **Technical coefficient matrix**: $A = (a_{ij})$ with $a_{ij} = c_{ij} / t_j$, its matrix
  factorization $A = C D_T^{-1}$ where $D_T = \mathrm{diag}(t_1, \dots, t_n)$, and the closed
  balance identity $D = (I - A) T$.
* **Direct footprints and intensities**: total economy-wide footprint $|E| = \sum_i e_i$,
  closed-economy aggregate demand-value equality $\sum_i d_i = \sum_i v_i$, direct emission
  intensity $F = (e_i / t_i) = E D_T^{-1}$, and direct consumer footprint
  $\langle D, F \rangle = \sum_i d_i f_i$ together with its $1 \times n$ by $n \times 1$ matrix
  product representation.
* **Total intensity and Neumann series**: the Leontief total intensity vector
  $X = F (I - A)^{-1}$, its fixed-point balance $X = F + X A$, and its convergent Neumann series
  expansion $X = \sum_{k=0}^\infty F A^k$ under strict row-sum contraction, strict column-sum
  contraction, strictly positive added value, and strictly positive final demand, together with
  coordinatewise nonnegativity and comparison $F \le X$.
* **Consumer footprint consistency**: full attribution of economy-wide emissions to final consumer
  demand, $\langle X, D \rangle = |E|$, both under explicit invertibility of $I - A$ and
  unconditionally for productive closed economies with positive final demand or positive added
  value, illustrated on a concrete two-sector economy.

## Main declarations

* `Papers.arxiv_2501_06251.technicalMatrix`: technical coefficient matrix
  $A_{ij} = C_{ij} / T_j$.
* `Papers.arxiv_2501_06251.technicalMatrix_eq_mul_diagonal_inv`: matrix identity
  $A = C D_T^{-1}$ for nonzero sector totals.
* `Papers.arxiv_2501_06251.demand_eq_one_sub_technicalMatrix_mulVec`: closed-economy balance
  $D = (I - A) T$.
* `Papers.arxiv_2501_06251.totalFootprint`: aggregate emission $|E| = \sum_i E_i$.
* `Papers.arxiv_2501_06251.directIntensity`: direct emission intensity $F_i = E_i / T_i$.
* `Papers.arxiv_2501_06251.directConsumerFootprint`: direct consumer footprint
  $\langle D, F \rangle$.
* `Papers.arxiv_2501_06251.totalIntensity`: total consumer intensity $X = F (I - A)^{-1}$.
* `Papers.arxiv_2501_06251.totalIntensity_eq_tsum_of_row_sum_lt_one`,
  `Papers.arxiv_2501_06251.totalIntensity_eq_tsum_of_col_sum_lt_one`,
  `Papers.arxiv_2501_06251.totalIntensity_technicalMatrix_eq_tsum_of_pos_addedValue`,
  `Papers.arxiv_2501_06251.totalIntensity_technicalMatrix_eq_tsum_of_pos_demand`: Neumann series
  identities $X = \sum_{k=0}^\infty F A^k$.
* `Papers.arxiv_2501_06251.dotProduct_totalIntensity_demand`: consumer footprint consistency
  $\langle X, D \rangle = |E|$.
* `Papers.arxiv_2501_06251.dotProduct_totalIntensity_demand_of_pos_demand`,
  `Papers.arxiv_2501_06251.dotProduct_totalIntensity_demand_of_pos_addedValue`: unconditional
  consumer footprint attribution in productive closed economies.

## Source correspondence

Corresponds to subsections *Basic Input-Output* and *Footprints* (lines 41--108) of
`SympaCO2.tex` (`arXiv:2501.06251`), including Definition 1, Definition 2, and Proposition 1.
-/

public section

namespace Papers.arxiv_2501_06251

/-! ### Diagonal inverse helpers and technical coefficient matrix -/

/-- When every entry of `T : Fin n → ℝ` is nonzero, the inverse of `Matrix.diagonal T` is the
diagonal matrix of entrywise reciprocals `(T i)⁻¹`. -/
theorem inv_diagonal_eq {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    (Matrix.diagonal T)⁻¹ = Matrix.diagonal fun i ↦ (T i)⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (hT i)]
  · simp [hij]

/-- When every entry of `T : Fin n → ℝ` is nonzero, `Matrix.diagonal T` is a unit in the matrix
ring `Matrix (Fin n) (Fin n) ℝ`. -/
lemma isUnit_diagonal_of_ne_zero {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    IsUnit (Matrix.diagonal T) := by
  refine IsUnit.of_mul_eq_one (Matrix.diagonal fun i ↦ (T i)⁻¹) ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hT i)]
  · simp [hij]

/-- The technical coefficient matrix $A = (a_{ij})$ associated to an inter-sector transaction
matrix `C` and total sector output vector `T`, with entries $a_{ij} = c_{ij} / t_j$. -/
noncomputable def technicalMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ C i j / T j

/-- Definitional unfolding of `technicalMatrix`. -/
lemma technicalMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) :
    technicalMatrix C T = Matrix.of fun i j ↦ C i j / T j := by
  rfl

/-- Entrywise formula $(A)_{ij} = C_{ij} / T_j$ for `technicalMatrix`. -/
@[simp, grind =]
lemma technicalMatrix_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ)
    (i j : Fin n) :
    technicalMatrix C T i j = C i j / T j := by
  rfl

/-- When all sector totals `T i` are nonzero, the technical coefficient matrix factors as
$A = C D_T^{-1}$, where $D_T$ is the diagonal matrix with diagonal `T`. -/
theorem technicalMatrix_eq_mul_diagonal_inv {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    technicalMatrix C T = C * (Matrix.diagonal T)⁻¹ := by
  rw [inv_diagonal_eq T hT]
  ext i j
  simp [div_eq_mul_inv]

/-- Right-multiplying the technical coefficient matrix by the diagonal matrix of nonzero sector
totals recovers the transaction matrix: $A D_T = C$. -/
theorem technicalMatrix_mul_diagonal {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    technicalMatrix C T * Matrix.diagonal T = C := by
  ext i j
  simp [div_mul_cancel₀ _ (hT j)]

/-- Acting with the technical coefficient matrix on the column vector `T` of nonzero sector totals
equals the row-sum vector $C \mathbf{1}$ of inter-sector sales. -/
theorem technicalMatrix_mulVec_total {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    (technicalMatrix C T).mulVec T = C.mulVec 1 := by
  ext i
  simp [Matrix.mulVec, dotProduct, div_mul_cancel₀ _ (hT _)]

/-- Nonnegative transactions and nonnegative sector totals yield nonnegative technical
coefficients. -/
lemma technicalMatrix_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hT : ∀ j, 0 ≤ T j) (i j : Fin n) :
    0 ≤ technicalMatrix C T i j :=
  div_nonneg (hC i j) (hT j)

/-- Strictly positive transactions and strictly positive sector totals yield strictly positive
technical coefficients. -/
lemma technicalMatrix_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {T : Fin n → ℝ}
    (hC : ∀ i j, 0 < C i j) (hT : ∀ j, 0 < T j) (i j : Fin n) :
    0 < technicalMatrix C T i j :=
  div_pos (hC i j) (hT j)

/-! ### Closed-economy output-demand balance -/

/-- In a closed economy satisfying $T_i = \sum_j C_{ij} + D_i$, the demand vector equals
$T - C \mathbf{1}$. -/
theorem demand_eq_sub_mulVec_one {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D T : Fin n → ℝ)
    (hDT : ∀ i, T i = ∑ j, C i j + D i) :
    D = T - C.mulVec 1 := by
  ext i
  simp [Matrix.mulVec, dotProduct, hDT i]

/-- In a closed economy with $T_i = \sum_j C_{ij} + D_i$ and nonzero sector totals $T_i \ne 0$,
the final demand vector satisfies the Leontief balance equation $D = (I - A) T$. -/
theorem demand_eq_one_sub_technicalMatrix_mulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D T : Fin n → ℝ)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hT : ∀ i, T i ≠ 0) :
    D = (1 - technicalMatrix C T).mulVec T := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, technicalMatrix_mulVec_total C T hT,
    demand_eq_sub_mulVec_one C D T hDT]

/-! ### Footprints, direct intensity, and row-column inner product -/

/-- Total economy-wide footprint $|E| = \sum_{i=1}^n E_i$ of a sector emission vector `E`. -/
def totalFootprint {n : ℕ} (E : Fin n → ℝ) : ℝ :=
  ∑ i, E i

/-- Definitional unfolding of `totalFootprint`. -/
lemma totalFootprint_def {n : ℕ} (E : Fin n → ℝ) :
    totalFootprint E = ∑ i, E i := by
  rfl

/-- The total footprint of the zero emission vector is zero. -/
@[simp, grind =]
lemma totalFootprint_zero {n : ℕ} :
    totalFootprint (0 : Fin n → ℝ) = 0 := by
  simp [totalFootprint]

/-- Total footprint is additive in the sector emission vector. -/
lemma totalFootprint_add {n : ℕ} (E₁ E₂ : Fin n → ℝ) :
    totalFootprint (E₁ + E₂) = totalFootprint E₁ + totalFootprint E₂ := by
  simp [totalFootprint, Finset.sum_add_distrib]

/-- Total footprint is homogeneous with respect to scalar multiplication. -/
lemma totalFootprint_smul {n : ℕ} (c : ℝ) (E : Fin n → ℝ) :
    totalFootprint (c • E) = c * totalFootprint E := by
  simp [totalFootprint, Finset.mul_sum]

/-- Nonnegative sector emissions have nonnegative total footprint. -/
lemma totalFootprint_nonneg {n : ℕ} {E : Fin n → ℝ} (hE : ∀ i, 0 ≤ E i) :
    0 ≤ totalFootprint E :=
  Finset.sum_nonneg fun i _ ↦ hE i

/-- Strictly positive sector emissions in a nonempty economy ($n > 0$) yield a strictly positive
total footprint. -/
lemma totalFootprint_pos {n : ℕ} (hn : 0 < n) {E : Fin n → ℝ} (hE : ∀ i, 0 < E i) :
    0 < totalFootprint E := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Finset.sum_pos (fun i _ ↦ hE i) Finset.univ_nonempty

/-- Closed-economy national accounting identity: when total output equals row transactions plus
demand ($T_i = \sum_j C_{ij} + D_i$) and total input equals added value plus column transactions
($T_i = V_i + \sum_j C_{ji}$), aggregate final demand equals aggregate added value. -/
theorem totalFootprint_demand_eq_totalFootprint_addedValue {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D V T : Fin n → ℝ)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hVT : ∀ i, T i = V i + ∑ j, C j i) :
    totalFootprint D = totalFootprint V := by
  have h1 : ∑ i, T i = ∑ i, ∑ j, C i j + totalFootprint D := by
    simp [totalFootprint, hDT, Finset.sum_add_distrib]
  have h2 : ∑ i, T i = totalFootprint V + ∑ i, ∑ j, C j i := by
    simp [totalFootprint, hVT, Finset.sum_add_distrib]
  have hcomm : ∑ i, ∑ j, C i j = ∑ i, ∑ j, C j i := Finset.sum_comm
  linarith

/-- Direct emission intensity vector $F = (f_1, \dots, f_n)$ with entries $f_i = e_i / t_i$,
measuring direct sector footprint per unit of sector monetary output. -/
noncomputable def directIntensity {n : ℕ} (E T : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ E i / T i

/-- Definitional unfolding of `directIntensity`. -/
lemma directIntensity_def {n : ℕ} (E T : Fin n → ℝ) :
    directIntensity E T = fun i ↦ E i / T i := by
  rfl

/-- Coordinatewise formula $F_i = E_i / T_i$ for `directIntensity`. -/
@[simp, grind =]
lemma directIntensity_apply {n : ℕ} (E T : Fin n → ℝ) (i : Fin n) :
    directIntensity E T i = E i / T i := by
  rfl

/-- Nonnegative direct emissions and nonnegative sector totals yield nonnegative direct
intensities. -/
lemma directIntensity_nonneg {n : ℕ} {E T : Fin n → ℝ}
    (hE : ∀ i, 0 ≤ E i) (hT : ∀ i, 0 ≤ T i) (i : Fin n) :
    0 ≤ directIntensity E T i :=
  div_nonneg (hE i) (hT i)

/-- Strictly positive direct emissions and strictly positive sector totals yield strictly positive
direct intensities. -/
lemma directIntensity_pos {n : ℕ} {E T : Fin n → ℝ}
    (hE : ∀ i, 0 < E i) (hT : ∀ i, 0 < T i) (i : Fin n) :
    0 < directIntensity E T i :=
  div_pos (hE i) (hT i)

/-- When all sector totals `T i` are nonzero, the direct intensity row vector satisfies
$F = E D_T^{-1}$. -/
theorem directIntensity_eq_vecMul_diagonal_inv {n : ℕ}
    (E T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    directIntensity E T = Matrix.vecMul E (Matrix.diagonal T)⁻¹ := by
  rw [inv_diagonal_eq T hT]
  ext i
  simp [Matrix.vecMul_diagonal, div_eq_mul_inv]

/-- Contracting the direct intensity vector $F = (E_i / T_i)$ with nonzero sector totals `T`
recovers the total footprint $|E| = \sum_i E_i$. -/
theorem dotProduct_directIntensity_total {n : ℕ}
    (E T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    dotProduct (directIntensity E T) T = totalFootprint E := by
  simp [dotProduct, totalFootprint, div_mul_cancel₀ _ (hT _)]

/-- Direct footprint $\langle D, F \rangle = \sum_{i=1}^n D_i F_i$ directly attributed to consumer
purchases `D` at direct intensity `F`, prior to accounting for inter-sector supply chains. -/
def directConsumerFootprint {n : ℕ} (D F : Fin n → ℝ) : ℝ :=
  dotProduct D F

/-- Definitional unfolding of `directConsumerFootprint`. -/
lemma directConsumerFootprint_def {n : ℕ} (D F : Fin n → ℝ) :
    directConsumerFootprint D F = dotProduct D F := by
  rfl

/-- Explicit sum formula $\langle D, F \rangle = \sum_i D_i F_i$ for `directConsumerFootprint`. -/
@[simp, grind =]
lemma directConsumerFootprint_apply {n : ℕ} (D F : Fin n → ℝ) :
    directConsumerFootprint D F = ∑ i, D i * F i := by
  rfl

/-- The scalar product $\langle X, Y \rangle = \sum_{i=1}^n X_i Y_i$ coincides with the unique
entry of the matrix product $X Y$ of the $1 \times n$ row matrix `Matrix.replicateRow (Fin 1) X`
and the $n \times 1$ column matrix `Matrix.replicateCol (Fin 1) Y`. -/
theorem directConsumerFootprint_eq_row_mul_col {n : ℕ} (X Y : Fin n → ℝ) :
    directConsumerFootprint X Y =
      (Matrix.replicateRow (Fin 1) X * Matrix.replicateCol (Fin 1) Y) 0 0 := by
  rfl

/-! ### Total intensity vector and Neumann series -/

/-- The Leontief total intensity vector $X = F (I - A)^{-1}$, giving the total direct and indirect
footprint per monetary unit of final consumer demand in each sector. -/
noncomputable def totalIntensity {n : ℕ}
    (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  Matrix.vecMul F (1 - A)⁻¹

/-- Definitional unfolding of `totalIntensity`. -/
lemma totalIntensity_def {n : ℕ} (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    totalIntensity F A = Matrix.vecMul F (1 - A)⁻¹ := by
  rfl

/-- Coordinatewise formula $X_i = \sum_j F_j ((I - A)^{-1})_{ji}$ for `totalIntensity`. -/
@[simp, grind =]
lemma totalIntensity_apply {n : ℕ} (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    totalIntensity F A i = ∑ j, F j * (1 - A)⁻¹ j i := by
  rfl

/-- When $I - A$ is invertible, the total intensity vector $X = F (I - A)^{-1}$ satisfies
$X - X A = F$. -/
theorem totalIntensity_sub_vecMul {n : ℕ}
    (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit (1 - A)) :
    totalIntensity F A - Matrix.vecMul (totalIntensity F A) A = F := by
  have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det (1 - A)).mp hA
  calc
    totalIntensity F A - Matrix.vecMul (totalIntensity F A) A
      = Matrix.vecMul (totalIntensity F A) (1 - A) := by
          rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    _ = Matrix.vecMul F ((1 - A)⁻¹ * (1 - A)) := by
          rw [totalIntensity_def, Matrix.vecMul_vecMul]
    _ = F := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]

/-- Fixed-point equilibrium equation $X = F + X A$ for the total intensity vector when $I - A$ is
invertible: total sector intensity equals direct intensity plus indirect supply-chain intensity. -/
theorem totalIntensity_eq_add_vecMul {n : ℕ}
    (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit (1 - A)) :
    totalIntensity F A = F + Matrix.vecMul (totalIntensity F A) A :=
  eq_add_of_sub_eq (totalIntensity_sub_vecMul F A hA)

/-- Private helper lifting entrywise Neumann convergence $(A^k)_{ji} \to ((I - A)^{-1})_{ji}$ to
vector convergence $\sum_{k=0}^\infty F A^k = F (I - A)^{-1}$ in `Fin n → ℝ`. -/
private lemma hasSum_vecMul_pow_of_entry_hasSum {n : ℕ}
    (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ j i, HasSum (fun k : ℕ ↦ (A ^ k) j i) ((1 - A)⁻¹ j i)) :
    HasSum (fun k : ℕ ↦ Matrix.vecMul F (A ^ k)) (totalIntensity F A) := by
  refine Pi.hasSum.mpr fun i ↦ ?_
  simpa only [Matrix.vecMul_apply_eq_sum, totalIntensity_apply] using
    hasSum_sum fun j _ ↦ (h j i).mul_left (F j)

open scoped Matrix.Norms.Operator in
/-- Private helper proving invertibility of $I - A$ and entrywise convergence of the Neumann
series $\sum_{k=0}^\infty A^k = (I - A)^{-1}$ when all row $L^1$-norms of `A` are strictly `< 1`. -/
private lemma isUnit_and_hasSum_pow_apply_of_row_sum_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, ∑ j, |A i j| < 1) :
    IsUnit (1 - A) ∧ ∀ j i, HasSum (fun k : ℕ ↦ (A ^ k) j i) ((1 - A)⁻¹ j i) := by
  have hnorm : ‖A‖ < 1 := by
    rw [Matrix.linfty_opNorm_def, NNReal.coe_lt_one, Finset.sup_lt_iff zero_lt_one]
    intro i _
    rw [← NNReal.coe_lt_one]
    simpa [NNReal.coe_sum, Real.norm_eq_abs] using hA i
  refine ⟨isUnit_one_sub_of_norm_lt_one hnorm, fun j i ↦ ?_⟩
  have hgeom : HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact hasSum_geom_series_inverse A hnorm
  let ev : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
    { toFun := fun M ↦ M j i
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous ev :=
    AddMonoidHomClass.continuous_of_bound ev 1 fun M ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm M j i
  exact hgeom.map ev hcont

/-! #### Row-sum contraction Neumann series -/

/-- If every row of `A` has absolute entry sum strictly less than `1`, then `1 - A` is a unit in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_one_sub_of_row_sum_lt_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, ∑ j, |A i j| < 1) :
    IsUnit (1 - A) :=
  (isUnit_and_hasSum_pow_apply_of_row_sum_lt_one hA).1

/-- If every row of `A` has absolute entry sum strictly less than `1`, the Neumann series
$\sum_{k=0}^\infty F A^k$ converges to `totalIntensity F A` ($= F (I - A)^{-1}$). -/
theorem hasSum_vecMul_pow_of_row_sum_lt_one {n : ℕ} (F : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, ∑ j, |A i j| < 1) :
    HasSum (fun k : ℕ ↦ Matrix.vecMul F (A ^ k)) (totalIntensity F A) :=
  hasSum_vecMul_pow_of_entry_hasSum F A (isUnit_and_hasSum_pow_apply_of_row_sum_lt_one hA).2

/-- If every row of `A` has absolute entry sum strictly less than `1`, the sequence
`k ↦ Matrix.vecMul F (A ^ k)` is summable. -/
theorem summable_vecMul_pow_of_row_sum_lt_one {n : ℕ} (F : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, ∑ j, |A i j| < 1) :
    Summable (fun k : ℕ ↦ Matrix.vecMul F (A ^ k)) :=
  (hasSum_vecMul_pow_of_row_sum_lt_one F hA).summable

/-- Neumann series expansion $X = \sum_{k=0}^\infty F A^k$ for `totalIntensity F A` when every row
of `A` has absolute entry sum strictly less than `1`. -/
theorem totalIntensity_eq_tsum_of_row_sum_lt_one {n : ℕ} (F : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, ∑ j, |A i j| < 1) :
    totalIntensity F A = ∑' k : ℕ, Matrix.vecMul F (A ^ k) :=
  (hasSum_vecMul_pow_of_row_sum_lt_one F hA).tsum_eq.symm

/-! #### Column-sum contraction Neumann series -/

/-- Private helper transferring entrywise Neumann convergence from `A.transpose` when all column
$L^1$-norms of `A` are strictly `< 1`. -/
private lemma isUnit_and_hasSum_pow_apply_of_col_sum_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ j, ∑ i, |A i j| < 1) :
    IsUnit (1 - A) ∧ ∀ j i, HasSum (fun k : ℕ ↦ (A ^ k) j i) ((1 - A)⁻¹ j i) := by
  have hAT : ∀ j, ∑ i, |A.transpose j i| < 1 := fun j ↦ hA j
  obtain ⟨hu, hsum⟩ := isUnit_and_hasSum_pow_apply_of_row_sum_lt_one hAT
  refine ⟨?_, fun j i ↦ ?_⟩
  · rw [← Matrix.isUnit_transpose]
    simpa using hu
  · have hij := hsum i j
    have hpow : ∀ k : ℕ, (A.transpose ^ k) i j = (A ^ k) j i := fun k ↦ by
      rw [← Matrix.transpose_pow, Matrix.transpose_apply]
    have hinv : (1 - A.transpose)⁻¹ i j = (1 - A)⁻¹ j i := by
      have hsub : 1 - A.transpose = (1 - A).transpose := by simp
      rw [hsub, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
    simpa only [hpow, hinv] using hij

/-- If every column of `A` has absolute entry sum strictly less than `1`, then `1 - A` is a unit in
`Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_one_sub_of_col_sum_lt_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ j, ∑ i, |A i j| < 1) :
    IsUnit (1 - A) :=
  (isUnit_and_hasSum_pow_apply_of_col_sum_lt_one hA).1

/-- If every column of `A` has absolute entry sum strictly less than `1`, the Neumann series
$\sum_{k=0}^\infty F A^k$ converges to `totalIntensity F A` ($= F (I - A)^{-1}$). -/
theorem hasSum_vecMul_pow_of_col_sum_lt_one {n : ℕ} (F : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ j, ∑ i, |A i j| < 1) :
    HasSum (fun k : ℕ ↦ Matrix.vecMul F (A ^ k)) (totalIntensity F A) :=
  hasSum_vecMul_pow_of_entry_hasSum F A (isUnit_and_hasSum_pow_apply_of_col_sum_lt_one hA).2

/-- If every column of `A` has absolute entry sum strictly less than `1`, the sequence
`k ↦ Matrix.vecMul F (A ^ k)` is summable. -/
theorem summable_vecMul_pow_of_col_sum_lt_one {n : ℕ} (F : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ j, ∑ i, |A i j| < 1) :
    Summable (fun k : ℕ ↦ Matrix.vecMul F (A ^ k)) :=
  (hasSum_vecMul_pow_of_col_sum_lt_one F hA).summable

/-- Neumann series expansion $X = \sum_{k=0}^\infty F A^k$ for `totalIntensity F A` when every
column of `A` has absolute entry sum strictly less than `1`. -/
theorem totalIntensity_eq_tsum_of_col_sum_lt_one {n : ℕ} (F : Fin n → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ j, ∑ i, |A i j| < 1) :
    totalIntensity F A = ∑' k : ℕ, Matrix.vecMul F (A ^ k) :=
  (hasSum_vecMul_pow_of_col_sum_lt_one F hA).tsum_eq.symm

/-! #### Productive closed economies: positive added value and positive demand -/

/-- In a closed economy with nonnegative transactions `C` and strictly positive sector added values
`V i > 0` satisfying $T_i = V_i + \sum_j C_{ji}$, every sector total `T i` is strictly positive. -/
theorem total_pos_of_pos_addedValue {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {V T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) (i : Fin n) :
    0 < T i := by
  rw [hVT i]
  exact add_pos_of_pos_of_nonneg (hV i) (Finset.sum_nonneg fun j _ ↦ hC j i)

/-- In a closed economy with nonnegative transactions `C` and strictly positive sector added values
`V i > 0` satisfying $T_i = V_i + \sum_j C_{ji}$, every column sum of `technicalMatrix C T` is
strictly less than `1`. -/
theorem col_sum_technicalMatrix_lt_one_of_pos_addedValue {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {V T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) (j : Fin n) :
    ∑ i, |technicalMatrix C T i j| < 1 := by
  have hTj : 0 < T j := total_pos_of_pos_addedValue hC hVT hV j
  have habs : ∀ i, |technicalMatrix C T i j| = C i j / T j := fun i ↦
    abs_of_nonneg (div_nonneg (hC i j) hTj.le)
  simp_rw [habs, ← Finset.sum_div]
  rw [div_lt_one hTj, hVT j]
  linarith [hV j]

/-- In a closed economy with nonnegative transactions `C` and strictly positive added values
`V i > 0`, the Leontief matrix `1 - technicalMatrix C T` is automatically invertible. -/
theorem isUnit_one_sub_technicalMatrix_of_pos_addedValue {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {V T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) :
    IsUnit (1 - technicalMatrix C T) :=
  isUnit_one_sub_of_col_sum_lt_one (col_sum_technicalMatrix_lt_one_of_pos_addedValue hC hVT hV)

/-- In a closed economy with nonnegative transactions `C` and strictly positive added values
`V i > 0`, the Neumann series $\sum_{k=0}^\infty F A^k$ converges to
`totalIntensity F (technicalMatrix C T)`. -/
theorem hasSum_vecMul_technicalMatrix_pow_of_pos_addedValue {n : ℕ}
    (F : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ} {V T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) :
    HasSum (fun k : ℕ ↦ Matrix.vecMul F (technicalMatrix C T ^ k))
      (totalIntensity F (technicalMatrix C T)) :=
  hasSum_vecMul_pow_of_col_sum_lt_one F
    (col_sum_technicalMatrix_lt_one_of_pos_addedValue hC hVT hV)

/-- In a closed economy with nonnegative transactions `C` and strictly positive added values
`V i > 0`, the Neumann series terms `k ↦ Matrix.vecMul F (technicalMatrix C T ^ k)` are summable. -/
theorem summable_vecMul_technicalMatrix_pow_of_pos_addedValue {n : ℕ}
    (F : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ} {V T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) :
    Summable (fun k : ℕ ↦ Matrix.vecMul F (technicalMatrix C T ^ k)) :=
  (hasSum_vecMul_technicalMatrix_pow_of_pos_addedValue F hC hVT hV).summable

/-- Neumann series formula $X = \sum_{k=0}^\infty F A^k$ for `technicalMatrix C T` in a closed
economy with nonnegative transactions `C` and strictly positive added values `V i > 0`. -/
theorem totalIntensity_technicalMatrix_eq_tsum_of_pos_addedValue {n : ℕ}
    (F : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ} {V T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) :
    totalIntensity F (technicalMatrix C T) =
      ∑' k : ℕ, Matrix.vecMul F (technicalMatrix C T ^ k) :=
  (hasSum_vecMul_technicalMatrix_pow_of_pos_addedValue F hC hVT hV).tsum_eq.symm

/-- In a closed economy with nonnegative transactions `C` and strictly positive final consumer
demand `D i > 0` satisfying $T_i = \sum_j C_{ij} + D_i$, every sector total `T i` is strictly
positive. -/
theorem total_pos_of_pos_demand {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {D T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) (i : Fin n) :
    0 < T i := by
  rw [hDT i]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ hC i j) (hD i)

/-- Private helper deducing invertibility of `1 - technicalMatrix C T` and entrywise Neumann
convergence under strictly positive final demand by diagonal similarity $A = D_T B D_T^{-1}$ to the
row-substochastic allocation matrix $B_{ij} = C_{ij} / T_i$. -/
private lemma isUnit_and_hasSum_technicalMatrix_pow_apply_of_pos_demand {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {D T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) :
    IsUnit (1 - technicalMatrix C T) ∧
      ∀ j i, HasSum (fun k : ℕ ↦ (technicalMatrix C T ^ k) j i)
        ((1 - technicalMatrix C T)⁻¹ j i) := by
  have hTpos : ∀ i, 0 < T i := total_pos_of_pos_demand hC hDT hD
  have hTne : ∀ i, T i ≠ 0 := fun i ↦ (hTpos i).ne'
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ C i j / T i
  have hBrow : ∀ i, ∑ j, |B i j| < 1 := by
    intro i
    have habs : ∀ j, |B i j| = C i j / T i := fun j ↦
      abs_of_nonneg (div_nonneg (hC i j) (hTpos i).le)
    simp_rw [habs, ← Finset.sum_div]
    rw [div_lt_one (hTpos i), hDT i]
    linarith [hD i]
  obtain ⟨huB, hsumB⟩ := isUnit_and_hasSum_pow_apply_of_row_sum_lt_one hBrow
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal T
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (T i)⁻¹
  have hPQ : P * Q = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [P, Q, mul_inv_cancel₀ (hTne i)]
    · simp [P, Q, hij]
  have hQP : Q * P = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [P, Q, inv_mul_cancel₀ (hTne i)]
    · simp [P, Q, hij]
  have hAB : technicalMatrix C T = P * B * Q := by
    ext i j
    simp only [technicalMatrix_apply, P, Q, B, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.of_apply]
    rw [mul_div_cancel₀ _ (hTne i), div_eq_mul_inv]
  have hpow : ∀ k : ℕ, technicalMatrix C T ^ k = P * B ^ k * Q := by
    intro k
    induction k with
    | zero => simp [hPQ]
    | succ k ih =>
      calc
        technicalMatrix C T ^ (k + 1)
          = (P * B ^ k * Q) * (P * B * Q) := by rw [pow_succ, ih, hAB]
        _ = P * B ^ k * (Q * P) * B * Q := by simp only [Matrix.mul_assoc]
        _ = P * B ^ (k + 1) * Q := by simp [hQP, pow_succ, Matrix.mul_assoc]
  have hsub : 1 - technicalMatrix C T = P * (1 - B) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ, hAB]
  have huP : IsUnit P := IsUnit.of_mul_eq_one Q hPQ
  have huQ : IsUnit Q := IsUnit.of_mul_eq_one P hQP
  have huA : IsUnit (1 - technicalMatrix C T) := by
    rw [hsub]
    exact (huP.mul huB).mul huQ
  have hinv : (1 - technicalMatrix C T)⁻¹ = P * (1 - B)⁻¹ * Q := by
    have hdetB : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det _).mp huB
    apply Matrix.inv_eq_left_inv
    rw [hsub]
    calc
      (P * (1 - B)⁻¹ * Q) * (P * (1 - B) * Q)
        = P * (1 - B)⁻¹ * (Q * P) * (1 - B) * Q := by simp only [Matrix.mul_assoc]
      _ = P * ((1 - B)⁻¹ * (1 - B)) * Q := by simp [hQP, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdetB, Matrix.mul_one, hPQ]
  refine ⟨huA, fun j i ↦ ?_⟩
  have hpow_ji : ∀ k : ℕ, (technicalMatrix C T ^ k) j i = T j * (B ^ k) j i * (T i)⁻¹ := by
    intro k
    rw [hpow k]
    simp [P, Q]
  have hinv_ji : (1 - technicalMatrix C T)⁻¹ j i = T j * (1 - B)⁻¹ j i * (T i)⁻¹ := by
    rw [hinv]
    simp [P, Q]
  simpa only [hpow_ji, hinv_ji] using ((hsumB j i).mul_left (T j)).mul_right (T i)⁻¹

/-- In a closed economy with nonnegative transactions `C` and strictly positive final demand
`D i > 0`, the Leontief matrix `1 - technicalMatrix C T` is automatically invertible. -/
theorem isUnit_one_sub_technicalMatrix_of_pos_demand {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {D T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) :
    IsUnit (1 - technicalMatrix C T) :=
  (isUnit_and_hasSum_technicalMatrix_pow_apply_of_pos_demand hC hDT hD).1

/-- In a closed economy with nonnegative transactions `C` and strictly positive final demand
`D i > 0`, the Neumann series $\sum_{k=0}^\infty F A^k$ converges to
`totalIntensity F (technicalMatrix C T)`. -/
theorem hasSum_vecMul_technicalMatrix_pow_of_pos_demand {n : ℕ}
    (F : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ} {D T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) :
    HasSum (fun k : ℕ ↦ Matrix.vecMul F (technicalMatrix C T ^ k))
      (totalIntensity F (technicalMatrix C T)) :=
  hasSum_vecMul_pow_of_entry_hasSum F (technicalMatrix C T)
    (isUnit_and_hasSum_technicalMatrix_pow_apply_of_pos_demand hC hDT hD).2

/-- In a closed economy with nonnegative transactions `C` and strictly positive final demand
`D i > 0`, the Neumann series terms `k ↦ Matrix.vecMul F (technicalMatrix C T ^ k)` are summable. -/
theorem summable_vecMul_technicalMatrix_pow_of_pos_demand {n : ℕ}
    (F : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ} {D T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) :
    Summable (fun k : ℕ ↦ Matrix.vecMul F (technicalMatrix C T ^ k)) :=
  (hasSum_vecMul_technicalMatrix_pow_of_pos_demand F hC hDT hD).summable

/-- Neumann series formula $X = \sum_{k=0}^\infty F A^k$ for `technicalMatrix C T` in a closed
economy with nonnegative transactions `C` and strictly positive final demand `D i > 0`. -/
theorem totalIntensity_technicalMatrix_eq_tsum_of_pos_demand {n : ℕ}
    (F : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ} {D T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) :
    totalIntensity F (technicalMatrix C T) =
      ∑' k : ℕ, Matrix.vecMul F (technicalMatrix C T ^ k) :=
  (hasSum_vecMul_technicalMatrix_pow_of_pos_demand F hC hDT hD).tsum_eq.symm

/-! #### Nonnegativity and direct-intensity lower bound for `totalIntensity` -/

/-- Private helper: when `F ≥ 0` and `A ≥ 0` entrywise, every Neumann series term $F A^k$ is
coordinatewise nonnegative, so any vector sum `HasSum (fun k ↦ F ᵥ* A ^ k) X` satisfies
`F i ≤ X i` and `0 ≤ X i`. -/
private lemma le_of_hasSum_vecMul_pow_nonneg {n : ℕ}
    {F X : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i, 0 ≤ F i) (hA₀ : ∀ i j, 0 ≤ A i j)
    (hsum : HasSum (fun k : ℕ ↦ Matrix.vecMul F (A ^ k)) X) (i : Fin n) :
    F i ≤ X i := by
  have hterm : ∀ k : ℕ, 0 ≤ Matrix.vecMul F (A ^ k) i := by
    intro k
    rw [Matrix.vecMul_apply_eq_sum]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hF j) (Matrix.pow_apply_nonneg hA₀ k j i)
  have hi : HasSum (fun k : ℕ ↦ Matrix.vecMul F (A ^ k) i) (X i) := Pi.hasSum.mp hsum i
  simpa using le_hasSum hi 0 fun k _ ↦ hterm k

/-- Under nonnegative direct intensities `F ≥ 0`, nonnegative matrix entries `A ≥ 0`, and row sums
strictly `< 1`, the total intensity dominates the direct intensity coordinatewise:
`F i ≤ totalIntensity F A i`. -/
theorem le_totalIntensity_of_row_sum_lt_one {n : ℕ}
    {F : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i, 0 ≤ F i) (hA₀ : ∀ i j, 0 ≤ A i j)
    (hA : ∀ i, ∑ j, |A i j| < 1) (i : Fin n) :
    F i ≤ totalIntensity F A i :=
  le_of_hasSum_vecMul_pow_nonneg hF hA₀ (hasSum_vecMul_pow_of_row_sum_lt_one F hA) i

/-- Under nonnegative direct intensities `F ≥ 0`, nonnegative matrix entries `A ≥ 0`, and row sums
strictly `< 1`, every coordinate of `totalIntensity F A` is nonnegative. -/
theorem totalIntensity_nonneg_of_row_sum_lt_one {n : ℕ}
    {F : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i, 0 ≤ F i) (hA₀ : ∀ i j, 0 ≤ A i j)
    (hA : ∀ i, ∑ j, |A i j| < 1) (i : Fin n) :
    0 ≤ totalIntensity F A i :=
  (hF i).trans (le_totalIntensity_of_row_sum_lt_one hF hA₀ hA i)

/-- Under nonnegative direct intensities `F ≥ 0`, nonnegative matrix entries `A ≥ 0`, and column
sums strictly `< 1`, the total intensity dominates the direct intensity coordinatewise:
`F i ≤ totalIntensity F A i`. -/
theorem le_totalIntensity_of_col_sum_lt_one {n : ℕ}
    {F : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i, 0 ≤ F i) (hA₀ : ∀ i j, 0 ≤ A i j)
    (hA : ∀ j, ∑ i, |A i j| < 1) (i : Fin n) :
    F i ≤ totalIntensity F A i :=
  le_of_hasSum_vecMul_pow_nonneg hF hA₀ (hasSum_vecMul_pow_of_col_sum_lt_one F hA) i

/-- Under nonnegative direct intensities `F ≥ 0`, nonnegative matrix entries `A ≥ 0`, and column
sums strictly `< 1`, every coordinate of `totalIntensity F A` is nonnegative. -/
theorem totalIntensity_nonneg_of_col_sum_lt_one {n : ℕ}
    {F : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i, 0 ≤ F i) (hA₀ : ∀ i j, 0 ≤ A i j)
    (hA : ∀ j, ∑ i, |A i j| < 1) (i : Fin n) :
    0 ≤ totalIntensity F A i :=
  (hF i).trans (le_totalIntensity_of_col_sum_lt_one hF hA₀ hA i)

/-- In a closed economy with nonnegative transactions `C`, nonnegative direct emissions `E`, and
strictly positive final demand `D i > 0`, every coordinate of the consumer total intensity
`totalIntensity (directIntensity E T) (technicalMatrix C T)` is nonnegative. -/
theorem totalIntensity_technicalMatrix_nonneg_of_pos_demand {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {D T E : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hE : ∀ i, 0 ≤ E i)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) (i : Fin n) :
    0 ≤ totalIntensity (directIntensity E T) (technicalMatrix C T) i := by
  have hT : ∀ j, 0 ≤ T j := fun j ↦ (total_pos_of_pos_demand hC hDT hD j).le
  have hF : ∀ j, 0 ≤ directIntensity E T j := directIntensity_nonneg hE hT
  exact (hF i).trans (le_of_hasSum_vecMul_pow_nonneg hF (technicalMatrix_nonneg hC hT)
    (hasSum_vecMul_technicalMatrix_pow_of_pos_demand _ hC hDT hD) i)

/-- In a closed economy with nonnegative transactions `C`, nonnegative direct emissions `E`, and
strictly positive added values `V i > 0`, every coordinate of the consumer total intensity
`totalIntensity (directIntensity E T) (technicalMatrix C T)` is nonnegative. -/
theorem totalIntensity_technicalMatrix_nonneg_of_pos_addedValue {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {V T E : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hE : ∀ i, 0 ≤ E i)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) (i : Fin n) :
    0 ≤ totalIntensity (directIntensity E T) (technicalMatrix C T) i := by
  have hT : ∀ j, 0 ≤ T j := fun j ↦ (total_pos_of_pos_addedValue hC hVT hV j).le
  have hF : ∀ j, 0 ≤ directIntensity E T j := directIntensity_nonneg hE hT
  exact (hF i).trans (le_of_hasSum_vecMul_pow_nonneg hF (technicalMatrix_nonneg hC hT)
    (hasSum_vecMul_technicalMatrix_pow_of_pos_addedValue _ hC hVT hV) i)

/-! ### Consumer footprint attribution consistency -/

/-- Consumer footprint consistency: in a closed economy satisfying $T_i = \sum_j C_{ij} + D_i$
with nonzero sector totals $T_i \ne 0$ and invertible Leontief matrix $I - A$, the inner product
$\langle X, D \rangle$ of the total intensity vector $X = F (I - A)^{-1}$ with final consumer
demand `D` equals the total economy-wide emission $|E| = \sum_i E_i$. -/
theorem dotProduct_totalIntensity_demand {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D T E : Fin n → ℝ)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hT : ∀ i, T i ≠ 0)
    (hA : IsUnit (1 - technicalMatrix C T)) :
    dotProduct (totalIntensity (directIntensity E T) (technicalMatrix C T)) D =
      totalFootprint E := by
  have hdet : IsUnit (1 - technicalMatrix C T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA
  calc
    dotProduct (totalIntensity (directIntensity E T) (technicalMatrix C T)) D
      = dotProduct (Matrix.vecMul (directIntensity E T) (1 - technicalMatrix C T)⁻¹)
          ((1 - technicalMatrix C T).mulVec T) := by
          rw [totalIntensity_def, ← demand_eq_one_sub_technicalMatrix_mulVec C D T hDT hT]
    _ = dotProduct (Matrix.vecMul (directIntensity E T)
          ((1 - technicalMatrix C T)⁻¹ * (1 - technicalMatrix C T))) T := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = dotProduct (directIntensity E T) T := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
    _ = totalFootprint E :=
          dotProduct_directIntensity_total E T hT

/-- Unconditional consumer footprint attribution under positive final demand: in a closed economy
with nonnegative transactions `C` and strictly positive consumer demand `D i > 0` satisfying
$T_i = \sum_j C_{ij} + D_i$, both $T_i > 0$ and invertibility of $I - A$ hold automatically, and
$\langle X, D \rangle = |E|$. -/
theorem dotProduct_totalIntensity_demand_of_pos_demand {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D T E : Fin n → ℝ)
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) :
    dotProduct (totalIntensity (directIntensity E T) (technicalMatrix C T)) D =
      totalFootprint E :=
  dotProduct_totalIntensity_demand C D T E hDT
    (fun i ↦ (total_pos_of_pos_demand hC hDT hD i).ne')
    (isUnit_one_sub_technicalMatrix_of_pos_demand hC hDT hD)

/-- Unconditional consumer footprint attribution under positive added value: in a closed economy
with nonnegative transactions `C`, output balance $T_i = \sum_j C_{ij} + D_i$, input balance
$T_i = V_i + \sum_j C_{ji}$, and strictly positive added values `V i > 0`, both $T_i > 0$ and
invertibility of $I - A$ hold automatically, and $\langle X, D \rangle = |E|$. -/
theorem dotProduct_totalIntensity_demand_of_pos_addedValue {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D V T E : Fin n → ℝ)
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) :
    dotProduct (totalIntensity (directIntensity E T) (technicalMatrix C T)) D =
      totalFootprint E :=
  dotProduct_totalIntensity_demand C D T E hDT
    (fun i ↦ (total_pos_of_pos_addedValue hC hVT hV i).ne')
    (isUnit_one_sub_technicalMatrix_of_pos_addedValue hC hVT hV)

/-! ### Non-degenerate two-sector closed-economy benchmark -/

/-- Concrete two-sector closed-economy transaction matrix
$C = \begin{pmatrix} 2 & 3 \\ 1 & 4 \end{pmatrix}$ with strictly positive internal and inter-sector
flows, witnessing joint satisfiability of all closed-economy and consumer-attribution hypotheses. -/
theorem exists_two_sector_closed_economy_benchmark :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (D V T E : Fin 2 → ℝ),
      (∀ i j, 0 < C i j) ∧
      (∀ i, 0 < D i) ∧
      (∀ i, 0 < V i) ∧
      (∀ i, T i = ∑ j, C i j + D i) ∧
      (∀ i, T i = V i + ∑ j, C j i) ∧
      IsUnit (1 - technicalMatrix C T) ∧
      totalFootprint E = 30 ∧
      dotProduct (totalIntensity (directIntensity E T) (technicalMatrix C T)) D = 30 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![1, 4]]
  let D : Fin 2 → ℝ := ![5, 5]
  let V : Fin 2 → ℝ := ![7, 3]
  let T : Fin 2 → ℝ := ![10, 10]
  let E : Fin 2 → ℝ := ![12, 18]
  have hC : ∀ i j, 0 < C i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [C]
  have hD : ∀ i, 0 < D i := by
    intro i
    fin_cases i <;> norm_num [D]
  have hV : ∀ i, 0 < V i := by
    intro i
    fin_cases i <;> norm_num [V]
  have hDT : ∀ i, T i = ∑ j, C i j + D i := by
    intro i
    fin_cases i <;> norm_num [C, D, T, Fin.sum_univ_two]
  have hVT : ∀ i, T i = V i + ∑ j, C j i := by
    intro i
    fin_cases i <;> norm_num [C, V, T, Fin.sum_univ_two]
  have hE : totalFootprint E = 30 := by
    norm_num [totalFootprint, E, Fin.sum_univ_two]
  have hCnn : ∀ i j, 0 ≤ C i j := fun i j ↦ (hC i j).le
  refine ⟨C, D, V, T, E, hC, hD, hV, hDT, hVT,
    isUnit_one_sub_technicalMatrix_of_pos_demand hCnn hDT hD, hE, ?_⟩
  rw [dotProduct_totalIntensity_demand_of_pos_demand C D T E hCnn hDT hD, hE]

end Papers.arxiv_2501_06251

end
