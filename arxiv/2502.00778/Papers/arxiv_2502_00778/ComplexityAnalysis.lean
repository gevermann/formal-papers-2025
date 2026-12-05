module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa,
"An Efficient Implementation of Edge-Based Discretization without Forming Dual Control Volumes",
arXiv:2502.00778 (v1), https://arxiv.org/abs/2502.00778v1. Original paper copyright (c) 2025
Hiroaki Nishikawa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Complexity Analysis of Dual-Free Edge-Based Grid Metric Algorithms

Exact rational operation-count analysis, combinatorial opposite-face reuse bounds, dual-volume
cost comparisons, and multi-step deforming-grid scaling for node-centered edge-based
discretizations on two-dimensional triangular and three-dimensional tetrahedral grids,
formalizing Sections 3.3, 4.3, and 5 of Hiroaki Nishikawa, *An Efficient Implementation of
Edge-Based Discretization without Forming Dual Control Volumes* (`arXiv:2502.00778v1`).

## Main declarations

* **Arithmetic cost carrier**:
  - `Papers.arxiv_2502_00778.OpCount`: exact `(adds, muls)` pair over `ℚ` equipped
    with `AddCommGroup` and `Module ℚ` instances (`OpCount.total`).
* **2D triangular directed-area complexity**:
  - Step-by-step and grid-level operation counts:
    `Papers.arxiv_2502_00778.tradDirAreaElem2D`,
    `Papers.arxiv_2502_00778.tradDirAreaGrid2D`,
    `Papers.arxiv_2502_00778.tradDirAreaGrid2D_eq`,
    `Papers.arxiv_2502_00778.propDirAreaElem2D`,
    `Papers.arxiv_2502_00778.propDirAreaGrid2D`,
    `Papers.arxiv_2502_00778.propDirAreaGrid2D_eq`.
  - Strict cost reductions, exact speedup ratios, and deferred edge-loop scaling:
    `Papers.arxiv_2502_00778.propDirAreaGrid2D_adds_lt_trad`,
    `Papers.arxiv_2502_00778.propDirAreaGrid2D_muls_lt_trad`,
    `Papers.arxiv_2502_00778.tradDirAreaGrid2D_muls_div_prop`,
    `Papers.arxiv_2502_00778.tradDirAreaGrid2D_adds_div_prop`,
    `Papers.arxiv_2502_00778.propDirAreaDeferredMuls2D`,
    `Papers.arxiv_2502_00778.propDirAreaDeferredMuls2D_three_mul`,
    `Papers.arxiv_2502_00778.propDirAreaDeferredMuls2D_three_halves_mul`,
    `Papers.arxiv_2502_00778.propDirAreaDeferredMuls2D_interior_lt`.
* **3D tetrahedral directed-area complexity, Table 1 comparison, and face-normal reuse**:
  - Step-by-step and grid-level operation counts:
    `Papers.arxiv_2502_00778.tradDirAreaEdge3D`,
    `Papers.arxiv_2502_00778.tradDirAreaEdge3D_eq`,
    `Papers.arxiv_2502_00778.tradDirAreaElem3D`,
    `Papers.arxiv_2502_00778.tradDirAreaGrid3D`,
    `Papers.arxiv_2502_00778.tradDirAreaGrid3D_eq`,
    `Papers.arxiv_2502_00778.tradDirAreaGrid3D_asymptotic_eq`,
    `Papers.arxiv_2502_00778.tradDirAreaGrid3D_table1_discrepancy`,
    `Papers.arxiv_2502_00778.propDirAreaEdge3D`,
    `Papers.arxiv_2502_00778.propDirAreaElem3D`,
    `Papers.arxiv_2502_00778.propDirAreaGrid3D`,
    `Papers.arxiv_2502_00778.propDirAreaGrid3D_eq`,
    `Papers.arxiv_2502_00778.propDirAreaGrid3D_asymptotic_eq`.
  - Strict asymptotic speedup bounds (`> 2×` in additions, `> 3×` in multiplications):
    `Papers.arxiv_2502_00778.two_mul_propDirAreaGrid3D_adds_lt_trad`,
    `Papers.arxiv_2502_00778.two_mul_propDirAreaGrid3D_adds_lt_table1`,
    `Papers.arxiv_2502_00778.three_mul_propDirAreaGrid3D_muls_lt_trad`,
    `Papers.arxiv_2502_00778.three_mul_propDirAreaGrid3D_muls_lt_table1`.
  - Combinatorial opposite-face reuse under min-to-max edge orientation:
    `Papers.arxiv_2502_00778.orderedSimplexSourceVertices`,
    `Papers.arxiv_2502_00778.orderedTriSourceVertices`,
    `Papers.arxiv_2502_00778.orderedTetSourceVertices`,
    `Papers.arxiv_2502_00778.card_orderedSimplexSourceVertices_eq`,
    `Papers.arxiv_2502_00778.card_orderedTriSourceVertices_eq_two`,
    `Papers.arxiv_2502_00778.card_orderedTetSourceVertices_eq_three`,
    `Papers.arxiv_2502_00778.propDirAreaReuseElem3D`.
* **2D and 3D median dual-volume complexity**:
  - `Papers.arxiv_2502_00778.elmDualVolGrid2D`,
    `Papers.arxiv_2502_00778.edgeDualVolGrid2D`,
    `Papers.arxiv_2502_00778.elmDualVolGrid2D_asymptotic_eq`,
    `Papers.arxiv_2502_00778.edgeDualVolGrid2D_asymptotic_eq`,
    `Papers.arxiv_2502_00778.elmDualVolGrid2D_muls_lt_edge`,
    `Papers.arxiv_2502_00778.edgeDualVolGrid2D_adds_lt_elm`.
  - `Papers.arxiv_2502_00778.elmDualVolGrid3D`,
    `Papers.arxiv_2502_00778.edgeDualVolGrid3D`,
    `Papers.arxiv_2502_00778.elmDualVolGrid3D_asymptotic_eq`,
    `Papers.arxiv_2502_00778.edgeDualVolGrid3D_asymptotic_eq`,
    `Papers.arxiv_2502_00778.two_mul_edgeDualVolGrid3D_adds_lt_elm`,
    `Papers.arxiv_2502_00778.two_mul_edgeDualVolGrid3D_muls_lt_elm`,
    `Papers.arxiv_2502_00778.elmDualVolGrid3D_muls_div_edge_asymptotic`.
* **Deforming-grid multi-step metric cost and numerical benchmark grids**:
  - `Papers.arxiv_2502_00778.multiStepMetricTime`,
    `Papers.arxiv_2502_00778.multiStepMetricTime_lt_of_lt`,
    `Papers.arxiv_2502_00778.multiStepMetricTime_div_eq`,
    `Papers.arxiv_2502_00778.multiStepMetricTime_tet_thousand_steps`,
    `Papers.arxiv_2502_00778.benchmark_grid_dimensions`.

## Source correspondence

* `arXiv:2502.00778v1` (`eb_njk_vj_3.tex`):
  - Section 3.3: `OpCount`, `OpCount.total`.
  - Section 3.3.1 and Table 1 (`\label{Tab.source_formulas_D}`,
    row 1): `tradDirAreaElem2D`, `tradDirAreaGrid2D`, `propDirAreaElem2D`, `propDirAreaGrid2D`,
    `propDirAreaDeferredMuls2D`.
  - Section 3.3.2 and Table 1 (`\label{Tab.source_formulas_D}`,
    row 2): `tradDirAreaEdge3D`, `tradDirAreaGrid3D`, `tradDirAreaGrid3D_table1_discrepancy`,
    `propDirAreaEdge3D`, `propDirAreaGrid3D`, `orderedTetSourceVertices`,
    `card_orderedTetSourceVertices_eq_three`.
  - Section 4.3 and Table 2:
    `elmDualVolGrid2D`, `edgeDualVolGrid2D`, `elmDualVolGrid3D`, `edgeDualVolGrid3D`.
  - Section 5 and Table 3:
    `multiStepMetricTime`, `multiStepMetricTime_tet_thousand_steps`, `benchmark_grid_dimensions`.

## Formalization Notes

* **Section 3.3.2 (`\label{eb_njk_complexity_tet}`, lines 926–931) and Table 1
  (`\label{Tab.source_formulas_D}`, row 2) in `arXiv:2502.00778v1`**:
  1. Multiplying the exact per-edge count of `33` additions across `6` edges per tetrahedron yields
     `6 × 33 = 198` additions (written as `196` on line 927); adding the `9` additions for the
     element centroid gives `207 N_E` total additions rather than `205 N_E`.
  2. In the final sentence of the paragraph (line 931), substituting `N_e = (7/6) N_E` into
     `129 N_E + 3 N_e` drops the `3 N_E` element-centroid multiplications and writes
     `126 N_E + 3 N_e = 129.5 N_E` instead of `129 N_E + 3 N_e = 132.5 N_E` (`(265/2) N_E`).
  Both arithmetic discrepancies are proved in `tradDirAreaGrid3D_table1_discrepancy`, and the
  headline `> 2×` addition speedup and `> 3×` multiplication speedup hold strictly under both the
  exact counts (`207 N_E`, `132.5 N_E`) and the Table 1 counts (`205 N_E`, `129.5 N_E`).
* **Section 3.3.1 Remark (line 874) and Section 4.3 (line 1243) minor notes in
  `arXiv:2502.00778v1`**:
  1. The Section 3.3.1 remark writes `N_e ≈ 3 N_E` for a triangular grid (yielding `2 N_e = 6 N_E`
     in `propDirAreaDeferredMuls2D_three_mul`), whereas for an interior triangular grid each edge
     is shared by two triangles so `N_e ≈ (3/2) N_E` (as used in Section 4.3, line 1243), under
     which deferred edge-loop scaling costs `2 N_e = 3 N_E < 6 N_E`
     (`propDirAreaDeferredMuls2D_three_halves_mul`, `propDirAreaDeferredMuls2D_interior_lt`).
  2. Line 1243 writes an intermediate display `3 N_e + N_v ≈ 2 N_e + 0.2 N_E` (`2 N_e` in place of
     `3 N_e`), while the immediately following asymptotic evaluation `(11/3) N_E ≈ 3.7 N_E` in the
     text and Table 2 uses the intended `3 N_e + N_v` (`edgeDualVolGrid3D_asymptotic_eq`).
-/

public section

namespace Papers.arxiv_2502_00778

/-! ### 1. Exact Rational Arithmetic Operation-Count Carrier -/

/-- Exact floating-point arithmetic operation count pairing scalar additions (with subtractions
counted as additions) and scalar multiplications (with divisions by fixed constants implemented as
multiplications), valued in `ℚ` so both discrete loop counts and rational asymptotic grid ratios
are represented without rounding or truncation. -/
@[ext]
structure OpCount where
  /-- Number of scalar additions and subtractions. -/
  adds : ℚ
  /-- Number of scalar multiplications (including constant-factor scalings). -/
  muls : ℚ
  deriving DecidableEq, Repr

namespace OpCount

/-- Zero arithmetic operations (`0` additions and `0` multiplications). -/
instance instZeroOpCount : Zero OpCount := ⟨⟨0, 0⟩⟩

/-- Componentwise sum of two arithmetic operation counts. -/
instance instAddOpCount : Add OpCount := ⟨fun a b ↦ ⟨a.adds + b.adds, a.muls + b.muls⟩⟩

/-- Componentwise negation of an arithmetic operation count. -/
instance instNegOpCount : Neg OpCount := ⟨fun a ↦ ⟨-a.adds, -a.muls⟩⟩

/-- Componentwise difference of two arithmetic operation counts. -/
instance instSubOpCount : Sub OpCount := ⟨fun a b ↦ ⟨a.adds - b.adds, a.muls - b.muls⟩⟩

/-- Scalar multiplication of an operation count by a natural-number loop multiplicity. -/
instance instSMulNatOpCount : SMul ℕ OpCount := ⟨fun n a ↦ ⟨(n : ℚ) * a.adds, (n : ℚ) * a.muls⟩⟩

/-- Scalar multiplication of an operation count by an integer weight. -/
instance instSMulIntOpCount : SMul ℤ OpCount := ⟨fun z a ↦ ⟨(z : ℚ) * a.adds, (z : ℚ) * a.muls⟩⟩

/-- Scalar multiplication of an operation count by a rational grid count or asymptotic factor. -/
instance instSMulRatOpCount : SMul ℚ OpCount := ⟨fun c a ↦ ⟨c * a.adds, c * a.muls⟩⟩

theorem zero_def : (0 : OpCount) = ⟨0, 0⟩ := by rfl
theorem add_def (a b : OpCount) : a + b = ⟨a.adds + b.adds, a.muls + b.muls⟩ := by rfl
theorem neg_def (a : OpCount) : -a = ⟨-a.adds, -a.muls⟩ := by rfl
theorem sub_def (a b : OpCount) : a - b = ⟨a.adds - b.adds, a.muls - b.muls⟩ := by rfl
theorem nsmul_def (n : ℕ) (a : OpCount) : n • a = ⟨(n : ℚ) * a.adds, (n : ℚ) * a.muls⟩ := by rfl
theorem zsmul_def (z : ℤ) (a : OpCount) : z • a = ⟨(z : ℚ) * a.adds, (z : ℚ) * a.muls⟩ := by rfl
theorem smul_def (c : ℚ) (a : OpCount) : c • a = ⟨c * a.adds, c * a.muls⟩ := by rfl

@[simp, grind =] theorem zero_adds : (0 : OpCount).adds = 0 := by rfl
@[simp, grind =] theorem zero_muls : (0 : OpCount).muls = 0 := by rfl
@[simp, grind =] theorem add_adds (a b : OpCount) : (a + b).adds = a.adds + b.adds := by rfl
@[simp, grind =] theorem add_muls (a b : OpCount) : (a + b).muls = a.muls + b.muls := by rfl
@[simp, grind =] theorem neg_adds (a : OpCount) : (-a).adds = -a.adds := by rfl
@[simp, grind =] theorem neg_muls (a : OpCount) : (-a).muls = -a.muls := by rfl
@[simp, grind =] theorem sub_adds (a b : OpCount) : (a - b).adds = a.adds - b.adds := by rfl
@[simp, grind =] theorem sub_muls (a b : OpCount) : (a - b).muls = a.muls - b.muls := by rfl
@[simp, grind =] theorem nsmul_adds (n : ℕ) (a : OpCount) : (n • a).adds = (n : ℚ) * a.adds :=
  by rfl
@[simp, grind =] theorem nsmul_muls (n : ℕ) (a : OpCount) : (n • a).muls = (n : ℚ) * a.muls :=
  by rfl
@[simp, grind =] theorem zsmul_adds (z : ℤ) (a : OpCount) : (z • a).adds = (z : ℚ) * a.adds :=
  by rfl
@[simp, grind =] theorem zsmul_muls (z : ℤ) (a : OpCount) : (z • a).muls = (z : ℚ) * a.muls :=
  by rfl
@[simp, grind =] theorem smul_adds (c : ℚ) (a : OpCount) : (c • a).adds = c * a.adds := by rfl
@[simp, grind =] theorem smul_muls (c : ℚ) (a : OpCount) : (c • a).muls = c * a.muls := by rfl

/-- Additive commutative group structure on `OpCount`. -/
instance instAddCommGroupOpCount : AddCommGroup OpCount where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [Nat.cast_add, add_mul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [Nat.cast_add, add_mul]
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq, Nat.cast_add, add_mul]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- `ℚ`-vector space structure on `OpCount`. -/
instance instModuleRatOpCount : Module ℚ OpCount where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Combined floating-point operation count `adds + muls`. -/
def total (a : OpCount) : ℚ := a.adds + a.muls

theorem total_def (a : OpCount) : a.total = a.adds + a.muls := by rfl
@[simp, grind =] theorem total_mk (adds muls : ℚ) : (⟨adds, muls⟩ : OpCount).total = adds + muls :=
  by rfl
@[simp, grind =] theorem total_zero : (0 : OpCount).total = 0 := by simp [total_def]

@[simp, grind =]
theorem total_add (a b : OpCount) : (a + b).total = a.total + b.total := by
  simp only [total_def, add_adds, add_muls]
  ring

@[simp, grind =]
theorem total_smul (c : ℚ) (a : OpCount) : (c • a).total = c * a.total := by
  simp only [total_def, smul_adds, smul_muls]
  ring

end OpCount

/-! ### 2. Two-Dimensional Triangular Directed-Area Complexity -/

/-- Cost of computing an edge midpoint `((x_j + x_k)/2, (y_j + y_k)/2)` in 2D (`2` additions and
`2` multiplications). -/
def tradDirAreaMidpoint2D : OpCount := ⟨2, 2⟩

/-- Cost of computing the 2D median-dual face vector `(y_m - y_E, x_E - x_m)` (`2` subtractions). -/
def tradDirAreaDualNormal2D : OpCount := ⟨2, 0⟩

/-- Cost of accumulating a 2D directed-area contribution into `n_{jk}` (`2` additions). -/
def tradDirAreaAccum2D : OpCount := ⟨2, 0⟩

/-- Per-edge cost within an element loop for the traditional 2D directed-area algorithm. -/
def tradDirAreaEdge2D : OpCount :=
  tradDirAreaMidpoint2D + tradDirAreaDualNormal2D + tradDirAreaAccum2D

/-- Cost of computing the 2D triangle centroid `((x_j + x_k + x_r)/3, (y_j + y_k + y_r)/3)` (`4`
additions and `2` multiplications). -/
def tradDirAreaCentroid2D : OpCount := ⟨4, 2⟩

/-- Per-element cost of the traditional 2D directed-area algorithm: element centroid plus `3` edge
contributions. -/
def tradDirAreaElem2D : OpCount := tradDirAreaCentroid2D + (3 : ℚ) • tradDirAreaEdge2D

/-- Total grid cost of the traditional 2D directed-area algorithm over `N_E` triangles. -/
def tradDirAreaGrid2D (N_E : ℚ) : OpCount := N_E • tradDirAreaElem2D

theorem tradDirAreaMidpoint2D_def : tradDirAreaMidpoint2D = ⟨2, 2⟩ := by rfl
theorem tradDirAreaDualNormal2D_def : tradDirAreaDualNormal2D = ⟨2, 0⟩ := by rfl
theorem tradDirAreaAccum2D_def : tradDirAreaAccum2D = ⟨2, 0⟩ := by rfl
theorem tradDirAreaEdge2D_def :
    tradDirAreaEdge2D = tradDirAreaMidpoint2D + tradDirAreaDualNormal2D + tradDirAreaAccum2D :=
    by rfl
theorem tradDirAreaCentroid2D_def : tradDirAreaCentroid2D = ⟨4, 2⟩ := by rfl
theorem tradDirAreaElem2D_def :
    tradDirAreaElem2D = tradDirAreaCentroid2D + (3 : ℚ) • tradDirAreaEdge2D := by rfl
theorem tradDirAreaGrid2D_def (N_E : ℚ) : tradDirAreaGrid2D N_E = N_E • tradDirAreaElem2D := by rfl

@[simp, grind =]
theorem tradDirAreaEdge2D_eq : tradDirAreaEdge2D = ⟨6, 2⟩ := by
  ext <;> norm_num [tradDirAreaEdge2D_def, tradDirAreaMidpoint2D_def,
    tradDirAreaDualNormal2D_def, tradDirAreaAccum2D_def]

@[simp, grind =]
theorem tradDirAreaElem2D_eq : tradDirAreaElem2D = ⟨22, 8⟩ := by
  ext <;> norm_num [tradDirAreaElem2D_def, tradDirAreaCentroid2D_def]

/-- Over a triangular grid with `N_E` elements, the traditional directed-area algorithm requires
`22 N_E` additions and `8 N_E` multiplications. -/
@[simp, grind =]
theorem tradDirAreaGrid2D_eq (N_E : ℚ) : tradDirAreaGrid2D N_E = ⟨22 * N_E, 8 * N_E⟩ := by
  ext <;> simp only [tradDirAreaGrid2D_def, tradDirAreaElem2D_eq, OpCount.smul_adds,
    OpCount.smul_muls] <;> ring

/-- Cost of computing the scaled opposite-face normal `n_j^E / 3 = ((y_k - y_r)/3, (x_r - x_k)/3)`
in the proposed 2D algorithm (`2` subtractions and `2` multiplications). -/
def propDirAreaScaledNormal2D : OpCount := ⟨2, 2⟩

/-- Cost of accumulating `n_j^E / 3` into `n_{jk}` in 2D (`2` additions). -/
def propDirAreaAccum2D : OpCount := ⟨2, 0⟩

/-- Per-edge cost within an element loop for the proposed 2D directed-area algorithm. -/
def propDirAreaEdge2D : OpCount := propDirAreaScaledNormal2D + propDirAreaAccum2D

/-- Per-element cost of the proposed 2D directed-area algorithm across the `3` edges of a
triangle. -/
def propDirAreaElem2D : OpCount := (3 : ℚ) • propDirAreaEdge2D

/-- Total grid cost of the proposed 2D directed-area algorithm over `N_E` triangles. -/
def propDirAreaGrid2D (N_E : ℚ) : OpCount := N_E • propDirAreaElem2D

theorem propDirAreaScaledNormal2D_def : propDirAreaScaledNormal2D = ⟨2, 2⟩ := by rfl
theorem propDirAreaAccum2D_def : propDirAreaAccum2D = ⟨2, 0⟩ := by rfl
theorem propDirAreaEdge2D_def :
    propDirAreaEdge2D = propDirAreaScaledNormal2D + propDirAreaAccum2D := by rfl
theorem propDirAreaElem2D_def : propDirAreaElem2D = (3 : ℚ) • propDirAreaEdge2D := by rfl
theorem propDirAreaGrid2D_def (N_E : ℚ) : propDirAreaGrid2D N_E = N_E • propDirAreaElem2D := by rfl

@[simp, grind =]
theorem propDirAreaEdge2D_eq : propDirAreaEdge2D = ⟨4, 2⟩ := by
  ext <;> norm_num [propDirAreaEdge2D_def, propDirAreaScaledNormal2D_def, propDirAreaAccum2D_def]

@[simp, grind =]
theorem propDirAreaElem2D_eq : propDirAreaElem2D = ⟨12, 6⟩ := by
  ext <;> norm_num [propDirAreaElem2D_def]

/-- Over a triangular grid with `N_E` elements, the proposed dual-free directed-area algorithm
requires `12 N_E` additions and `6 N_E` multiplications. -/
@[simp, grind =]
theorem propDirAreaGrid2D_eq (N_E : ℚ) : propDirAreaGrid2D N_E = ⟨12 * N_E, 6 * N_E⟩ := by
  ext <;> simp only [propDirAreaGrid2D_def, propDirAreaElem2D_eq, OpCount.smul_adds,
    OpCount.smul_muls] <;> ring

/-- For any positive triangle count `0 < N_E`, the proposed 2D algorithm strictly reduces the
number of additions relative to the traditional 2D algorithm (`12 N_E < 22 N_E`). -/
theorem propDirAreaGrid2D_adds_lt_trad {N_E : ℚ} (hNE : 0 < N_E) :
    (propDirAreaGrid2D N_E).adds < (tradDirAreaGrid2D N_E).adds := by
  simp only [propDirAreaGrid2D_eq, tradDirAreaGrid2D_eq]
  linarith

/-- For any positive triangle count `0 < N_E`, the proposed 2D algorithm strictly reduces the
number of multiplications relative to the traditional 2D algorithm (`6 N_E < 8 N_E`). -/
theorem propDirAreaGrid2D_muls_lt_trad {N_E : ℚ} (hNE : 0 < N_E) :
    (propDirAreaGrid2D N_E).muls < (tradDirAreaGrid2D N_E).muls := by
  simp only [propDirAreaGrid2D_eq, tradDirAreaGrid2D_eq]
  linarith

/-- For `0 < N_E`, the exact multiplication ratio of the traditional to the proposed 2D
directed-area algorithm is `8 / 6 = 4 / 3`. -/
theorem tradDirAreaGrid2D_muls_div_prop {N_E : ℚ} (hNE : 0 < N_E) :
    (tradDirAreaGrid2D N_E).muls / (propDirAreaGrid2D N_E).muls = 4 / 3 := by
  have hNE_ne : N_E ≠ 0 := ne_of_gt hNE
  simp only [tradDirAreaGrid2D_eq, propDirAreaGrid2D_eq]
  field_simp
  norm_num

/-- For `0 < N_E`, the exact addition ratio of the traditional to the proposed 2D directed-area
algorithm is `22 / 12 = 11 / 6`. -/
theorem tradDirAreaGrid2D_adds_div_prop {N_E : ℚ} (hNE : 0 < N_E) :
    (tradDirAreaGrid2D N_E).adds / (propDirAreaGrid2D N_E).adds = 11 / 6 := by
  have hNE_ne : N_E ≠ 0 := ne_of_gt hNE
  simp only [tradDirAreaGrid2D_eq, propDirAreaGrid2D_eq]
  field_simp
  norm_num

/-- Multiplication count `2 N_e` when the `1/3` factor in 2D is deferred to a post-accumulation
loop over `N_e` edges (`2` scalar components per edge). -/
def propDirAreaDeferredMuls2D (N_e : ℚ) : ℚ := 2 * N_e

/-- Total 2D grid operation count when unscaled opposite-face normals `n_j^E` are accumulated in
the element loop and scaled by `1/3` in a subsequent loop over `N_e` edges. -/
def propDirAreaDeferredGrid2D (N_E N_e : ℚ) : OpCount := ⟨12 * N_E, propDirAreaDeferredMuls2D N_e⟩

theorem propDirAreaDeferredMuls2D_def (N_e : ℚ) : propDirAreaDeferredMuls2D N_e = 2 * N_e := by rfl
theorem propDirAreaDeferredGrid2D_def (N_E N_e : ℚ) :
    propDirAreaDeferredGrid2D N_E N_e = ⟨12 * N_E, propDirAreaDeferredMuls2D N_e⟩ := by rfl

@[simp, grind =]
theorem propDirAreaDeferredMuls2D_apply (N_e : ℚ) : propDirAreaDeferredMuls2D N_e = 2 * N_e :=
  by rfl

/-- Under the substitution `N_e = 3 N_E` (corresponding to unshared per-element edges), deferred
edge-loop scaling uses `6 N_E` multiplications, matching element-loop scaling. -/
theorem propDirAreaDeferredMuls2D_three_mul (N_E : ℚ) :
    propDirAreaDeferredMuls2D (3 * N_E) = 6 * N_E := by
  rw [propDirAreaDeferredMuls2D_apply]
  ring

/-- Under the interior triangular-grid incidence ratio `N_e = (3 / 2) N_E` (each interior edge
shared by two triangles), deferred edge-loop scaling uses `3 N_E` multiplications. -/
theorem propDirAreaDeferredMuls2D_three_halves_mul (N_E : ℚ) :
    propDirAreaDeferredMuls2D ((3 / 2) * N_E) = 3 * N_E := by
  rw [propDirAreaDeferredMuls2D_apply]
  ring

/-- For `0 < N_E`, under the interior triangular-grid ratio `N_e = (3 / 2) N_E`, deferring the
`1/3` factor to the edge loop halves the multiplication count (`3 N_E < 6 N_E`). -/
theorem propDirAreaDeferredMuls2D_interior_lt {N_E : ℚ} (hNE : 0 < N_E) :
    propDirAreaDeferredMuls2D ((3 / 2) * N_E) < (propDirAreaGrid2D N_E).muls := by
  rw [propDirAreaDeferredMuls2D_three_halves_mul]
  simp only [propDirAreaGrid2D_eq]
  linarith

/-! ### 3. Three-Dimensional Tetrahedral Directed-Area Complexity & Face-Normal Reuse -/

/-- Cost of computing a 3D edge midpoint `(x_m, y_m, z_m)` (`3` additions and `3`
multiplications). -/
def tradDirAreaMidpoint3D : OpCount := ⟨3, 3⟩

/-- Cost of computing the left triangular face centroid `(x_L, y_L, z_L)` (`6` additions and `3`
multiplications). -/
def tradDirAreaFaceCentroidL3D : OpCount := ⟨6, 3⟩

/-- Cost of computing the right triangular face centroid `(x_R, y_R, z_R)` (`6` additions and `3`
multiplications). -/
def tradDirAreaFaceCentroidR3D : OpCount := ⟨6, 3⟩

/-- Cost of computing the unscaled left median-dual face vector `2 n_{jk}^{E,L}` (`6` additions
and `6` multiplications). -/
def tradDirAreaDualNormalL3D : OpCount := ⟨6, 6⟩

/-- Cost of computing the unscaled right median-dual face vector `2 n_{jk}^{E,R}` (`6` additions
and `6` multiplications). -/
def tradDirAreaDualNormalR3D : OpCount := ⟨6, 6⟩

/-- Cost of summing `2 n_{jk}^{E,L}` and `2 n_{jk}^{E,R}` in 3D (`3` additions). -/
def tradDirAreaSumLR3D : OpCount := ⟨3, 0⟩

/-- Cost of accumulating the local 3D directed-area vector into `n_{jk}` (`3` additions). -/
def tradDirAreaAccum3D : OpCount := ⟨3, 0⟩

/-- Per-edge cost within an element loop for the traditional 3D tetrahedral directed-area
algorithm. -/
def tradDirAreaEdge3D : OpCount :=
  tradDirAreaMidpoint3D + tradDirAreaFaceCentroidL3D + tradDirAreaFaceCentroidR3D +
    tradDirAreaDualNormalL3D + tradDirAreaDualNormalR3D + tradDirAreaSumLR3D +
    tradDirAreaAccum3D

/-- Cost of computing the 3D tetrahedron centroid `(x_E, y_E, z_E)` (`9` additions and `3`
multiplications). -/
def tradDirAreaCentroid3D : OpCount := ⟨9, 3⟩

/-- Per-element cost of the traditional 3D directed-area algorithm: element centroid plus `6` edge
contributions. -/
def tradDirAreaElem3D : OpCount := tradDirAreaCentroid3D + (6 : ℚ) • tradDirAreaEdge3D

/-- Cost of applying the deferred factor `1/2` across `N_e` 3D edges (`3 N_e` multiplications). -/
def tradDirAreaEdgeScale3D (N_e : ℚ) : OpCount := ⟨0, 3 * N_e⟩

/-- Total grid cost of the traditional 3D directed-area algorithm on a grid with `N_E` tetrahedra
and `N_e` edges. -/
def tradDirAreaGrid3D (N_E N_e : ℚ) : OpCount :=
  N_E • tradDirAreaElem3D + tradDirAreaEdgeScale3D N_e

theorem tradDirAreaMidpoint3D_def : tradDirAreaMidpoint3D = ⟨3, 3⟩ := by rfl
theorem tradDirAreaFaceCentroidL3D_def : tradDirAreaFaceCentroidL3D = ⟨6, 3⟩ := by rfl
theorem tradDirAreaFaceCentroidR3D_def : tradDirAreaFaceCentroidR3D = ⟨6, 3⟩ := by rfl
theorem tradDirAreaDualNormalL3D_def : tradDirAreaDualNormalL3D = ⟨6, 6⟩ := by rfl
theorem tradDirAreaDualNormalR3D_def : tradDirAreaDualNormalR3D = ⟨6, 6⟩ := by rfl
theorem tradDirAreaSumLR3D_def : tradDirAreaSumLR3D = ⟨3, 0⟩ := by rfl
theorem tradDirAreaAccum3D_def : tradDirAreaAccum3D = ⟨3, 0⟩ := by rfl
theorem tradDirAreaEdge3D_def :
    tradDirAreaEdge3D =
      tradDirAreaMidpoint3D + tradDirAreaFaceCentroidL3D + tradDirAreaFaceCentroidR3D +
        tradDirAreaDualNormalL3D + tradDirAreaDualNormalR3D + tradDirAreaSumLR3D +
        tradDirAreaAccum3D := by rfl
theorem tradDirAreaCentroid3D_def : tradDirAreaCentroid3D = ⟨9, 3⟩ := by rfl
theorem tradDirAreaElem3D_def :
    tradDirAreaElem3D = tradDirAreaCentroid3D + (6 : ℚ) • tradDirAreaEdge3D := by rfl
theorem tradDirAreaEdgeScale3D_def (N_e : ℚ) : tradDirAreaEdgeScale3D N_e = ⟨0, 3 * N_e⟩ := by rfl
theorem tradDirAreaGrid3D_def (N_E N_e : ℚ) :
    tradDirAreaGrid3D N_E N_e = N_E • tradDirAreaElem3D + tradDirAreaEdgeScale3D N_e := by rfl

/-- At each edge of a tetrahedron, the traditional 3D algorithm requires `33` additions and `21`
multiplications. -/
@[simp, grind =]
theorem tradDirAreaEdge3D_eq : tradDirAreaEdge3D = ⟨33, 21⟩ := by
  ext <;> norm_num [tradDirAreaEdge3D_def, tradDirAreaMidpoint3D_def,
    tradDirAreaFaceCentroidL3D_def, tradDirAreaFaceCentroidR3D_def,
    tradDirAreaDualNormalL3D_def, tradDirAreaDualNormalR3D_def,
    tradDirAreaSumLR3D_def, tradDirAreaAccum3D_def]

/-- Across `6` edges plus the element centroid, each tetrahedron in the traditional 3D algorithm
requires `207` additions (`9 + 6 × 33`) and `129` multiplications (`3 + 6 × 21`). -/
@[simp, grind =]
theorem tradDirAreaElem3D_eq : tradDirAreaElem3D = ⟨207, 129⟩ := by
  ext <;> norm_num [tradDirAreaElem3D_def, tradDirAreaCentroid3D_def]

/-- Total exact operation count of the traditional 3D directed-area algorithm for `N_E` tetrahedra
and `N_e` edges: `207 N_E` additions and `129 N_E + 3 N_e` multiplications. -/
@[simp, grind =]
theorem tradDirAreaGrid3D_eq (N_E N_e : ℚ) :
    tradDirAreaGrid3D N_E N_e = ⟨207 * N_E, 129 * N_E + 3 * N_e⟩ := by
  ext <;> simp only [tradDirAreaGrid3D_def, tradDirAreaElem3D_eq, tradDirAreaEdgeScale3D_def,
    OpCount.add_adds, OpCount.add_muls, OpCount.smul_adds, OpCount.smul_muls] <;> ring

/-- Under the typical tetrahedral node-to-element and node-to-edge relations `N_E = 6 N_v` and
`N_e = 7 N_v`, the grid cost of `tradDirAreaGrid3D` equals its `(7 / 6) N_E` asymptotic form. -/
theorem tradDirAreaGrid3D_node_ratio_eq (N_v : ℚ) :
    tradDirAreaGrid3D (6 * N_v) (7 * N_v) =
      tradDirAreaGrid3D (6 * N_v) ((7 / 6) * (6 * N_v)) := by
  have h : (7 : ℚ) * N_v = (7 / 6) * (6 * N_v) := by ring
  rw [h]

/-- Under the asymptotic tetrahedral ratio `N_e = (7 / 6) N_E`, the traditional 3D directed-area
algorithm requires `207 N_E` additions and `(265 / 2) N_E = 132.5 N_E` multiplications. -/
theorem tradDirAreaGrid3D_asymptotic_eq (N_E : ℚ) :
    tradDirAreaGrid3D N_E ((7 / 6) * N_E) = ⟨207 * N_E, (265 / 2) * N_E⟩ := by
  ext
  · simp only [tradDirAreaGrid3D_eq]
  · simp only [tradDirAreaGrid3D_eq]
    ring

/-- Exact tally of the two arithmetic discrepancies between the step-by-step traditional 3D counts
and the summary figures (`196`, `205 N_E`, and `129.5 N_E = (259 / 2) N_E`):
`6 × 33 = 198 ≠ 196`, giving `207 N_E ≠ 205 N_E` additions, and retaining the `3 N_E` centroid
multiplications gives `(265 / 2) N_E ≠ (259 / 2) N_E` multiplications for every `0 < N_E`. -/
theorem tradDirAreaGrid3D_table1_discrepancy {N_E : ℚ} (hNE : 0 < N_E) :
    ((6 : ℕ) * 33 = 198 ∧ (6 : ℕ) * 33 ≠ 196) ∧
      ((tradDirAreaGrid3D N_E ((7 / 6) * N_E)).adds = 207 * N_E ∧
        (tradDirAreaGrid3D N_E ((7 / 6) * N_E)).adds ≠ 205 * N_E) ∧
      ((tradDirAreaGrid3D N_E ((7 / 6) * N_E)).muls = (265 / 2) * N_E ∧
        (tradDirAreaGrid3D N_E ((7 / 6) * N_E)).muls ≠ (259 / 2) * N_E) := by
  rw [tradDirAreaGrid3D_asymptotic_eq]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> linarith

/-- Cost of computing the unscaled opposite-face directed-area vector `2 n_j^E` in 3D (`9`
subtractions and `6` multiplications). -/
def propDirAreaScaledNormal3D : OpCount := ⟨9, 6⟩

/-- Cost of accumulating `2 n_j^E` into `n_{jk}` in 3D (`3` additions). -/
def propDirAreaAccum3D : OpCount := ⟨3, 0⟩

/-- Per-edge cost within an element loop for the proposed 3D directed-area algorithm. -/
def propDirAreaEdge3D : OpCount := propDirAreaScaledNormal3D + propDirAreaAccum3D

/-- Per-element cost of the proposed 3D directed-area algorithm across `6` edges of a
tetrahedron. -/
def propDirAreaElem3D : OpCount := (6 : ℚ) • propDirAreaEdge3D

/-- Cost of applying the deferred factor `1/12` across `N_e` 3D edges (`3 N_e`
multiplications). -/
def propDirAreaEdgeScale3D (N_e : ℚ) : OpCount := ⟨0, 3 * N_e⟩

/-- Total grid cost of the proposed dual-free 3D directed-area algorithm on a grid with `N_E`
tetrahedra and `N_e` edges. -/
def propDirAreaGrid3D (N_E N_e : ℚ) : OpCount :=
  N_E • propDirAreaElem3D + propDirAreaEdgeScale3D N_e

theorem propDirAreaScaledNormal3D_def : propDirAreaScaledNormal3D = ⟨9, 6⟩ := by rfl
theorem propDirAreaAccum3D_def : propDirAreaAccum3D = ⟨3, 0⟩ := by rfl
theorem propDirAreaEdge3D_def :
    propDirAreaEdge3D = propDirAreaScaledNormal3D + propDirAreaAccum3D := by rfl
theorem propDirAreaElem3D_def : propDirAreaElem3D = (6 : ℚ) • propDirAreaEdge3D := by rfl
theorem propDirAreaEdgeScale3D_def (N_e : ℚ) : propDirAreaEdgeScale3D N_e = ⟨0, 3 * N_e⟩ := by rfl
theorem propDirAreaGrid3D_def (N_E N_e : ℚ) :
    propDirAreaGrid3D N_E N_e = N_E • propDirAreaElem3D + propDirAreaEdgeScale3D N_e := by rfl

@[simp, grind =]
theorem propDirAreaEdge3D_eq : propDirAreaEdge3D = ⟨12, 6⟩ := by
  ext <;> norm_num [propDirAreaEdge3D_def, propDirAreaScaledNormal3D_def, propDirAreaAccum3D_def]

@[simp, grind =]
theorem propDirAreaElem3D_eq : propDirAreaElem3D = ⟨72, 36⟩ := by
  ext <;> norm_num [propDirAreaElem3D_def]

/-- Total exact operation count of the proposed 3D directed-area algorithm for `N_E` tetrahedra
and `N_e` edges: `72 N_E` additions and `36 N_E + 3 N_e` multiplications. -/
@[simp, grind =]
theorem propDirAreaGrid3D_eq (N_E N_e : ℚ) :
    propDirAreaGrid3D N_E N_e = ⟨72 * N_E, 36 * N_E + 3 * N_e⟩ := by
  ext <;> simp only [propDirAreaGrid3D_def, propDirAreaElem3D_eq, propDirAreaEdgeScale3D_def,
    OpCount.add_adds, OpCount.add_muls, OpCount.smul_adds, OpCount.smul_muls] <;> ring

/-- Under the asymptotic tetrahedral ratio `N_e = (7 / 6) N_E`, the proposed 3D directed-area
algorithm requires `72 N_E` additions and `(79 / 2) N_E = 39.5 N_E` multiplications. -/
theorem propDirAreaGrid3D_asymptotic_eq (N_E : ℚ) :
    propDirAreaGrid3D N_E ((7 / 6) * N_E) = ⟨72 * N_E, (79 / 2) * N_E⟩ := by
  ext
  · simp only [propDirAreaGrid3D_eq]
  · simp only [propDirAreaGrid3D_eq]
    ring

/-- For `0 < N_E`, the proposed 3D directed-area algorithm achieves strictly more than a `2×`
reduction in additions against the exact traditional count (`144 N_E < 207 N_E`). -/
theorem two_mul_propDirAreaGrid3D_adds_lt_trad {N_E : ℚ} (hNE : 0 < N_E) :
    2 * (propDirAreaGrid3D N_E ((7 / 6) * N_E)).adds <
      (tradDirAreaGrid3D N_E ((7 / 6) * N_E)).adds := by
  rw [propDirAreaGrid3D_asymptotic_eq, tradDirAreaGrid3D_asymptotic_eq]
  linarith

/-- For `0 < N_E`, the proposed 3D directed-area algorithm also achieves strictly more than a `2×`
reduction in additions against the reported `205 N_E` count (`144 N_E < 205 N_E`). -/
theorem two_mul_propDirAreaGrid3D_adds_lt_table1 {N_E : ℚ} (hNE : 0 < N_E) :
    2 * (propDirAreaGrid3D N_E ((7 / 6) * N_E)).adds < 205 * N_E := by
  rw [propDirAreaGrid3D_asymptotic_eq]
  linarith

/-- For `0 < N_E`, the proposed 3D directed-area algorithm achieves strictly more than a `3×`
reduction in multiplications against the exact traditional count (`118.5 N_E < 132.5 N_E`). -/
theorem three_mul_propDirAreaGrid3D_muls_lt_trad {N_E : ℚ} (hNE : 0 < N_E) :
    3 * (propDirAreaGrid3D N_E ((7 / 6) * N_E)).muls <
      (tradDirAreaGrid3D N_E ((7 / 6) * N_E)).muls := by
  rw [propDirAreaGrid3D_asymptotic_eq, tradDirAreaGrid3D_asymptotic_eq]
  linarith

/-- For `0 < N_E`, the proposed 3D directed-area algorithm also achieves strictly more than a `3×`
reduction in multiplications against the reported `(259 / 2) N_E = 129.5 N_E` count. -/
theorem three_mul_propDirAreaGrid3D_muls_lt_table1 {N_E : ℚ} (hNE : 0 < N_E) :
    3 * (propDirAreaGrid3D N_E ((7 / 6) * N_E)).muls < (259 / 2) * N_E := by
  rw [propDirAreaGrid3D_asymptotic_eq]
  linarith

/-- Exact asymptotic addition speedup ratio `207 / 72 = 23 / 8` of the proposed 3D directed-area
algorithm for `0 < N_E`. -/
theorem tradDirAreaGrid3D_adds_div_prop_asymptotic {N_E : ℚ} (hNE : 0 < N_E) :
    (tradDirAreaGrid3D N_E ((7 / 6) * N_E)).adds /
      (propDirAreaGrid3D N_E ((7 / 6) * N_E)).adds = 23 / 8 := by
  have hNE_ne : N_E ≠ 0 := ne_of_gt hNE
  rw [tradDirAreaGrid3D_asymptotic_eq, propDirAreaGrid3D_asymptotic_eq]
  dsimp only
  field_simp
  norm_num

/-- Exact asymptotic multiplication speedup ratio `(265 / 2) / (79 / 2) = 265 / 79` of the
proposed 3D directed-area algorithm for `0 < N_E`. -/
theorem tradDirAreaGrid3D_muls_div_prop_asymptotic {N_E : ℚ} (hNE : 0 < N_E) :
    (tradDirAreaGrid3D N_E ((7 / 6) * N_E)).muls /
      (propDirAreaGrid3D N_E ((7 / 6) * N_E)).muls = 265 / 79 := by
  have hNE_ne : N_E ≠ 0 := ne_of_gt hNE
  rw [tradDirAreaGrid3D_asymptotic_eq, propDirAreaGrid3D_asymptotic_eq]
  dsimp only
  field_simp

/-- Local vertices of an `(n + 1)`-vertex simplex `elem : Fin (n + 1) → V` whose opposite face
directed-area vector is required when every edge `{a, c}` is oriented from its smaller endpoint to
its larger endpoint (`elem a < elem c`). -/
def orderedSimplexSourceVertices {V : Type*} [LinearOrder V] {n : ℕ}
    (elem : Fin (n + 1) → V) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun a ↦ ∃ c : Fin (n + 1), elem a < elem c

/-- Local vertices of a triangle `elem : Fin 3 → V` whose opposite edge normal is required when
every edge `{a, c}` is oriented from `min` to `max` (`elem a < elem c`). -/
def orderedTriSourceVertices {V : Type*} [LinearOrder V] (elem : Fin 3 → V) :
    Finset (Fin 3) :=
  Finset.univ.filter fun a ↦ ∃ c : Fin 3, elem a < elem c

/-- Local vertices of a tetrahedron `elem : Fin 4 → V` whose opposite triangular face normal is
required when every edge `{a, c}` is oriented from `min` to `max` (`elem a < elem c`). -/
def orderedTetSourceVertices {V : Type*} [LinearOrder V] (elem : Fin 4 → V) :
    Finset (Fin 4) :=
  Finset.univ.filter fun a ↦ ∃ c : Fin 4, elem a < elem c

theorem orderedSimplexSourceVertices_def {V : Type*} [LinearOrder V] {n : ℕ}
    (elem : Fin (n + 1) → V) :
    orderedSimplexSourceVertices elem =
      Finset.univ.filter fun a ↦ ∃ c : Fin (n + 1), elem a < elem c := by rfl

theorem orderedTriSourceVertices_def {V : Type*} [LinearOrder V] (elem : Fin 3 → V) :
    orderedTriSourceVertices elem =
      Finset.univ.filter fun a ↦ ∃ c : Fin 3, elem a < elem c := by rfl

theorem orderedTetSourceVertices_def {V : Type*} [LinearOrder V] (elem : Fin 4 → V) :
    orderedTetSourceVertices elem =
      Finset.univ.filter fun a ↦ ∃ c : Fin 4, elem a < elem c := by rfl

@[simp, grind =]
theorem mem_orderedSimplexSourceVertices_iff {V : Type*} [LinearOrder V] {n : ℕ}
    (elem : Fin (n + 1) → V) (a : Fin (n + 1)) :
    a ∈ orderedSimplexSourceVertices elem ↔ ∃ c : Fin (n + 1), elem a < elem c := by
  simp [orderedSimplexSourceVertices_def]

@[simp, grind =]
theorem mem_orderedTriSourceVertices_iff {V : Type*} [LinearOrder V]
    (elem : Fin 3 → V) (a : Fin 3) :
    a ∈ orderedTriSourceVertices elem ↔ ∃ c : Fin 3, elem a < elem c := by
  simp [orderedTriSourceVertices_def]

@[simp, grind =]
theorem mem_orderedTetSourceVertices_iff {V : Type*} [LinearOrder V]
    (elem : Fin 4 → V) (a : Fin 4) :
    a ∈ orderedTetSourceVertices elem ↔ ∃ c : Fin 4, elem a < elem c := by
  simp [orderedTetSourceVertices_def]

/-- In any `(n + 1)`-simplex with pairwise distinct vertices in a linearly ordered node set `V`,
orienting every edge from its smaller vertex to its larger vertex requires opposite-face normals at
exactly `n` of the `n + 1` vertices (all except the unique maximum vertex). -/
theorem card_orderedSimplexSourceVertices_eq {V : Type*} [LinearOrder V] {n : ℕ}
    {elem : Fin (n + 1) → V} (hinj : Function.Injective elem) :
    (orderedSimplexSourceVertices elem).card = n := by
  let vals : Finset V := Finset.univ.image elem
  have hvals : vals.Nonempty := Finset.univ_nonempty.image elem
  obtain ⟨amax, _, hamax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals)
  have hle_amax : ∀ c : Fin (n + 1), elem c ≤ elem amax := by
    intro c
    rw [hamax_eq]
    exact Finset.le_max' vals (elem c) (Finset.mem_image_of_mem elem (Finset.mem_univ c))
  have hset : orderedSimplexSourceVertices elem = Finset.univ.erase amax := by
    ext a
    simp only [mem_orderedSimplexSourceVertices_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨c, hac⟩ rfl
      exact (not_lt_of_ge (hle_amax c)) hac
    · intro hne
      exact ⟨amax, lt_of_le_of_ne (hle_amax a) (hinj.ne hne)⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ amax), Finset.card_fin]
  omega

/-- In any non-degenerate vertex-numbered triangle (`hinj : Function.Injective elem`) with edges
oriented from smaller to larger node index, exactly `2` opposite-edge normals are needed per
element. -/
theorem card_orderedTriSourceVertices_eq_two {V : Type*} [LinearOrder V]
    {elem : Fin 3 → V} (hinj : Function.Injective elem) :
    (orderedTriSourceVertices elem).card = 2 :=
  card_orderedSimplexSourceVertices_eq (n := 2) hinj

/-- In any non-degenerate vertex-numbered tetrahedron (`hinj : Function.Injective elem`) with edges
oriented from smaller to larger node index, exactly `3` opposite-face directed-area vectors are
needed across all `6` edges of the element. -/
theorem card_orderedTetSourceVertices_eq_three {V : Type*} [LinearOrder V]
    {elem : Fin 4 → V} (hinj : Function.Injective elem) :
    (orderedTetSourceVertices elem).card = 3 :=
  card_orderedSimplexSourceVertices_eq (n := 3) hinj

/-- Sharpness of the injectivity hypothesis in `card_orderedTetSourceVertices_eq_three`: on a
degenerate constant map `fun _ ↦ v`, no strict edge orientation occurs and `0 ≠ 3` source vertices
exist. -/
theorem orderedTetSourceVertices_const_eq_empty {V : Type*} [LinearOrder V] (v : V) :
    orderedTetSourceVertices (fun _ : Fin 4 ↦ v) = ∅ := by
  ext a
  simp

/-- Per-element operation count in 3D when the `3` distinct opposite-face vectors `2 n_j^E` of an
ordered tetrahedron are computed once per element and accumulated across all `6` edges (`45`
additions and `18` multiplications per element). -/
def propDirAreaReuseElem3D : OpCount :=
  (3 : ℚ) • propDirAreaScaledNormal3D + (6 : ℚ) • propDirAreaAccum3D

theorem propDirAreaReuseElem3D_def :
    propDirAreaReuseElem3D = (3 : ℚ) • propDirAreaScaledNormal3D + (6 : ℚ) • propDirAreaAccum3D :=
  by rfl

@[simp, grind =]
theorem propDirAreaReuseElem3D_eq : propDirAreaReuseElem3D = ⟨45, 18⟩ := by
  ext <;> norm_num [propDirAreaReuseElem3D_def, propDirAreaScaledNormal3D_def,
    propDirAreaAccum3D_def]

/-! ### 4. Two- and Three-Dimensional Median Dual-Volume Complexity -/

/-- Total grid operation count of the 2D element-based dual-volume algorithm for `N_E` triangles
and `N_v` nodes: `5 N_E` additions and `2 N_E + N_v` multiplications. -/
def elmDualVolGrid2D (N_E N_v : ℚ) : OpCount := ⟨5 * N_E, 2 * N_E + N_v⟩

/-- Total grid operation count of the 2D edge-based dual-volume algorithm for `N_e` edges and `N_v`
nodes: `3 N_e` additions and `2 N_e + N_v` multiplications. -/
def edgeDualVolGrid2D (N_e N_v : ℚ) : OpCount := ⟨3 * N_e, 2 * N_e + N_v⟩

theorem elmDualVolGrid2D_def (N_E N_v : ℚ) :
    elmDualVolGrid2D N_E N_v = ⟨5 * N_E, 2 * N_E + N_v⟩ := by rfl
theorem edgeDualVolGrid2D_def (N_e N_v : ℚ) :
    edgeDualVolGrid2D N_e N_v = ⟨3 * N_e, 2 * N_e + N_v⟩ := by rfl

@[simp, grind =]
theorem elmDualVolGrid2D_adds (N_E N_v : ℚ) : (elmDualVolGrid2D N_E N_v).adds = 5 * N_E := by rfl
@[simp, grind =]
theorem elmDualVolGrid2D_muls (N_E N_v : ℚ) :
    (elmDualVolGrid2D N_E N_v).muls = 2 * N_E + N_v := by rfl
@[simp, grind =]
theorem edgeDualVolGrid2D_adds (N_e N_v : ℚ) : (edgeDualVolGrid2D N_e N_v).adds = 3 * N_e := by rfl
@[simp, grind =]
theorem edgeDualVolGrid2D_muls (N_e N_v : ℚ) :
    (edgeDualVolGrid2D N_e N_v).muls = 2 * N_e + N_v := by rfl

/-- Under the 2D interior triangular-grid relation `N_v = (1 / 2) N_E`, the element-based
dual-volume algorithm requires `5 N_E` additions and `(5 / 2) N_E = 2.5 N_E` multiplications. -/
theorem elmDualVolGrid2D_asymptotic_eq (N_E : ℚ) :
    elmDualVolGrid2D N_E ((1 / 2) * N_E) = ⟨5 * N_E, (5 / 2) * N_E⟩ := by
  ext
  · simp only [elmDualVolGrid2D_adds]
  · simp only [elmDualVolGrid2D_muls]
    ring

/-- Under the 2D interior triangular-grid relations `N_e = (3 / 2) N_E` and `N_v = (1 / 2) N_E`,
the edge-based dual-volume algorithm requires `(9 / 2) N_E = 4.5 N_E` additions and
`(7 / 2) N_E = 3.5 N_E` multiplications. -/
theorem edgeDualVolGrid2D_asymptotic_eq (N_E : ℚ) :
    edgeDualVolGrid2D ((3 / 2) * N_E) ((1 / 2) * N_E) = ⟨(9 / 2) * N_E, (7 / 2) * N_E⟩ := by
  ext <;> simp only [edgeDualVolGrid2D_adds, edgeDualVolGrid2D_muls] <;> ring

/-- In 2D (`0 < N_E`), the element-based dual-volume algorithm uses strictly fewer multiplications
than the edge-based algorithm (`2.5 N_E < 3.5 N_E`). -/
theorem elmDualVolGrid2D_muls_lt_edge {N_E : ℚ} (hNE : 0 < N_E) :
    (elmDualVolGrid2D N_E ((1 / 2) * N_E)).muls <
      (edgeDualVolGrid2D ((3 / 2) * N_E) ((1 / 2) * N_E)).muls := by
  simp only [elmDualVolGrid2D_muls, edgeDualVolGrid2D_muls]
  linarith

/-- In 2D (`0 < N_E`), the edge-based dual-volume algorithm uses slightly fewer additions than the
element-based algorithm (`4.5 N_E < 5 N_E`), showing neither algorithm dominates on both counts. -/
theorem edgeDualVolGrid2D_adds_lt_elm {N_E : ℚ} (hNE : 0 < N_E) :
    (edgeDualVolGrid2D ((3 / 2) * N_E) ((1 / 2) * N_E)).adds <
      (elmDualVolGrid2D N_E ((1 / 2) * N_E)).adds := by
  simp only [edgeDualVolGrid2D_adds, elmDualVolGrid2D_adds]
  linarith

/-- Total grid operation count of the 3D element-based dual-volume algorithm for `N_E` tetrahedra
and `N_v` nodes: `12 N_E` additions and `9 N_E + N_v` multiplications. -/
def elmDualVolGrid3D (N_E N_v : ℚ) : OpCount := ⟨12 * N_E, 9 * N_E + N_v⟩

/-- Total grid operation count of the 3D edge-based dual-volume algorithm for `N_e` edges and `N_v`
nodes: `5 N_e` additions and `3 N_e + N_v` multiplications. -/
def edgeDualVolGrid3D (N_e N_v : ℚ) : OpCount := ⟨5 * N_e, 3 * N_e + N_v⟩

theorem elmDualVolGrid3D_def (N_E N_v : ℚ) :
    elmDualVolGrid3D N_E N_v = ⟨12 * N_E, 9 * N_E + N_v⟩ := by rfl
theorem edgeDualVolGrid3D_def (N_e N_v : ℚ) :
    edgeDualVolGrid3D N_e N_v = ⟨5 * N_e, 3 * N_e + N_v⟩ := by rfl

@[simp, grind =]
theorem elmDualVolGrid3D_adds (N_E N_v : ℚ) : (elmDualVolGrid3D N_E N_v).adds = 12 * N_E := by rfl
@[simp, grind =]
theorem elmDualVolGrid3D_muls (N_E N_v : ℚ) :
    (elmDualVolGrid3D N_E N_v).muls = 9 * N_E + N_v := by rfl
@[simp, grind =]
theorem edgeDualVolGrid3D_adds (N_e N_v : ℚ) : (edgeDualVolGrid3D N_e N_v).adds = 5 * N_e := by rfl
@[simp, grind =]
theorem edgeDualVolGrid3D_muls (N_e N_v : ℚ) :
    (edgeDualVolGrid3D N_e N_v).muls = 3 * N_e + N_v := by rfl

/-- Under the 3D asymptotic tetrahedral relation `N_v = (1 / 6) N_E`, the element-based dual-volume
algorithm requires `12 N_E` additions and `(55 / 6) N_E ≈ 9.2 N_E` multiplications. -/
theorem elmDualVolGrid3D_asymptotic_eq (N_E : ℚ) :
    elmDualVolGrid3D N_E ((1 / 6) * N_E) = ⟨12 * N_E, (55 / 6) * N_E⟩ := by
  ext
  · simp only [elmDualVolGrid3D_adds]
  · simp only [elmDualVolGrid3D_muls]
    ring

/-- Under the 3D asymptotic tetrahedral relations `N_e = (7 / 6) N_E` and `N_v = (1 / 6) N_E`, the
edge-based dual-volume algorithm requires `(35 / 6) N_E ≈ 5.8 N_E` additions and
`(11 / 3) N_E ≈ 3.7 N_E` multiplications. -/
theorem edgeDualVolGrid3D_asymptotic_eq (N_E : ℚ) :
    edgeDualVolGrid3D ((7 / 6) * N_E) ((1 / 6) * N_E) = ⟨(35 / 6) * N_E, (11 / 3) * N_E⟩ := by
  ext <;> simp only [edgeDualVolGrid3D_adds, edgeDualVolGrid3D_muls] <;> ring

/-- In 3D (`0 < N_E`), the edge-based dual-volume algorithm achieves strictly more than a `2×`
reduction in additions relative to the element-based algorithm (`(35 / 3) N_E < 12 N_E`). -/
theorem two_mul_edgeDualVolGrid3D_adds_lt_elm {N_E : ℚ} (hNE : 0 < N_E) :
    2 * (edgeDualVolGrid3D ((7 / 6) * N_E) ((1 / 6) * N_E)).adds <
      (elmDualVolGrid3D N_E ((1 / 6) * N_E)).adds := by
  simp only [edgeDualVolGrid3D_adds, elmDualVolGrid3D_adds]
  linarith

/-- In 3D (`0 < N_E`), the edge-based dual-volume algorithm achieves strictly more than a `2×`
reduction in multiplications relative to the element-based algorithm
(`(22 / 3) N_E < (55 / 6) N_E`). -/
theorem two_mul_edgeDualVolGrid3D_muls_lt_elm {N_E : ℚ} (hNE : 0 < N_E) :
    2 * (edgeDualVolGrid3D ((7 / 6) * N_E) ((1 / 6) * N_E)).muls <
      (elmDualVolGrid3D N_E ((1 / 6) * N_E)).muls := by
  simp only [edgeDualVolGrid3D_muls, elmDualVolGrid3D_muls]
  linarith

/-- For `0 < N_E`, the exact asymptotic multiplication ratio of the 3D element-based to edge-based
dual-volume algorithm is `((55 / 6) N_E) / ((11 / 3) N_E) = 5 / 2`. -/
theorem elmDualVolGrid3D_muls_div_edge_asymptotic {N_E : ℚ} (hNE : 0 < N_E) :
    (elmDualVolGrid3D N_E ((1 / 6) * N_E)).muls /
      (edgeDualVolGrid3D ((7 / 6) * N_E) ((1 / 6) * N_E)).muls = 5 / 2 := by
  have hNE_ne : N_E ≠ 0 := ne_of_gt hNE
  rw [elmDualVolGrid3D_asymptotic_eq, edgeDualVolGrid3D_asymptotic_eq]
  dsimp only
  field_simp
  norm_num

/-- For `0 < N_E`, the exact asymptotic addition ratio of the 3D element-based to edge-based
dual-volume algorithm is `(12 N_E) / ((35 / 6) N_E) = 72 / 35`. -/
theorem elmDualVolGrid3D_adds_div_edge_asymptotic {N_E : ℚ} (hNE : 0 < N_E) :
    (elmDualVolGrid3D N_E ((1 / 6) * N_E)).adds /
      (edgeDualVolGrid3D ((7 / 6) * N_E) ((1 / 6) * N_E)).adds = 72 / 35 := by
  have hNE_ne : N_E ≠ 0 := ne_of_gt hNE
  rw [elmDualVolGrid3D_asymptotic_eq, edgeDualVolGrid3D_asymptotic_eq]
  dsimp only
  field_simp
  norm_num

/-! ### 5. Deforming-Grid Multi-Step Metric Scaling & Numerical Benchmark Grids -/

/-- Cumulative grid-metric recomputation cost across `steps` physical time steps in a deforming-grid
simulation with per-step cost `stepCost`. -/
def multiStepMetricTime (steps : ℕ) (stepCost : ℚ) : ℚ := (steps : ℚ) * stepCost

theorem multiStepMetricTime_def (steps : ℕ) (stepCost : ℚ) :
    multiStepMetricTime steps stepCost = (steps : ℚ) * stepCost := by rfl

@[simp, grind =]
theorem multiStepMetricTime_apply (steps : ℕ) (stepCost : ℚ) :
    multiStepMetricTime steps stepCost = (steps : ℚ) * stepCost := by rfl

/-- Additivity of cumulative deforming-grid metric cost across consecutive step blocks. -/
theorem multiStepMetricTime_add_steps (m n : ℕ) (stepCost : ℚ) :
    multiStepMetricTime (m + n) stepCost =
      multiStepMetricTime m stepCost + multiStepMetricTime n stepCost := by
  simp [Nat.cast_add, add_mul]

/-- Cumulative time saved over `steps` deforming-grid steps equals `steps` times the per-step time
saving. -/
theorem multiStepMetricTime_sub_cost (steps : ℕ) (c_trad c_prop : ℚ) :
    multiStepMetricTime steps c_trad - multiStepMetricTime steps c_prop =
      multiStepMetricTime steps (c_trad - c_prop) := by
  simp [mul_sub]

/-- Strict per-step cost reduction (`c_prop < c_trad`) lifts to strict cumulative cost reduction
over any positive number of deforming-grid time steps (`0 < steps`). -/
theorem multiStepMetricTime_lt_of_lt {steps : ℕ} {c_prop c_trad : ℚ}
    (hsteps : 0 < steps) (hcost : c_prop < c_trad) :
    multiStepMetricTime steps c_prop < multiStepMetricTime steps c_trad := by
  have hsteps_q : (0 : ℚ) < (steps : ℚ) := Nat.cast_pos.mpr hsteps
  simp only [multiStepMetricTime_apply]
  exact mul_lt_mul_of_pos_left hcost hsteps_q

/-- Strict positivity of cumulative deforming-grid metric cost when both `steps` and `stepCost`
are strictly positive. -/
theorem multiStepMetricTime_pos {steps : ℕ} {stepCost : ℚ}
    (hsteps : 0 < steps) (hcost : 0 < stepCost) :
    0 < multiStepMetricTime steps stepCost := by
  simp only [multiStepMetricTime_apply]
  exact mul_pos (Nat.cast_pos.mpr hsteps) hcost

/-- Scale invariance of the relative speedup ratio across any positive number of deforming-grid
time steps (`0 < steps`, `0 < c_prop`). -/
theorem multiStepMetricTime_div_eq {steps : ℕ} (c_trad : ℚ) {c_prop : ℚ}
    (hsteps : 0 < steps) (hc : 0 < c_prop) :
    multiStepMetricTime steps c_trad / multiStepMetricTime steps c_prop = c_trad / c_prop := by
  have hsteps_ne : (steps : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hsteps)
  have hc_ne : c_prop ≠ 0 := ne_of_gt hc
  simp only [multiStepMetricTime_apply]
  rw [div_eq_div_iff (mul_ne_zero hsteps_ne hc_ne) hc_ne]
  ring

/-- Over `1,000` physical time steps on a deforming tetrahedral grid with `100,663,296` elements,
recomputing the directed-area vectors takes `29.22 × 1000 = 29,220` seconds under the traditional
algorithm versus `13.5 × 1000 = 13,500` seconds under the proposed algorithm. -/
theorem multiStepMetricTime_tet_thousand_steps :
    multiStepMetricTime 1000 (2922 / 100) = 29220 ∧
      multiStepMetricTime 1000 (135 / 10) = 13500 := by
  norm_num

/-- Expressed in hours (`3,600` seconds per hour), the `1,000`-step proposed tetrahedral metric
recomputation time equals `15 / 4 = 3.75` hours, saving `15,720` seconds relative to `29,220`
seconds. -/
theorem multiStepMetricTime_tet_thousand_steps_hours :
    multiStepMetricTime 1000 (135 / 10) / 3600 = 15 / 4 ∧
      multiStepMetricTime 1000 (2922 / 100) - multiStepMetricTime 1000 (135 / 10) = 15720 := by
  norm_num

/-- Structural verification of the two structured benchmark meshes used in the timing experiments:
a `256 × 256`-node unit-square grid split into `2 × 255² = 130,050` triangles (`65,536` nodes), and
a `257 × 257 × 257`-node unit-cube grid split into `6 × 256³ = 100,663,296` tetrahedra
(`16,974,593` nodes), with strictly smaller operation counts for the proposed 2D and 3D algorithms
on these concrete non-degenerate grid sizes. -/
theorem benchmark_grid_dimensions :
    (256 : ℕ) ^ 2 = 65536 ∧
      2 * (255 : ℕ) ^ 2 = 130050 ∧
      (257 : ℕ) ^ 3 = 16974593 ∧
      6 * (256 : ℕ) ^ 3 = 100663296 ∧
      (propDirAreaGrid2D 130050).muls < (tradDirAreaGrid2D 130050).muls ∧
      3 * (propDirAreaGrid3D 100663296 ((7 / 6) * 100663296)).muls <
        (tradDirAreaGrid3D 100663296 ((7 / 6) * 100663296)).muls := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact propDirAreaGrid2D_muls_lt_trad (by norm_num)
  · exact three_mul_propDirAreaGrid3D_muls_lt_trad (by norm_num)

end Papers.arxiv_2502_00778
