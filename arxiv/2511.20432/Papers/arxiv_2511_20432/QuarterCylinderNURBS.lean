module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Yang, Ye Ji, Matthias Möller, Can
   Ayas, "Efficient thermal simulation in metal additive manufacturing via semi-analytical
   isogeometric analysis", arXiv:2511.20432, https://arxiv.org/abs/2511.20432. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.KnotVector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quarter-Cylinder Benchmark NURBS Geometry (`arXiv:2511.20432`)

Formalization of the 3D NURBS parameterization and geometric invariants for the single-heat-source
benchmark part in `arXiv:2511.20432` (Yang, Ji, Möller, and Ayas, Section 3.1): a `[0, 2]^3` cubic
domain in `EuclideanSpace ℝ (Fin 3)` with a quarter-cylinder of radius `1` centered at `(2, 0)`
removed. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Knot vectors and regularity**: `xiKnotVector`, `etaKnotVector`, `zetaKnotVector`, expanded
   sequences `xiKnotSeq` and `etaKnotSeq`, admissibility, openness, basis count `5`, and $C^0$
   regularity (`knotRegularity = 0`) at `ξ = 1 / 2`.
2. **Control net and weights**: `quarterCylinderArcCtrl`, `quarterCylinderOuterCtrl`,
   `quarterCylinderCtrl3D`, and `quarterCylinderWeights = ![1, cos (π / 8), 1, cos (π / 8), 1]`.
3. **Closed-form basis and NURBS maps**: quadratic Bernstein formulas for
   `BSpline.basis xiKnotSeq 2` and `xiClampedBasis`, `etaClampedBasis`, `quarterCylinderArcPoint`,
   `quarterCylinderOuterPoint`, `quarterCylinderTopSurface`, `quarterCylinderSolid`, and
   tensor-product NURBS identifications.
4. **Geometric theorems**: quarter-circle locus `(x - 2)^2 + y^2 = 1` on `z = 2`, outer-boundary
   segments, cube and exterior-cylinder containment (`↔ η = 0`), and exact distance `1 / 10`
   (`100 μm`) from `benchmarkLaserSource` to the arc.

## Main declarations

* `xiKnotVector`, `etaKnotVector`, `zetaKnotVector`, `xiKnotSeq`, `etaKnotSeq`,
  `xiKnotSeq_eq_expandedKnot`, `xiKnotVector_isAdmissible`, `xiKnotVector_isOpen`,
  `xiKnotVector_numBasis`, `xiKnotVector_mid_regularity`
* `quarterCylinderArcCtrl`, `quarterCylinderOuterCtrl`, `quarterCylinderCtrl3D`,
  `quarterCylinderWeights`, `quarterCylinderWeights_pos`, `cos_pi_div_eight_sq`
* `xiClampedBasis`, `etaClampedBasis`, `xiBasis_eq_on_Ico_left`, `xiBasis_eq_on_Ico_right`,
  `xiClampedBasis_eq_on_Icc_left`, `xiClampedBasis_eq_on_Icc_right`, `etaClampedBasis_eq`
* `quarterCylinderArcPoint`, `quarterCylinderOuterPoint`, `quarterCylinderTopSurface`,
  `quarterCylinderSolid`, `quarterCylinderSolid_eq_tensorNURBS`
* `quarterCylinderArcPoint_on_circle`, `quarterCylinderArcPoint_eval`,
  `quarterCylinderOuterPoint_eval`, `quarterCylinderOuterPoint_image_left`,
  `quarterCylinderOuterPoint_image_right`, `quarterCylinderSolid_mem_benchmark_domain`,
  `benchmarkLaserSource`, `benchmarkLaserSource_distance_to_arc`

## Source correspondence

`elsarticle-template-num.tex`, Section 3.1: lines 466–492 and 608.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_20432

private theorem euclid3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext d; fin_cases d <;> assumption

/-! ### 1. Knot Vectors and Canonical Expanded Sequences -/

/-- Quadratic two-span knot vector `Ξ = {0, 0, 0, 0.5, 0.5, 1, 1, 1}` along `ξ`. -/
noncomputable def xiKnotVector : BSpline.KnotVector where
  numIntervals := 2; knot := ![0, 1 / 2, 1]; mult := ![3, 2, 3]; degree := 2

/-- Definitional formula for `xiKnotVector`. -/
theorem xiKnotVector_def : xiKnotVector = ⟨2, ![0, 1 / 2, 1], ![3, 2, 3], 2⟩ := rfl

/-- Linear single-span knot vector `H = {0, 0, 1, 1}` along `η`. -/
def etaKnotVector : BSpline.KnotVector where
  numIntervals := 1; knot := ![0, 1]; mult := ![2, 2]; degree := 1

/-- Definitional formula for `etaKnotVector`. -/
theorem etaKnotVector_def : etaKnotVector = ⟨1, ![0, 1], ![2, 2], 1⟩ := rfl

/-- Linear single-span knot vector `Z = {0, 0, 1, 1}` along `ζ`. -/
def zetaKnotVector : BSpline.KnotVector where
  numIntervals := 1; knot := ![0, 1]; mult := ![2, 2]; degree := 1

/-- Definitional formula for `zetaKnotVector`. -/
theorem zetaKnotVector_def : zetaKnotVector = ⟨1, ![0, 1], ![2, 2], 1⟩ := rfl

/-- Expanded knot sequence for `Ξ`, extending `![0, 0, 0, 1 / 2, 1 / 2, 1, 1, 1]` by `1`. -/
noncomputable def xiKnotSeq (k : ℕ) : ℝ :=
  if hk : k < 8 then (![0, 0, 0, 1 / 2, 1 / 2, 1, 1, 1] : Fin 8 → ℝ) ⟨k, hk⟩ else 1

/-- Definitional formula for `xiKnotSeq`. -/
theorem xiKnotSeq_def (k : ℕ) :
    xiKnotSeq k =
      if hk : k < 8 then (![0, 0, 0, 1 / 2, 1 / 2, 1, 1, 1] : Fin 8 → ℝ) ⟨k, hk⟩ else 1 := rfl

/-- Piecewise characterization of `xiKnotSeq`. -/
@[simp, grind =]
theorem xiKnotSeq_apply (k : ℕ) :
    xiKnotSeq k = if k < 3 then 0 else if k < 5 then 1 / 2 else 1 := by
  rw [xiKnotSeq_def]
  rcases Nat.lt_or_ge k 8 with hk | hk
  · interval_cases k <;> simp
  · have h3 : ¬ k < 3 := by omega
    have h5 : ¬ k < 5 := by omega
    simp [hk, h3, h5]

/-- Monotonicity of `xiKnotSeq`. -/
theorem xiKnotSeq_monotone : Monotone xiKnotSeq := by
  intro a b hab; simp only [xiKnotSeq_apply]
  split_ifs <;> first | exact le_rfl | (norm_num; done) | omega

/-- Expanded knot sequence for `H` and `Z`, extending `![0, 0, 1, 1]` by `1`. -/
def etaKnotSeq (k : ℕ) : ℝ :=
  if hk : k < 4 then (![0, 0, 1, 1] : Fin 4 → ℝ) ⟨k, hk⟩ else 1

/-- Definitional formula for `etaKnotSeq`. -/
theorem etaKnotSeq_def (k : ℕ) :
    etaKnotSeq k =
      if hk : k < 4 then (![0, 0, 1, 1] : Fin 4 → ℝ) ⟨k, hk⟩ else 1 := rfl

/-- Piecewise characterization of `etaKnotSeq`. -/
@[simp, grind =]
theorem etaKnotSeq_apply (k : ℕ) : etaKnotSeq k = if k < 2 then 0 else 1 := by
  rw [etaKnotSeq_def]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> simp
  · have h2 : ¬ k < 2 := by omega
    simp [hk, h2]

/-- Monotonicity of `etaKnotSeq`. -/
theorem etaKnotSeq_monotone : Monotone etaKnotSeq := by
  intro a b hab; simp only [etaKnotSeq_apply]
  split_ifs <;> first | exact le_rfl | (norm_num; done) | omega

/-- Admissibility of `xiKnotVector`. -/
theorem xiKnotVector_isAdmissible : xiKnotVector.IsAdmissible := by
  rw [BSpline.KnotVector.isAdmissible_iff]
  refine ⟨by norm_num [xiKnotVector], fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [xiKnotVector]; norm_num at *
  · fin_cases i <;> simp [xiKnotVector]
  · fin_cases i <;> simp [xiKnotVector]

/-- Openness of `xiKnotVector`. -/
theorem xiKnotVector_isOpen : xiKnotVector.IsOpen := by
  rw [BSpline.KnotVector.isOpen_iff]
  refine ⟨xiKnotVector_isAdmissible, by simp [xiKnotVector], by simp [xiKnotVector],
    fun i hi0 hi2 ↦ ?_⟩
  have hi1 : i.val = 1 := by change i.val < 2 at hi2; omega
  have hi_eq : i = ⟨1, by dsimp [xiKnotVector]; omega⟩ := Fin.ext hi1
  rw [hi_eq]; simp [xiKnotVector]

/-- `xiKnotVector` generates `5` quadratic B-spline basis functions. -/
theorem xiKnotVector_numBasis : xiKnotVector.numBasis = 5 := by
  have htot : xiKnotVector.totalKnots = ∑ i : Fin 3, (![3, 2, 3] : Fin 3 → ℕ) i := rfl
  rw [BSpline.KnotVector.numBasis_def, htot, Fin.sum_univ_three]; norm_num [xiKnotVector]

/-- At `ξ = 1 / 2` (breakpoint `1`), `xiKnotVector` has regularity `0` ($C^0$ continuity). -/
theorem xiKnotVector_mid_regularity : xiKnotVector.knotRegularity 1 = 0 := by
  rw [BSpline.KnotVector.knotRegularity_def]; simp [xiKnotVector]

/-- `xiKnotSeq` agrees everywhere with `xiKnotVector.expandedKnot`. -/
theorem xiKnotSeq_eq_expandedKnot (k : ℕ) :
    xiKnotSeq k = xiKnotVector.expandedKnot k := by
  have hc0 : xiKnotVector.cumMult 0 = 3 := by
    rw [BSpline.KnotVector.cumMult_zero]; simp [xiKnotVector]
  have hp1 : xiKnotVector.prevCumMult 1 = 3 :=
    (xiKnotVector.prevCumMult_succ ⟨0, Nat.zero_lt_two⟩).trans hc0
  have hc1 : xiKnotVector.cumMult 1 = 5 := by
    rw [← xiKnotVector.prevCumMult_add_mult 1, hp1]; simp [xiKnotVector]
  have hp2 : xiKnotVector.prevCumMult 2 = 5 :=
    (xiKnotVector.prevCumMult_succ ⟨1, Nat.one_lt_two⟩).trans hc1
  have hc2 : xiKnotVector.cumMult 2 = 8 := by
    rw [← xiKnotVector.prevCumMult_add_mult 2, hp2]; simp [xiKnotVector]
  have htot : xiKnotVector.totalKnots = 8 := (BSpline.KnotVector.cumMult_last _).symm.trans hc2
  rw [xiKnotSeq_apply]
  split_ifs with hk3 hk5
  · simpa [xiKnotVector] using (xiKnotVector.expandedKnot_eq_of_mem_block (i := 0)
      (by rw [BSpline.KnotVector.prevCumMult_zero]; exact Nat.zero_le k)
      (by rw [hc0]; exact hk3)).symm
  · simpa [xiKnotVector] using (xiKnotVector.expandedKnot_eq_of_mem_block (i := 1)
      (by rw [hp1]; omega) (by rw [hc1]; exact hk5)).symm
  · by_cases hk8 : k < 8
    · simpa [xiKnotVector] using (xiKnotVector.expandedKnot_eq_of_mem_block (i := 2)
        (by rw [hp2]; omega) (by rw [hc2]; exact hk8)).symm
    · simpa [xiKnotVector] using
        (xiKnotVector.expandedKnot_eq_last_of_ge (by rw [htot]; omega)).symm

/-- `xiKnotSeq` agrees with `xiKnotVector.expandedKnot` on `Fin 8`. -/
theorem xiKnotSeq_eq_expandedKnot_fin8 (k : Fin 8) :
    xiKnotSeq k.1 = xiKnotVector.expandedKnot k.1 :=
  xiKnotSeq_eq_expandedKnot k.1

/-- Admissibility of `etaKnotVector`. -/
theorem etaKnotVector_isAdmissible : etaKnotVector.IsAdmissible := by
  rw [BSpline.KnotVector.isAdmissible_iff]
  refine ⟨by norm_num [etaKnotVector], fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [etaKnotVector]
  · fin_cases i <;> simp [etaKnotVector]
  · fin_cases i <;> simp [etaKnotVector]

/-- Openness of `etaKnotVector`. -/
theorem etaKnotVector_isOpen : etaKnotVector.IsOpen := by
  rw [BSpline.KnotVector.isOpen_iff]
  refine ⟨etaKnotVector_isAdmissible, by simp [etaKnotVector], by simp [etaKnotVector],
    fun i _ hi1 ↦ by change i.val < 1 at hi1; omega⟩

/-- Basis function count `2` for `etaKnotVector`. -/
theorem etaKnotVector_numBasis : etaKnotVector.numBasis = 2 := by
  have htot : etaKnotVector.totalKnots = ∑ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i := rfl
  rw [BSpline.KnotVector.numBasis_def, htot, Fin.sum_univ_two]; norm_num [etaKnotVector]

/-- Admissibility of `zetaKnotVector`. -/
theorem zetaKnotVector_isAdmissible : zetaKnotVector.IsAdmissible := etaKnotVector_isAdmissible

/-- Openness of `zetaKnotVector`. -/
theorem zetaKnotVector_isOpen : zetaKnotVector.IsOpen := etaKnotVector_isOpen

/-- Basis function count `2` for `zetaKnotVector`. -/
theorem zetaKnotVector_numBasis : zetaKnotVector.numBasis = 2 := etaKnotVector_numBasis

/-- `etaKnotSeq` agrees everywhere with `etaKnotVector.expandedKnot`. -/
theorem etaKnotSeq_eq_expandedKnot (k : ℕ) :
    etaKnotSeq k = etaKnotVector.expandedKnot k := by
  have hc0 : etaKnotVector.cumMult 0 = 2 := by
    rw [BSpline.KnotVector.cumMult_zero]; simp [etaKnotVector]
  have hp1 : etaKnotVector.prevCumMult 1 = 2 :=
    (etaKnotVector.prevCumMult_succ ⟨0, Nat.zero_lt_one⟩).trans hc0
  have hc1 : etaKnotVector.cumMult 1 = 4 := by
    rw [← etaKnotVector.prevCumMult_add_mult 1, hp1]; simp [etaKnotVector]
  have htot : etaKnotVector.totalKnots = 4 := (BSpline.KnotVector.cumMult_last _).symm.trans hc1
  rw [etaKnotSeq_apply]
  split_ifs with hk2
  · simpa [etaKnotVector] using (etaKnotVector.expandedKnot_eq_of_mem_block (i := 0)
      (by rw [BSpline.KnotVector.prevCumMult_zero]; exact Nat.zero_le k)
      (by rw [hc0]; exact hk2)).symm
  · by_cases hk4 : k < 4
    · simpa [etaKnotVector] using (etaKnotVector.expandedKnot_eq_of_mem_block (i := 1)
        (by rw [hp1]; omega) (by rw [hc1]; exact hk4)).symm
    · simpa [etaKnotVector] using
        (etaKnotVector.expandedKnot_eq_last_of_ge (by rw [htot]; omega)).symm

/-! ### 2. Exact Control Net and Circular-Arc NURBS Weights -/

/-- Inner-row control points `B_{i,1}` along the quarter-circle boundary on `x_3 = 2`. -/
noncomputable def quarterCylinderArcCtrl : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 2], !₂[1, Real.sqrt 2 - 1, 2], !₂[2 - Real.sqrt 2 / 2, Real.sqrt 2 / 2, 2],
    !₂[3 - Real.sqrt 2, 1, 2], !₂[2, 1, 2]]

/-- Definitional formula for `quarterCylinderArcCtrl`. -/
theorem quarterCylinderArcCtrl_def :
    quarterCylinderArcCtrl =
      ![!₂[1, 0, 2], !₂[1, Real.sqrt 2 - 1, 2], !₂[2 - Real.sqrt 2 / 2, Real.sqrt 2 / 2, 2],
        !₂[3 - Real.sqrt 2, 1, 2], !₂[2, 1, 2]] := rfl

/-- Outer-row control points `B_{i,2}` along the outer boundary segments on `x_3 = 2`. -/
noncomputable def quarterCylinderOuterCtrl : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 2], !₂[0, 1, 2], !₂[0, 2, 2], !₂[1, 2, 2], !₂[2, 2, 2]]

/-- Definitional formula for `quarterCylinderOuterCtrl`. -/
theorem quarterCylinderOuterCtrl_def :
    quarterCylinderOuterCtrl =
      ![!₂[0, 0, 2], !₂[0, 1, 2], !₂[0, 2, 2], !₂[1, 2, 2], !₂[2, 2, 2]] := rfl

/-- Extruded 3D control net `B_{i,j,k}` (`k = 0` at `x_3 = 0` and `k = 1` at `x_3 = 2`). -/
noncomputable def quarterCylinderCtrl3D (i : Fin 5) (j k : Fin 2) :
    EuclideanSpace ℝ (Fin 3) :=
  let top := if j = 0 then quarterCylinderArcCtrl i else quarterCylinderOuterCtrl i
  !₂[top 0, top 1, if k = 0 then 0 else 2]

/-- Definitional formula for `quarterCylinderCtrl3D`. -/
theorem quarterCylinderCtrl3D_def (i : Fin 5) (j k : Fin 2) :
    quarterCylinderCtrl3D i j k =
      let top := if j = 0 then quarterCylinderArcCtrl i else quarterCylinderOuterCtrl i
      !₂[top 0, top 1, if k = 0 then 0 else 2] := rfl

/-- Top-layer inner control points recover `quarterCylinderArcCtrl`. -/
@[simp]
theorem quarterCylinderCtrl3D_top_arc (i : Fin 5) :
    quarterCylinderCtrl3D i 0 1 = quarterCylinderArcCtrl i := by
  apply euclid3_ext <;> fin_cases i <;> rfl

/-- Top-layer outer control points recover `quarterCylinderOuterCtrl`. -/
@[simp]
theorem quarterCylinderCtrl3D_top_outer (i : Fin 5) :
    quarterCylinderCtrl3D i 1 1 = quarterCylinderOuterCtrl i := by
  apply euclid3_ext <;> fin_cases i <;> rfl

/-- Standard quadratic circular-arc NURBS weights `![1, cos (π / 8), 1, cos (π / 8), 1]`. -/
noncomputable def quarterCylinderWeights : Fin 5 → ℝ :=
  ![1, Real.cos (Real.pi / 8), 1, Real.cos (Real.pi / 8), 1]

/-- Definitional formula for `quarterCylinderWeights`. -/
theorem quarterCylinderWeights_def :
    quarterCylinderWeights = ![1, Real.cos (Real.pi / 8), 1, Real.cos (Real.pi / 8), 1] := rfl

/-- Exact half-angle identity `cos (π / 8) ^ 2 = (2 + √2) / 4`. -/
theorem cos_pi_div_eight_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have hcos4 : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rwa [harg] at h
  rw [Real.cos_pi_div_four] at hcos4; linarith

private theorem cos_pi_div_eight_pos : 0 < Real.cos (Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- All five NURBS weights in `quarterCylinderWeights` are strictly positive. -/
theorem quarterCylinderWeights_pos (i : Fin 5) : 0 < quarterCylinderWeights i := by
  fin_cases i <;>
    first | (norm_num [quarterCylinderWeights_def]; done) | exact cos_pi_div_eight_pos

/-! ### 3. Closed-Form B-Spline Basis and NURBS Parameterization -/

/-- Clamped quadratic B-spline basis along `ξ` over `xiKnotSeq`. -/
noncomputable def xiClampedBasis (i : Fin 5) (ξ : ℝ) : ℝ :=
  BSpline.clampedBasis xiKnotSeq 2 4 i.1 ξ

/-- Definitional formula for `xiClampedBasis`. -/
theorem xiClampedBasis_def (i : Fin 5) (ξ : ℝ) :
    xiClampedBasis i ξ = BSpline.clampedBasis xiKnotSeq 2 4 i.1 ξ := rfl

/-- Clamped linear B-spline basis along `η` (and `ζ`) over `etaKnotSeq`. -/
noncomputable def etaClampedBasis (j : Fin 2) (η : ℝ) : ℝ :=
  BSpline.clampedBasis etaKnotSeq 1 1 j.1 η

/-- Definitional formula for `etaClampedBasis`. -/
theorem etaClampedBasis_def (j : Fin 2) (η : ℝ) :
    etaClampedBasis j η = BSpline.clampedBasis etaKnotSeq 1 1 j.1 η := rfl

private theorem xiBasis_deg0_left {ξ : ℝ} (hξ : ξ ∈ Set.Ico (0 : ℝ) (1 / 2)) (i : ℕ) :
    BSpline.basis xiKnotSeq 0 i ξ = if i = 2 then 1 else 0 := by
  rcases Nat.lt_or_ge i 3 with hi3 | hi3
  · rw [BSpline.basis_zero_apply]; interval_cases i
    · simp [xiKnotSeq_apply]
    · simp [xiKnotSeq_apply]
    · rw [ite_eq_left ⟨by rw [xiKnotSeq_apply]; norm_num; exact hξ.1,
        by rw [xiKnotSeq_apply]; norm_num; exact hξ.2⟩]; simp
  · have hk : 1 / 2 ≤ xiKnotSeq i := by
      simp only [xiKnotSeq_apply]; split_ifs <;> first | omega | norm_num
    rw [BSpline.basis_eq_zero_of_lt xiKnotSeq_monotone (lt_of_lt_of_le hξ.2 hk)]
    have hne : i ≠ 2 := by omega
    simp [hne]

private theorem xiBasis_deg1_left {ξ : ℝ} (hξ : ξ ∈ Set.Ico (0 : ℝ) (1 / 2)) (i : ℕ) :
    BSpline.basis xiKnotSeq 1 i ξ =
      if i = 1 then 1 - 2 * ξ else if i = 2 then 2 * ξ else 0 := by
  rw [BSpline.basis_succ_apply, xiBasis_deg0_left hξ i, xiBasis_deg0_left hξ (i + 1)]
  rcases Nat.lt_or_ge i 3 with hi3 | hi3
  · interval_cases i <;> simp [xiKnotSeq_apply] <;> ring
  · have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i + 1 ≠ 2 := by omega
    simp [h1, h2, h3]

/-- Closed-form quadratic Bernstein formulas for `BSpline.basis xiKnotSeq 2 i ξ` on `[0, 1 / 2)`. -/
theorem xiBasis_eq_on_Ico_left {ξ : ℝ} (hξ : ξ ∈ Set.Ico (0 : ℝ) (1 / 2)) (i : Fin 5) :
    BSpline.basis xiKnotSeq 2 i.1 ξ =
      ![(1 - 2 * ξ) ^ 2, 4 * ξ * (1 - 2 * ξ), (2 * ξ) ^ 2, 0, 0] i := by
  rw [BSpline.basis_succ_apply, xiBasis_deg1_left hξ i.1, xiBasis_deg1_left hξ (i.1 + 1)]
  fin_cases i <;> simp [xiKnotSeq_apply] <;> ring

private theorem xiBasis_deg0_right {ξ : ℝ} (hξ : ξ ∈ Set.Ico (1 / 2 : ℝ) 1) (i : ℕ) :
    BSpline.basis xiKnotSeq 0 i ξ = if i = 4 then 1 else 0 := by
  rcases Nat.lt_or_ge i 5 with hi5 | hi5
  · rw [BSpline.basis_zero_apply]; interval_cases i
    · simp [xiKnotSeq_apply]
    · simp [xiKnotSeq_apply]
    · rw [ite_eq_right fun h ↦ by
        have hlt := h.2; rw [xiKnotSeq_apply] at hlt; norm_num at hlt; linarith [hξ.1]]; simp
    · simp [xiKnotSeq_apply]
    · rw [ite_eq_left ⟨by rw [xiKnotSeq_apply]; norm_num; exact hξ.1,
        by rw [xiKnotSeq_apply]; norm_num; exact hξ.2⟩]; simp
  · have hk : 1 ≤ xiKnotSeq i := by
      simp only [xiKnotSeq_apply]; split_ifs <;> first | omega | exact le_rfl
    rw [BSpline.basis_eq_zero_of_lt xiKnotSeq_monotone (lt_of_lt_of_le hξ.2 hk)]
    have hne : i ≠ 4 := by omega
    simp [hne]

private theorem xiBasis_deg1_right {ξ : ℝ} (hξ : ξ ∈ Set.Ico (1 / 2 : ℝ) 1) (i : ℕ) :
    BSpline.basis xiKnotSeq 1 i ξ =
      if i = 3 then 2 - 2 * ξ else if i = 4 then 2 * ξ - 1 else 0 := by
  rw [BSpline.basis_succ_apply, xiBasis_deg0_right hξ i, xiBasis_deg0_right hξ (i + 1)]
  rcases Nat.lt_or_ge i 5 with hi5 | hi5
  · interval_cases i <;> simp [xiKnotSeq_apply] <;> ring
  · have h3 : i ≠ 3 := by omega
    have h4 : i ≠ 4 := by omega
    have h5 : i + 1 ≠ 4 := by omega
    simp [h3, h4, h5]

/-- Closed-form quadratic Bernstein formulas for `BSpline.basis xiKnotSeq 2 i ξ` on `[1 / 2, 1)`. -/
theorem xiBasis_eq_on_Ico_right {ξ : ℝ} (hξ : ξ ∈ Set.Ico (1 / 2 : ℝ) 1) (i : Fin 5) :
    BSpline.basis xiKnotSeq 2 i.1 ξ =
      ![0, 0, (2 - 2 * ξ) ^ 2, 2 * (2 * ξ - 1) * (2 - 2 * ξ), (2 * ξ - 1) ^ 2] i := by
  rw [BSpline.basis_succ_apply, xiBasis_deg1_right hξ i.1, xiBasis_deg1_right hξ (i.1 + 1)]
  fin_cases i <;> simp [xiKnotSeq_apply] <;> ring

/-- Closed-form quadratic Bernstein formulas for `xiClampedBasis` on `[0, 1 / 2)`. -/
theorem xiClampedBasis_eq_on_Ico_left {ξ : ℝ} (hξ : ξ ∈ Set.Ico (0 : ℝ) (1 / 2)) (i : Fin 5) :
    xiClampedBasis i ξ =
      ![(1 - 2 * ξ) ^ 2, 4 * ξ * (1 - 2 * ξ), (2 * ξ) ^ 2, 0, 0] i := by
  have hk5 : xiKnotSeq (4 + 1) = 1 := by simp [xiKnotSeq_apply]
  rw [xiClampedBasis_def, BSpline.clampedBasis_eq_basis_of_lt xiKnotSeq 2 4 i.1
    (by linarith [hξ.2, hk5])]
  exact xiBasis_eq_on_Ico_left hξ i

/-- Closed-form quadratic Bernstein formulas for `xiClampedBasis` on `[1 / 2, 1]`. -/
theorem xiClampedBasis_eq_on_Icc_right {ξ : ℝ} (hξ : ξ ∈ Set.Icc (1 / 2 : ℝ) 1) (i : Fin 5) :
    xiClampedBasis i ξ =
      ![0, 0, (2 - 2 * ξ) ^ 2, 2 * (2 * ξ - 1) * (2 - 2 * ξ), (2 * ξ - 1) ^ 2] i := by
  have hk5 : xiKnotSeq (4 + 1) = 1 := by simp [xiKnotSeq_apply]
  rcases eq_or_lt_of_le hξ.2 with rfl | hlt1
  · have hk_lt : xiKnotSeq 2 < xiKnotSeq (4 + 1) := by simp [xiKnotSeq_apply]
    rw [xiClampedBasis_def, ← hk5, BSpline.clampedBasis_right hk_lt i.1]
    fin_cases i <;> norm_num
  · rw [xiClampedBasis_def, BSpline.clampedBasis_eq_basis_of_lt xiKnotSeq 2 4 i.1
      (by linarith [hlt1, hk5])]
    exact xiBasis_eq_on_Ico_right ⟨hξ.1, hlt1⟩ i

/-- Closed-form quadratic Bernstein formulas for `xiClampedBasis` on `[0, 1 / 2]`. -/
theorem xiClampedBasis_eq_on_Icc_left {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : Fin 5) :
    xiClampedBasis i ξ =
      ![(1 - 2 * ξ) ^ 2, 4 * ξ * (1 - 2 * ξ), (2 * ξ) ^ 2, 0, 0] i := by
  rcases eq_or_lt_of_le hξ.2 with rfl | hlt
  · rw [xiClampedBasis_eq_on_Icc_right ⟨le_rfl, by norm_num⟩ i]; fin_cases i <;> norm_num
  · exact xiClampedBasis_eq_on_Ico_left ⟨hξ.1, hlt⟩ i

/-- Global nonnegativity of `xiClampedBasis`. -/
theorem xiClampedBasis_nonneg (i : Fin 5) (ξ : ℝ) : 0 ≤ xiClampedBasis i ξ :=
  BSpline.clampedBasis_nonneg xiKnotSeq_monotone 2 4 i.1 ξ

/-- Partition of unity for `xiClampedBasis` on `[0, 1]`. -/
theorem sum_xiClampedBasis_eq_one {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin 5, xiClampedBasis i ξ = 1 := by
  have hk2 : xiKnotSeq 2 = 0 := by simp [xiKnotSeq_apply]
  have hk5 : xiKnotSeq 5 = 1 := by simp [xiKnotSeq_apply]
  refine BSpline.sum_clampedBasis_fin_eq_one xiKnotSeq_monotone (p := 2) (n := 4)
    (by decide) (by linarith [hk2, hk5]) ?_
  simpa [hk2, hk5] using hξ

/-- Closed-form linear formulas for `etaClampedBasis` on `[0, 1]`. -/
theorem etaClampedBasis_eq {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (j : Fin 2) :
    etaClampedBasis j η = if j = 0 then 1 - η else η := by
  have hk1 : etaKnotSeq 1 = 0 := by simp [etaKnotSeq_apply]
  have hk2 : etaKnotSeq 2 = 1 := by simp [etaKnotSeq_apply]
  rcases eq_or_lt_of_le hη.2 with rfl | hlt1
  · rw [etaClampedBasis_def, ← hk2, BSpline.clampedBasis_right (by linarith [hk1, hk2])]
    fin_cases j <;> norm_num
  · rw [etaClampedBasis_def, BSpline.clampedBasis_eq_basis_of_lt etaKnotSeq 1 1 j.1
      (by linarith [hlt1, hk2]), BSpline.basis_succ_apply, BSpline.basis_zero_apply,
      BSpline.basis_zero_apply]
    have hb0 : (if etaKnotSeq j.1 ≤ η ∧ η < etaKnotSeq (j.1 + 1) then (1 : ℝ) else 0) =
        if j.1 = 1 then 1 else 0 := by
      fin_cases j
      · simp [etaKnotSeq_apply]
      · rw [ite_eq_left ⟨by rw [etaKnotSeq_apply]; norm_num; exact hη.1,
          by rw [etaKnotSeq_apply]; norm_num; exact hlt1⟩]; simp
    have hb1 : (if etaKnotSeq (j.1 + 1) ≤ η ∧ η < etaKnotSeq (j.1 + 1 + 1) then (1 : ℝ) else 0) =
        if j.1 + 1 = 1 then 1 else 0 := by
      fin_cases j
      · rw [ite_eq_left ⟨by rw [etaKnotSeq_apply]; norm_num; exact hη.1,
          by rw [etaKnotSeq_apply]; norm_num; exact hlt1⟩]; simp
      · simp [etaKnotSeq_apply, not_le_of_gt hlt1]
    rw [hb0, hb1]; fin_cases j <;> simp [etaKnotSeq_apply]

/-- Inner quarter-circle NURBS boundary map `C_inner(ξ)` along control points `B_{i,1}`. -/
noncomputable def quarterCylinderArcPoint (ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  NURBS.point quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) quarterCylinderArcCtrl

/-- Definitional formula for `quarterCylinderArcPoint`. -/
theorem quarterCylinderArcPoint_def (ξ : ℝ) :
    quarterCylinderArcPoint ξ =
      NURBS.point quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ)
        quarterCylinderArcCtrl := rfl

/-- Outer boundary NURBS map `C_outer(ξ)` along control points `B_{i,2}`. -/
noncomputable def quarterCylinderOuterPoint (ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  NURBS.point quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) quarterCylinderOuterCtrl

/-- Definitional formula for `quarterCylinderOuterPoint`. -/
theorem quarterCylinderOuterPoint_def (ξ : ℝ) :
    quarterCylinderOuterPoint ξ =
      NURBS.point quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ)
        quarterCylinderOuterCtrl := rfl

/-- Top-surface NURBS map `S(ξ, η)` interpolating from the inner arc to the outer boundary. -/
noncomputable def quarterCylinderTopSurface (ξ η : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - η) • quarterCylinderArcPoint ξ + η • quarterCylinderOuterPoint ξ

/-- Definitional formula for `quarterCylinderTopSurface`. -/
theorem quarterCylinderTopSurface_def (ξ η : ℝ) :
    quarterCylinderTopSurface ξ η =
      (1 - η) • quarterCylinderArcPoint ξ + η • quarterCylinderOuterPoint ξ := rfl

/-- 3D solid NURBS benchmark parameterization extruded to `x_3 = 2 * ζ`. -/
noncomputable def quarterCylinderSolid (ξ η ζ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[quarterCylinderTopSurface ξ η 0, quarterCylinderTopSurface ξ η 1, 2 * ζ]

/-- Definitional formula for `quarterCylinderSolid`. -/
theorem quarterCylinderSolid_def (ξ η ζ : ℝ) :
    quarterCylinderSolid ξ η ζ =
      !₂[quarterCylinderTopSurface ξ η 0, quarterCylinderTopSurface ξ η 1, 2 * ζ] := rfl

/-- On `ℝ × [0, 1]`, `quarterCylinderTopSurface` agrees with the bivariate tensor-product NURBS
surface over `Fin 5 × Fin 2`. -/
theorem quarterCylinderTopSurface_eq_tensorNURBS {ξ η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    quarterCylinderTopSurface ξ η =
      NURBS.point (fun p : Fin 5 × Fin 2 ↦ quarterCylinderWeights p.1)
        (fun p ↦ BSpline.tensorBasis xiClampedBasis etaClampedBasis p (ξ, η))
        (fun p ↦ if p.2 = 0 then quarterCylinderArcCtrl p.1 else quarterCylinderOuterCtrl p.1) := by
  have hW_tensor :
      NURBS.weightSum (fun p : Fin 5 × Fin 2 ↦ quarterCylinderWeights p.1)
        (fun p ↦ BSpline.tensorBasis xiClampedBasis etaClampedBasis p (ξ, η)) =
      NURBS.weightSum quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) := by
    rw [NURBS.weightSum_def, Fintype.sum_prod_type, NURBS.weightSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]; simp only [BSpline.tensorBasis_apply, etaClampedBasis_eq hη]
    norm_num; ring
  ext d
  rw [quarterCylinderTopSurface_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, quarterCylinderArcPoint_def, quarterCylinderOuterPoint_def,
    NURBS.point_euclidean_apply, NURBS.point_euclidean_apply, NURBS.point_euclidean_apply,
    Fintype.sum_prod_type]
  simp_rw [NURBS.basis_apply, hW_tensor, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]; simp only [BSpline.tensorBasis_apply, etaClampedBasis_eq hη, Fin.isValue]
  norm_num; ring

/-- On `[0, 1]^3`, `quarterCylinderSolid` agrees identically with the trivariate tensor-product
NURBS volume over `quarterCylinderCtrl3D`. -/
theorem quarterCylinderSolid_eq_tensorNURBS {ξ η ζ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1) :
    quarterCylinderSolid ξ η ζ =
      NURBS.point (fun p : Fin 5 × Fin 2 × Fin 2 ↦ quarterCylinderWeights p.1)
        (fun p ↦ xiClampedBasis p.1 ξ * etaClampedBasis p.2.1 η * etaClampedBasis p.2.2 ζ)
        (fun p ↦ quarterCylinderCtrl3D p.1 p.2.1 p.2.2) := by
  have hW_pos := NURBS.weightSum_pos_of_sum_eq_one quarterCylinderWeights_pos
    (fun i ↦ xiClampedBasis_nonneg i ξ) (sum_xiClampedBasis_eq_one hξ)
  have hW_tensor :
      NURBS.weightSum (fun p : Fin 5 × Fin 2 × Fin 2 ↦ quarterCylinderWeights p.1)
        (fun p ↦ xiClampedBasis p.1 ξ * etaClampedBasis p.2.1 η * etaClampedBasis p.2.2 ζ) =
      NURBS.weightSum quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) := by
    rw [NURBS.weightSum_def, Fintype.sum_prod_type, NURBS.weightSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [etaClampedBasis_eq hη, etaClampedBasis_eq hζ]; norm_num; ring
  have hxy : ∀ (d : Fin 2) (i : Fin 5) (j k : Fin 2),
      quarterCylinderCtrl3D i j k ⟨d.1, by omega⟩ =
        if j = 0 then quarterCylinderArcCtrl i ⟨d.1, by omega⟩
        else quarterCylinderOuterCtrl i ⟨d.1, by omega⟩ := fun d i j k ↦ by
    fin_cases d <;> fin_cases j <;> rfl
  have hcoord : ∀ d : Fin 2, quarterCylinderTopSurface ξ η ⟨d.1, by omega⟩ =
      NURBS.point (fun p : Fin 5 × Fin 2 × Fin 2 ↦ quarterCylinderWeights p.1)
        (fun p ↦ xiClampedBasis p.1 ξ * etaClampedBasis p.2.1 η * etaClampedBasis p.2.2 ζ)
        (fun p ↦ quarterCylinderCtrl3D p.1 p.2.1 p.2.2) ⟨d.1, by omega⟩ := fun d ↦ by
    rw [quarterCylinderTopSurface_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, quarterCylinderArcPoint_def, quarterCylinderOuterPoint_def,
      NURBS.point_euclidean_apply, NURBS.point_euclidean_apply, NURBS.point_euclidean_apply,
      Fintype.sum_prod_type]
    simp_rw [NURBS.basis_apply, hW_tensor, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [etaClampedBasis_eq hη, etaClampedBasis_eq hζ, hxy d i]; norm_num; ring
  apply euclid3_ext
  · simpa [quarterCylinderSolid_def] using hcoord 0
  · simpa [quarterCylinderSolid_def] using hcoord 1
  · change 2 * ζ = _; rw [NURBS.point_euclidean_apply, Fintype.sum_prod_type]
    simp_rw [NURBS.basis_apply, hW_tensor]
    have hsum_z : (∑ i : Fin 5, ∑ x : Fin 2 × Fin 2, quarterCylinderWeights i *
          (xiClampedBasis i ξ * etaClampedBasis x.1 η * etaClampedBasis x.2 ζ) /
          NURBS.weightSum quarterCylinderWeights (fun j ↦ xiClampedBasis j ξ) *
          quarterCylinderCtrl3D i x.1 x.2 2) =
        (2 * ζ / NURBS.weightSum quarterCylinderWeights (fun j ↦ xiClampedBasis j ξ)) *
          ∑ i : Fin 5, quarterCylinderWeights i * xiClampedBasis i ξ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [etaClampedBasis_eq hη, etaClampedBasis_eq hζ, quarterCylinderCtrl3D_def]
      norm_num; ring
    rw [hsum_z, ← NURBS.weightSum_def, div_mul_cancel₀ _ hW_pos.ne']

/-- At `ζ = 1`, `quarterCylinderSolid` recovers `quarterCylinderTopSurface` for `ξ ∈ [0, 1]`. -/
theorem quarterCylinderSolid_top {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    quarterCylinderSolid ξ η 1 = quarterCylinderTopSurface ξ η := by
  have hsum1 := NURBS.sum_basis_eq_one quarterCylinderWeights_pos
    (fun i ↦ xiClampedBasis_nonneg i ξ) (sum_xiClampedBasis_eq_one hξ)
  have harc2 : quarterCylinderArcPoint ξ 2 = 2 := by
    rw [quarterCylinderArcPoint_def, NURBS.point_euclidean_apply]
    have hc : ∀ i : Fin 5, quarterCylinderArcCtrl i 2 = 2 := fun i ↦ by fin_cases i <;> rfl
    simp_rw [hc, mul_comm _ (2 : ℝ), ← Finset.mul_sum, hsum1, mul_one]
  have hout2 : quarterCylinderOuterPoint ξ 2 = 2 := by
    rw [quarterCylinderOuterPoint_def, NURBS.point_euclidean_apply]
    have hc : ∀ i : Fin 5, quarterCylinderOuterCtrl i 2 = 2 := fun i ↦ by fin_cases i <;> rfl
    simp_rw [hc, mul_comm _ (2 : ℝ), ← Finset.mul_sum, hsum1, mul_one]
  apply euclid3_ext <;> first | rfl |
    (change 2 * 1 = (1 - η) * quarterCylinderArcPoint ξ 2 + η * quarterCylinderOuterPoint ξ 2
     rw [harc2, hout2]; ring)

/-! ### 4. Exact Geometric Theorems on the Benchmark Domain -/

private theorem weightSum_xi_left {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let t := 2 * ξ; let c := Real.cos (Real.pi / 8)
    let W := (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2
    NURBS.weightSum quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) = W ∧ 0 < W := by
  intro t c W
  have hξ01 : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans (by norm_num)⟩
  have hW_eq : NURBS.weightSum quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) = W := by
    rw [NURBS.weightSum_def, Fin.sum_univ_five, xiClampedBasis_eq_on_Icc_left hξ 0,
      xiClampedBasis_eq_on_Icc_left hξ 1, xiClampedBasis_eq_on_Icc_left hξ 2,
      xiClampedBasis_eq_on_Icc_left hξ 3, xiClampedBasis_eq_on_Icc_left hξ 4]
    change 1 * (1 - 2 * ξ) ^ 2 + c * (4 * ξ * (1 - 2 * ξ)) + 1 * (2 * ξ) ^ 2 + c * 0 + 1 * 0 = W
    dsimp only [W, t]; ring
  exact ⟨hW_eq, hW_eq ▸ NURBS.weightSum_pos_of_sum_eq_one quarterCylinderWeights_pos
    (fun i ↦ xiClampedBasis_nonneg i ξ) (sum_xiClampedBasis_eq_one hξ01)⟩

private theorem weightSum_xi_right {ξ : ℝ} (hξ : ξ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let t := 2 - 2 * ξ; let c := Real.cos (Real.pi / 8)
    let W := (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2
    NURBS.weightSum quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) = W ∧ 0 < W := by
  intro t c W
  have hξ01 : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hξ.1, hξ.2⟩
  have hW_eq : NURBS.weightSum quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) = W := by
    rw [NURBS.weightSum_def, Fin.sum_univ_five, xiClampedBasis_eq_on_Icc_right hξ 0,
      xiClampedBasis_eq_on_Icc_right hξ 1, xiClampedBasis_eq_on_Icc_right hξ 2,
      xiClampedBasis_eq_on_Icc_right hξ 3, xiClampedBasis_eq_on_Icc_right hξ 4]
    change 1 * 0 + c * 0 + 1 * (2 - 2 * ξ) ^ 2 +
      c * (2 * (2 * ξ - 1) * (2 - 2 * ξ)) + 1 * (2 * ξ - 1) ^ 2 = W
    dsimp only [W, t]; ring
  exact ⟨hW_eq, hW_eq ▸ NURBS.weightSum_pos_of_sum_eq_one quarterCylinderWeights_pos
    (fun i ↦ xiClampedBasis_nonneg i ξ) (sum_xiClampedBasis_eq_one hξ01)⟩

private theorem point_xi_left (ctrl : Fin 5 → EuclideanSpace ℝ (Fin 3))
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) (d : Fin 3) :
    let t := 2 * ξ; let c := Real.cos (Real.pi / 8)
    let W := (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2
    NURBS.point quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) ctrl d =
      ((1 - t) ^ 2 * ctrl 0 d + 2 * c * t * (1 - t) * ctrl 1 d + t ^ 2 * ctrl 2 d) / W := by
  intro t c W; obtain ⟨hW_eq, hW_pos⟩ := weightSum_xi_left hξ
  have hb0 : xiClampedBasis 0 ξ = (1 - t) ^ 2 := xiClampedBasis_eq_on_Icc_left hξ 0
  have hb1 : xiClampedBasis 1 ξ = 2 * t * (1 - t) := by
    rw [xiClampedBasis_eq_on_Icc_left hξ 1]; change 4 * ξ * (1 - 2 * ξ) = 2 * t * (1 - t); ring
  have hb2 : xiClampedBasis 2 ξ = t ^ 2 := xiClampedBasis_eq_on_Icc_left hξ 2
  have hb3 : xiClampedBasis 3 ξ = 0 := xiClampedBasis_eq_on_Icc_left hξ 3
  have hb4 : xiClampedBasis 4 ξ = 0 := xiClampedBasis_eq_on_Icc_left hξ 4
  have hw0 : quarterCylinderWeights 0 = 1 := rfl; have hw1 : quarterCylinderWeights 1 = c := rfl
  have hw2 : quarterCylinderWeights 2 = 1 := rfl; have hw3 : quarterCylinderWeights 3 = c := rfl
  have hw4 : quarterCylinderWeights 4 = 1 := rfl
  rw [NURBS.point_euclidean_apply, Fin.sum_univ_five]; simp_rw [NURBS.basis_apply, hW_eq]
  rw [hb0, hb1, hb2, hb3, hb4, hw0, hw1, hw2, hw3, hw4]; dsimp only [W, t, c]
  have hW_ne : (1 - 2 * ξ) ^ 2 + 2 * Real.cos (Real.pi / 8) * (2 * ξ) * (1 - 2 * ξ) +
      (2 * ξ) ^ 2 ≠ 0 := hW_pos.ne'
  field_simp; ring

private theorem point_xi_right (ctrl : Fin 5 → EuclideanSpace ℝ (Fin 3))
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (1 / 2 : ℝ) 1) (d : Fin 3) :
    let t := 2 - 2 * ξ; let c := Real.cos (Real.pi / 8)
    let W := (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2
    NURBS.point quarterCylinderWeights (fun i ↦ xiClampedBasis i ξ) ctrl d =
      (t ^ 2 * ctrl 2 d + 2 * c * t * (1 - t) * ctrl 3 d + (1 - t) ^ 2 * ctrl 4 d) / W := by
  intro t c W; obtain ⟨hW_eq, hW_pos⟩ := weightSum_xi_right hξ
  have hb0 : xiClampedBasis 0 ξ = 0 := xiClampedBasis_eq_on_Icc_right hξ 0
  have hb1 : xiClampedBasis 1 ξ = 0 := xiClampedBasis_eq_on_Icc_right hξ 1
  have hb2 : xiClampedBasis 2 ξ = t ^ 2 := xiClampedBasis_eq_on_Icc_right hξ 2
  have hb3 : xiClampedBasis 3 ξ = 2 * t * (1 - t) := by
    rw [xiClampedBasis_eq_on_Icc_right hξ 3]
    change 2 * (2 * ξ - 1) * (2 - 2 * ξ) = 2 * t * (1 - t); ring
  have hb4 : xiClampedBasis 4 ξ = (1 - t) ^ 2 := by
    rw [xiClampedBasis_eq_on_Icc_right hξ 4]; change (2 * ξ - 1) ^ 2 = (1 - t) ^ 2; ring
  have hw0 : quarterCylinderWeights 0 = 1 := rfl; have hw1 : quarterCylinderWeights 1 = c := rfl
  have hw2 : quarterCylinderWeights 2 = 1 := rfl; have hw3 : quarterCylinderWeights 3 = c := rfl
  have hw4 : quarterCylinderWeights 4 = 1 := rfl
  rw [NURBS.point_euclidean_apply, Fin.sum_univ_five]; simp_rw [NURBS.basis_apply, hW_eq]
  rw [hb0, hb1, hb2, hb3, hb4, hw0, hw1, hw2, hw3, hw4]; dsimp only [W, t, c]
  have hW_ne : (1 - (2 - 2 * ξ)) ^ 2 + 2 * Real.cos (Real.pi / 8) * (2 - 2 * ξ) *
      (1 - (2 - 2 * ξ)) + (2 - 2 * ξ) ^ 2 ≠ 0 := hW_pos.ne'
  field_simp; ring

private theorem arc_circle_algebra (t : ℝ) :
    let c := Real.cos (Real.pi / 8); let s := Real.sqrt 2
    let W := (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2
    let A := -((1 - t) ^ 2 + 2 * c * t * (1 - t) + (s / 2) * t ^ 2)
    let B := 2 * c * (s - 1) * t * (1 - t) + (s / 2) * t ^ 2
    A ^ 2 + B ^ 2 = W ^ 2 := by
  intro c s W A B
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hc2 : 4 * c ^ 2 = 2 + s := by have h := cos_pi_div_eight_sq; linarith
  have hid : A ^ 2 + B ^ 2 - W ^ 2 = (s ^ 2 / 2 - 1) * (t ^ 2) ^ 2 +
      2 * c * (s ^ 2 - 2) * (t * (1 - t)) * t ^ 2 +
      (4 * c ^ 2 * (s ^ 2 - 2 * s + 1) + s - 2) * (t * (1 - t)) ^ 2 := by dsimp only [W, A, B]; ring
  have h1 : s ^ 2 / 2 - 1 = 0 := by rw [hs2]; ring
  have h2 : s ^ 2 - 2 = 0 := by rw [hs2]; ring
  have h3 : 4 * c ^ 2 * (s ^ 2 - 2 * s + 1) + s - 2 = 0 := by rw [hc2, hs2]; ring_nf; rw [hs2]; ring
  rw [h1, h2, h3] at hid; linarith

private theorem quarterCylinderArcPoint_Icc_left {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let t := 2 * ξ; let c := Real.cos (Real.pi / 8)
    let W := (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2
    0 < W ∧
      quarterCylinderArcPoint ξ 0 - 2 =
        -((1 - t) ^ 2 + 2 * c * t * (1 - t) + (Real.sqrt 2 / 2) * t ^ 2) / W ∧
      quarterCylinderArcPoint ξ 1 =
        (2 * c * (Real.sqrt 2 - 1) * t * (1 - t) + (Real.sqrt 2 / 2) * t ^ 2) / W ∧
      quarterCylinderArcPoint ξ 2 = 2 := by
  intro t c W; have hW_pos := (weightSum_xi_left hξ).2; have hW_ne : W ≠ 0 := hW_pos.ne'
  refine ⟨hW_pos, ?_, ?_, ?_⟩
  · rw [quarterCylinderArcPoint_def, point_xi_left _ hξ 0]
    change ((1 - t) ^ 2 * 1 + 2 * c * t * (1 - t) * 1 +
      t ^ 2 * (2 - Real.sqrt 2 / 2)) / W - 2 = _; field_simp; ring
  · rw [quarterCylinderArcPoint_def, point_xi_left _ hξ 1]
    change ((1 - t) ^ 2 * 0 + 2 * c * t * (1 - t) * (Real.sqrt 2 - 1) +
      t ^ 2 * (Real.sqrt 2 / 2)) / W = _; ring
  · rw [quarterCylinderArcPoint_def, point_xi_left _ hξ 2]
    change ((1 - t) ^ 2 * 2 + 2 * c * t * (1 - t) * 2 + t ^ 2 * 2) / W = 2
    field_simp; dsimp only [W]; ring

private theorem quarterCylinderArcPoint_Icc_right {ξ : ℝ} (hξ : ξ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let t := 2 - 2 * ξ; let c := Real.cos (Real.pi / 8)
    let W := (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2
    0 < W ∧
      quarterCylinderArcPoint ξ 0 - 2 =
        -(2 * c * (Real.sqrt 2 - 1) * t * (1 - t) + (Real.sqrt 2 / 2) * t ^ 2) / W ∧
      quarterCylinderArcPoint ξ 1 =
        ((1 - t) ^ 2 + 2 * c * t * (1 - t) + (Real.sqrt 2 / 2) * t ^ 2) / W ∧
      quarterCylinderArcPoint ξ 2 = 2 := by
  intro t c W; have hW_pos := (weightSum_xi_right hξ).2; have hW_ne : W ≠ 0 := hW_pos.ne'
  refine ⟨hW_pos, ?_, ?_, ?_⟩
  · rw [quarterCylinderArcPoint_def, point_xi_right _ hξ 0]
    change (t ^ 2 * (2 - Real.sqrt 2 / 2) + 2 * c * t * (1 - t) * (3 - Real.sqrt 2) +
      (1 - t) ^ 2 * 2) / W - 2 = _; field_simp; ring
  · rw [quarterCylinderArcPoint_def, point_xi_right _ hξ 1]
    change (t ^ 2 * (Real.sqrt 2 / 2) + 2 * c * t * (1 - t) * 1 + (1 - t) ^ 2 * 1) / W = _; ring
  · rw [quarterCylinderArcPoint_def, point_xi_right _ hξ 2]
    change (t ^ 2 * 2 + 2 * c * t * (1 - t) * 2 + (1 - t) ^ 2 * 2) / W = 2
    field_simp; dsimp only [W]; ring

/-- **Exact quarter-circle theorem**: for every `ξ ∈ [0, 1]`, `quarterCylinderArcPoint ξ` lies
identically on the circle of radius `1` centered at `(2, 0)` in `x_3 = 2`. -/
theorem quarterCylinderArcPoint_on_circle {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (quarterCylinderArcPoint ξ 0 - 2) ^ 2 + (quarterCylinderArcPoint ξ 1) ^ 2 = 1 ∧
      quarterCylinderArcPoint ξ 2 = 2 := by
  rcases le_or_gt ξ (1 / 2) with hle | hgt
  · rcases quarterCylinderArcPoint_Icc_left ⟨hξ.1, hle⟩ with ⟨hW, hx, hy, hz⟩
    refine ⟨?_, hz⟩; rw [hx, hy, div_pow, div_pow, ← add_div,
      div_eq_one_iff_eq (pow_ne_zero 2 hW.ne')]; exact arc_circle_algebra (2 * ξ)
  · rcases quarterCylinderArcPoint_Icc_right ⟨hgt.le, hξ.2⟩ with ⟨hW, hx, hy, hz⟩
    refine ⟨?_, hz⟩; rw [hx, hy, div_pow, div_pow, ← add_div,
      div_eq_one_iff_eq (pow_ne_zero 2 hW.ne')]
    have hid := arc_circle_algebra (2 - 2 * ξ); linarith [hid]

/-- Exact evaluation of `quarterCylinderArcPoint` at `ξ = 0`, `ξ = 1 / 2`, and `ξ = 1`. -/
theorem quarterCylinderArcPoint_eval :
    quarterCylinderArcPoint 0 = !₂[1, 0, 2] ∧
      quarterCylinderArcPoint (1 / 2) = !₂[2 - Real.sqrt 2 / 2, Real.sqrt 2 / 2, 2] ∧
      quarterCylinderArcPoint 1 = !₂[2, 1, 2] := by
  refine ⟨?_, ?_, ?_⟩
  · rcases quarterCylinderArcPoint_Icc_left ⟨le_rfl, by norm_num⟩ with ⟨_, hx, hy, hz⟩
    norm_num at hx hy; apply euclid3_ext <;> [ (change quarterCylinderArcPoint 0 0 = 1; linarith);
      exact hy; exact hz ]
  · rcases quarterCylinderArcPoint_Icc_left ⟨by norm_num, le_rfl⟩ with ⟨_, hx, hy, hz⟩
    norm_num at hx hy; apply euclid3_ext <;>
      [ (change quarterCylinderArcPoint (1 / 2) 0 = 2 - Real.sqrt 2 / 2; linarith);
        exact hy; exact hz ]
  · rcases quarterCylinderArcPoint_Icc_right ⟨by norm_num, le_rfl⟩ with ⟨_, hx, hy, hz⟩
    norm_num at hx hy; apply euclid3_ext <;> [ (change quarterCylinderArcPoint 1 0 = 2; linarith);
      exact hy; exact hz ]

private theorem quarterCylinderOuterPoint_Icc_left {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let t := 2 * ξ; let c := Real.cos (Real.pi / 8)
    let W := (1 - t) ^ 2 + 2 * c * t * (1 - t) + t ^ 2
    0 < W ∧ quarterCylinderOuterPoint ξ 0 = 0 ∧
      quarterCylinderOuterPoint ξ 1 = (2 * c * t * (1 - t) + 2 * t ^ 2) / W ∧
      quarterCylinderOuterPoint ξ 2 = 2 ∧
      0 ≤ quarterCylinderOuterPoint ξ 1 ∧ quarterCylinderOuterPoint ξ 1 ≤ 2 := by
  intro t c W; have hW_pos := (weightSum_xi_left hξ).2; have hW_ne : W ≠ 0 := hW_pos.ne'
  have hx0 : quarterCylinderOuterPoint ξ 0 = 0 := by
    rw [quarterCylinderOuterPoint_def, point_xi_left _ hξ 0]
    change ((1 - t) ^ 2 * 0 + 2 * c * t * (1 - t) * 0 + t ^ 2 * 0) / W = 0; simp
  have hx1 : quarterCylinderOuterPoint ξ 1 = (2 * c * t * (1 - t) + 2 * t ^ 2) / W := by
    rw [quarterCylinderOuterPoint_def, point_xi_left _ hξ 1]
    change ((1 - t) ^ 2 * 0 + 2 * c * t * (1 - t) * 1 + t ^ 2 * 2) / W = _; ring
  have hx2 : quarterCylinderOuterPoint ξ 2 = 2 := by
    rw [quarterCylinderOuterPoint_def, point_xi_left _ hξ 2]
    change ((1 - t) ^ 2 * 2 + 2 * c * t * (1 - t) * 2 + t ^ 2 * 2) / W = 2
    field_simp; dsimp only [W]; ring
  have ht0 : 0 ≤ t := by linarith [hξ.1]
  have ht1 : 0 ≤ 1 - t := by linarith [hξ.2]
  have hc0 : 0 ≤ c := cos_pi_div_eight_pos.le
  have hnum_nn : 0 ≤ 2 * c * t * (1 - t) + 2 * t ^ 2 := by positivity
  have hnum_le : 2 * c * t * (1 - t) + 2 * t ^ 2 ≤ 2 * W := by
    have hsq : 0 ≤ 2 * (1 - t) ^ 2 + 2 * c * t * (1 - t) := by positivity
    dsimp only [W]; linarith
  exact ⟨hW_pos, hx0, hx1, hx2, hx1 ▸ div_nonneg hnum_nn hW_pos.le,
    by rw [hx1, div_le_iff₀ hW_pos]; exact hnum_le⟩

private theorem quarterCylinderOuterPoint_Icc_right {ξ : ℝ} (hξ : ξ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let s := 2 * ξ - 1; let c := Real.cos (Real.pi / 8)
    let W := (1 - s) ^ 2 + 2 * c * s * (1 - s) + s ^ 2
    0 < W ∧ quarterCylinderOuterPoint ξ 0 = (2 * c * s * (1 - s) + 2 * s ^ 2) / W ∧
      quarterCylinderOuterPoint ξ 1 = 2 ∧ quarterCylinderOuterPoint ξ 2 = 2 ∧
      0 ≤ quarterCylinderOuterPoint ξ 0 ∧ quarterCylinderOuterPoint ξ 0 ≤ 2 := by
  intro s c W
  have hW_eq' : (1 - (2 - 2 * ξ)) ^ 2 + 2 * c * (2 - 2 * ξ) * (1 - (2 - 2 * ξ)) +
      (2 - 2 * ξ) ^ 2 = W := by dsimp only [W, s]; ring
  have hW_pos : 0 < W := by rw [← hW_eq']; exact (weightSum_xi_right hξ).2
  have hW_ne : W ≠ 0 := hW_pos.ne'; have hs_eq : 1 - (2 - 2 * ξ) = s := by ring
  have hx0 : quarterCylinderOuterPoint ξ 0 = (2 * c * s * (1 - s) + 2 * s ^ 2) / W := by
    rw [quarterCylinderOuterPoint_def, point_xi_right _ hξ 0, hW_eq']
    change ((2 - 2 * ξ) ^ 2 * 0 + 2 * c * (2 - 2 * ξ) * (1 - (2 - 2 * ξ)) * 1 +
      (1 - (2 - 2 * ξ)) ^ 2 * 2) / W = _; rw [hs_eq]; ring
  have hx1 : quarterCylinderOuterPoint ξ 1 = 2 := by
    rw [quarterCylinderOuterPoint_def, point_xi_right _ hξ 1, hW_eq']
    change ((2 - 2 * ξ) ^ 2 * 2 + 2 * c * (2 - 2 * ξ) * (1 - (2 - 2 * ξ)) * 2 +
      (1 - (2 - 2 * ξ)) ^ 2 * 2) / W = 2; rw [hs_eq]; field_simp; dsimp only [W]; ring
  have hx2 : quarterCylinderOuterPoint ξ 2 = 2 := by
    rw [quarterCylinderOuterPoint_def, point_xi_right _ hξ 2, hW_eq']
    change ((2 - 2 * ξ) ^ 2 * 2 + 2 * c * (2 - 2 * ξ) * (1 - (2 - 2 * ξ)) * 2 +
      (1 - (2 - 2 * ξ)) ^ 2 * 2) / W = 2; rw [hs_eq]; field_simp; dsimp only [W]; ring
  have hs0 : 0 ≤ s := by linarith [hξ.1]
  have hs1 : 0 ≤ 1 - s := by linarith [hξ.2]
  have hc0 : 0 ≤ c := cos_pi_div_eight_pos.le
  have hnum_nn : 0 ≤ 2 * c * s * (1 - s) + 2 * s ^ 2 := by positivity
  have hnum_le : 2 * c * s * (1 - s) + 2 * s ^ 2 ≤ 2 * W := by
    have hsq : 0 ≤ 2 * (1 - s) ^ 2 + 2 * c * s * (1 - s) := by positivity
    dsimp only [W]; linarith
  exact ⟨hW_pos, hx0, hx1, hx2, hx0 ▸ div_nonneg hnum_nn hW_pos.le,
    by rw [hx0, div_le_iff₀ hW_pos]; exact hnum_le⟩

/-- Exact evaluation and linear-segment tracing of `quarterCylinderOuterPoint` along `η = 1`. -/
theorem quarterCylinderOuterPoint_eval :
    quarterCylinderOuterPoint 0 = !₂[0, 0, 2] ∧
      quarterCylinderOuterPoint (1 / 2) = !₂[0, 2, 2] ∧
      quarterCylinderOuterPoint 1 = !₂[2, 2, 2] ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) (1 / 2),
        quarterCylinderOuterPoint ξ ∈ segment ℝ (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3))
          !₂[0, 2, 2]) ∧
      (∀ ξ ∈ Set.Icc (1 / 2 : ℝ) 1,
        quarterCylinderOuterPoint ξ ∈ segment ℝ (!₂[0, 2, 2] : EuclideanSpace ℝ (Fin 3))
          !₂[2, 2, 2]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases quarterCylinderOuterPoint_Icc_left ⟨le_rfl, by norm_num⟩ with ⟨_, hx0, hx1, hx2, _, _⟩
    norm_num at hx1; apply euclid3_ext <;> assumption
  · rcases quarterCylinderOuterPoint_Icc_left ⟨by norm_num, le_rfl⟩ with ⟨_, hx0, hx1, hx2, _, _⟩
    norm_num at hx1; apply euclid3_ext <;> assumption
  · rcases quarterCylinderOuterPoint_Icc_right ⟨by norm_num, le_rfl⟩ with ⟨_, hx0, hx1, hx2, _, _⟩
    norm_num at hx0; apply euclid3_ext <;> assumption
  · intro ξ hξ; rcases quarterCylinderOuterPoint_Icc_left hξ with ⟨_, hx0, _, hx2, hy0, hy2⟩
    refine ⟨1 - quarterCylinderOuterPoint ξ 1 / 2, quarterCylinderOuterPoint ξ 1 / 2,
      by linarith, by linarith, by ring, ?_⟩
    apply euclid3_ext <;> [ (change (1 - quarterCylinderOuterPoint ξ 1 / 2) * 0 +
        quarterCylinderOuterPoint ξ 1 / 2 * 0 = quarterCylinderOuterPoint ξ 0; rw [hx0]; ring);
      (change (1 - quarterCylinderOuterPoint ξ 1 / 2) * 0 +
        quarterCylinderOuterPoint ξ 1 / 2 * 2 = quarterCylinderOuterPoint ξ 1; ring);
      (change (1 - quarterCylinderOuterPoint ξ 1 / 2) * 2 +
        quarterCylinderOuterPoint ξ 1 / 2 * 2 = quarterCylinderOuterPoint ξ 2; rw [hx2]; ring) ]
  · intro ξ hξ; rcases quarterCylinderOuterPoint_Icc_right hξ with ⟨_, _, hx1, hx2, hx0, hx2'⟩
    refine ⟨1 - quarterCylinderOuterPoint ξ 0 / 2, quarterCylinderOuterPoint ξ 0 / 2,
      by linarith, by linarith, by ring, ?_⟩
    apply euclid3_ext <;> [ (change (1 - quarterCylinderOuterPoint ξ 0 / 2) * 0 +
        quarterCylinderOuterPoint ξ 0 / 2 * 2 = quarterCylinderOuterPoint ξ 0; ring);
      (change (1 - quarterCylinderOuterPoint ξ 0 / 2) * 2 +
        quarterCylinderOuterPoint ξ 0 / 2 * 2 = quarterCylinderOuterPoint ξ 1; rw [hx1]; ring);
      (change (1 - quarterCylinderOuterPoint ξ 0 / 2) * 2 +
        quarterCylinderOuterPoint ξ 0 / 2 * 2 = quarterCylinderOuterPoint ξ 2; rw [hx2]; ring) ]

/-- Exact image of `[0, 1 / 2]` under `quarterCylinderOuterPoint`. -/
theorem quarterCylinderOuterPoint_image_left :
    quarterCylinderOuterPoint '' Set.Icc (0 : ℝ) (1 / 2) =
      segment ℝ (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) !₂[0, 2, 2] := by
  ext p; constructor
  · rintro ⟨ξ, hξ, rfl⟩; exact quarterCylinderOuterPoint_eval.2.2.2.1 ξ hξ
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let c := Real.cos (Real.pi / 8)
    let denom : ℝ → ℝ := fun ξ ↦ (1 - 2 * ξ) ^ 2 + 2 * c * (2 * ξ) * (1 - 2 * ξ) + (2 * ξ) ^ 2
    let f : ℝ → ℝ := fun ξ ↦ (2 * c * (2 * ξ) * (1 - 2 * ξ) + 2 * (2 * ξ) ^ 2) / denom ξ
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2)) := ContinuousOn.div (by fun_prop)
      (by fun_prop) fun ξ hξ ↦ (quarterCylinderOuterPoint_Icc_left hξ).1.ne'
    have hf0 : f 0 = 0 := by norm_num [f, denom]
    have hf_half : f (1 / 2) = 2 := by norm_num [f, denom]
    have hmem : 2 * b ∈ Set.Icc (f 0) (f (1 / 2)) := by
      rw [hf0, hf_half]; exact ⟨by linarith, by linarith⟩
    obtain ⟨ξ, hξ, hfξ⟩ := intermediate_value_Icc (by norm_num) hf_cont hmem
    dsimp only [f, denom, c] at hfξ; refine ⟨ξ, hξ, ?_⟩
    rcases quarterCylinderOuterPoint_Icc_left hξ with ⟨_, hx0, hx1, hx2, _, _⟩
    apply euclid3_ext <;> [ (change quarterCylinderOuterPoint ξ 0 = a * 0 + b * 0; simp [hx0]);
      (change quarterCylinderOuterPoint ξ 1 = a * 0 + b * 2; rw [hx1, hfξ]; ring);
      (change quarterCylinderOuterPoint ξ 2 = a * 2 + b * 2; rw [hx2]; linarith) ]

/-- Exact image of `[1 / 2, 1]` under `quarterCylinderOuterPoint`. -/
theorem quarterCylinderOuterPoint_image_right :
    quarterCylinderOuterPoint '' Set.Icc (1 / 2 : ℝ) 1 =
      segment ℝ (!₂[0, 2, 2] : EuclideanSpace ℝ (Fin 3)) !₂[2, 2, 2] := by
  ext p; constructor
  · rintro ⟨ξ, hξ, rfl⟩; exact quarterCylinderOuterPoint_eval.2.2.2.2 ξ hξ
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let c := Real.cos (Real.pi / 8)
    let denom : ℝ → ℝ := fun ξ ↦
      (1 - (2 * ξ - 1)) ^ 2 + 2 * c * (2 * ξ - 1) * (1 - (2 * ξ - 1)) + (2 * ξ - 1) ^ 2
    let f : ℝ → ℝ := fun ξ ↦
      (2 * c * (2 * ξ - 1) * (1 - (2 * ξ - 1)) + 2 * (2 * ξ - 1) ^ 2) / denom ξ
    have hf_cont : ContinuousOn f (Set.Icc (1 / 2 : ℝ) 1) := ContinuousOn.div (by fun_prop)
      (by fun_prop) fun ξ hξ ↦ (quarterCylinderOuterPoint_Icc_right hξ).1.ne'
    have hf_half : f (1 / 2) = 0 := by norm_num [f, denom]
    have hf1 : f 1 = 2 := by norm_num [f, denom]
    have hmem : 2 * b ∈ Set.Icc (f (1 / 2)) (f 1) := by
      rw [hf_half, hf1]; exact ⟨by linarith, by linarith⟩
    obtain ⟨ξ, hξ, hfξ⟩ := intermediate_value_Icc (by norm_num) hf_cont hmem
    dsimp only [f, denom, c] at hfξ; refine ⟨ξ, hξ, ?_⟩
    rcases quarterCylinderOuterPoint_Icc_right hξ with ⟨_, hx0, hx1, hx2, _, _⟩
    apply euclid3_ext <;>
      [ (change quarterCylinderOuterPoint ξ 0 = a * 0 + b * 2; rw [hx0, hfξ]; ring);
        (change quarterCylinderOuterPoint ξ 1 = a * 2 + b * 2; rw [hx1]; linarith);
        (change quarterCylinderOuterPoint ξ 2 = a * 2 + b * 2; rw [hx2]; linarith) ]

private theorem arcCtrl_box :
    ∀ i : Fin 5, quarterCylinderArcCtrl i ∈ Set.Icc (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3))
      !₂[2, 2, 2] := by
  have hs_lo : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs_hi : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  intro i; refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩ <;>
  · fin_cases i <;> fin_cases d <;> simp [quarterCylinderArcCtrl_def] <;> linarith

private theorem outerCtrl_box :
    ∀ i : Fin 5, quarterCylinderOuterCtrl i ∈ Set.Icc (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3))
      !₂[2, 2, 2] := fun i ↦
  ⟨fun d ↦ by fin_cases i <;> fin_cases d <;> norm_num [quarterCylinderOuterCtrl_def],
   fun d ↦ by fin_cases i <;> fin_cases d <;> norm_num [quarterCylinderOuterCtrl_def]⟩

private theorem arc_outer_inner_gt_one {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    1 < (quarterCylinderArcPoint ξ 0 - 2) * (quarterCylinderOuterPoint ξ 0 - 2) +
      quarterCylinderArcPoint ξ 1 * quarterCylinderOuterPoint ξ 1 := by
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hW_pos := NURBS.weightSum_pos_of_sum_eq_one quarterCylinderWeights_pos
    (fun i ↦ xiClampedBasis_nonneg i ξ) (sum_xiClampedBasis_eq_one hξ)
  have hb_nn : ∀ i : Fin 5, 0 ≤ NURBS.basis quarterCylinderWeights (fun j ↦ xiClampedBasis j ξ) i :=
    fun i ↦ NURBS.basis_nonneg (fun j ↦ (quarterCylinderWeights_pos j).le)
      (fun j ↦ xiClampedBasis_nonneg j ξ) i
  have hb_sum := NURBS.sum_basis_eq_one quarterCylinderWeights_pos
    (fun i ↦ xiClampedBasis_nonneg i ξ) (sum_xiClampedBasis_eq_one hξ)
  rcases le_or_gt ξ (1 / 2) with hle | hgt
  · have hleft : ξ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hξ.1, hle⟩
    have hx_le : quarterCylinderArcPoint ξ 0 ≤ 2 - Real.sqrt 2 / 2 := by
      rw [quarterCylinderArcPoint_def, NURBS.point_euclidean_apply, ← one_mul (2 - Real.sqrt 2 / 2),
        ← hb_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_; fin_cases i
      · exact mul_le_mul_of_nonneg_left (by change (1 : ℝ) ≤ _; linarith) (hb_nn 0)
      · exact mul_le_mul_of_nonneg_left (by change (1 : ℝ) ≤ _; linarith) (hb_nn 1)
      · exact le_rfl
      · simp [NURBS.basis_apply, xiClampedBasis_eq_on_Icc_left hleft 3]
      · simp [NURBS.basis_apply, xiClampedBasis_eq_on_Icc_left hleft 4]
    have hy_nn : 0 ≤ quarterCylinderArcPoint ξ 1 :=
      (NURBS.le_point_euclidean_of_le (fun i ↦ (quarterCylinderWeights_pos i).le)
        (fun i ↦ xiClampedBasis_nonneg i ξ) hW_pos.ne' (fun i ↦ (arcCtrl_box i).1)) 1
    rcases quarterCylinderOuterPoint_Icc_left hleft with ⟨_, hxout0, _, _, hyout0, _⟩
    have hprod1 : Real.sqrt 2 ≤
        (quarterCylinderArcPoint ξ 0 - 2) * (quarterCylinderOuterPoint ξ 0 - 2) := by
      rw [hxout0]; linarith
    have hprod2 : 0 ≤ quarterCylinderArcPoint ξ 1 * quarterCylinderOuterPoint ξ 1 :=
      mul_nonneg hy_nn hyout0
    linarith
  · have hright : ξ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hgt.le, hξ.2⟩
    have hy_ge : Real.sqrt 2 / 2 ≤ quarterCylinderArcPoint ξ 1 := by
      rw [quarterCylinderArcPoint_def, NURBS.point_euclidean_apply, ← one_mul (Real.sqrt 2 / 2),
        ← hb_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_; fin_cases i
      · simp [NURBS.basis_apply, xiClampedBasis_eq_on_Icc_right hright 0]
      · simp [NURBS.basis_apply, xiClampedBasis_eq_on_Icc_right hright 1]
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left (by change _ ≤ (1 : ℝ); linarith) (hb_nn 3)
      · exact mul_le_mul_of_nonneg_left (by change _ ≤ (1 : ℝ); linarith) (hb_nn 4)
    have hx_le : quarterCylinderArcPoint ξ 0 ≤ 2 :=
      (NURBS.point_euclidean_le_of_le (fun i ↦ (quarterCylinderWeights_pos i).le)
        (fun i ↦ xiClampedBasis_nonneg i ξ) hW_pos.ne' (fun i ↦ (arcCtrl_box i).2)) 0
    rcases quarterCylinderOuterPoint_Icc_right hright with ⟨_, _, hyout2, _, _, hxout2⟩
    have hprod1 : 0 ≤ (quarterCylinderArcPoint ξ 0 - 2) * (quarterCylinderOuterPoint ξ 0 - 2) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx_le) (sub_nonpos.mpr hxout2)
    have hprod2 : Real.sqrt 2 ≤ quarterCylinderArcPoint ξ 1 * quarterCylinderOuterPoint ξ 1 := by
      rw [hyout2]; linarith
    linarith

private theorem radial_sq_identity (u0 u1 v0 v1 η : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (u0 + η * (v0 - u0)) ^ 2 + (u1 + η * (v1 - u1)) ^ 2 =
      1 + 2 * η * (u0 * v0 + u1 * v1 - 1) + η ^ 2 * ((v0 - u0) ^ 2 + (v1 - u1) ^ 2) := by
  linear_combination (1 - 2 * η) * hu

/-- **Benchmark domain containment and exterior-cylinder theorem**: for all `ξ, η, ζ ∈ [0, 1]`,
`quarterCylinderSolid ξ η ζ` lies inside `[0, 2]^3` and outside `(x_1 - 2)^2 + x_2^2 < 1`,
attaining `= 1` if and only if `η = 0`. -/
theorem quarterCylinderSolid_mem_benchmark_domain {ξ η ζ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1) :
    (∀ d : Fin 3, 0 ≤ quarterCylinderSolid ξ η ζ d ∧ quarterCylinderSolid ξ η ζ d ≤ 2) ∧
      1 ≤ (quarterCylinderSolid ξ η ζ 0 - 2) ^ 2 + (quarterCylinderSolid ξ η ζ 1) ^ 2 ∧
      ((quarterCylinderSolid ξ η ζ 0 - 2) ^ 2 + (quarterCylinderSolid ξ η ζ 1) ^ 2 = 1 ↔
        η = 0) := by
  have hW_pos := NURBS.weightSum_pos_of_sum_eq_one quarterCylinderWeights_pos
    (fun i ↦ xiClampedBasis_nonneg i ξ) (sum_xiClampedBasis_eq_one hξ)
  have harc_box := NURBS.point_euclidean_mem_Icc_of_mem_Icc
    (fun i ↦ (quarterCylinderWeights_pos i).le) (fun i ↦ xiClampedBasis_nonneg i ξ)
    hW_pos.ne' arcCtrl_box
  have hout_box := NURBS.point_euclidean_mem_Icc_of_mem_Icc
    (fun i ↦ (quarterCylinderWeights_pos i).le) (fun i ↦ xiClampedBasis_nonneg i ξ)
    hW_pos.ne' outerCtrl_box
  have hbox0 : 0 ≤ quarterCylinderSolid ξ η ζ 0 ∧ quarterCylinderSolid ξ η ζ 0 ≤ 2 := by
    have ha : 0 ≤ quarterCylinderArcPoint ξ 0 := harc_box.1 0
    have ha' : quarterCylinderArcPoint ξ 0 ≤ 2 := harc_box.2 0
    have ho : 0 ≤ quarterCylinderOuterPoint ξ 0 := hout_box.1 0
    have ho' : quarterCylinderOuterPoint ξ 0 ≤ 2 := hout_box.2 0
    change 0 ≤ (1 - η) * quarterCylinderArcPoint ξ 0 + η * quarterCylinderOuterPoint ξ 0 ∧
      (1 - η) * quarterCylinderArcPoint ξ 0 + η * quarterCylinderOuterPoint ξ 0 ≤ 2
    exact ⟨by nlinarith [hη.1, hη.2], by nlinarith [hη.1, hη.2]⟩
  have hbox1 : 0 ≤ quarterCylinderSolid ξ η ζ 1 ∧ quarterCylinderSolid ξ η ζ 1 ≤ 2 := by
    have ha : 0 ≤ quarterCylinderArcPoint ξ 1 := harc_box.1 1
    have ha' : quarterCylinderArcPoint ξ 1 ≤ 2 := harc_box.2 1
    have ho : 0 ≤ quarterCylinderOuterPoint ξ 1 := hout_box.1 1
    have ho' : quarterCylinderOuterPoint ξ 1 ≤ 2 := hout_box.2 1
    change 0 ≤ (1 - η) * quarterCylinderArcPoint ξ 1 + η * quarterCylinderOuterPoint ξ 1 ∧
      (1 - η) * quarterCylinderArcPoint ξ 1 + η * quarterCylinderOuterPoint ξ 1 ≤ 2
    exact ⟨by nlinarith [hη.1, hη.2], by nlinarith [hη.1, hη.2]⟩
  have hbox2 : 0 ≤ quarterCylinderSolid ξ η ζ 2 ∧ quarterCylinderSolid ξ η ζ 2 ≤ 2 := by
    change 0 ≤ 2 * ζ ∧ 2 * ζ ≤ 2; exact ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  have hcirc := (quarterCylinderArcPoint_on_circle hξ).1
  have hdot := arc_outer_inner_gt_one hξ
  let u0 := quarterCylinderArcPoint ξ 0 - 2; let u1 := quarterCylinderArcPoint ξ 1
  let v0 := quarterCylinderOuterPoint ξ 0 - 2; let v1 := quarterCylinderOuterPoint ξ 1
  have hs0 : quarterCylinderSolid ξ η ζ 0 - 2 = u0 + η * (v0 - u0) := by
    change (1 - η) * quarterCylinderArcPoint ξ 0 + η * quarterCylinderOuterPoint ξ 0 - 2 = _
    dsimp only [u0, v0]; ring
  have hs1 : quarterCylinderSolid ξ η ζ 1 = u1 + η * (v1 - u1) := by
    change (1 - η) * quarterCylinderArcPoint ξ 1 + η * quarterCylinderOuterPoint ξ 1 = _
    dsimp only [u1, v1]; ring
  have hrad_id :
      (quarterCylinderSolid ξ η ζ 0 - 2) ^ 2 + (quarterCylinderSolid ξ η ζ 1) ^ 2 =
        1 + 2 * η * (u0 * v0 + u1 * v1 - 1) + η ^ 2 * ((v0 - u0) ^ 2 + (v1 - u1) ^ 2) := by
    rw [hs0, hs1]; exact radial_sq_identity u0 u1 v0 v1 η hcirc
  have hnonneg1 : 0 ≤ 2 * η * (u0 * v0 + u1 * v1 - 1) := by nlinarith [hη.1, hdot]
  have hnonneg2 : 0 ≤ η ^ 2 * ((v0 - u0) ^ 2 + (v1 - u1) ^ 2) := by positivity
  refine ⟨fun d ↦ by fin_cases d <;> assumption, by linarith [hrad_id, hnonneg1, hnonneg2], ?_⟩
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h0 ↦ by rw [hrad_id, h0]; ring⟩
  have hη_pos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm hne)
  have hstrict : 0 < 2 * η * (u0 * v0 + u1 * v1 - 1) := by nlinarith [hη_pos, hdot]
  linarith [hrad_id, hstrict, hnonneg2]

/-- Benchmark single point heat source placed `0.1 mm` (`100 μm`) from the curved boundary along the
`π / 4` bisector on the top plane `x_3 = 2`. -/
noncomputable def benchmarkLaserSource : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 - (1 + 1 / 10) * (Real.sqrt 2 / 2), (1 + 1 / 10) * (Real.sqrt 2 / 2), 2]

/-- Definitional formula for `benchmarkLaserSource`. -/
theorem benchmarkLaserSource_def :
    benchmarkLaserSource =
      !₂[2 - (1 + 1 / 10) * (Real.sqrt 2 / 2), (1 + 1 / 10) * (Real.sqrt 2 / 2), 2] := rfl

/-- The Euclidean distance from `benchmarkLaserSource` to `quarterCylinderArcPoint (1 / 2)` equals
`1 / 10` (`0.1 mm = 100 μm`). -/
theorem benchmarkLaserSource_distance_to_arc :
    dist benchmarkLaserSource (quarterCylinderArcPoint (1 / 2)) = 1 / 10 := by
  have harc := quarterCylinderArcPoint_eval.2.1
  have h0 : dist (benchmarkLaserSource 0) (quarterCylinderArcPoint (1 / 2) 0) ^ 2 =
      ((1 / 10 : ℝ) * (Real.sqrt 2 / 2)) ^ 2 := by
    rw [benchmarkLaserSource_def, harc, Real.dist_eq, sq_abs]
    change ((2 - (1 + 1 / 10) * (Real.sqrt 2 / 2)) - (2 - Real.sqrt 2 / 2)) ^ 2 = _; ring
  have h1 : dist (benchmarkLaserSource 1) (quarterCylinderArcPoint (1 / 2) 1) ^ 2 =
      ((1 / 10 : ℝ) * (Real.sqrt 2 / 2)) ^ 2 := by
    rw [benchmarkLaserSource_def, harc, Real.dist_eq, sq_abs]
    change ((1 + 1 / 10) * (Real.sqrt 2 / 2) - Real.sqrt 2 / 2) ^ 2 = _; ring
  have h2 : dist (benchmarkLaserSource 2) (quarterCylinderArcPoint (1 / 2) 2) ^ 2 = 0 := by
    rw [benchmarkLaserSource_def, harc, Real.dist_eq, sq_abs]; change ((2 : ℝ) - 2) ^ 2 = 0; ring
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, h0, h1, h2]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsum : ((1 / 10 : ℝ) * (Real.sqrt 2 / 2)) ^ 2 + ((1 / 10 : ℝ) * (Real.sqrt 2 / 2)) ^ 2 + 0 =
      (1 / 10 : ℝ) ^ 2 := by linear_combination (1 / 200 : ℝ) * hs2
  rw [hsum, Real.sqrt_sq (by norm_num)]

/-- `benchmarkLaserSource` lies strictly inside `[0, 2]^3` outside the closed quarter-cylinder. -/
theorem benchmarkLaserSource_mem_benchmark_domain :
    (∀ d : Fin 3, 0 ≤ benchmarkLaserSource d ∧ benchmarkLaserSource d ≤ 2) ∧
      1 < (benchmarkLaserSource 0 - 2) ^ 2 + (benchmarkLaserSource 1) ^ 2 := by
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs_hi : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hb0 : benchmarkLaserSource 0 = 2 - (1 + 1 / 10) * (Real.sqrt 2 / 2) := rfl
  have hb1 : benchmarkLaserSource 1 = (1 + 1 / 10) * (Real.sqrt 2 / 2) := rfl
  have hb2 : benchmarkLaserSource 2 = 2 := rfl
  have hbox0 : 0 ≤ benchmarkLaserSource 0 ∧ benchmarkLaserSource 0 ≤ 2 := by
    rw [hb0]; constructor <;> linarith
  have hbox1 : 0 ≤ benchmarkLaserSource 1 ∧ benchmarkLaserSource 1 ≤ 2 := by
    rw [hb1]; constructor <;> linarith
  have hbox2 : 0 ≤ benchmarkLaserSource 2 ∧ benchmarkLaserSource 2 ≤ 2 := by rw [hb2]; norm_num
  refine ⟨fun d ↦ by fin_cases d <;> assumption, ?_⟩
  rw [hb0, hb1]; have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have heq : ((2 - (1 + 1 / 10) * (Real.sqrt 2 / 2)) - 2) ^ 2 +
      ((1 + 1 / 10) * (Real.sqrt 2 / 2)) ^ 2 = 121 / 100 := by
    linear_combination (121 / 200 : ℝ) * hs2
  linarith

end Papers.arxiv_2511_20432

end
