module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moysey Brio, Jean-Guy Caputo, "Numerical
   analysis of scattering on combinatorial graphs", arXiv:2508.20781 (v1),
   https://arxiv.org/abs/2508.20781v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_20781.OptimizationAndGrid

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases

/-!
# Impedance Refinements on `gsqaa` and Scattering on the 14-Vertex Graph `g14`

This module formalizes the remaining Section 3.2 `v = 0.5` impedance results on `gsqaa`
(`bc.tex:571-572, 585-586, 599`)—including the impedance-scaled `λ = 5` eigenvector, exact
vertex-5 scattering solutions at `k = √2 / 2` and `k = 1`, and global refutation of the
claimed `|b| = 0` zero at vertex 5—together with general `2 × 2` scattering norm formulas,
band-wide `IntervalIntegrable` and `T ≤ 2` bounds, and Section 3.3 `g14` graph definitions
and exact rational scattering evaluations (`bc.tex:665-691`, Figs. `w1w06g14.eps`,
`histTRANSg14.eps`) from Moysey Brio and Jean-Guy Caputo, "Numerical analysis of scattering on
combinatorial graphs" (`arXiv:2508.20781v1`).

## Main declarations

- `Papers.arxiv_2508_20781.gsqaa_vHalf_kSqrt5Div2_eigen`: `√5 / 2 ∈ (0, 2)` and impedance
  scaling of the `λ = 5` eigenvector under `v = 1 / 2`.
- `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex5_solutions`: exact scattering amplitudes for
  vertex 5 at `v = 1 / 2` (`k = √2 / 2` and `k = 1`).
- `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex5_scatSys_b_ne_zero`,
  `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex5_b_ne_zero`: global refutation of `|b| = 0`
  for vertex 5 at `v = 1 / 2` across `(0, 2]` (block system) and `(0, 2)` (scattering matrix).
- `Papers.arxiv_2508_20781.scatteringMatrix_entry_norm_sq_le_one`,
  `Papers.arxiv_2508_20781.totalTransmission_intervalIntegrable`,
  `Papers.arxiv_2508_20781.totalTransmission_le_two`,
  `Papers.arxiv_2508_20781.scatteringMatrix_finTwo_col1_norm_sq`: unconditional unitarity
  entry bound, integrability, `T ≤ 2` bound, and closed-form `2 × 2` transmission formula.
- `Papers.arxiv_2508_20781.g14Graph`, `Papers.arxiv_2508_20781.g14Attach`,
  `Papers.arxiv_2508_20781.g14_totalTransmission_nonneg`,
  `Papers.arxiv_2508_20781.g14_totalTransmission_intervalIntegrable`,
  `Papers.arxiv_2508_20781.g14_totalTransmission_le_two`: 14-vertex graph `g14` and
  total transmission bounds.
- `Papers.arxiv_2508_20781.g14_vOne_vertex3_values`,
  `Papers.arxiv_2508_20781.g14_vOne_vertex13_values`,
  `Papers.arxiv_2508_20781.g14_vQuarter_vertex5_kOne`,
  `Papers.arxiv_2508_20781.g14_vQuarter_vertex8_kOne`: exact rational `g14` scattering
  evaluations at `v = 1` (`k = 1, √2, √3`) and `v = 1 / 4` (`k = 1`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open scoped Matrix

/-! ## Remaining `gsqaa` Impedance `v = 0.5` Results -/

private def gsqaaLapRat' : Matrix (Fin 6) (Fin 6) ℚ :=
  !![ 2, -1,  0, -1,  0,  0;
     -1,  2, -1,  0,  0,  0;
      0, -1,  3, -1, -1,  0;
     -1,  0, -1,  3,  0, -1;
      0,  0, -1,  0,  2, -1;
      0,  0,  0, -1, -1,  2]

private theorem gsqaa_degree_eq' (i : Fin 6) :
    (gsqaaGraph.degree i : ℝ) = (![2, 2, 3, 3, 2, 2] : Fin 6 → ℝ) i := by
  rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_six]
  fin_cases i <;> simp [gsqaaGraph_adj_iff] <;> norm_num

private theorem gsqaa_lapMatrix_eq' :
    gsqaaGraph.lapMatrix ℝ = gsqaaLapRat'.map (Rat.castHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      gsqaa_degree_eq', gsqaaGraph_adj_iff, gsqaaLapRat']

private def gsqaaInteriorRat' (j : Fin 6) (vSq kSq : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  vSq • gsqaaLapRat' +
    Matrix.diagonal (fun i ↦ (if i = 5 then 1 else 0) + (if i = 0 then 1 else 0) +
      (if i = j then 1 else 0)) -
    kSq • 1

private theorem gsqaaInteriorRat_apply' (j : Fin 6) (vSq kSq : ℚ) (i r : Fin 6) :
    gsqaaInteriorRat' j vSq kSq i r =
      vSq * gsqaaLapRat' i r +
        (if i = r then (if i = 5 then 1 else 0) + (if i = 0 then 1 else 0) +
          (if i = j then 1 else 0) - kSq else 0) := by
  by_cases hir : i = r <;> simp [gsqaaInteriorRat', hir]; ring

private theorem gsqaa_leadDegreeMatrix_eq' (j : Fin 6) :
    leadDegreeMatrix (gsqaaAttach j) =
      (Matrix.diagonal fun i : Fin 6 ↦
        (if i = 5 then (1 : ℚ) else 0) + (if i = 0 then 1 else 0) +
          (if i = j then 1 else 0)).map (Rat.castHom ℝ) := by
  have h0 : gsqaaAttach j 0 = 5 := by simp
  have h1 : gsqaaAttach j 1 = 0 := by simp
  have h2 : gsqaaAttach j 2 = j := by simp
  rw [leadDegreeMatrix_def]
  ext i r
  simp only [Matrix.mul_apply, Matrix.transpose_apply, leadMatrix_apply, Fin.sum_univ_three,
    h0, h1, h2, Matrix.map_apply, Rat.coe_castHom, Matrix.diagonal_apply]
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte, Rat.cast_add]
    split_ifs <;> norm_num
  · simp only [hir, ↓reduceIte, Rat.cast_zero]
    have hmul (a : Fin 6) :
        (if i = a then (1 : ℝ) else 0) * (if r = a then 1 else 0) = 0 := by
      split_ifs with ha hb
      · exact absurd (ha.trans hb.symm) hir
      · ring
      · ring
      · ring
    rw [hmul 5, hmul 0, hmul j]
    norm_num

private theorem gsqaa_interiorMatrix_eq' (j : Fin 6) {v k : ℝ} {vSq kSq : ℚ}
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ)) :
    interiorMatrix gsqaaGraph (gsqaaAttach j) v k =
      (gsqaaInteriorRat' j vSq kSq).map (Rat.castHom ℝ) := by
  rw [interiorMatrix_def, internalHelmholtz_def, internalLap_def, gsqaa_lapMatrix_eq',
    gsqaa_leadDegreeMatrix_eq', hv, hk]
  ext i r
  by_cases hir : i = r <;> simp [gsqaaInteriorRat', hir]; ring

private theorem gsqaa_isUnit_interior' (j : Fin 6) {v k : ℝ} {vSq kSq : ℚ}
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ))
    (Finv : Matrix (Fin 6) (Fin 6) ℚ) (hinv : gsqaaInteriorRat' j vSq kSq * Finv = 1) :
    IsUnit (interiorMatrix gsqaaGraph (gsqaaAttach j) v k) := by
  rw [gsqaa_interiorMatrix_eq' j hv hk]
  have h1 : (gsqaaInteriorRat' j vSq kSq).map (Rat.castHom ℝ) *
      Finv.map (Rat.castHom ℝ) = 1 := by
    rw [← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _)]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h1)

private theorem norm_sq_add_mul_I' (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

private theorem cexp_dispersion_of_sq' {k kSq r : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) (hr0 : 0 ≤ r)
    (hkSq : k ^ 2 = kSq) (hr : r ^ 2 = kSq * (4 - kSq)) :
    Complex.exp (Complex.I * dispersionAlpha k) =
      ((1 - kSq / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I ∧
    Complex.exp (-Complex.I * dispersionAlpha k) =
      ((1 - kSq / 2 : ℝ) : ℂ) - ((r / 2 : ℝ) : ℂ) * Complex.I := by
  set α := dispersionAlpha k
  have hα0 : 0 ≤ α / 2 := by linarith [dispersionAlpha_nonneg hk0]
  have hαπ : α / 2 ≤ Real.pi / 2 := by linarith [dispersionAlpha_le_pi hk2]
  have hsin_half : Real.sin (α / 2) = k / 2 := sin_dispersionAlpha_div_two (by linarith) hk2
  have hcos_nonneg : 0 ≤ Real.cos (α / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hαπ⟩
  have hcos_half : Real.cos (α / 2) = Real.sqrt (4 - k ^ 2) / 2 := by
    have hsq : Real.cos (α / 2) ^ 2 = (4 - k ^ 2) / 4 := by
      have h1 := Real.cos_sq_add_sin_sq (α / 2)
      rw [hsin_half] at h1
      linarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_sq hcos_nonneg, hsq, Real.sqrt_div (by nlinarith), hsqrt4]
  have hcos : Real.cos α = 1 - kSq / 2 := by
    have hα : α = 2 * (α / 2) := by ring
    have hsin_sq : Real.sin (α / 2) ^ 2 = k ^ 2 / 4 := by rw [hsin_half]; ring
    conv_lhs => rw [hα, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (α / 2), hsin_sq, hkSq]
  have hprod : k * Real.sqrt (4 - k ^ 2) = r := by
    have h4 : 0 ≤ 4 - k ^ 2 := by nlinarith
    have hnn : 0 ≤ k * Real.sqrt (4 - k ^ 2) := mul_nonneg hk0 (Real.sqrt_nonneg _)
    have hsq : (k * Real.sqrt (4 - k ^ 2)) ^ 2 = r ^ 2 := by
      calc (k * Real.sqrt (4 - k ^ 2)) ^ 2 = k ^ 2 * (Real.sqrt (4 - k ^ 2)) ^ 2 := by ring
      _ = k ^ 2 * (4 - k ^ 2) := by rw [Real.sq_sqrt h4]
      _ = kSq * (4 - kSq) := by rw [hkSq]
      _ = r ^ 2 := hr.symm
    nlinarith
  have hsin : Real.sin α = r / 2 := by
    have hα : α = 2 * (α / 2) := by ring
    conv_lhs => rw [hα, Real.sin_two_mul]
    rw [hsin_half, hcos_half]
    linarith
  have hexpP : Complex.exp (Complex.I * α) =
      ((1 - kSq / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (α : ℂ), Complex.exp_ofReal_mul_I, hcos, hsin]
  have hexpM : Complex.exp (-Complex.I * α) =
      ((1 - kSq / 2 : ℝ) : ℂ) - ((r / 2 : ℝ) : ℂ) * Complex.I := by
    have hneg : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hcos, hsin]
    push_cast
    ring
  exact ⟨hexpP, hexpM⟩

private theorem gsqaa_solve_col1' (j : Fin 6) (v k : ℝ) (vSq kSq : ℚ)
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ)) (hk0 : 0 < k) (hk2 : k < 2)
    (Finv : Matrix (Fin 6) (Fin 6) ℚ) (hinv : gsqaaInteriorRat' j vSq kSq * Finv = 1)
    (φ : Fin 6 → ℂ) (b : Fin 3 → ℂ)
    (h1 : -((gsqaaInteriorRat' j vSq kSq).map (Rat.castHom ℂ)) *ᵥ φ +
        (leadMatrix (gsqaaAttach j)).map Complex.ofReal *ᵥ b =
      -((leadMatrix (gsqaaAttach j)).map Complex.ofReal *ᵥ Pi.single 1 (1 : ℂ)))
    (h2 : (leadMatrix (gsqaaAttach j))ᵀ.map Complex.ofReal *ᵥ φ -
        Complex.exp (-Complex.I * dispersionAlpha k) • b =
      Complex.exp (Complex.I * dispersionAlpha k) • Pi.single 1 (1 : ℂ)) :
    scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 0 1 = b 0 ∧
      scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 1 1 = b 1 ∧
      scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 2 1 = b 2 := by
  have hF := gsqaa_isUnit_interior' j hv hk Finv hinv
  have hInt : (internalHelmholtz gsqaaGraph (gsqaaAttach j) v k).map Complex.ofReal =
      -((gsqaaInteriorRat' j vSq kSq).map (Rat.castHom ℂ)) := by
    have hF' : internalHelmholtz gsqaaGraph (gsqaaAttach j) v k =
        -((gsqaaInteriorRat' j vSq kSq).map (Rat.castHom ℝ)) := by
      rw [← neg_neg (internalHelmholtz gsqaaGraph (gsqaaAttach j) v k), ← interiorMatrix_def,
        gsqaa_interiorMatrix_eq' j hv hk]
    rw [hF']
    ext i r
    simp
  have hSys : scatteringBlockMatrix gsqaaGraph (gsqaaAttach j) v k *ᵥ Sum.elim φ b =
      scatteringBlockRhs (gsqaaAttach j) k (Pi.single 1 1) := by
    rw [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def, hInt, h1, h2]
  have hb := ((scatSys_iff_scatteringMatrix hF hk0 hk2 (Pi.single 1 1) b φ).mp hSys).1
  have hcol : ∀ l : Fin 3, scatteringMatrix gsqaaGraph (gsqaaAttach j) v k l 1 = b l := by
    intro l
    simpa [Matrix.mulVec_single] using (congrFun hb l).symm
  exact ⟨hcol 0, hcol 1, hcol 2⟩

/-- At `v = 1 / 2`, the scaled wavenumber `√5 / 2` lies inside `(0, 2)` and solves the
impedance-scaled kernel equation for the `λ = 5` Laplacian eigenvector (`bc.tex:571-572`). -/
theorem gsqaa_vHalf_kSqrt5Div2_eigen :
    Real.sqrt 5 / 2 ∈ Set.Ioo (0 : ℝ) 2 ∧
      ((1 / 2 : ℝ) ^ 2 • internalLap gsqaaGraph + (Real.sqrt 5 / 2) ^ 2 • 1) *ᵥ
        (![-1, 1, -2, 2, 1, -1] : Fin 6 → ℝ) = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hmem : Real.sqrt 5 / 2 ∈ Set.Ioo (0 : ℝ) 2 := ⟨by positivity, by nlinarith⟩
  refine ⟨hmem, ?_⟩
  rw [internalEigen_impedance_scaling gsqaaGraph (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hkdiv : (Real.sqrt 5 / 2 / (1 / 2)) ^ 2 = (5 : ℝ) := by linarith
  have hLap : gsqaaGraph.lapMatrix ℝ *ᵥ (![-1, 1, -2, 2, 1, -1] : Fin 6 → ℝ) =
      (5 : ℝ) • ![-1, 1, -2, 2, 1, -1] :=
    gsqaa_lapMatrix_eigenpairs.2.2.2.2.2.1
  rw [hkdiv, Matrix.add_mulVec, internalLap_def, Matrix.neg_mulVec, hLap, Matrix.smul_mulVec,
    Matrix.one_mulVec, neg_add_cancel]

private theorem gsqaa_vHalf_vertex5_kSqrt2Div2 :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) (Real.sqrt 2 / 2)
    ‖S 0 1‖ ^ 2 = 7 / 218 ∧ ‖S 1 1‖ ^ 2 = 81 / 109 ∧ ‖S 2 1‖ ^ 2 = 49 / 218 := by
  have hv : ((1 / 2 : ℝ) ^ 2) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hk2 : (Real.sqrt 2 / 2) ^ 2 = ((1 / 2 : ℚ) : ℝ) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast; linarith
  have hk0 : 0 < Real.sqrt 2 / 2 := by positivity
  have hklt : Real.sqrt 2 / 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq' (kSq := 1 / 2) (r := Real.sqrt 7 / 2)
    hk0.le hklt.le (by positivity)
    (by have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); linarith)
    (by have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num); linarith)
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![11 / 13, -7 / 13, -11 / 13, -1 / 13, -3 / 13, -1 / 13;
       -7 / 13, 47 / 13, -45 / 13, -75 / 13, -17 / 13, -23 / 13;
       -11 / 13, -45 / 13, 11 / 13, 1 / 13, 3 / 13, 1 / 13;
       -1 / 13, -75 / 13, 1 / 13, 71 / 13, 5 / 13, 19 / 13;
       -3 / 13, -17 / 13, 3 / 13, 5 / 13, 15 / 13, 5 / 13;
       -1 / 13, -23 / 13, 1 / 13, 19 / 13, 5 / 13, 19 / 13]
  let φ : Fin 6 → ℂ :=
    ![((651 / 436 : ℝ) : ℂ) + ((37 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((-693 / 436 : ℝ) : ℂ) + ((45 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((-651 / 436 : ℝ) : ℂ) + ((-37 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((77 / 436 : ℝ) : ℂ) + ((-5 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((-35 / 436 : ℝ) : ℂ) + ((-77 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((77 / 436 : ℝ) : ℂ) + ((-5 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((133 / 872 : ℝ) : ℂ) + ((31 * Real.sqrt 7 / 872 : ℝ) : ℂ) * Complex.I,
      ((369 / 436 : ℝ) : ℂ) + ((27 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((217 / 872 : ℝ) : ℂ) + ((-133 * Real.sqrt 7 / 872 : ℝ) : ℂ) * Complex.I]
  obtain ⟨ha, hb, hc⟩ := gsqaa_solve_col1' 4 (1 / 2) (Real.sqrt 2 / 2) (1 / 4) (1 / 2)
    hv hk2 hk0 hklt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply', gsqaaLapRat', Finv, Matrix.mul_apply,
          Fin.sum_univ_six] <;> norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply', gsqaaLapRat', φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num <;> ring_nf)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)])
  dsimp only
  rw [ha, hb, hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show b 0 = ((133 / 872 : ℝ) : ℂ) + ((31 * Real.sqrt 7 / 872 : ℝ) : ℂ) * Complex.I
      from rfl, norm_sq_add_mul_I']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  · rw [show b 1 = ((369 / 436 : ℝ) : ℂ) + ((27 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I
      from rfl, norm_sq_add_mul_I']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  · rw [show b 2 = ((217 / 872 : ℝ) : ℂ) + ((-133 * Real.sqrt 7 / 872 : ℝ) : ℂ) * Complex.I
      from rfl, norm_sq_add_mul_I']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

private theorem gsqaa_vHalf_vertex5_kOne :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) 1
    ‖S 0 1‖ ^ 2 = 21 / 73 ∧ ‖S 1 1‖ ^ 2 = 37 / 511 ∧ ‖S 2 1‖ ^ 2 = 327 / 511 := by
  have hv : ((1 / 2 : ℝ) ^ 2) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hk2 : ((1 : ℝ) ^ 2) = ((1 : ℚ) : ℝ) := by norm_num
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq' (k := 1) (kSq := 1) (r := Real.sqrt 3)
    (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![1 / 5, -7 / 5, 13 / 5, -11 / 5, 1, -3 / 5;
       -7 / 5, -11 / 5, 9 / 5, -3 / 5, 1, 1 / 5;
       13 / 5, 9 / 5, -31 / 5, 17 / 5, -3, 1 / 5;
       -11 / 5, -3 / 5, 17 / 5, -19 / 5, 1, -7 / 5;
       1, 1, -3, 1, 1, 1;
       -3 / 5, 1 / 5, 1 / 5, -7 / 5, 1, 9 / 5]
  let φ : Fin 6 → ℂ :=
    ![((375 / 1022 : ℝ) : ℂ) + ((649 * Real.sqrt 3 / 1022 : ℝ) : ℂ) * Complex.I,
      ((-921 / 1022 : ℝ) : ℂ) + ((401 * Real.sqrt 3 / 1022 : ℝ) : ℂ) * Complex.I,
      ((1467 / 1022 : ℝ) : ℂ) + ((-1451 * Real.sqrt 3 / 1022 : ℝ) : ℂ) * Complex.I,
      ((-1317 / 1022 : ℝ) : ℂ) + ((893 * Real.sqrt 3 / 1022 : ℝ) : ℂ) * Complex.I,
      ((771 / 1022 : ℝ) : ℂ) + ((157 * Real.sqrt 3 / 1022 : ℝ) : ℂ) * Complex.I,
      ((-75 / 146 : ℝ) : ℂ) + ((-13 * Real.sqrt 3 / 146 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((-9 / 73 : ℝ) : ℂ) + ((-22 * Real.sqrt 3 / 73 : ℝ) : ℂ) * Complex.I,
      ((-275 / 1022 : ℝ) : ℂ) + ((Real.sqrt 3 / 1022 : ℝ) : ℂ) * Complex.I,
      ((75 / 511 : ℝ) : ℂ) + ((232 * Real.sqrt 3 / 511 : ℝ) : ℂ) * Complex.I]
  obtain ⟨ha, hb, hc⟩ := gsqaa_solve_col1' 4 (1 / 2) 1 (1 / 4) 1
    hv hk2 (by norm_num) (by norm_num) Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply', gsqaaLapRat', Finv, Matrix.mul_apply,
          Fin.sum_univ_six] <;> norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply', gsqaaLapRat', φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num <;> ring_nf)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  dsimp only
  rw [ha, hb, hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show b 0 = ((-9 / 73 : ℝ) : ℂ) + ((-22 * Real.sqrt 3 / 73 : ℝ) : ℂ) * Complex.I
      from rfl, norm_sq_add_mul_I']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [show b 1 = ((-275 / 1022 : ℝ) : ℂ) + ((Real.sqrt 3 / 1022 : ℝ) : ℂ) * Complex.I
      from rfl, norm_sq_add_mul_I']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [show b 2 = ((75 / 511 : ℝ) : ℂ) + ((232 * Real.sqrt 3 / 511 : ℝ) : ℂ) * Complex.I
      from rfl, norm_sq_add_mul_I']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Exact `v = 1 / 2` scattering solutions at vertex 5 (`gsqaaAttach 4`) for `k = √2 / 2` and
`k = 1` (`bc.tex:599`): both `|a|^2 = 7/218` and `|c|^2 = 49/218` lie below `1 / 4` at `√2 / 2`
and strictly increase at `k = 1` (`21/73` and `327/511`), while `|b|^2 = 37/511 > 0`. -/
theorem gsqaa_vHalf_vertex5_solutions :
    let S1 := scatteringMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) (Real.sqrt 2 / 2)
    let S2 := scatteringMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) 1
    ‖S1 0 1‖ ^ 2 = 7 / 218 ∧ ‖S1 1 1‖ ^ 2 = 81 / 109 ∧ ‖S1 2 1‖ ^ 2 = 49 / 218 ∧
      ‖S1 0 1‖ ^ 2 < 1 / 4 ∧ ‖S1 2 1‖ ^ 2 < 1 / 4 ∧
      ‖S2 0 1‖ ^ 2 = 21 / 73 ∧ ‖S2 1 1‖ ^ 2 = 37 / 511 ∧ ‖S2 2 1‖ ^ 2 = 327 / 511 ∧
      ‖S1 0 1‖ ^ 2 < ‖S2 0 1‖ ^ 2 ∧ ‖S1 2 1‖ ^ 2 < ‖S2 2 1‖ ^ 2 ∧ 0 < ‖S2 1 1‖ ^ 2 := by
  dsimp only
  obtain ⟨ha1, hb1, hc1⟩ := gsqaa_vHalf_vertex5_kSqrt2Div2
  obtain ⟨ha2, hb2, hc2⟩ := gsqaa_vHalf_vertex5_kOne
  refine ⟨ha1, hb1, hc1, ?_, ?_, ha2, hb2, hc2, ?_, ?_, ?_⟩
  · rw [ha1]; norm_num
  · rw [hc1]; norm_num
  · rw [ha1, ha2]; norm_num
  · rw [hc1, hc2]; norm_num
  · rw [hb2]; norm_num

/-- Global refutation of the claimed `|b| = 0` zero at vertex 5, `v = 1 / 2` (`bc.tex:599`) for
the coupled block system `scatSys`: no wavenumber `k ∈ (0, 2]` admits a solution `(φ, b)` with
`b 1 = 0`. -/
theorem gsqaa_vHalf_vertex5_scatSys_b_ne_zero :
    ¬ ∃ k ∈ Set.Ioc (0 : ℝ) 2, ∃ (φ : Fin 6 → ℂ) (b : Fin 3 → ℂ),
      scatteringBlockMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) k *ᵥ Sum.elim φ b =
        scatteringBlockRhs (gsqaaAttach 4) k (Pi.single 1 1) ∧ b 1 = 0 := by
  rintro ⟨k, ⟨hk0, hk2⟩, φ, b, hsys, hb1⟩
  rw [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def] at hsys
  have hrow1 : (internalHelmholtz gsqaaGraph (gsqaaAttach 4) (1 / 2) k).map Complex.ofReal *ᵥ φ +
      (leadMatrix (gsqaaAttach 4)).map Complex.ofReal *ᵥ b =
      -((leadMatrix (gsqaaAttach 4)).map Complex.ofReal *ᵥ Pi.single 1 (1 : ℂ)) :=
    funext fun i ↦ congrFun hsys (Sum.inl i)
  have hrow2 : (leadMatrix (gsqaaAttach 4))ᵀ.map Complex.ofReal *ᵥ φ -
      Complex.exp (-Complex.I * dispersionAlpha k) • b =
      Complex.exp (Complex.I * dispersionAlpha k) • Pi.single 1 (1 : ℂ) :=
    funext fun l ↦ congrFun hsys (Sum.inr l)
  set ep : ℂ := Complex.exp (Complex.I * dispersionAlpha k)
  set em : ℂ := Complex.exp (-Complex.I * dispersionAlpha k)
  set u : ℂ := (k : ℂ) ^ 2
  have hepm : ep * em = 1 := by
    dsimp only [ep, em]
    rw [← Complex.exp_add]
    simp
  have hep_quad : ep ^ 2 - (2 - u) * ep + 1 = 0 := by
    have hsum := cexp_dispersionAlpha_add_neg hk0.le hk2
    change ep + em = 2 - u at hsum
    calc
      ep ^ 2 - (2 - u) * ep + 1 = ep ^ 2 - (ep + em) * ep + ep * em := by
        rw [hsum, hepm]
      _ = 0 := by ring
  have hφ0 : φ 0 = ep := by
    have h := congrFun hrow2 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, leadMatrix_transpose_mulVec,
      gsqaaAttach_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hb1, mul_zero, sub_zero,
      Pi.single_eq_same, mul_one] at h
    exact h
  have hb0 : b 0 = ep * φ 5 := by
    have h := congrFun hrow2 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, leadMatrix_transpose_mulVec,
      gsqaaAttach_apply, Matrix.cons_val_zero, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      mul_zero] at h
    have hmul := congrArg (ep * ·) h
    simp only [mul_zero, mul_sub] at hmul
    rw [← mul_assoc, hepm, one_mul] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hb2 : b 2 = ep * φ 4 := by
    have h := congrFun hrow2 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, leadMatrix_transpose_mulVec,
      gsqaaAttach_apply, Matrix.cons_val_two,
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero] at h
    have hmul := congrArg (ep * ·) h
    simp only [mul_zero, mul_sub] at hmul
    rw [← mul_assoc, hepm, one_mul] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hvSq : ((1 / 2 : ℝ) ^ 2) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hF : (internalHelmholtz gsqaaGraph (gsqaaAttach 4) (1 / 2) k).map Complex.ofReal =
      -((gsqaaInteriorRat' 4 (1 / 4) 0).map (Rat.castHom ℂ)) +
        u • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    rw [internalHelmholtz_def, internalLap_def, gsqaa_lapMatrix_eq', gsqaa_leadDegreeMatrix_eq',
      hvSq]
    ext i r
    by_cases hir : i = r
    · simp [gsqaaInteriorRat', hir, u]; ring
    · simp [gsqaaInteriorRat', hir, u]
  have hsys4 : ∀ i : Fin 6,
      (4 : ℂ) * ((internalHelmholtz gsqaaGraph (gsqaaAttach 4) (1 / 2) k).map Complex.ofReal *ᵥ
        φ + (leadMatrix (gsqaaAttach 4)).map Complex.ofReal *ᵥ b) i =
      if i = 0 then -4 else 0 := by
    intro i
    rw [congrFun hrow1 i]
    simp only [Pi.neg_apply, Matrix.mulVec_single]
    fin_cases i <;> simp [gsqaaAttach_apply, leadMatrix_apply]
  let c0 : ℂ := ep ^ 2 * (-1024 * u ^ 3 + 2048 * u ^ 2 - 1216 * u + 208) +
    ep * (-2048 * u ^ 4 + 7168 * u ^ 3 - 8448 * u ^ 2 + 3904 * u - 580) -
    1024 * u ^ 5 + 5120 * u ^ 4 - 9472 * u ^ 3 + 7984 * u ^ 2 - 2996 * u + 387
  let c1 : ℂ := ep ^ 2 * (256 * u ^ 2 - 384 * u + 144) +
    ep * (512 * u ^ 3 - 1536 * u ^ 2 + 1408 * u - 408) +
    256 * u ^ 4 - 1152 * u ^ 3 + 1824 * u ^ 2 - 1200 * u + 279
  let c2 : ℂ := ep ^ 2 * (80 - 128 * u) + ep * (-256 * u ^ 2 + 544 * u - 236) -
    128 * u ^ 3 + 464 * u ^ 2 - 520 * u + 171
  let c3 : ℂ := ep ^ 2 * (256 * u ^ 2 - 320 * u + 96) +
    ep * (512 * u ^ 3 - 1408 * u ^ 2 + 1136 * u - 280) +
    256 * u ^ 4 - 1088 * u ^ 3 + 1600 * u ^ 2 - 956 * u + 199
  let c4 : ℂ := ep * (32 * u - 20) + 48 * u ^ 2 - 88 * u + 35
  let c5 : ℂ := ep * (-64 * u ^ 2 + 80 * u - 24) - 64 * u ^ 3 + 176 * u ^ 2 - 148 * u + 39
  have h0 := hsys4 0
  have h1 := hsys4 1
  have h2 := hsys4 2
  have h3 := hsys4 3
  have h4 := hsys4 4
  have h5 := hsys4 5
  rw [hF] at h0 h1 h2 h3 h4 h5
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six, Fin.sum_univ_three, Matrix.map_apply, Rat.coe_castHom,
    gsqaaInteriorRat_apply', gsqaaLapRat', leadMatrix_apply, gsqaaAttach_apply]
    at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  rw [hb1] at h0
  rw [hφ0] at h0 h1 h3
  rw [hb2] at h4
  rw [hb0] at h5
  let comb : ℂ := c0 * (-4 - ((4 * u - 6) * ep + φ 1 + φ 3)) +
    c1 * (0 - (ep + (4 * u - 2) * φ 1 + φ 2)) +
    c2 * (0 - (φ 1 + (4 * u - 3) * φ 2 + φ 3 + φ 4)) +
    c3 * (0 - (ep + φ 2 + (4 * u - 3) * φ 3 + φ 5)) +
    c4 * (0 - (φ 2 + (4 * u - 6 + 4 * ep) * φ 4 + φ 5)) +
    c5 * (0 - (φ 3 + φ 4 + (4 * u - 6 + 4 * ep) * φ 5))
  have hh0 : (4 * u - 6) * ep + φ 1 + φ 3 = -4 := by linear_combination h0
  have hh1 : ep + (4 * u - 2) * φ 1 + φ 2 = 0 := by linear_combination 4 * h1
  have hh2 : φ 1 + (4 * u - 3) * φ 2 + φ 3 + φ 4 = 0 := by linear_combination 4 * h2
  have hh3 : ep + φ 2 + (4 * u - 3) * φ 3 + φ 5 = 0 := by linear_combination 4 * h3
  have hh4 : φ 2 + (4 * u - 6 + 4 * ep) * φ 4 + φ 5 = 0 := by linear_combination 4 * h4
  have hh5 : φ 3 + φ 4 + (4 * u - 6 + 4 * ep) * φ 5 = 0 := by linear_combination 4 * h5
  have hcomb : comb = 0 := by
    dsimp only [comb]
    rw [hh0, hh1, hh2, hh3, hh4, hh5]
    ring
  let qim : ℂ := 192 * u ^ 4 - 224 * u ^ 3 - 72 * u ^ 2 + 116 * u - 15
  let qre : ℂ := -512 * u ^ 4 + 832 * u ^ 3 - 272 * u ^ 2 - 56 * u + 15
  let qquo : ℂ := ep * (4096 * u ^ 4 - 14336 * u ^ 3 + 16640 * u ^ 2 - 7424 * u + 1008) +
    4096 * u ^ 5 - 18432 * u ^ 4 + 34560 * u ^ 3 - 30848 * u ^ 2 + 12208 * u - 1608
  have hid : comb = qquo * (ep ^ 2 - (2 - u) * ep + 1) + 4 * (ep * qim + qre) := by
    dsimp only [comb, c0, c1, c2, c3, c4, c5, qquo, qim, qre]
    ring
  rw [hid, hep_quad, mul_zero, zero_add] at hcomb
  have heq0 : ep * qim + qre = 0 := by linear_combination hcomb / 4
  rcases eq_or_lt_of_le hk2 with rfl | hklt
  · have hep2 : ep = -1 := by
      dsimp only [ep]
      rw [dispersionAlpha_two, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    have hu4 : u = 4 := by dsimp only [u]; norm_num
    rw [hep2] at heq0
    dsimp only [qim, qre] at heq0
    rw [hu4] at heq0
    norm_num at heq0
  · let uR : ℝ := k ^ 2
    let qimR : ℝ := 192 * uR ^ 4 - 224 * uR ^ 3 - 72 * uR ^ 2 + 116 * uR - 15
    let qreR : ℝ := -512 * uR ^ 4 + 832 * uR ^ 3 - 272 * uR ^ 2 - 56 * uR + 15
    have hqimC : qim = (qimR : ℂ) := by dsimp only [qim, qimR, u, uR]; push_cast; ring
    have hqreC : qre = (qreR : ℂ) := by dsimp only [qre, qreR, u, uR]; push_cast; ring
    have him : (ep * (qimR : ℂ) + (qreR : ℂ)).im = 0 := by
      rw [← hqimC, ← hqreC, heq0, Complex.zero_im]
    have hep_im : ep.im = Real.sin (dispersionAlpha k) := by
      dsimp only [ep]
      rw [mul_comm Complex.I (dispersionAlpha k : ℂ), Complex.exp_ofReal_mul_I_im]
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_add, hep_im, mul_eq_zero] at him
    have hqim0 : qimR = 0 := by
      rcases him with hsin | hq
      · exact (sin_dispersionAlpha_ne_zero hk0 hklt hsin).elim
      · exact hq
    have hqre0 : qreR = 0 := by
      rw [hqimC, hqim0, Complex.ofReal_zero, mul_zero, zero_add, hqreC, Complex.ofReal_eq_zero]
        at heq0
      exact heq0
    let sR : ℝ := 138752 * uR ^ 3 - 92992 * uR ^ 2 - 2368 * uR + 6356
    let tR : ℝ := 52032 * uR ^ 3 - 11024 * uR ^ 2 - 25272 * uR + 7031
    have hbez : sR * qimR + tR * qreR = 10125 := by
      dsimp only [sR, tR, qimR, qreR]
      ring
    rw [hqim0, hqre0, mul_zero, mul_zero, add_zero] at hbez
    norm_num at hbez

private theorem scatteringMatrix_of_not_isUnit {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (hF : ¬ IsUnit (interiorMatrix G attach v k)) :
    scatteringMatrix G attach v k =
      (-(Complex.exp (-Complex.I * dispersionAlpha k))⁻¹ *
        Complex.exp (Complex.I * dispersionAlpha k)) • (1 : Matrix L L ℂ) := by
  have hFdet : ¬ IsUnit (interiorMatrix G attach v k).det := by
    rwa [← Matrix.isUnit_iff_isUnit_det]
  have hFinv : (interiorMatrix G attach v k)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ hFdet
  have hR : couplingResolvent G attach v k = 0 := by
    simp [couplingResolvent_def, hFinv]
  set em : ℂ := Complex.exp (-Complex.I * dispersionAlpha k)
  set ep : ℂ := Complex.exp (Complex.I * dispersionAlpha k)
  have hH : scatteringDenom G attach v k = em • (1 : Matrix L L ℂ) := by
    rw [scatteringDenom_def, hR, sub_zero]
  have hHadj : (scatteringDenom G attach v k)ᴴ = ep • (1 : Matrix L L ℂ) := by
    rw [scatteringDenom_conjTranspose_eq, hR, sub_zero]
  have hem : em ≠ 0 := Complex.exp_ne_zero _
  have hHinv : (em • (1 : Matrix L L ℂ))⁻¹ = em⁻¹ • (1 : Matrix L L ℂ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hem, one_smul])
  rw [scatteringMatrix_def, hHadj, hH, hHinv, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, smul_smul, mul_comm ep em⁻¹, ← neg_smul, ← neg_mul]

/-- Global refutation of `|b| = 0` (`bc.tex:599`) for the scattering matrix at vertex 5 and
`v = 1 / 2`: `S_{1,1}(k) ≠ 0` for every `k ∈ (0, 2)` (and `‖S_{1,1}(1)‖^2 = 37 / 511`). -/
theorem gsqaa_vHalf_vertex5_b_ne_zero :
    ‖scatteringMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) 1 1 1‖ ^ 2 = 37 / 511 ∧
      ∀ k ∈ Set.Ioo (0 : ℝ) 2,
        scatteringMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) k 1 1 ≠ 0 := by
  refine ⟨gsqaa_vHalf_vertex5_kOne.2.1, fun k hk hzero ↦ ?_⟩
  by_cases hF : IsUnit (interiorMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) k)
  · set b := scatteringMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) k *ᵥ Pi.single 1 (1 : ℂ)
    set φ := (interiorMatrix gsqaaGraph (gsqaaAttach 4) (1 / 2) k)⁻¹.map Complex.ofReal *ᵥ
      ((leadMatrix (gsqaaAttach 4)).map Complex.ofReal *ᵥ (Pi.single 1 1 + b))
    have hsys := (scatSys_iff_scatteringMatrix hF hk.1 hk.2 (Pi.single 1 1) b φ).mpr ⟨rfl, rfl⟩
    have hb1 : b 1 = 0 := by simpa [b, Matrix.mulVec_single] using hzero
    exact gsqaa_vHalf_vertex5_scatSys_b_ne_zero
      ⟨k, ⟨hk.1, hk.2.le⟩, φ, b, hsys, hb1⟩
  · rw [scatteringMatrix_of_not_isUnit _ _ _ _ hF, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, mul_eq_zero, neg_eq_zero, inv_eq_zero] at hzero
    exact hzero.elim (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-! ## General Transmission Bounds, Integrability, and `2 × 2` Formula -/

private theorem measurable_matrix_det {α n R : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] [CommRing R] [MeasurableSpace R] [MeasurableAdd₂ R] [MeasurableMul₂ R]
    (A : α → Matrix n n R) (hA : ∀ i j, Measurable fun x ↦ A x i j) :
    Measurable fun x ↦ (A x).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i)

private theorem measurable_matrix_inv {α n R : Type*} [MeasurableSpace α] [Fintype n]
    [DecidableEq n] [Field R] [MeasurableSpace R] [MeasurableAdd₂ R] [MeasurableMul₂ R]
    [MeasurableInv R] (A : α → Matrix n n R) (hA : ∀ i j, Measurable fun x ↦ A x i j)
    (i j : n) : Measurable fun x ↦ (A x)⁻¹ i j := by
  have hdet : Measurable fun x ↦ (A x).det := measurable_matrix_det A hA
  have hadj : Measurable fun x ↦ (A x).adjugate i j := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_matrix_det _ fun r c ↦ ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact hA r c
  have hinv : ∀ x, (A x)⁻¹ i j = ((A x).det)⁻¹ * (A x).adjugate i j := fun x ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp_rw [hinv]
  exact hdet.inv.mul hadj

/-- Every entry of `scatteringMatrix` satisfies `‖S outIdx inIdx‖ ^ 2 ≤ 1` for all `k ∈ [0, 2]`,
unconditionally on invertibility of `F` or `H`. -/
theorem scatteringMatrix_entry_norm_sq_le_one {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ) {k : ℝ}
    (hk0 : 0 ≤ k) (hk2 : k ≤ 2) (outIdx inIdx : L) :
    ‖scatteringMatrix G attach v k outIdx inIdx‖ ^ 2 ≤ 1 := by
  have hself : ∀ {k₀ : ℝ}, (scatteringDenom G attach v k₀)ᴴ = scatteringDenom G attach v k₀ →
      ‖scatteringMatrix G attach v k₀ outIdx inIdx‖ ^ 2 ≤ 1 := by
    intro k₀ hHadj
    set H := scatteringDenom G attach v k₀
    by_cases hH : IsUnit H.det
    · rw [scatteringMatrix_def, hHadj, Matrix.neg_mul, Matrix.nonsing_inv_mul H hH,
        Matrix.neg_apply, Matrix.one_apply, norm_neg]
      split_ifs <;> norm_num
    · rw [scatteringMatrix_def, Matrix.nonsing_inv_apply_not_isUnit H hH, neg_zero,
        Matrix.zero_mul, Matrix.zero_apply, norm_zero]
      norm_num
  rcases eq_or_lt_of_le hk0 with rfl | hk0'
  · refine hself ?_
    rw [scatteringDenom_conjTranspose_eq, scatteringDenom_def, dispersionAlpha_zero]
    simp
  · rcases eq_or_lt_of_le hk2 with rfl | hk2'
    · refine hself ?_
      rw [scatteringDenom_conjTranspose_eq, scatteringDenom_def, dispersionAlpha_two]
      have he1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm, Complex.exp_pi_mul_I]
      have he2 : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [show -Complex.I * (Real.pi : ℂ) = -(Complex.I * (Real.pi : ℂ)) by ring,
          Complex.exp_neg, he1, inv_neg, inv_one]
      rw [he1, he2]
    · by_cases hF : IsUnit (interiorMatrix G attach v k)
      · have hE := scatteringMatrix_energy_conservation hF hk0' hk2' (Pi.single inIdx 1)
        have hsingle : ∀ l : L, (scatteringMatrix G attach v k *ᵥ Pi.single inIdx (1 : ℂ)) l =
            scatteringMatrix G attach v k l inIdx := fun l ↦ by simp [Matrix.mulVec_single]
        simp_rw [hsingle] at hE
        have hrhs : ∑ l : L, ‖(Pi.single inIdx (1 : ℂ) : L → ℂ) l‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single inIdx]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hrhs] at hE
        have hle : ‖scatteringMatrix G attach v k outIdx inIdx‖ ^ 2 ≤
            ∑ l : L, ‖scatteringMatrix G attach v k l inIdx‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun l ↦ ‖scatteringMatrix G attach v k l inIdx‖ ^ 2)
            (fun l _ ↦ sq_nonneg _) (Finset.mem_univ outIdx)
        linarith
      · rw [scatteringMatrix_of_not_isUnit G attach v k hF, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        by_cases hio : outIdx = inIdx
        · subst hio
          simp only [↓reduceIte, mul_one, norm_neg, norm_mul, norm_inv]
          have hnem : ‖Complex.exp (-Complex.I * dispersionAlpha k)‖ = 1 := by
            rw [show -Complex.I * (dispersionAlpha k : ℂ) =
              ((-dispersionAlpha k : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          have hnep : ‖Complex.exp (Complex.I * dispersionAlpha k)‖ = 1 := by
            rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
          rw [hnem, hnep]
          norm_num
        · simp [hio]

/-- The squared transmission entry `k ↦ ‖S(k)_{out, in}‖^2` is interval integrable on `[0, 2]`. -/
theorem totalTransmission_intervalIntegrable {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ)
    (outIdx inIdx : L) :
    IntervalIntegrable (fun k ↦ ‖scatteringMatrix G attach v k outIdx inIdx‖ ^ 2)
      MeasureTheory.volume 0 2 := by
  have hFmeas : ∀ i r, Measurable fun k : ℝ ↦ interiorMatrix G attach v k i r := by
    intro i r
    have hcont : Continuous fun k : ℝ ↦
        -((v ^ 2) • internalLap G - leadDegreeMatrix attach + (k ^ 2) • 1) i r := by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      exact (continuous_const.add ((continuous_pow 2).mul continuous_const)).neg
    simpa [interiorMatrix_def, internalHelmholtz_def] using hcont.measurable
  have hFinv_meas : ∀ i r, Measurable fun k : ℝ ↦ (interiorMatrix G attach v k)⁻¹ i r :=
    fun i r ↦ measurable_matrix_inv (fun k ↦ interiorMatrix G attach v k) hFmeas i r
  have hR_meas : ∀ l₁ l₂, Measurable fun k : ℝ ↦ couplingResolvent G attach v k l₁ l₂ := by
    intro l₁ l₂
    simp_rw [couplingResolvent_def, Matrix.map_apply, Matrix.mul_apply]
    refine Complex.measurable_ofReal.comp ?_
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    refine Measurable.mul ?_ measurable_const
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact measurable_const.mul (hFinv_meas i r)
  have hα_meas : Measurable dispersionAlpha := by
    simp_rw [dispersionAlpha_def]
    exact measurable_const.mul (Real.measurable_arcsin.comp (measurable_id.div_const 2))
  have hem_meas : Measurable fun k : ℝ ↦ Complex.exp (-Complex.I * dispersionAlpha k) :=
    Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hα_meas))
  have hep_meas : Measurable fun k : ℝ ↦ Complex.exp (Complex.I * dispersionAlpha k) :=
    Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hα_meas))
  have hH_meas : ∀ l₁ l₂, Measurable fun k : ℝ ↦ scatteringDenom G attach v k l₁ l₂ := by
    intro l₁ l₂
    simp_rw [scatteringDenom_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    exact (hem_meas.mul measurable_const).sub (hR_meas l₁ l₂)
  have hHinv_meas : ∀ l₁ l₂, Measurable fun k : ℝ ↦ (scatteringDenom G attach v k)⁻¹ l₁ l₂ :=
    fun l₁ l₂ ↦ measurable_matrix_inv (fun k ↦ scatteringDenom G attach v k) hH_meas l₁ l₂
  have hHadj_meas : ∀ l₁ l₂, Measurable fun k : ℝ ↦ (scatteringDenom G attach v k)ᴴ l₁ l₂ := by
    intro l₁ l₂
    simp_rw [scatteringDenom_conjTranspose_eq, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    exact (hep_meas.mul measurable_const).sub (hR_meas l₁ l₂)
  have hS_meas : Measurable fun k : ℝ ↦ scatteringMatrix G attach v k outIdx inIdx := by
    simp_rw [scatteringMatrix_def, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.measurable_sum Finset.univ fun l _ ↦
      (hHinv_meas outIdx l).mul (hHadj_meas l inIdx)).neg
  have hf_meas : Measurable fun k : ℝ ↦ ‖scatteringMatrix G attach v k outIdx inIdx‖ ^ 2 :=
    (hS_meas.norm).pow_const 2
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
    hf_meas.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with k hk
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hk
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact scatteringMatrix_entry_norm_sq_le_one G attach v hk.1.le hk.2 outIdx inIdx

/-- Universal upper bound `totalTransmission G attach v outIdx inIdx ≤ 2` over the band `[0, 2]`. -/
theorem totalTransmission_le_two {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ)
    (outIdx inIdx : L) :
    totalTransmission G attach v outIdx inIdx ≤ 2 := by
  rw [totalTransmission_def]
  have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
    (totalTransmission_intervalIntegrable G attach v outIdx inIdx)
    intervalIntegrable_const
    (fun k hk ↦ scatteringMatrix_entry_norm_sq_le_one G attach v hk.1 hk.2 outIdx inIdx)
  simpa using hle

/-- Closed-form transmission `‖S 0 1‖^2` and reflection `‖S 1 1‖^2` for any two-lead graph in
terms of the `2 × 2` coupling resolvent entries `r00, r01, r11`. -/
theorem scatteringMatrix_finTwo_col1_norm_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : Fin 2 → V) {v k : ℝ}
    (hk0 : 0 < k) (hk2 : k < 2) (hF : IsUnit (interiorMatrix G attach v k)) :
    let R := (leadMatrix attach)ᵀ * (interiorMatrix G attach v k)⁻¹ * leadMatrix attach
    let r00 := R 0 0
    let r01 := R 0 1
    let r11 := R 1 1
    let c := 1 - k ^ 2 / 2
    let s2 := k ^ 2 * (4 - k ^ 2) / 4
    ‖scatteringMatrix G attach v k 0 1‖ ^ 2 =
        (4 * s2 * r01 ^ 2) /
          (((c - r00) * (c - r11) - r01 ^ 2 - s2) ^ 2 + s2 * (2 * c - r00 - r11) ^ 2) ∧
      ‖scatteringMatrix G attach v k 1 1‖ ^ 2 = 1 - ‖scatteringMatrix G attach v k 0 1‖ ^ 2 := by
  dsimp only
  set R := (leadMatrix attach)ᵀ * (interiorMatrix G attach v k)⁻¹ * leadMatrix attach
  set r00 := R 0 0
  set r01 := R 0 1
  set r11 := R 1 1
  set c := 1 - k ^ 2 / 2
  set s := k * Real.sqrt (4 - k ^ 2) / 2
  set s2 := k ^ 2 * (4 - k ^ 2) / 4
  have hs2 : s ^ 2 = s2 := by
    have h4 : 0 ≤ 4 - k ^ 2 := by nlinarith
    dsimp only [s, s2]
    calc (k * Real.sqrt (4 - k ^ 2) / 2) ^ 2 = k ^ 2 * (Real.sqrt (4 - k ^ 2)) ^ 2 / 4 := by ring
    _ = k ^ 2 * (4 - k ^ 2) / 4 := by rw [Real.sq_sqrt h4]
  have hs_pos : 0 < s := by
    have h4 : 0 < 4 - k ^ 2 := by nlinarith
    dsimp only [s]
    positivity
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq' hk0.le hk2.le (mul_nonneg hk0.le
    (Real.sqrt_nonneg _)) (rfl : k ^ 2 = k ^ 2) (by
      have h4 : 0 ≤ 4 - k ^ 2 := by nlinarith
      calc (k * Real.sqrt (4 - k ^ 2)) ^ 2 = k ^ 2 * (Real.sqrt (4 - k ^ 2)) ^ 2 := by ring
      _ = k ^ 2 * (4 - k ^ 2) := by rw [Real.sq_sqrt h4])
  have hexpP' : Complex.exp (Complex.I * dispersionAlpha k) =
      (c : ℂ) + (s : ℂ) * Complex.I := by
    simpa [c, s] using hexpP
  have hexpM' : Complex.exp (-Complex.I * dispersionAlpha k) =
      (c : ℂ) - (s : ℂ) * Complex.I := by
    simpa [c, s] using hexpM
  have hnegM : Complex.exp (-(Complex.I * (dispersionAlpha k : ℂ))) =
      (c : ℂ) - (s : ℂ) * Complex.I := by
    simpa [neg_mul] using hexpM'
  have hRsym : R 1 0 = r01 := by
    have h1 := ((couplingResolvent_isSymm G attach v k).apply 1 0)
    have h2 := congrArg Complex.re h1
    simpa [couplingResolvent_def, R, r01] using h2.symm
  set H := scatteringDenom G attach v k
  have hH : IsUnit H := isUnit_scatteringDenom hF hk0 hk2
  have hHdet_ne : H.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det H).mp hH).ne_zero
  have hH_entries : H 0 0 = (c : ℂ) - (s : ℂ) * Complex.I - (r00 : ℂ) ∧
      H 0 1 = -(r01 : ℂ) ∧ H 1 0 = -(r01 : ℂ) ∧
      H 1 1 = (c : ℂ) - (s : ℂ) * Complex.I - (r11 : ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [H, scatteringDenom_def, couplingResolvent_def, R, hnegM, r00, r01, r11, hRsym]
  have hHinv : H⁻¹ = H.det⁻¹ • !![H 1 1, -H 0 1; -H 1 0, H 0 0] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul]
    have hmul : H * !![H 1 1, -H 0 1; -H 1 0, H 0 0] =
        H.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [Matrix.det_fin_two]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hmul, smul_smul, inv_mul_cancel₀ hHdet_ne, one_smul]
  have hHadj_eq : Hᴴ = Complex.exp (Complex.I * dispersionAlpha k) • 1 -
      couplingResolvent G attach v k := scatteringDenom_conjTranspose_eq G attach v k
  have hHadj : Hᴴ 0 1 = -(r01 : ℂ) ∧
      Hᴴ 1 1 = (c : ℂ) + (s : ℂ) * Complex.I - (r11 : ℂ) := by
    refine ⟨?_, ?_⟩
    · rw [hHadj_eq]
      simp [couplingResolvent_def, R, r01]
    · rw [hHadj_eq]
      simp [couplingResolvent_def, R, hexpP', r11]
  have hS01 : scatteringMatrix G attach v k 0 1 =
      (-(2 * (s : ℂ) * (r01 : ℂ) * Complex.I)) / H.det := by
    rw [scatteringMatrix_def]
    change (-H⁻¹ * Hᴴ) 0 1 = _
    rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, hHinv]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hHadj.1, hHadj.2, hH_entries.2.1, hH_entries.2.2.2]
    rw [div_eq_inv_mul, mul_comm H.det⁻¹ _]
    ring
  have hdet_eq : H.det = (((c - r00) * (c - r11) - r01 ^ 2 - s2 : ℝ) : ℂ) +
      ((-(s * (2 * c - r00 - r11)) : ℝ) : ℂ) * Complex.I := by
    rw [Matrix.det_fin_two, hH_entries.1, hH_entries.2.1, hH_entries.2.2.1, hH_entries.2.2.2]
    calc
      (((c : ℂ) - (s : ℂ) * Complex.I - (r00 : ℂ)) *
          ((c : ℂ) - (s : ℂ) * Complex.I - (r11 : ℂ)) - (-(r01 : ℂ)) * (-(r01 : ℂ)))
          = (((c - r00) * (c - r11) - r01 ^ 2 : ℝ) : ℂ) + ((s : ℂ) ^ 2) * Complex.I ^ 2 +
              ((-(s * (2 * c - r00 - r11)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (((c - r00) * (c - r11) - r01 ^ 2 - s2 : ℝ) : ℂ) +
            ((-(s * (2 * c - r00 - r11)) : ℝ) : ℂ) * Complex.I := by
          rw [Complex.I_sq, ← hs2]; push_cast; ring
  have hnorm_det : ‖H.det‖ ^ 2 =
      ((c - r00) * (c - r11) - r01 ^ 2 - s2) ^ 2 + s2 * (2 * c - r00 - r11) ^ 2 := by
    rw [hdet_eq, norm_sq_add_mul_I', ← hs2]
    ring
  have hnorm_num : ‖-(2 * (s : ℂ) * (r01 : ℂ) * Complex.I)‖ ^ 2 = 4 * s2 * r01 ^ 2 := by
    rw [norm_neg, show (2 * (s : ℂ) * (r01 : ℂ) * Complex.I) =
      ((0 : ℝ) : ℂ) + ((2 * s * r01 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_sq_add_mul_I', ← hs2]
    ring
  have ha2 : ‖scatteringMatrix G attach v k 0 1‖ ^ 2 =
      (4 * s2 * r01 ^ 2) /
        (((c - r00) * (c - r11) - r01 ^ 2 - s2) ^ 2 + s2 * (2 * c - r00 - r11) ^ 2) := by
    rw [hS01, Complex.norm_div, div_pow, hnorm_num, hnorm_det]
  have hE := scatteringMatrix_energy_conservation hF hk0 hk2 (Pi.single 1 1)
  have hsum : ‖scatteringMatrix G attach v k 0 1‖ ^ 2 +
      ‖scatteringMatrix G attach v k 1 1‖ ^ 2 = 1 := by
    simpa [Fin.sum_univ_two, Matrix.mulVec_single] using hE
  exact ⟨ha2, by linarith⟩

/-! ## 14-Vertex Graph `g14` and Exact Rational Scattering Evaluations -/

/-- The 14-vertex, 20-edge graph `g14` from Section 3.3 (`bc.tex:665-691`, Fig. `w1w06g14.eps`),
with 0-indexed vertices `0..13` corresponding to paper vertices `1..14`. -/
def g14Graph : SimpleGraph (Fin 14) :=
  { Adj := fun u w ↦
      ((u == 0 && w == 1) || (u == 1 && w == 0) || (u == 0 && w == 4) || (u == 4 && w == 0) ||
       (u == 1 && w == 2) || (u == 2 && w == 1) || (u == 1 && w == 3) || (u == 3 && w == 1) ||
       (u == 1 && w == 4) || (u == 4 && w == 1) || (u == 2 && w == 3) || (u == 3 && w == 2) ||
       (u == 3 && w == 4) || (u == 4 && w == 3) || (u == 3 && w == 6) || (u == 6 && w == 3) ||
       (u == 3 && w == 8) || (u == 8 && w == 3) || (u == 4 && w == 5) || (u == 5 && w == 4) ||
       (u == 5 && w == 10) || (u == 10 && w == 5) ||
       (u == 5 && w == 11) || (u == 11 && w == 5) ||
       (u == 5 && w == 12) || (u == 12 && w == 5) ||
       (u == 6 && w == 7) || (u == 7 && w == 6) || (u == 6 && w == 8) || (u == 8 && w == 6) ||
       (u == 8 && w == 9) || (u == 9 && w == 8) ||
       (u == 8 && w == 13) || (u == 13 && w == 8) ||
       (u == 9 && w == 10) || (u == 10 && w == 9) ||
       (u == 11 && w == 12) || (u == 12 && w == 11) ||
       (u == 12 && w == 13) || (u == 13 && w == 12)) = true
    symm := ⟨fun u w h ↦ by revert u w h; decide⟩
    loopless := ⟨fun u ↦ by revert u; decide⟩ }

/-- Decidable adjacency instance for `g14Graph`. -/
instance instDecidableRelG14GraphAdj : DecidableRel g14Graph.Adj :=
  fun u w ↦ inferInstanceAs (Decidable (
    ((u == 0 && w == 1) || (u == 1 && w == 0) || (u == 0 && w == 4) || (u == 4 && w == 0) ||
     (u == 1 && w == 2) || (u == 2 && w == 1) || (u == 1 && w == 3) || (u == 3 && w == 1) ||
     (u == 1 && w == 4) || (u == 4 && w == 1) || (u == 2 && w == 3) || (u == 3 && w == 2) ||
     (u == 3 && w == 4) || (u == 4 && w == 3) || (u == 3 && w == 6) || (u == 6 && w == 3) ||
     (u == 3 && w == 8) || (u == 8 && w == 3) || (u == 4 && w == 5) || (u == 5 && w == 4) ||
     (u == 5 && w == 10) || (u == 10 && w == 5) ||
     (u == 5 && w == 11) || (u == 11 && w == 5) ||
     (u == 5 && w == 12) || (u == 12 && w == 5) ||
     (u == 6 && w == 7) || (u == 7 && w == 6) || (u == 6 && w == 8) || (u == 8 && w == 6) ||
     (u == 8 && w == 9) || (u == 9 && w == 8) ||
     (u == 8 && w == 13) || (u == 13 && w == 8) ||
     (u == 9 && w == 10) || (u == 10 && w == 9) ||
     (u == 11 && w == 12) || (u == 12 && w == 11) ||
     (u == 12 && w == 13) || (u == 13 && w == 12)) = true))

/-- Definitional characterization of `g14Graph.Adj`. -/
theorem g14Graph_adj_iff (u w : Fin 14) :
    g14Graph.Adj u w ↔
      ((u == 0 && w == 1) || (u == 1 && w == 0) || (u == 0 && w == 4) || (u == 4 && w == 0) ||
       (u == 1 && w == 2) || (u == 2 && w == 1) || (u == 1 && w == 3) || (u == 3 && w == 1) ||
       (u == 1 && w == 4) || (u == 4 && w == 1) || (u == 2 && w == 3) || (u == 3 && w == 2) ||
       (u == 3 && w == 4) || (u == 4 && w == 3) || (u == 3 && w == 6) || (u == 6 && w == 3) ||
       (u == 3 && w == 8) || (u == 8 && w == 3) || (u == 4 && w == 5) || (u == 5 && w == 4) ||
       (u == 5 && w == 10) || (u == 10 && w == 5) ||
       (u == 5 && w == 11) || (u == 11 && w == 5) ||
       (u == 5 && w == 12) || (u == 12 && w == 5) ||
       (u == 6 && w == 7) || (u == 7 && w == 6) || (u == 6 && w == 8) || (u == 8 && w == 6) ||
       (u == 8 && w == 9) || (u == 9 && w == 8) ||
       (u == 8 && w == 13) || (u == 13 && w == 8) ||
       (u == 9 && w == 10) || (u == 10 && w == 9) ||
       (u == 11 && w == 12) || (u == 12 && w == 11) ||
       (u == 12 && w == 13) || (u == 13 && w == 12)) = true := by rfl

/-- Two-lead attachment on `g14`: lead `0` (`a`) at output vertex `j`, lead `1` (`b`) at input
vertex `0` (paper vertex `1`). -/
def g14Attach (j : Fin 14) : Fin 2 → Fin 14 :=
  ![j, 0]

/-- Definitional unfolding of `g14Attach`. -/
theorem g14Attach_def (j : Fin 14) : g14Attach j = ![j, 0] := by rfl

/-- Pointwise evaluation of `g14Attach`. -/
@[simp]
theorem g14Attach_apply (j : Fin 14) (l : Fin 2) :
    g14Attach j l = (![j, 0] : Fin 2 → Fin 14) l := by rfl

/-- Injectivity of `g14Attach j` when output vertex `j` differs from input vertex `0`. -/
theorem g14Attach_injective {j : Fin 14} (hj : j ≠ 0) : Function.Injective (g14Attach j) := by
  intro l₁ l₂ h
  fin_cases l₁ <;> fin_cases l₂
  · rfl
  · exact absurd h hj
  · exact absurd h.symm hj
  · rfl

/-- Nonnegativity of `totalTransmission` on `g14`. -/
theorem g14_totalTransmission_nonneg (j : Fin 14) (v : ℝ) :
    0 ≤ totalTransmission g14Graph (g14Attach j) v 0 1 :=
  totalTransmission_nonneg g14Graph (g14Attach j) v 0 1

/-- Interval integrability of the `g14` transmission density over `[0, 2]`. -/
theorem g14_totalTransmission_intervalIntegrable (j : Fin 14) (v : ℝ) :
    IntervalIntegrable (fun k ↦ ‖scatteringMatrix g14Graph (g14Attach j) v k 0 1‖ ^ 2)
      MeasureTheory.volume 0 2 :=
  totalTransmission_intervalIntegrable g14Graph (g14Attach j) v 0 1

/-- Universal bound `T_j ≤ 2` on `g14` (`bc.tex:676-691`). -/
theorem g14_totalTransmission_le_two (j : Fin 14) (v : ℝ) :
    totalTransmission g14Graph (g14Attach j) v 0 1 ≤ 2 :=
  totalTransmission_le_two g14Graph (g14Attach j) v 0 1

private def g14LapZ : Matrix (Fin 14) (Fin 14) ℤ :=
  !![ 2, -1,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
     -1,  4, -1, -1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0, -1,  2, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0, -1, -1,  5, -1,  0, -1,  0, -1,  0,  0,  0,  0,  0;
     -1, -1,  0, -1,  4, -1,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0, -1,  4,  0,  0,  0,  0, -1, -1, -1,  0;
      0,  0,  0, -1,  0,  0,  3, -1, -1,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  1,  0,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  0,  0, -1,  0,  4, -1,  0,  0,  0, -1;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  2, -1,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  0,  0,  0, -1,  2,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0, -1,  3, -1;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0, -1,  2]

private def g14InteriorZ (j : Fin 14) (vNum scale kSq : ℤ) : Matrix (Fin 14) (Fin 14) ℤ :=
  Matrix.of fun i r ↦
    vNum * g14LapZ i r +
      if i = r then
        scale * ((if i = j then 1 else 0) + (if i = 0 then 1 else 0) - kSq)
      else 0

private def matMulEqDiagBool {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) : Bool :=
  (List.finRange n).all fun i ↦
    (List.finRange n).all fun r ↦
      ((List.finRange n).foldl (fun acc t ↦ acc + A i t * B t r) 0) ==
        (if i == r then d else 0)

private theorem matMul_eq_smul_one_of_bool {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (h : matMulEqDiagBool A B d = true) : A * B = d • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext i r
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hr := List.all_eq_true.mp hi r (List.mem_finRange r)
  have heq : (List.finRange n).foldl (fun acc t ↦ acc + A i t * B t r) 0 =
      if i = r then d else 0 := by
    simpa [beq_iff_eq] using hr
  have hfold : ∀ (l : List (Fin n)) (init : ℤ),
      l.foldl (fun acc t ↦ acc + A i t * B t r) init =
        init + (l.map fun t ↦ A i t * B t r).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        ring
  have hsum : ((List.finRange n).map fun t ↦ A i t * B t r).sum =
      ∑ t : Fin n, A i t * B t r := by
    simpa using (Fin.sum_univ_def (fun t ↦ A i t * B t r)).symm
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [hfold (List.finRange n) 0, zero_add, hsum] at heq
  rw [heq]
  split_ifs <;> simp

private theorem g14_degree_eq (i : Fin 14) :
    (g14Graph.degree i : ℝ) = (g14LapZ i i : ℝ) := by
  have hdeg : (List.finRange 14).all (fun u ↦
      ((List.finRange 14).map (fun w ↦ if g14Graph.Adj u w then (1 : ℤ) else 0)).sum ==
        g14LapZ u u) = true := by
    decide
  have hi : ((List.finRange 14).map (fun w ↦
      if g14Graph.Adj i w then (1 : ℤ) else 0)).sum = g14LapZ i i := by
    simpa [beq_iff_eq] using List.all_eq_true.mp hdeg i (List.mem_finRange i)
  rw [SimpleGraph.degree_eq_sum_if_adj]
  have hsum : ∑ w : Fin 14, (if g14Graph.Adj i w then (1 : ℝ) else 0) =
      (((List.finRange 14).map (fun w ↦
        if g14Graph.Adj i w then (1 : ℤ) else 0)).sum : ℝ) := by
    rw [← Fin.sum_univ_def]
    push_cast
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp
  simpa [hsum] using congrArg (Int.cast : ℤ → ℝ) hi

private theorem g14_adj_eq_lapZ {i j : Fin 14} (hij : i ≠ j) :
    (if g14Graph.Adj i j then (1 : ℝ) else 0) = -(g14LapZ i j : ℝ) := by
  have hall : (List.finRange 14).all (fun u ↦ (List.finRange 14).all fun w ↦
      (u == w) || ((if g14Graph.Adj u w then (1 : ℤ) else 0) == -g14LapZ u w)) = true := by
    decide
  have hu := List.all_eq_true.mp hall i (List.mem_finRange i)
  have hw := List.all_eq_true.mp hu j (List.mem_finRange j)
  have heq : (if g14Graph.Adj i j then (1 : ℤ) else 0) = -g14LapZ i j := by
    simpa [beq_iff_eq, hij] using hw
  have hR := congrArg (Int.cast : ℤ → ℝ) heq
  split_ifs at hR ⊢ <;> simpa using hR

private theorem g14_lapMatrix_eq :
    g14Graph.lapMatrix ℝ = g14LapZ.map (Int.castRingHom ℝ) := by
  ext i j
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  by_cases hij : i = j
  · subst hij
    simp [g14_degree_eq i]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_sub, g14_adj_eq_lapZ hij, neg_neg]

private theorem g14_eval_col1_norm_sq (j : Fin 14) (v k : ℝ)
    (vNum scale kSq : ℤ) (d : ℤ) (Adj : Matrix (Fin 14) (Fin 14) ℤ)
    (hscale : scale ≠ 0) (hd : d ≠ 0)
    (hv : (scale : ℝ) * v ^ 2 = (vNum : ℝ)) (hk : k ^ 2 = (kSq : ℝ))
    (hk0 : 0 < k) (hk2 : k < 2)
    (hbool : matMulEqDiagBool (g14InteriorZ j vNum scale kSq) Adj d = true)
    (r00Z r01Z r11Z : ℤ)
    (hr : Adj j j = r00Z ∧ Adj j 0 = r01Z ∧ Adj 0 0 = r11Z)
    (a2_target b2_target : ℝ)
    (hformula :
      let r00 : ℝ := (scale : ℝ) * (r00Z : ℝ) / (d : ℝ)
      let r01 : ℝ := (scale : ℝ) * (r01Z : ℝ) / (d : ℝ)
      let r11 : ℝ := (scale : ℝ) * (r11Z : ℝ) / (d : ℝ)
      let c : ℝ := 1 - (kSq : ℝ) / 2
      let s2 : ℝ := (kSq : ℝ) * (4 - (kSq : ℝ)) / 4
      (4 * s2 * r01 ^ 2) /
          (((c - r00) * (c - r11) - r01 ^ 2 - s2) ^ 2 + s2 * (2 * c - r00 - r11) ^ 2) =
        a2_target ∧
      1 - a2_target = b2_target) :
    ‖scatteringMatrix g14Graph (g14Attach j) v k 0 1‖ ^ 2 = a2_target ∧
      ‖scatteringMatrix g14Graph (g14Attach j) v k 1 1‖ ^ 2 = b2_target := by
  have hmulZ := matMul_eq_smul_one_of_bool (g14InteriorZ j vNum scale kSq) Adj d hbool
  have hlead : leadDegreeMatrix (g14Attach j) =
      Matrix.diagonal fun i : Fin 14 ↦
        (if i = j then (1 : ℝ) else 0) + (if i = 0 then 1 else 0) := by
    have h0 : g14Attach j 0 = j := by simp
    have h1 : g14Attach j 1 = 0 := by simp
    rw [leadDegreeMatrix_def]
    ext i r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, leadMatrix_apply, Fin.sum_univ_two,
      h0, h1, Matrix.diagonal_apply]
    by_cases hir : i = r
    · subst hir
      simp only [↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hir, ↓reduceIte]
      have hmul (a : Fin 14) :
          (if i = a then (1 : ℝ) else 0) * (if r = a then 1 else 0) = 0 := by
        split_ifs with ha hb
        · exact absurd (ha.trans hb.symm) hir
        · ring
        · ring
        · ring
      rw [hmul j, hmul 0]
      norm_num
  have hdiag (i : Fin 14) :
      (scale : ℝ) * (((if i = j then (1 : ℝ) else 0) + (if i = 0 then 1 else 0)) - k ^ 2) =
        ((scale * ((if i = j then (1 : ℤ) else 0) +
          (if i = 0 then 1 else 0) - kSq) : ℤ) : ℝ) := by
    split_ifs <;> (push_cast; rw [hk]; ring)
  have hlap (i r : Fin 14) :
      (scale : ℝ) * (v ^ 2 * (g14LapZ i r : ℝ)) = ((vNum * g14LapZ i r : ℤ) : ℝ) := by
    push_cast
    linear_combination (g14LapZ i r : ℝ) * hv
  have hFZ : (scale : ℝ) • interiorMatrix g14Graph (g14Attach j) v k =
      (g14InteriorZ j vNum scale kSq).map (Int.castRingHom ℝ) := by
    rw [interiorMatrix_def, internalHelmholtz_def, internalLap_def, g14_lapMatrix_eq, hlead]
    ext i r
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom,
      g14InteriorZ, Matrix.of_apply]
    by_cases hir : i = r
    · subst hir
      simp only [↓reduceIte, mul_one]
      have hl := hlap i i
      have hd := hdiag i
      push_cast at hl hd ⊢
      linear_combination hl + hd
    · simp only [hir, ↓reduceIte, mul_zero, sub_zero, add_zero]
      have hl := hlap i r
      push_cast at hl ⊢
      linear_combination hl
  have _ : (scale : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hscale
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  set F := interiorMatrix g14Graph (g14Attach j) v k
  set FinvR : Matrix (Fin 14) (Fin 14) ℝ :=
    ((scale : ℝ) / (d : ℝ)) • Adj.map (Int.castRingHom ℝ)
  have hFR : F * FinvR = 1 := by
    have hmulR : (g14InteriorZ j vNum scale kSq).map (Int.castRingHom ℝ) *
        Adj.map (Int.castRingHom ℝ) = (d : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ) := by
      rw [← Matrix.map_mul, hmulZ]
      ext i r
      simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> simp
    calc
      F * FinvR = (1 / (d : ℝ)) • (((scale : ℝ) • F) * Adj.map (Int.castRingHom ℝ)) := by
          dsimp only [FinvR]
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          congr 1
          field_simp [hdR]
      _ = (1 / (d : ℝ)) • ((d : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ)) := by
          rw [hFZ, hmulR]
      _ = 1 := by
          rw [smul_smul, one_div_mul_cancel hdR, one_smul]
  have hFunit : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr
    (Matrix.isUnit_det_of_right_inverse hFR)
  have hFinv_eq : F⁻¹ = FinvR := Matrix.inv_eq_right_inv hFR
  have hRentry : ∀ l₁ l₂ : Fin 2,
      ((leadMatrix (g14Attach j))ᵀ * F⁻¹ * leadMatrix (g14Attach j)) l₁ l₂ =
        (scale : ℝ) * (Adj (g14Attach j l₁) (g14Attach j l₂) : ℝ) / (d : ℝ) := by
    intro l₁ l₂
    rw [hFinv_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, leadMatrix_apply, FinvR,
      Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul]
    rw [Finset.sum_eq_single (g14Attach j l₂)]
    · rw [Finset.sum_eq_single (g14Attach j l₁)]
      · simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      · intro i _ hi
        rw [g14Attach_apply] at hi
        simp [hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hr
      rw [g14Attach_apply] at hr
      simp [hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨ha2, hb2⟩ := scatteringMatrix_finTwo_col1_norm_sq g14Graph (g14Attach j) hk0 hk2 hFunit
  dsimp only at ha2 hb2 hformula
  rw [hRentry 0 0, hRentry 0 1, hRentry 1 1, g14Attach_apply, g14Attach_apply] at ha2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha2
  rw [hr.1, hr.2.1, hr.2.2, hk] at ha2
  have ha_eq : ‖scatteringMatrix g14Graph (g14Attach j) v k 0 1‖ ^ 2 = a2_target :=
    ha2.trans hformula.1
  refine ⟨ha_eq, ?_⟩
  rw [hb2, ha_eq, hformula.2]

private def adjV1J2K1 : Matrix (Fin 14) (Fin 14) ℤ :=
    !![-21, -29, -24, -19, -23, 0, 0, 19, 0, 15, 15, 4, 4, 4;
       -29, -31, -26, -21, -27, 0, 0, 21, 0, 15, 15, 6, 6, 6;
       -24, -26, -16, -16, -22, 0, 0, 16, 0, 10, 10, 6, 6, 6;
       -19, -21, -16, -11, -17, 0, 0, 11, 0, 5, 5, 6, 6, 6;
       -23, -27, -22, -17, -19, 0, 0, 17, 0, 15, 15, 2, 2, 2;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, -10, -10, -10;
       0, 0, 0, 0, 0, 0, 0, -10, 0, 0, 0, 0, 0, 0;
       19, 21, 16, 11, 17, 0, -10, -31, 0, 15, 15, -16, -16, -16;
       0, 0, 0, 0, 0, 0, 0, 0, 0, -20, -20, 10, 10, 10;
       15, 15, 10, 5, 15, 10, 0, 15, -20, -85, -75, 50, 40, 20;
       15, 15, 10, 5, 15, 10, 0, 15, -20, -75, -55, 40, 30, 10;
       4, 6, 6, 6, 2, -10, 0, -16, 10, 50, 40, -36, -36, -26;
       4, 6, 6, 6, 2, -10, 0, -16, 10, 40, 30, -36, -26, -16;
       4, 6, 6, 6, 2, -10, 0, -16, 10, 20, 10, -26, -16, 4]

private def adjV1J2K2 : Matrix (Fin 14) (Fin 14) ℤ :=
    !![-213, 77, 215, 138, 14, 26, 82, -82, 26, -26, -26, 90, -26, -142;
       77, -5, 65, 70, 82, 22, 46, -46, 22, -22, -22, 6, -22, -50;
       215, 65, -237, 2, 150, 18, 10, -10, 18, -18, -18, -78, -18, 42;
       138, 70, 2, -68, 68, -4, -36, 36, -4, 4, 4, -84, 4, 92;
       14, 82, 150, 68, -68, 4, 36, -36, 4, -4, -4, 84, -4, -92;
       26, 22, 18, -4, 4, -36, -20, 20, -36, 36, 36, 156, 36, -84;
       82, 46, 10, -36, 36, -20, -180, 180, -20, 20, 20, -116, 20, 156;
       -82, -46, -10, 36, -36, 20, 180, 124, 20, -20, -20, 116, -20, -156;
       26, 22, 18, -4, 4, -36, -20, 20, -36, 36, 36, -148, 36, 220;
       -26, -22, -18, 4, -4, 36, 20, -20, 36, -36, 268, -156, -36, 84;
       -26, -22, -18, 4, -4, 36, 20, -20, 36, 268, -36, 148, -36, -220;
       90, 6, -78, -84, 84, 156, -116, 116, -148, -156, 148, -68, 148, 60;
       -26, -22, -18, 4, -4, 36, 20, -20, 36, -36, -36, 148, -36, 84;
       -142, -50, 42, 92, -92, -84, 156, -156, 220, 84, -220, 60, 84, 108]

private def adjV1J2K3 : Matrix (Fin 14) (Fin 14) ℤ :=
    !![-9, -3, 12, 3, -9, 0, 6, -3, 0, -9, 9, 0, 0, 0;
       -3, -5, -24, 5, 5, 8, 26, -13, 8, -19, 11, -4, -4, -4;
       12, -24, -72, 12, 24, 24, 72, -36, 24, -48, 24, -12, -12, -12;
       3, 5, 12, -5, -5, -8, -26, 13, -8, 19, -11, 4, 4, 4;
       -9, 5, 24, -5, -5, -8, -26, 13, -8, 19, -11, 4, 4, 4;
       0, 8, 24, -8, -8, -8, -32, 16, -8, 28, -20, 4, 4, 4;
       6, 26, 72, -26, -26, -32, -92, 46, -32, 70, -38, 16, 16, 16;
       -3, -13, -36, 13, 13, 16, 46, -29, 16, -35, 19, -8, -8, -8;
       0, 8, 24, -8, -8, -8, -32, 16, -8, 16, -8, 4, 4, 4;
       -9, -19, -48, 19, 19, 28, 70, -35, 16, -65, 37, -20, -8, -8;
       9, 11, 24, -11, -11, -20, -38, 19, -8, 37, -29, 16, 4, 4;
       0, -4, -12, 4, 4, 4, 16, -8, 4, -20, 16, -8, -8, 4;
       0, -4, -12, 4, 4, 4, 16, -8, 4, -8, 4, -8, 4, -8;
       0, -4, -12, 4, 4, 4, 16, -8, 4, -8, 4, 4, -8, -8]

private def adjV1J12K1 : Matrix (Fin 14) (Fin 14) ℤ :=
    !![-5, 19, 36, 17, 9, -4, 0, -21, 4, -5, -9, -8, -4, 0;
       19, 19, 38, 19, 19, 0, 0, -19, 0, -19, -19, 0, 0, 0;
       36, 38, 22, 22, 34, 6, 0, -16, -6, -40, -34, 12, 6, 0;
       17, 19, 22, 3, 15, 6, 0, 3, -6, -21, -15, 12, 6, 0;
       9, 19, 34, 15, -1, -8, 0, -23, 8, 9, 1, -16, -8, 0;
       -4, 0, 6, 6, -8, -26, 0, -32, 26, 72, 46, -52, -26, 0;
       0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0, 0, 0, 0;
       -21, -19, -16, 3, -23, -32, 38, 41, 32, 55, 23, -64, -32, 0;
       4, 0, -6, -6, 8, 26, 0, 32, -26, -34, -8, 52, 26, 0;
       -5, -19, -40, -21, 9, 72, 0, 55, -34, -157, -85, 182, 110, 76;
       -9, -19, -34, -15, 1, 46, 0, 23, -8, -85, -77, 130, 84, 76;
       -8, 0, 12, 12, -16, -52, 0, -64, 52, 182, 130, -180, -90, -38;
       -4, 0, 6, 6, -8, -26, 0, -32, 26, 110, 84, -90, -64, -38;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 76, -38, -38, -76]

private def adjV1J12K2 : Matrix (Fin 14) (Fin 14) ℤ :=
    !![-225, -33, 242, 33, -116, -7, 13, -13, -7, 7, 7, 88, 7, -67;
       -33, -17, 74, 17, -16, 1, 9, -9, 1, -1, -1, 20, -1, -23;
       242, 74, -264, 2, 168, 18, 10, -10, 18, -18, -18, -96, -18, 42;
       33, 17, 2, -17, 16, -1, -9, 9, -1, 1, 1, -20, 1, 23;
       -116, -16, 168, 16, -100, -8, 4, -4, -8, 8, 8, 68, 8, -44;
       -7, 1, 18, -1, -8, -9, -5, 5, -9, 9, 9, 48, 9, -21;
       13, 9, 10, -9, 4, -5, -45, 45, -5, 5, 5, -24, 5, 39;
       -13, -9, -10, 9, -4, 5, 45, 31, 5, -5, -5, 24, -5, -39;
       -7, 1, 18, -1, -8, -9, -5, 5, -9, 9, 9, -28, 9, 55;
       7, -1, -18, 1, 8, 9, 5, -5, 9, -9, 67, -48, -9, 21;
       7, -1, -18, 1, 8, 9, 5, -5, 9, 67, -9, 28, -9, -55;
       88, 20, -96, -20, 68, 48, -24, 24, -28, -48, 28, -28, 28, 36;
       7, -1, -18, 1, 8, 9, 5, -5, 9, -9, -9, 28, -9, 21;
       -67, -23, 42, 23, -44, -21, 39, -39, 55, 21, -55, 36, 21, 27]

private def adjV1J12K3 : Matrix (Fin 14) (Fin 14) ℤ :=
    !![-77, -67, 16, 51, -57, 36, 174, -87, 36, -165, 129, -24, -12, -24;
       -67, 19, -36, 17, -19, 12, 58, -29, 12, -55, 43, -8, -4, -8;
       16, -36, -108, 20, 36, 36, 112, -56, 36, -72, 36, -24, -12, -24;
       51, 17, 20, -37, -17, -48, -170, 85, -48, 127, -79, 32, 16, 32;
       -57, -19, 36, -17, 19, -12, -58, 29, -12, 55, -43, 8, 4, 8;
       36, 12, 36, -48, -12, -12, -120, 60, -12, 148, -136, 8, 4, 8;
       174, 58, 112, -170, -58, -120, -332, 166, -120, 302, -182, 80, 40, 80;
       -87, -29, -56, 85, 29, 60, 166, -145, 60, -151, 91, -40, -20, -40;
       36, 12, 36, -48, -12, -12, -120, 60, -12, 24, -12, 8, 4, 8;
       -165, -55, -72, 127, 55, 148, 302, -151, 24, -389, 241, -140, -8, -16;
       129, 43, 36, -79, -43, -136, -182, 91, -12, 241, -229, 132, 4, 8;
       -24, -8, -24, 32, 8, 8, 80, -40, 8, -140, 132, -88, -44, 36;
       -12, -4, -12, 16, 4, 4, 40, -20, 4, -8, 4, -44, 40, -44;
       -24, -8, -24, 32, 8, 8, 80, -40, 8, -16, 8, 36, -44, -88]

private def adjVQJ4K1 : Matrix (Fin 14) (Fin 14) ℤ :=
    !![100557792593701, -10171798076251, 808739845861, -1150559765803, 21845604241253,
         -1853017786635, 81867180405, -5457812027, 91744232565, -16089420731, 133507657669,
         122762788149, 134338752549, -16148784651;
       -10171798076251, -14694375211099, 921740975589, 1790001552853, -5649220941403,
         479287968885, -127528462155, 8501897477, -140633442315, 12554646981, -35131615419,
         -31706530699, -35396539099, 12573570101;
       808739845861, 921740975589, -13676780748379, 1111410479317, 695738716133, -58936436235,
         -79206390795, 5280426053, -87007825035, 5944477509, 3785139909, 3940235189, 3773143589,
         5945334389;
       -1150559765803, 1790001552853, 1111410479317, -17349748263291, -4091121084459,
         345822138405, 1236417933285, -82427862219, 1358742992805, -95777332107, -17860343307,
         -23456761947, -17427471147, -95808251547;
       21845604241253, -5649220941403, 695738716133, -4091121084459, 49340429423909,
         -4185323542155, 291262822965, -19417521531, 324121907445, -44733488443, 302146930757,
         277232106997, 304074044197, -44871139403;
       -1853017786635, 479287968885, -58936436235, 345822138405, -4185323542155, -15713386489275,
         -25705359675, 1713690645, -13366153275, -79621847915, 1128072024085, 1041328932485,
         1134781434485, -80101091515;
       81867180405, -127528462155, -79206390795, 1236417933285, 291262822965, -25705359675,
         -14831821652475, 988788110165, 1146696416325, -82458744555, 7726007445, 1248451845,
         8227033845, -82494532155;
       -5457812027, 8501897477, 5280426053, -82427862219, -19417521531, 1713690645, 988788110165,
         -12695371142171, -76446427755, 5497249637, -515067163, -83230123, -548468923,
         5499635477;
       91744232565, -140633442315, -87007825035, 1358742992805, 324121907445, -13366153275,
         1146696416325, -76446427755, -16189349977275, 1162243761685, -82062686315, 7310118085,
         -88975499915, 1162737534085;
       -16089420731, 12554646981, 5944477509, -95777332107, -44733488443, -79621847915,
         -82458744555, 5497249637, 1162243761685, -13684799696539, 983172967461, 4815319381,
         12207376581, -83889367019;
       133507657669, -35131615419, 3785139909, -17860343307, 302146930757, 1128072024085,
         7726007445, -515067163, -82062686315, 983172967461, -13682358858139, -74724589419,
         -81927772219, 11713604181;
       122762788149, -31706530699, 3940235189, -23456761947, 277232106997, 1041328932485,
         1248451845, -83230123, 7310118085, 4815319381, -74724589419, -13675742557499,
         977287850101, -70328426299;
       134338752549, -35396539099, 3773143589, -17427471147, 304074044197, 1134781434485,
         8227033845, -548468923, -88975499915, 12207376581, -81927772219, 977287850101,
         -14816811335899, 1064699059701;
       -16148784651, 12573570101, 5945334389, -95808251547, -44871139403, -80101091515,
         -82494532155, 5499635477, 1162737534085, -83889367019, 11713604181, -70328426299,
         1064699059701, -13690658258299]

private def adjVQJ7K1 : Matrix (Fin 14) (Fin 14) ℤ :=
    !![20094555208357, -1574229053211, 92309906405, 281890363541, -1578006839771, 133865558565,
         -18540180859, -18540180859, -22327831515, 2289513845, -9725362315, -8862389067,
         -9792111627, 2294281653;
       -1574229053211, -3556538524507, 234867223461, 268397396053, 408080418085, -34594835355,
         -17662840187, -17662840187, -21117633435, 1338728373, 2375436213, 2300974261,
         2381195701, 1338316981;
       92309906405, 234867223461, -3131980335067, 271511157781, -50247410651, 4280640165,
         -17865303419, -17865303419, -21396909915, 1558140405, -417055755, -275186507,
         -428029067, 1558924213;
       281890363541, 268397396053, 271511157781, -4069553604987, 295383331029, -25334126955,
         267777088053, 267777088053, 320674372245, -23152694043, 3463344357, 1551636837,
         3611211237, -23163255963;
       -1578006839771, 408080418085, -50247410651, 295383331029, -3564094097627, 302325952485,
         -19417521531, -19417521531, -23538029595, 3240299317, -21826160843, -20025752395,
         -21965418955, 3250246325;
       133865558565, -34594835355, 4280640165, -25334126955, 302325952485, -3701848026075,
         1436191365, 1436191365, 5227447845, -19359139979, 265800511861, 245318806709,
         267384732149, -19472298571;
       -18540180859, -17662840187, -17865303419, 267777088053, -19417521531, 1436191365,
         -3132193930331, -3132193930331, 241591626885, -17337674795, 1135820245, -191045867,
         1238450773, -17345005547;
       -18540180859, -17662840187, -17865303419, 267777088053, -19417521531, 1436191365,
         -3132193930331, 40209152379365, 241591626885, -17337674795, 1135820245, -191045867,
         1238450773, -17345005547;
       -22327831515, -21117633435, -21396909915, 320674372245, -23538029595, 5227447845,
         241591626885, 241591626885, -3702957148635, 265880141173, -19364827787, 1123005301,
         -20949522059, 265993333621;
       2289513845, 1338728373, 1558140405, -23152694043, 3240299317, -19359139979, -17337674795,
         -17337674795, 265880141173, -3130874510011, 225016689285, 1177419141, 2875272005,
         -19196815227;
       -9725362315, 2375436213, -417055755, 3463344357, -21826160843, 265800511861, 1135820245,
         1135820245, -19364827787, 225016689285, -3130868822203, -17606873275, -19304286011,
         2762079557;
       -8862389067, 2300974261, -275186507, 1551636837, -20025752395, 245318806709, -191045867,
         -191045867, 1123005301, 1177419141, -17606873275, -3129267081659, 223074026821,
         -16014073723;
       -9792111627, 2381195701, -428029067, 3611211237, -21965418955, 267384732149, 1238450773,
         1238450773, -20949522059, 2875272005, -19304286011, 223074026821, -3390421107643,
         243669330693;
       2294281653, 1338316981, 1558924213, -23163255963, 3250246325, -19472298571, -17345005547,
         -17345005547, 265993333621, -19196815227, 2762079557, -16014073723, 243669330693,
         -3132214926715]

/-- Exact scattering evaluations on `g14` at `v = 1` for output vertex 3 (`j = 2`), the
maximal-transmission vertex in `histTRANSg14.eps`, at `k = 1`, `√2`, and `√3`. -/
theorem g14_vOne_vertex3_values :
    let S1 := scatteringMatrix g14Graph (g14Attach 2) 1 1
    let S2 := scatteringMatrix g14Graph (g14Attach 2) 1 (Real.sqrt 2)
    let S3 := scatteringMatrix g14Graph (g14Attach 2) 1 (Real.sqrt 3)
    ‖S1 0 1‖ ^ 2 = 576 / 589 ∧ ‖S1 1 1‖ ^ 2 = 13 / 589 ∧
      ‖S2 0 1‖ ^ 2 = 1849 / 2866 ∧ ‖S2 1 1‖ ^ 2 = 1017 / 2866 ∧
      ‖S3 0 1‖ ^ 2 = 16 / 133 ∧ ‖S3 1 1‖ ^ 2 = 117 / 133 := by
  dsimp only
  have h1 := g14_eval_col1_norm_sq 2 1 1 1 1 1 10 adjV1J2K1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (-16) (-24) (-21) (by decide) (576 / 589) (13 / 589) ⟨by norm_num, by norm_num⟩
  have h2 := g14_eval_col1_norm_sq 2 1 (Real.sqrt 2) 1 1 2 (-304) adjV1J2K2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) (by decide)
    (-237) 215 (-213) (by decide) (1849 / 2866) (1017 / 2866) ⟨by norm_num, by norm_num⟩
  have h3 := g14_eval_col1_norm_sq 2 1 (Real.sqrt 3) 1 1 3 12 adjV1J2K3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]) (by decide)
    (-72) 12 (-9) (by decide) (16 / 133) (117 / 133) ⟨by norm_num, by norm_num⟩
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

/-- Exact scattering evaluations on `g14` at `v = 1` for output vertex 13 (`j = 12`), the
minimal-transmission vertex in `histTRANSg14.eps`, at `k = 1`, `√2`, and `√3`. -/
theorem g14_vOne_vertex13_values :
    let S1 := scatteringMatrix g14Graph (g14Attach 12) 1 1
    let S2 := scatteringMatrix g14Graph (g14Attach 12) 1 (Real.sqrt 2)
    let S3 := scatteringMatrix g14Graph (g14Attach 12) 1 (Real.sqrt 3)
    ‖S1 0 1‖ ^ 2 = 48 / 2791 ∧ ‖S1 1 1‖ ^ 2 = 2743 / 2791 ∧
      ‖S2 0 1‖ ^ 2 = 49 / 14314 ∧ ‖S2 1 1‖ ^ 2 = 14265 / 14314 ∧
      ‖S3 0 1‖ ^ 2 = 48 / 1891 ∧ ‖S3 1 1‖ ^ 2 = 1843 / 1891 := by
  dsimp only
  have h1 := g14_eval_col1_norm_sq 12 1 1 1 1 1 (-38) adjV1J12K1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (-64) (-4) (-5) (by decide) (48 / 2791) (2743 / 2791) ⟨by norm_num, by norm_num⟩
  have h2 := g14_eval_col1_norm_sq 12 1 (Real.sqrt 2) 1 1 2 (-76) adjV1J12K2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) (by decide)
    (-9) 7 (-225) (by decide) (49 / 14314) (14265 / 14314) ⟨by norm_num, by norm_num⟩
  have h3 := g14_eval_col1_norm_sq 12 1 (Real.sqrt 3) 1 1 3 124 adjV1J12K3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]) (by decide)
    40 (-12) (-77) (by decide) (48 / 1891) (1843 / 1891) ⟨by norm_num, by norm_num⟩
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

/-- Exact `v = 1 / 4` scattering values at `k = 1` on `g14` for vertex 5 (`j = 4`), the
maximal-transmission vertex for `v = 1 / 4` in `histTRANSg14.eps` and `w1w06g14.eps`. -/
theorem g14_vQuarter_vertex5_kOne :
    let S := scatteringMatrix g14Graph (g14Attach 4) (1 / 4) 1
    ‖S 0 1‖ ^ 2 =
        1431691273996353185481030027 / 103022594794047013332940971724 ∧
      ‖S 1 1‖ ^ 2 =
        101590903520050660147459941697 / 103022594794047013332940971724 ∧
      ‖S 0 1‖ ^ 2 < 1 / 50 := by
  dsimp only
  have h := g14_eval_col1_norm_sq 4 (1 / 4) 1 1 16 1 189441779022400 adjVQJ4K1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) 49340429423909 21845604241253 100557792593701 (by decide)
    (1431691273996353185481030027 / 103022594794047013332940971724)
    (101590903520050660147459941697 / 103022594794047013332940971724)
    ⟨by norm_num, by norm_num⟩
  refine ⟨h.1, h.2, ?_⟩
  rw [h.1]
  norm_num

/-- Exact `v = 1 / 4` scattering values at `k = 1` on `g14` for vertex 8 (`j = 7`), the
minimal-transmission vertex for `v = 1 / 4` in `histTRANSg14.eps` and `w1w06g14.eps`. -/
theorem g14_vQuarter_vertex8_kOne :
    let S := scatteringMatrix g14Graph (g14Attach 7) (1 / 4) 1
    ‖S 0 1‖ ^ 2 =
        1031214918853289933643 / 73654846954971698651637743692 ∧
      ‖S 1 1‖ ^ 2 =
        73654845923756779798347810049 / 73654846954971698651637743692 ∧
      ‖S 0 1‖ ^ 2 < 1 / 10000 := by
  dsimp only
  have h := g14_eval_col1_norm_sq 7 (1 / 4) 1 1 16 1 43341346309696 adjVQJ7K1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) 40209152379365 (-18540180859) 20094555208357 (by decide)
    (1031214918853289933643 / 73654846954971698651637743692)
    (73654845923756779798347810049 / 73654846954971698651637743692)
    ⟨by norm_num, by norm_num⟩
  refine ⟨h.1, h.2, ?_⟩
  rw [h.1]
  norm_num

end Papers.arxiv_2508_20781
