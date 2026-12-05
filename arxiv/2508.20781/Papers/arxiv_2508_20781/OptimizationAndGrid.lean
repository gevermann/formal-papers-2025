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
public import Papers.arxiv_2508_20781.GraphSymmetries

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases

/-!
# Impedance Scaling, Total Transmission, and Grid Symmetry

This module formalizes the propagating-band wavenumber bound erratum, impedance scaling of
internal Laplacian eigenvectors to total-reflection resonances, `v = 0.5` and `v = 1` numerical
scattering values and refutations on `gsqaa`, the integrated total transmission functional
`T_j = ∫_0^2 |a(k)|^2 dk` with automorphism invariance, and the `3 × 3` grid graph `g3`
reflection symmetry (`2 ↔ 3`, `4 ↔ 6`, `7 ↔ 9`) from Moysey Brio and Jean-Guy Caputo, "Numerical
analysis of scattering on combinatorial graphs" (`arXiv:2508.20781v1`, Section 3.1–3.3).

## Main declarations

- `Papers.arxiv_2508_20781.propagatingBand_sq_bounds`,
  `Papers.arxiv_2508_20781.propagatingBand_sq_le_two_false`: sharp bound `k^2 ≤ 4` on `[0, 2]`
  and disproof of the claimed `k^2 ≤ 2` bound (`bc.tex:546-547`).
- `Papers.arxiv_2508_20781.internalEigen_impedance_scaling`,
  `Papers.arxiv_2508_20781.internalEigen_totalReflection_of_vanishing`: impedance scaling of
  internal eigenvalues and total reflection from vanishing at non-input leads.
- `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex2_kSqrt3Div2`,
  `Papers.arxiv_2508_20781.gsqaa_vOne_vertex3_kSqrt2_not_min`,
  `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex2_kSqrt2Div2_vs_kOne`: `v = 0.5` and `v = 1`
  scattering solutions and minimum-claim refutation on `gsqaa`.
- `Papers.arxiv_2508_20781.totalTransmission`,
  `Papers.arxiv_2508_20781.totalTransmission_nonneg`,
  `Papers.arxiv_2508_20781.totalTransmission_iso_eq`: integrated transmission functional,
  nonnegativity, and isomorphism invariance.
- `Papers.arxiv_2508_20781.g3Graph`, `Papers.arxiv_2508_20781.g3Attach`,
  `Papers.arxiv_2508_20781.g3Refl`, `Papers.arxiv_2508_20781.g3_scattering_symm`,
  `Papers.arxiv_2508_20781.g3_totalTransmission_symm`: `3 × 3` grid graph `g3`, reflection
  automorphism, and exact scattering/transmission symmetries (`2 ↔ 3`, `4 ↔ 6`, `7 ↔ 9`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open scoped Matrix

/-! ## Propagating-Band Wavenumber Bounds -/

/-- On the propagating band `[0, 2]`, `k^2` ranges over `[0, 4]` and hence cannot reach `5`. -/
theorem propagatingBand_sq_bounds {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    0 ≤ k ^ 2 ∧ k ^ 2 ≤ 4 ∧ k ^ 2 ≠ 5 := by
  refine ⟨sq_nonneg k, ?_, ?_⟩
  · nlinarith [hk.1, hk.2]
  · intro h
    nlinarith [hk.1, hk.2]

/-- Disproof of the upper bound `k^2 ≤ 2` stated at `bc.tex:546-547`: `k = √3 ∈ [0, 2]` satisfies
`k^2 = 3 > 2`. -/
theorem propagatingBand_sq_le_two_false :
    ∃ k ∈ Set.Icc (0 : ℝ) 2, ¬ k ^ 2 ≤ 2 := by
  refine ⟨Real.sqrt 3, ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-! ## Impedance Scaling and Total Reflection from Internal Eigenvectors -/

/-- For nonzero impedance `v`, `(v^2 L₀ + k^2 I) φ = 0` scales to `(L₀ + (k/v)^2 I) φ = 0`. -/
theorem internalEigen_impedance_scaling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : ℝ} (hv : v ≠ 0) (k : ℝ) (φ : V → ℝ) :
    ((v ^ 2) • internalLap G + (k ^ 2) • 1) *ᵥ φ = 0 ↔
      (internalLap G + ((k / v) ^ 2) • 1) *ᵥ φ = 0 := by
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hmat :
      (v ^ 2) • internalLap G + (k ^ 2) • (1 : Matrix V V ℝ) =
        (v ^ 2) • (internalLap G + ((k / v) ^ 2) • 1) := by
    rw [smul_add, smul_smul, div_pow, mul_div_cancel₀ _ hv2]
  rw [hmat, Matrix.smul_mulVec, smul_eq_zero, or_iff_right hv2]

/-- An internal eigenvector `(v^2 L₀ + k^2 I) φ₀ = 0` that vanishes on all lead attachment vertices
except `attach l₀` produces total reflection at lead `l₀` for non-resonant `k ∈ (0, 2)`. -/
theorem internalEigen_totalReflection_of_vanishing {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {attach : L → V}
    (hAttach : Function.Injective attach) {v k : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (hF : IsUnit (interiorMatrix G attach v k)) {φ₀ : V → ℂ}
    (hEig : (((v ^ 2) • internalLap G + (k ^ 2) • 1).map Complex.ofReal) *ᵥ φ₀ = 0)
    {l₀ : L} (hNonzero : φ₀ (attach l₀) ≠ 0) (hVanish : ∀ l ≠ l₀, φ₀ (attach l) = 0) :
    (∀ l ≠ l₀, scatteringMatrix G attach v k l l₀ = 0) ∧
      ‖scatteringMatrix G attach v k l₀ l₀‖ = 1 := by
  set c : ℂ := Complex.exp (Complex.I * dispersionAlpha k)
  set cInv : ℂ := Complex.exp (-Complex.I * dispersionAlpha k)
  set s : ℂ := (1 + c) / φ₀ (attach l₀)
  set φ : V → ℂ := s • φ₀
  set a : L → ℂ := Pi.single l₀ 1
  set b : L → ℂ := c • a
  have hcInv : cInv * c = 1 := by
    dsimp only [cInv, c]
    rw [← Complex.exp_add]
    simp
  have hWab : ∀ i : V,
      ((leadMatrix attach).map Complex.ofReal *ᵥ (a + b)) i =
        if i = attach l₀ then 1 + c else 0 := by
    intro i
    rw [leadMatrix_mulVec_apply, Finset.sum_eq_single l₀]
    · simp [a, b]
    · intro l _ hl
      simp [a, b, hl]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hDphi : ∀ i : V,
      ((leadDegreeMatrix attach).map Complex.ofReal *ᵥ φ) i =
        if i = attach l₀ then 1 + c else 0 := by
    intro i
    rw [leadDegreeMatrix_eq_diagonal hAttach]
    simp only [Matrix.map_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = attach l₀
      · subst hi
        have hex : ∃ l : L, attach l₀ = attach l := ⟨l₀, rfl⟩
        simp only [↓reduceIte, hex, Complex.ofReal_one, one_mul, φ, Pi.smul_apply, smul_eq_mul, s]
        exact div_mul_cancel₀ (1 + c) hNonzero
      · simp only [hi, ↓reduceIte]
        by_cases hex : ∃ l : L, i = attach l
        · obtain ⟨l, hl⟩ := hex
          have hlne : l ≠ l₀ := fun h ↦ hi (hl.trans (congrArg attach h))
          simp [φ, Pi.smul_apply, smul_eq_mul, hl, hVanish l hlne]
        · simp [hex]
    · intro r _ hr
      simp [hr.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hRow1 : (internalHelmholtz G attach v k).map Complex.ofReal *ᵥ φ +
      (leadMatrix attach).map Complex.ofReal *ᵥ b =
        -((leadMatrix attach).map Complex.ofReal *ᵥ a) := by
    have hHmap : (internalHelmholtz G attach v k).map Complex.ofReal =
        (((v ^ 2) • internalLap G + (k ^ 2) • 1).map Complex.ofReal) -
          (leadDegreeMatrix attach).map Complex.ofReal := by
      rw [internalHelmholtz_def]
      ext i r
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      push_cast
      ring
    have hEigPhi : (((v ^ 2) • internalLap G + (k ^ 2) • 1).map Complex.ofReal) *ᵥ φ = 0 := by
      dsimp only [φ]
      rw [Matrix.mulVec_smul, hEig, smul_zero]
    rw [hHmap, Matrix.sub_mulVec, hEigPhi, zero_sub]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, hDphi i]
    have hW := hWab i
    rw [Matrix.mulVec_add, Pi.add_apply] at hW
    rw [← hW]
    ring
  have hRow2 : (leadMatrix attach)ᵀ.map Complex.ofReal *ᵥ φ - cInv • b = c • a := by
    ext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, leadMatrix_transpose_mulVec]
    by_cases hl : l = l₀
    · rw [hl]
      have hphi : φ (attach l₀) = 1 + c := by
        simp only [φ, Pi.smul_apply, smul_eq_mul, s]
        exact div_mul_cancel₀ (1 + c) hNonzero
      have hba : b l₀ = c := by simp [b, a]
      have ha1 : a l₀ = 1 := by simp [a]
      rw [hphi, hba, ha1]
      calc
        (1 + c) - cInv * c = (1 + c) - 1 := by rw [hcInv]
        _ = c * 1 := by ring
    · have hphi : φ (attach l) = 0 := by simp [φ, hVanish l hl]
      have hba : b l = 0 := by simp [b, a, hl]
      have ha0 : a l = 0 := by simp [a, hl]
      rw [hphi, hba, ha0]
      ring
  have hSys : scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ b =
      scatteringBlockRhs attach k a := by
    rw [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def, hRow1, hRow2]
  have hb := ((scatSys_iff_scatteringMatrix hF hk0 hk2 a b φ).mp hSys).1
  have hcol : ∀ l : L, scatteringMatrix G attach v k l l₀ = b l := by
    intro l
    simpa [a, Matrix.mulVec_single] using (congrFun hb l).symm
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rw [hcol l]
    simp [b, a, hl]
  · rw [hcol l₀]
    have hbl0 : b l₀ = Complex.exp ((dispersionAlpha k : ℂ) * Complex.I) := by
      simp [b, a, c, mul_comm]
    rw [hbl0, Complex.norm_exp_ofReal_mul_I]

/-! ## Exact `v = 0.5` and `v = 1` Solutions on `gsqaa` -/

private def gsqaaLapRat : Matrix (Fin 6) (Fin 6) ℚ :=
  !![ 2, -1,  0, -1,  0,  0;
     -1,  2, -1,  0,  0,  0;
      0, -1,  3, -1, -1,  0;
     -1,  0, -1,  3,  0, -1;
      0,  0, -1,  0,  2, -1;
      0,  0,  0, -1, -1,  2]

private theorem gsqaa_degree_eq (i : Fin 6) :
    (gsqaaGraph.degree i : ℝ) = (![2, 2, 3, 3, 2, 2] : Fin 6 → ℝ) i := by
  rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_six]
  fin_cases i <;> simp [gsqaaGraph_adj_iff] <;> norm_num

private theorem gsqaa_lapMatrix_eq :
    gsqaaGraph.lapMatrix ℝ = gsqaaLapRat.map (Rat.castHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      gsqaa_degree_eq, gsqaaGraph_adj_iff, gsqaaLapRat]

private def gsqaaInteriorRat (j : Fin 6) (vSq kSq : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  vSq • gsqaaLapRat +
    Matrix.diagonal (fun i ↦ (if i = 5 then 1 else 0) + (if i = 0 then 1 else 0) +
      (if i = j then 1 else 0)) -
    kSq • 1

private theorem gsqaaInteriorRat_apply (j : Fin 6) (vSq kSq : ℚ) (i r : Fin 6) :
    gsqaaInteriorRat j vSq kSq i r =
      vSq * gsqaaLapRat i r +
        (if i = r then (if i = 5 then 1 else 0) + (if i = 0 then 1 else 0) +
          (if i = j then 1 else 0) - kSq else 0) := by
  by_cases hir : i = r <;> simp [gsqaaInteriorRat, hir]; ring

private theorem gsqaa_leadDegreeMatrix_eq (j : Fin 6) :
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

private theorem gsqaa_interiorMatrix_eq (j : Fin 6) {v k : ℝ} {vSq kSq : ℚ}
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ)) :
    interiorMatrix gsqaaGraph (gsqaaAttach j) v k =
      (gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℝ) := by
  rw [interiorMatrix_def, internalHelmholtz_def, internalLap_def, gsqaa_lapMatrix_eq,
    gsqaa_leadDegreeMatrix_eq, hv, hk]
  ext i r
  by_cases hir : i = r <;> simp [gsqaaInteriorRat, hir]; ring

private theorem gsqaa_isUnit_interior (j : Fin 6) {v k : ℝ} {vSq kSq : ℚ}
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ))
    (Finv : Matrix (Fin 6) (Fin 6) ℚ) (hinv : gsqaaInteriorRat j vSq kSq * Finv = 1) :
    IsUnit (interiorMatrix gsqaaGraph (gsqaaAttach j) v k) := by
  rw [gsqaa_interiorMatrix_eq j hv hk]
  have h1 : (gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℝ) *
      Finv.map (Rat.castHom ℝ) = 1 := by
    rw [← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _)]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h1)

private theorem gsqaa_norm_sq_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

private theorem cexp_dispersion_of_sq {k kSq r : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) (hr0 : 0 ≤ r)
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

private theorem gsqaa_solve_col1 (j : Fin 6) (v k : ℝ) (vSq kSq : ℚ)
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ)) (hk0 : 0 < k) (hk2 : k < 2)
    (Finv : Matrix (Fin 6) (Fin 6) ℚ) (hinv : gsqaaInteriorRat j vSq kSq * Finv = 1)
    (φ : Fin 6 → ℂ) (b : Fin 3 → ℂ)
    (h1 : -((gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℂ)) *ᵥ φ +
        (leadMatrix (gsqaaAttach j)).map Complex.ofReal *ᵥ b =
      -((leadMatrix (gsqaaAttach j)).map Complex.ofReal *ᵥ Pi.single 1 (1 : ℂ)))
    (h2 : (leadMatrix (gsqaaAttach j))ᵀ.map Complex.ofReal *ᵥ φ -
        Complex.exp (-Complex.I * dispersionAlpha k) • b =
      Complex.exp (Complex.I * dispersionAlpha k) • Pi.single 1 (1 : ℂ)) :
    scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 0 1 = b 0 ∧
      scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 1 1 = b 1 ∧
      scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 2 1 = b 2 := by
  have hF := gsqaa_isUnit_interior j hv hk Finv hinv
  have hInt : (internalHelmholtz gsqaaGraph (gsqaaAttach j) v k).map Complex.ofReal =
      -((gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℂ)) := by
    have hF' : internalHelmholtz gsqaaGraph (gsqaaAttach j) v k =
        -((gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℝ)) := by
      rw [← neg_neg (internalHelmholtz gsqaaGraph (gsqaaAttach j) v k), ← interiorMatrix_def,
        gsqaa_interiorMatrix_eq j hv hk]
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

/-- Total reflection at `k = √3 / 2, v = 1 / 2` for vertex 2 (`j = 1`) via impedance scaling
of the `λ = 3` eigenvector (`bc.tex:591, 597`). -/
theorem gsqaa_vHalf_vertex2_kSqrt3Div2 :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 1) (1 / 2) (Real.sqrt 3 / 2)
    S 0 1 = 0 ∧ S 2 1 = 0 ∧ ‖S 1 1‖ = 1 := by
  dsimp only
  have hAttach : Function.Injective (gsqaaAttach 1) := by
    intro l₁ l₂ h
    fin_cases l₁ <;> fin_cases l₂ <;> simp_all [gsqaaAttach_apply]
  have hk0 : 0 < Real.sqrt 3 / 2 := by positivity
  have hk2 : Real.sqrt 3 / 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hvSq : ((1 / 2 : ℝ) ^ 2) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hkSq : (Real.sqrt 3 / 2) ^ 2 = ((3 / 4 : ℚ) : ℝ) := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    push_cast
    linarith
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![1, 0, -1, -1, 1, 0;
       0, 3 / 2, 1 / 2, -3 / 2, 0, -1 / 2;
       -1, 1 / 2, 5 / 2, -7 / 2, -1, -3 / 2;
       -1, -3 / 2, -7 / 2, -3 / 2, 3, 1 / 2;
       1, 0, -1, 3, -3, 0;
       0, -1 / 2, -3 / 2, 1 / 2, 0, 3 / 2]
  have hF : IsUnit (interiorMatrix gsqaaGraph (gsqaaAttach 1) (1 / 2) (Real.sqrt 3 / 2)) :=
    gsqaa_isUnit_interior 1 hvSq hkSq Finv (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
  let v₀ : Fin 6 → ℝ := ![1, 0, -1, -1, 1, 0]
  have hLap : gsqaaGraph.lapMatrix ℝ *ᵥ v₀ = (3 : ℝ) • v₀ :=
    gsqaa_lapMatrix_eigenpairs.2.2.2.2.1
  have hScaled :
      ((1 / 2 : ℝ) ^ 2 • internalLap gsqaaGraph + (Real.sqrt 3 / 2) ^ 2 • 1) *ᵥ v₀ = 0 := by
    rw [internalEigen_impedance_scaling gsqaaGraph (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hkdiv : (Real.sqrt 3 / 2 / (1 / 2)) ^ 2 = (3 : ℝ) := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith
    rw [hkdiv, Matrix.add_mulVec, internalLap_def, Matrix.neg_mulVec, hLap, Matrix.smul_mulVec,
      Matrix.one_mulVec, neg_add_cancel]
  let φ₀ : Fin 6 → ℂ := fun i ↦ (v₀ i : ℂ)
  have hEig : ((((1 / 2 : ℝ) ^ 2 • internalLap gsqaaGraph +
      (Real.sqrt 3 / 2) ^ 2 • 1).map Complex.ofReal)) *ᵥ φ₀ = 0 := by
    ext i
    have hi := congrFun hScaled i
    simpa [φ₀, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal hi
  have hNonzero : φ₀ (gsqaaAttach 1 1) ≠ 0 := by simp [φ₀, v₀]
  have hVanish : ∀ l ≠ (1 : Fin 3), φ₀ (gsqaaAttach 1 l) = 0 := by
    intro l hl
    fin_cases l <;> simp_all [φ₀, v₀]
  obtain ⟨h02, h1⟩ := internalEigen_totalReflection_of_vanishing hAttach hk0 hk2 hF hEig
    hNonzero hVanish
  exact ⟨h02 0 (by decide), h02 2 (by decide), h1⟩

/-- Exact amplitudes at `v = 1, k = √2` for vertex 3 (`j = 2`) and disproof of the claimed
minimum of `|a|` at `k = √2` (`bc.tex:592`): `‖a(√2)‖^2 = 2/9`, whereas `‖a(√3)‖^2 = 1/9`. -/
theorem gsqaa_vOne_vertex3_kSqrt2_not_min :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 2)
    ‖S 0 1‖ ^ 2 = 2 / 9 ∧ ‖S 1 1‖ ^ 2 = 5 / 9 ∧ ‖S 2 1‖ ^ 2 = 2 / 9 ∧
      ¬ IsMinOn (fun k ↦ ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 k 0 1‖)
        (Set.Ioo 0 2) (Real.sqrt 2) := by
  dsimp only
  have hk2 : Real.sqrt 2 ^ 2 = ((2 : ℚ) : ℝ) := by norm_num
  have hk0 : 0 < Real.sqrt 2 := by positivity
  have hklt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq (kSq := 2) (r := 2) hk0.le hklt.le
    (by norm_num) (by norm_num) (by norm_num)
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![1 / 3, -1, -1 / 3, 1 / 3, 0, 1 / 3;
       -1, 0, 0, -1, 1, 0;
       -1 / 3, 0, 1 / 3, -1 / 3, 0, -1 / 3;
       1 / 3, -1, -1 / 3, 4 / 3, -1, 1 / 3;
       0, 1, 0, -1, 0, -1;
       1 / 3, 0, -1 / 3, 1 / 3, -1, 1 / 3]
  let φ : Fin 6 → ℂ :=
    ![((1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I,
      ((-5 / 3 : ℝ) : ℂ) + ((-1 / 3 : ℝ) : ℂ) * Complex.I,
      ((-1 / 3 : ℝ) : ℂ) + ((-1 / 3 : ℝ) : ℂ) * Complex.I,
      ((1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I,
      ((1 / 3 : ℝ) : ℂ) + ((-1 / 3 : ℝ) : ℂ) * Complex.I,
      ((1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((-1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I,
      ((2 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I,
      ((1 / 3 : ℝ) : ℂ) + ((-1 / 3 : ℝ) : ℂ) * Complex.I]
  obtain ⟨ha, hb, hc⟩ := gsqaa_solve_col1 2 1 (Real.sqrt 2) 1 2
    (by norm_num) hk2 hk0 hklt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;> norm_num)
  have na : ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 2) 0 1‖ ^ 2 = 2 / 9 := by
    rw [ha, show b 0 = ((-1 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num
  have nb : ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 2) 1 1‖ ^ 2 = 5 / 9 := by
    rw [hb, show b 1 = ((2 / 3 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num
  have nc : ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 2) 2 1‖ ^ 2 = 2 / 9 := by
    rw [hc, show b 2 = ((1 / 3 : ℝ) : ℂ) + ((-1 / 3 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num
  refine ⟨na, nb, nc, ?_⟩
  have h3 := gsqaa_vertex3_kSqrt3_false.1
  have hlt : ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 3) 0 1‖ <
      ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 2) 0 1‖ := by
    have hsq : ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 3) 0 1‖ ^ 2 <
        ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 2) 0 1‖ ^ 2 := by
      rw [h3, na]; norm_num
    nlinarith [norm_nonneg (scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 3) 0 1),
      norm_nonneg (scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 2) 0 1)]
  intro hmin
  have hmem : Real.sqrt 3 ∈ Set.Ioo (0 : ℝ) 2 :=
    ⟨by positivity, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩
  exact not_lt_of_ge (hmin hmem) hlt

private theorem gsqaa_vHalf_vertex2_kSqrt2Div2 :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 1) (1 / 2) (Real.sqrt 2 / 2)
    ‖S 0 1‖ ^ 2 = 7 / 218 ∧ ‖S 2 1‖ ^ 2 = 77 / 218 := by
  have hv : ((1 / 2 : ℝ) ^ 2) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hk2 : (Real.sqrt 2 / 2) ^ 2 = ((1 / 2 : ℚ) : ℝ) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast; linarith
  have hk0 : 0 < Real.sqrt 2 / 2 := by positivity
  have hklt : Real.sqrt 2 / 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq (kSq := 1 / 2) (r := Real.sqrt 7 / 2)
    hk0.le hklt.le (by positivity) (by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith)
    (by
      have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      linarith)
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![19 / 13, 5 / 13, 1 / 13, 19 / 13, -23 / 13, -1 / 13;
       5 / 13, 15 / 13, 3 / 13, 5 / 13, -17 / 13, -3 / 13;
       1 / 13, 3 / 13, 11 / 13, 1 / 13, -45 / 13, -11 / 13;
       19 / 13, 5 / 13, 1 / 13, 71 / 13, -75 / 13, -1 / 13;
       -23 / 13, -17 / 13, -45 / 13, -75 / 13, 47 / 13, -7 / 13;
       -1 / 13, -3 / 13, -11 / 13, -1 / 13, -7 / 13, 11 / 13]
  let φ : Fin 6 → ℂ :=
    ![((567 / 436 : ℝ) : ℂ) + ((201 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((-119 / 436 : ℝ) : ℂ) + ((87 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((-77 / 436 : ℝ) : ℂ) + ((5 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((567 / 436 : ℝ) : ℂ) + ((201 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((-525 / 436 : ℝ) : ℂ) + ((-283 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((77 / 436 : ℝ) : ℂ) + ((-5 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((133 / 872 : ℝ) : ℂ) + ((31 * Real.sqrt 7 / 872 : ℝ) : ℂ) * Complex.I,
      ((19 / 436 : ℝ) : ℂ) + ((129 * Real.sqrt 7 / 436 : ℝ) : ℂ) * Complex.I,
      ((-483 / 872 : ℝ) : ℂ) + ((71 * Real.sqrt 7 / 872 : ℝ) : ℂ) * Complex.I]
  obtain ⟨ha, _, hc⟩ := gsqaa_solve_col1 1 (1 / 2) (Real.sqrt 2 / 2) (1 / 4) (1 / 2)
    hv hk2 hk0 hklt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num <;> ring_nf)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)])
  refine ⟨?_, ?_⟩
  · rw [ha, show b 0 = ((133 / 872 : ℝ) : ℂ) + ((31 * Real.sqrt 7 / 872 : ℝ) : ℂ) * Complex.I
      from rfl, gsqaa_norm_sq_add_mul_I]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  · rw [hc, show b 2 = ((-483 / 872 : ℝ) : ℂ) + ((71 * Real.sqrt 7 / 872 : ℝ) : ℂ) * Complex.I
      from rfl, gsqaa_norm_sq_add_mul_I]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

private theorem gsqaa_vHalf_vertex2_kOne :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 1) (1 / 2) 1
    ‖S 0 1‖ ^ 2 = 21 / 73 ∧ ‖S 2 1‖ ^ 2 = 9 / 73 := by
  have hv : ((1 / 2 : ℝ) ^ 2) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hk2 : ((1 : ℝ) ^ 2) = ((1 : ℚ) : ℝ) := by norm_num
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq (k := 1) (kSq := 1) (r := Real.sqrt 3)
    (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![9 / 5, 1, 1 / 5, -7 / 5, 1 / 5, -3 / 5;
       1, 1, -3, 1, 1, 1;
       1 / 5, -3, -31 / 5, 17 / 5, 9 / 5, 13 / 5;
       -7 / 5, 1, 17 / 5, -19 / 5, -3 / 5, -11 / 5;
       1 / 5, 1, 9 / 5, -3 / 5, -11 / 5, -7 / 5;
       -3 / 5, 1, 13 / 5, -11 / 5, -7 / 5, 1 / 5]
  let φ : Fin 6 → ℂ :=
    ![((105 / 146 : ℝ) : ℂ) + ((135 * Real.sqrt 3 / 146 : ℝ) : ℂ) * Complex.I,
      ((21 / 146 : ℝ) : ℂ) + ((27 * Real.sqrt 3 / 146 : ℝ) : ℂ) * Complex.I,
      ((57 / 146 : ℝ) : ℂ) + ((-177 * Real.sqrt 3 / 146 : ℝ) : ℂ) * Complex.I,
      ((-87 / 146 : ℝ) : ℂ) + ((55 * Real.sqrt 3 / 146 : ℝ) : ℂ) * Complex.I,
      ((9 / 146 : ℝ) : ℂ) + ((95 * Real.sqrt 3 / 146 : ℝ) : ℂ) * Complex.I,
      ((-75 / 146 : ℝ) : ℂ) + ((-13 * Real.sqrt 3 / 146 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((-9 / 73 : ℝ) : ℂ) + ((-22 * Real.sqrt 3 / 73 : ℝ) : ℂ) * Complex.I,
      ((-77 / 146 : ℝ) : ℂ) + ((47 * Real.sqrt 3 / 146 : ℝ) : ℂ) * Complex.I,
      ((-15 / 73 : ℝ) : ℂ) + ((12 * Real.sqrt 3 / 73 : ℝ) : ℂ) * Complex.I]
  obtain ⟨ha, _, hc⟩ := gsqaa_solve_col1 1 (1 / 2) 1 (1 / 4) 1
    hv hk2 (by norm_num) (by norm_num) Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num <;> ring_nf)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  refine ⟨?_, ?_⟩
  · rw [ha, show b 0 = ((-9 / 73 : ℝ) : ℂ) + ((-22 * Real.sqrt 3 / 73 : ℝ) : ℂ) * Complex.I
      from rfl, gsqaa_norm_sq_add_mul_I]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [hc, show b 2 = ((-15 / 73 : ℝ) : ℂ) + ((12 * Real.sqrt 3 / 73 : ℝ) : ℂ) * Complex.I
      from rfl, gsqaa_norm_sq_add_mul_I]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Comparison of `|a|` and `|c|` at `k = √2 / 2` versus `k = 1` for `v = 1 / 2` and top lead at
vertex 2 (`bc.tex:599`): `|a|^2 = 7/218 < 77/218 = |c|^2` at `√2 / 2`, whereas
`|c|^2 = 9/73 < 21/73 = |a|^2` at `1`. -/
theorem gsqaa_vHalf_vertex2_kSqrt2Div2_vs_kOne :
    let S1 := scatteringMatrix gsqaaGraph (gsqaaAttach 1) (1 / 2) (Real.sqrt 2 / 2)
    let S2 := scatteringMatrix gsqaaGraph (gsqaaAttach 1) (1 / 2) 1
    ‖S1 0 1‖ ^ 2 = 7 / 218 ∧ ‖S1 2 1‖ ^ 2 = 77 / 218 ∧ ‖S1 0 1‖ ^ 2 < ‖S1 2 1‖ ^ 2 ∧
      ‖S2 0 1‖ ^ 2 = 21 / 73 ∧ ‖S2 2 1‖ ^ 2 = 9 / 73 ∧ ‖S2 2 1‖ ^ 2 < ‖S2 0 1‖ ^ 2 := by
  dsimp only
  obtain ⟨ha1, hc1⟩ := gsqaa_vHalf_vertex2_kSqrt2Div2
  obtain ⟨ha2, hc2⟩ := gsqaa_vHalf_vertex2_kOne
  refine ⟨ha1, hc1, ?_, ha2, hc2, ?_⟩
  · rw [ha1, hc1]; norm_num
  · rw [ha2, hc2]; norm_num

/-! ## Total Transmission and Automorphism Invariance -/

/-- Total transmission `T = ∫_0^2 |S_{out, in}(k)|^2 dk` over the propagating band `[0, 2]`. -/
noncomputable def totalTransmission {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ)
    (outIdx inIdx : L) : ℝ :=
  ∫ k in (0 : ℝ)..2, ‖scatteringMatrix G attach v k outIdx inIdx‖ ^ 2

/-- Definitional unfolding of `totalTransmission`. -/
theorem totalTransmission_def {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ)
    (outIdx inIdx : L) :
    totalTransmission G attach v outIdx inIdx =
      ∫ k in (0 : ℝ)..2, ‖scatteringMatrix G attach v k outIdx inIdx‖ ^ 2 := by rfl

/-- Nonnegativity of `totalTransmission`. -/
theorem totalTransmission_nonneg {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v : ℝ)
    (outIdx inIdx : L) :
    0 ≤ totalTransmission G attach v outIdx inIdx := by
  rw [totalTransmission_def]
  exact intervalIntegral.integral_nonneg (by norm_num) (fun k _ ↦ sq_nonneg _)

/-- Invariance of `totalTransmission` under compatible graph and lead isomorphisms. -/
theorem totalTransmission_iso_eq {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L₁] [DecidableEq L₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v : ℝ) (outIdx inIdx : L₁) :
    totalTransmission G₂ attach₂ v (π outIdx) (π inIdx) =
      totalTransmission G₁ attach₁ v outIdx inIdx := by
  rw [totalTransmission_def, totalTransmission_def]
  congr 1
  funext k
  rw [scatteringMatrix_iso_apply σ π hAttach v k outIdx inIdx]

/-! ## `3 × 3` Grid Graph `g3` and Reflection Symmetry -/

/-- The 9-vertex `3 × 3` grid graph `g3` from Fig. 9 (`g3.eps`), with 0-indexed vertices `0..8`
matching paper vertices `1..9` (top row `1, 3, 8`; middle `0, 4, 7`; bottom `2, 5, 6`). -/
def g3Graph : SimpleGraph (Fin 9) :=
  { Adj := fun u w ↦
      ((u == 0 && w == 1) || (u == 1 && w == 0) ||
       (u == 0 && w == 2) || (u == 2 && w == 0) ||
       (u == 0 && w == 4) || (u == 4 && w == 0) ||
       (u == 1 && w == 3) || (u == 3 && w == 1) ||
       (u == 2 && w == 5) || (u == 5 && w == 2) ||
       (u == 3 && w == 4) || (u == 4 && w == 3) ||
       (u == 3 && w == 8) || (u == 8 && w == 3) ||
       (u == 4 && w == 5) || (u == 5 && w == 4) ||
       (u == 4 && w == 7) || (u == 7 && w == 4) ||
       (u == 5 && w == 6) || (u == 6 && w == 5) ||
       (u == 6 && w == 7) || (u == 7 && w == 6) ||
       (u == 7 && w == 8) || (u == 8 && w == 7)) = true
    symm := ⟨fun u w h ↦ by revert u w h; decide⟩
    loopless := ⟨fun u ↦ by revert u; decide⟩ }

/-- Decidable adjacency instance for `g3Graph`. -/
instance instDecidableRelG3GraphAdj : DecidableRel g3Graph.Adj :=
  fun u w ↦ inferInstanceAs (Decidable (
    ((u == 0 && w == 1) || (u == 1 && w == 0) ||
     (u == 0 && w == 2) || (u == 2 && w == 0) ||
     (u == 0 && w == 4) || (u == 4 && w == 0) ||
     (u == 1 && w == 3) || (u == 3 && w == 1) ||
     (u == 2 && w == 5) || (u == 5 && w == 2) ||
     (u == 3 && w == 4) || (u == 4 && w == 3) ||
     (u == 3 && w == 8) || (u == 8 && w == 3) ||
     (u == 4 && w == 5) || (u == 5 && w == 4) ||
     (u == 4 && w == 7) || (u == 7 && w == 4) ||
     (u == 5 && w == 6) || (u == 6 && w == 5) ||
     (u == 6 && w == 7) || (u == 7 && w == 6) ||
     (u == 7 && w == 8) || (u == 8 && w == 7)) = true))

/-- Definitional characterization of `g3Graph.Adj`. -/
theorem g3Graph_adj_iff (u w : Fin 9) :
    g3Graph.Adj u w ↔
      ((u == 0 && w == 1) || (u == 1 && w == 0) ||
       (u == 0 && w == 2) || (u == 2 && w == 0) ||
       (u == 0 && w == 4) || (u == 4 && w == 0) ||
       (u == 1 && w == 3) || (u == 3 && w == 1) ||
       (u == 2 && w == 5) || (u == 5 && w == 2) ||
       (u == 3 && w == 4) || (u == 4 && w == 3) ||
       (u == 3 && w == 8) || (u == 8 && w == 3) ||
       (u == 4 && w == 5) || (u == 5 && w == 4) ||
       (u == 4 && w == 7) || (u == 7 && w == 4) ||
       (u == 5 && w == 6) || (u == 6 && w == 5) ||
       (u == 6 && w == 7) || (u == 7 && w == 6) ||
       (u == 7 && w == 8) || (u == 8 && w == 7)) = true := by rfl

/-- Two-lead attachment on `g3`: lead `0` (`a`) at output vertex `j`, lead `1` (`b`) at input
vertex `0` (paper vertex `1`). -/
def g3Attach (j : Fin 9) : Fin 2 → Fin 9 :=
  ![j, 0]

/-- Definitional unfolding of `g3Attach`. -/
theorem g3Attach_def (j : Fin 9) : g3Attach j = ![j, 0] := by rfl

/-- Pointwise evaluation of `g3Attach`. -/
@[simp]
theorem g3Attach_apply (j : Fin 9) (l : Fin 2) :
    g3Attach j l = (![j, 0] : Fin 2 → Fin 9) l := by rfl

/-- Injectivity of `g3Attach j` when the output vertex `j` differs from input vertex `0`. -/
theorem g3Attach_injective {j : Fin 9} (hj : j ≠ 0) : Function.Injective (g3Attach j) := by
  intro l₁ l₂ h
  fin_cases l₁ <;> fin_cases l₂
  · rfl
  · exact absurd h hj
  · exact absurd h.symm hj
  · rfl

/-- Top-bottom reflection automorphism of `g3Graph` fixing the middle row `(0, 4, 7)` and
swapping `(1 ↔ 2)`, `(3 ↔ 5)`, `(6 ↔ 8)` (paper `2 ↔ 3`, `4 ↔ 6`, `7 ↔ 9`). -/
def g3Refl : g3Graph ≃g g3Graph where
  toFun := ![0, 2, 1, 5, 4, 3, 8, 7, 6]
  invFun := ![0, 2, 1, 5, 4, 3, 8, 7, 6]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro a b
    revert a b
    decide

/-- Pointwise evaluation of `g3Refl`. -/
@[simp]
theorem g3Refl_apply (i : Fin 9) :
    g3Refl i = (![0, 2, 1, 5, 4, 3, 8, 7, 6] : Fin 9 → Fin 9) i := by rfl

private theorem g3_scattering_refl (j : Fin 9) (v k : ℝ) :
    scatteringMatrix g3Graph (g3Attach j) v k =
      scatteringMatrix g3Graph (g3Attach (g3Refl j)) v k := by
  have hAttach : ∀ l : Fin 2,
      g3Attach (g3Refl j) (Equiv.refl (Fin 2) l) = g3Refl (g3Attach j l) := by
    intro l
    fin_cases l <;> rfl
  ext l₁ l₂
  exact (scatteringMatrix_iso_apply g3Refl (Equiv.refl (Fin 2)) hAttach v k l₁ l₂).symm

private theorem g3_totalTransmission_refl (j : Fin 9) (v : ℝ) :
    totalTransmission g3Graph (g3Attach j) v 0 1 =
      totalTransmission g3Graph (g3Attach (g3Refl j)) v 0 1 := by
  have hAttach : ∀ l : Fin 2,
      g3Attach (g3Refl j) (Equiv.refl (Fin 2) l) = g3Refl (g3Attach j l) := by
    intro l
    fin_cases l <;> rfl
  exact (totalTransmission_iso_eq g3Refl (Equiv.refl (Fin 2)) hAttach v 0 1).symm

/-- Exact scattering matrix symmetry on `g3` between mirrored output vertices `1 ↔ 2` (`2 ↔ 3`),
`3 ↔ 5` (`4 ↔ 6`), and `6 ↔ 8` (`7 ↔ 9`). -/
theorem g3_scattering_symm (v k : ℝ) :
    scatteringMatrix g3Graph (g3Attach 1) v k = scatteringMatrix g3Graph (g3Attach 2) v k ∧
      scatteringMatrix g3Graph (g3Attach 3) v k = scatteringMatrix g3Graph (g3Attach 5) v k ∧
      scatteringMatrix g3Graph (g3Attach 6) v k = scatteringMatrix g3Graph (g3Attach 8) v k :=
  ⟨g3_scattering_refl 1 v k, g3_scattering_refl 3 v k, g3_scattering_refl 6 v k⟩

/-- Exact total transmission symmetry `T_2 = T_3`, `T_4 = T_6`, `T_7 = T_9` on `g3`
(`bc.tex:637`). -/
theorem g3_totalTransmission_symm (v : ℝ) :
    totalTransmission g3Graph (g3Attach 1) v 0 1 =
        totalTransmission g3Graph (g3Attach 2) v 0 1 ∧
      totalTransmission g3Graph (g3Attach 3) v 0 1 =
        totalTransmission g3Graph (g3Attach 5) v 0 1 ∧
      totalTransmission g3Graph (g3Attach 6) v 0 1 =
        totalTransmission g3Graph (g3Attach 8) v 0 1 :=
  ⟨g3_totalTransmission_refl 1 v, g3_totalTransmission_refl 3 v, g3_totalTransmission_refl 6 v⟩

end Papers.arxiv_2508_20781
