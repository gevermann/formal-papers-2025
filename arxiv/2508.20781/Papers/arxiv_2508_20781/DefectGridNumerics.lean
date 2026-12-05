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

public import Papers.arxiv_2508_20781.DefectDetection

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Concrete Defect Bound State and Scattering Numerics on `g3`

This module formalizes the concrete Section 4 (`bc.tex:708-736`, Figs. `con2k.eps.png` and
`conk1.eps.png`) bound-state singularity and exact Gaussian defect evaluations on the `3 × 3`
grid graph `g3` from Moysey Brio and Jean-Guy Caputo, "Numerical analysis of scattering on
combinatorial graphs" (`arXiv:2508.20781v1`).

## Main declarations

- `Papers.arxiv_2508_20781.g3_kOne_boundState`: kernel vector `vb` at `k = 1` on `g3`, proving
  singularity of `interiorMatrix` and `scatteringBlockMatrix` at `k = 1`.
- `Papers.arxiv_2508_20781.g3_kOne_defect_incompatible`: Fredholm incompatibility at `k = 1`
  for any nonzero point defect at `i_d ∈ {1, 3, 8}` (paper `{2, 4, 9}`).
- `Papers.arxiv_2508_20781.g3_con2k_half`, `Papers.arxiv_2508_20781.g3_con2k_threeHalves`,
  `Papers.arxiv_2508_20781.g3_con2k_sign_reversal`: exact `con2k` frequency-variation
  deviations (`< 1` at `k_d = 1/2`, `> 1` at `k_d = 3/2`) for a defect at vertex `1` (paper `2`).
- `Papers.arxiv_2508_20781.g3_conk1_position_variation`: exact `conk1` position-variation
  ordering across `{1, 3, 4, 7, 8}` (paper `{2, 4, 5, 8, 9}`) near `k_d = 1` (`k = 11/10`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open scoped Matrix

private theorem sum_elim_eq_iff {V L α : Type*} (u₁ u₂ : V → α) (v₁ v₂ : L → α) :
    Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun l ↦ congrFun h (Sum.inr l)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ## Concrete `g3` Defect Helpers, Bound State, and Numerics -/

private def g3LapInt : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 3, -1, -1,  0, -1,  0,  0,  0,  0; -1,  2,  0, -1,  0,  0,  0,  0,  0;
     -1,  0,  2,  0,  0, -1,  0,  0,  0;  0, -1,  0,  3, -1,  0,  0,  0, -1;
     -1,  0,  0, -1,  4, -1,  0, -1,  0;  0,  0, -1,  0, -1,  3, -1,  0,  0;
      0,  0,  0,  0,  0, -1,  2, -1,  0;  0,  0,  0,  0, -1,  0, -1,  3, -1;
      0,  0,  0, -1,  0,  0,  0, -1,  2]

private def g3WInt : Matrix (Fin 9) (Fin 2) ℤ :=
  Matrix.of fun i l ↦ if i = (![7, 0] : Fin 2 → Fin 9) l then 1 else 0

private def g3InteriorInt (kNum kDen : ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  kDen • g3LapInt +
    kDen • Matrix.diagonal (fun i : Fin 9 ↦ if i = 0 ∨ i = 7 then 1 else 0) -
    kNum • (1 : Matrix (Fin 9) (Fin 9) ℤ)

private def g3AdjB (u w : Fin 9) : Bool :=
  (u == 0 && w == 1) || (u == 1 && w == 0) ||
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
  (u == 7 && w == 8) || (u == 8 && w == 7)

private theorem g3_adj_iff_b (u w : Fin 9) :
    g3Graph.Adj u w ↔ g3AdjB u w = true :=
  g3Graph_adj_iff u w

private theorem g3_degree_eq (i : Fin 9) :
    (g3Graph.degree i : ℝ) = (g3LapInt i i : ℝ) := by
  have hdeg : (List.finRange 9).all (fun u ↦
      ((List.finRange 9).map (fun w ↦ if g3AdjB u w then (1 : ℤ) else 0)).sum ==
        g3LapInt u u) = true := by
    decide
  have hi : ((List.finRange 9).map (fun w ↦
      if g3AdjB i w then (1 : ℤ) else 0)).sum = g3LapInt i i := by
    simpa [beq_iff_eq] using List.all_eq_true.mp hdeg i (List.mem_finRange i)
  rw [SimpleGraph.degree_eq_sum_if_adj]
  have hsum : ∑ w : Fin 9, (if g3Graph.Adj i w then (1 : ℝ) else 0) =
      (((List.finRange 9).map (fun w ↦
        if g3AdjB i w then (1 : ℤ) else 0)).sum : ℝ) := by
    rw [← Fin.sum_univ_def]
    push_cast
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [g3_adj_iff_b]
  simpa [hsum] using congrArg (Int.cast : ℤ → ℝ) hi

private theorem g3_adj_eq_lapZ {i j : Fin 9} (hij : i ≠ j) :
    (if g3Graph.Adj i j then (1 : ℝ) else 0) = -(g3LapInt i j : ℝ) := by
  have hall : (List.finRange 9).all (fun u ↦ (List.finRange 9).all fun w ↦
      (u == w) || ((if g3AdjB u w then (1 : ℤ) else 0) == -g3LapInt u w)) = true := by
    decide
  have hu := List.all_eq_true.mp hall i (List.mem_finRange i)
  have hw := List.all_eq_true.mp hu j (List.mem_finRange j)
  have heq : (if g3AdjB i j then (1 : ℤ) else 0) = -g3LapInt i j := by
    simpa [beq_iff_eq, hij] using hw
  have hR := congrArg (Int.cast : ℤ → ℝ) heq
  simp only [g3_adj_iff_b]
  split_ifs at hR ⊢ <;> simpa using hR

private theorem g3_lapMatrix_eq :
    g3Graph.lapMatrix ℝ = g3LapInt.map (Int.castRingHom ℝ) := by
  ext i j
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  by_cases hij : i = j
  · subst hij
    simp [g3_degree_eq i]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_sub, g3_adj_eq_lapZ hij, neg_neg]

private theorem g3_leadMatrix_eq :
    leadMatrix (g3Attach 7) = g3WInt.map (Int.castRingHom ℝ) := by
  ext i l
  simp only [leadMatrix_apply, g3WInt, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,
    g3Attach_apply]
  split_ifs <;> simp

private theorem g3_leadDegreeMatrix_eq :
    leadDegreeMatrix (g3Attach 7) =
      (Matrix.diagonal fun i : Fin 9 ↦ if i = 0 ∨ i = 7 then (1 : ℤ) else 0).map
        (Int.castRingHom ℝ) := by
  rw [leadDegreeMatrix_eq_diagonal (g3Attach_injective (by decide))]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.map_apply, Int.coe_castRingHom]
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [g3Attach_apply]
  · simp [hij]

private theorem g3_interiorMatrix_eq {k : ℝ} {kNum kDen : ℤ}
    (hkDen : (kDen : ℝ) ≠ 0) (hkSq : k ^ 2 = (kNum : ℝ) / kDen) :
    interiorMatrix g3Graph (g3Attach 7) 1 k =
      ((kDen : ℝ)⁻¹) • (g3InteriorInt kNum kDen).map (Int.castRingHom ℝ) := by
  rw [interiorMatrix_def, internalHelmholtz_def, internalLap_def, g3_lapMatrix_eq,
    g3_leadDegreeMatrix_eq, hkSq]
  ext i j
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, Matrix.diagonal_apply, Int.coe_castRingHom,
    g3InteriorInt, smul_eq_mul, one_pow, one_mul]
  push_cast; field_simp [hkDen]; ring

private theorem g3_isUnit_interior {k : ℝ} {kNum kDen D : ℤ}
    (hkDen : (kDen : ℝ) ≠ 0) (hkSq : k ^ 2 = (kNum : ℝ) / kDen) (hD : (D : ℝ) ≠ 0)
    (Finv : Matrix (Fin 9) (Fin 9) ℤ) (hinv : g3InteriorInt kNum kDen * Finv = D • 1) :
    IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 k) := by
  rw [g3_interiorMatrix_eq hkDen hkSq]
  have hmap : (g3InteriorInt kNum kDen).map (Int.castRingHom ℝ) * Finv.map (Int.castRingHom ℝ) =
      (D : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ) := by
    rw [← Matrix.map_mul, hinv]
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  have h1 :
      (((kDen : ℝ)⁻¹) • (g3InteriorInt kNum kDen).map (Int.castRingHom ℝ)) *
        (((kDen : ℝ) / (D : ℝ)) • Finv.map (Int.castRingHom ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmap, smul_smul]
    have hcoeff : (kDen : ℝ)⁻¹ * ((kDen : ℝ) / (D : ℝ)) * (D : ℝ) = 1 := by field_simp [hkDen, hD]
    rw [hcoeff, one_smul]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h1)

private noncomputable def g3VecC {n : Type*} (r : ℝ) (D : ℤ) (re im : n → ℤ) : n → ℂ :=
  fun i ↦
    (((re i : ℝ) / (D : ℝ) : ℝ) : ℂ) + (((im i : ℝ) / (D : ℝ) : ℝ) : ℂ) * (r : ℂ) * Complex.I

private theorem g3VecC_mulVec {m n : Type*} [Fintype n] (r : ℝ) (D : ℤ) (M : Matrix m n ℤ)
    (re im : n → ℤ) :
    M.map (Int.castRingHom ℂ) *ᵥ g3VecC r D re im = g3VecC r D (M *ᵥ re) (M *ᵥ im) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, g3VecC,
    Int.cast_sum, Int.cast_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem cexp_dispersion_of_k {k : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) :
    Complex.exp (Complex.I * dispersionAlpha k) =
        ((1 - k ^ 2 / 2 : ℝ) : ℂ) +
          ((k / 2 : ℝ) : ℂ) * (Real.sqrt (4 - k ^ 2) : ℂ) * Complex.I ∧
      Complex.exp (-Complex.I * dispersionAlpha k) =
        ((1 - k ^ 2 / 2 : ℝ) : ℂ) -
          ((k / 2 : ℝ) : ℂ) * (Real.sqrt (4 - k ^ 2) : ℂ) * Complex.I := by
  set α := dispersionAlpha k
  have hαπ : α / 2 ≤ Real.pi / 2 := by linarith [dispersionAlpha_le_pi hk2]
  have hsin_half : Real.sin (α / 2) = k / 2 := sin_dispersionAlpha_div_two (by linarith) hk2
  have hcos_nonneg : 0 ≤ Real.cos (α / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [dispersionAlpha_nonneg hk0], hαπ⟩
  have hcos_half : Real.cos (α / 2) = Real.sqrt (4 - k ^ 2) / 2 := by
    have hsq : Real.cos (α / 2) ^ 2 = (4 - k ^ 2) / 4 := by
      have h1 := Real.cos_sq_add_sin_sq (α / 2); rw [hsin_half] at h1; linarith
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_sq hcos_nonneg, hsq, Real.sqrt_div (by nlinarith), hsqrt4]
  have hcos : Real.cos α = 1 - k ^ 2 / 2 := by
    have hα : α = 2 * (α / 2) := by ring
    have hsin_sq : Real.sin (α / 2) ^ 2 = k ^ 2 / 4 := by rw [hsin_half]; ring
    conv_lhs => rw [hα, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (α / 2), hsin_sq]
  have hsin : Real.sin α = k / 2 * Real.sqrt (4 - k ^ 2) := by
    have hα : α = 2 * (α / 2) := by ring
    conv_lhs => rw [hα, Real.sin_two_mul]
    rw [hsin_half, hcos_half]
    ring
  refine ⟨?_, ?_⟩
  · rw [mul_comm Complex.I (α : ℂ), Complex.exp_ofReal_mul_I, hcos, hsin]; push_cast; ring
  · have hneg : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hcos, hsin]; push_cast; ring

private theorem g3_solve_int {k r : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2)
    {kNum kDen rNum rDen eRe eIm eDen D : ℤ}
    (hkDen : (kDen : ℝ) ≠ 0) (hkSq : k ^ 2 = (kNum : ℝ) / kDen)
    (hrDen : (rDen : ℝ) ≠ 0) (hrSq : r ^ 2 = (rNum : ℝ) / rDen)
    (heDen : (eDen : ℝ) ≠ 0)
    (heRe : 1 - k ^ 2 / 2 = (eRe : ℝ) / eDen) (heIm : k / 2 = (eIm : ℝ) / eDen)
    (hrEq : r = Real.sqrt (4 - k ^ 2)) (hD : (D : ℝ) ≠ 0)
    (φRe φIm : Fin 9 → ℤ) (bRe bIm aInt : Fin 2 → ℤ) (FInt : Fin 9 → ℤ)
    (hR1Re :
      g3InteriorInt kNum kDen *ᵥ φRe - kDen • (g3WInt *ᵥ (D • aInt + bRe)) = -(kDen * D) • FInt)
    (hR1Im : g3InteriorInt kNum kDen *ᵥ φIm - kDen • (g3WInt *ᵥ bIm) = 0)
    (hR2Re :
      (eDen * rDen) • (g3WIntᵀ *ᵥ φRe) - ((rDen * eRe) • bRe + (eIm * rNum) • bIm) =
        (D * rDen * eRe) • aInt)
    (hR2Im : eDen • (g3WIntᵀ *ᵥ φIm) - (eRe • bIm - eIm • bRe) = (D * eIm) • aInt) :
    scatteringBlockMatrix g3Graph (g3Attach 7) 1 k *ᵥ
        Sum.elim (g3VecC r D φRe φIm) (g3VecC r D bRe bIm) =
      forcedScatteringBlockRhs (g3Attach 7) k (fun l ↦ (aInt l : ℂ)) (fun i ↦ (FInt i : ℂ)) := by
  set φ := g3VecC r D φRe φIm
  set b := g3VecC r D bRe bIm
  set a : Fin 2 → ℂ := fun l ↦ (aInt l : ℂ)
  set F_k : Fin 9 → ℂ := fun i ↦ (FInt i : ℂ)
  have hkDenC : (kDen : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkDen
  have hrDenC : (rDen : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrDen
  have heDenC : (eDen : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heDen
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hInt : (internalHelmholtz g3Graph (g3Attach 7) 1 k).map Complex.ofReal =
      -((1 / (kDen : ℂ)) • (g3InteriorInt kNum kDen).map (Int.castRingHom ℂ)) := by
    have hF' : internalHelmholtz g3Graph (g3Attach 7) 1 k =
        -((kDen : ℝ)⁻¹ • (g3InteriorInt kNum kDen).map (Int.castRingHom ℝ)) := by
      rw [← neg_neg (internalHelmholtz g3Graph (g3Attach 7) 1 k), ← interiorMatrix_def,
        g3_interiorMatrix_eq hkDen hkSq]
    rw [hF']; ext i j; simp
  have hW : (leadMatrix (g3Attach 7)).map Complex.ofReal = g3WInt.map (Int.castRingHom ℂ) := by
    rw [g3_leadMatrix_eq]; ext i l; simp
  have hWT : (leadMatrix (g3Attach 7))ᵀ.map Complex.ofReal = g3WIntᵀ.map (Int.castRingHom ℂ) := by
    rw [Matrix.transpose_map, Matrix.transpose_map, hW]
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_k hk0 hk2
  rw [← hrEq, heRe, heIm] at hexpP hexpM
  rw [scatteringBlockMatrix_mulVec, forcedScatteringBlockRhs_def, sum_elim_eq_iff]
  refine ⟨?_, ?_⟩
  · have ha' : a = g3VecC r D (D • aInt) 0 := by
      ext l; simp only [a, g3VecC, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_mul,
        Int.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_div,
        Complex.ofReal_intCast]
      push_cast; field_simp [hDC]
    have hF' : F_k = g3VecC r D (D • FInt) 0 := by
      ext i; simp only [F_k, g3VecC, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_mul,
        Int.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_div,
        Complex.ofReal_intCast]
      push_cast; field_simp [hDC]
    rw [hInt, Matrix.neg_mulVec, Matrix.smul_mulVec, hW, ha', hF']
    dsimp only [φ, b]
    rw [g3VecC_mulVec, g3VecC_mulVec, g3VecC_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, g3VecC,
      Complex.ofReal_div, Complex.ofReal_intCast, Matrix.mulVec_zero, Pi.zero_apply,
      Int.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
    have hre := congrArg (Int.cast (R := ℂ)) (congrFun hR1Re i)
    have him := congrArg (Int.cast (R := ℂ)) (congrFun hR1Im i)
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, Int.cast_neg, Int.cast_zero] at hre him
    have hw : ((g3WInt *ᵥ (D • aInt + bRe)) i : ℂ) =
        ((g3WInt *ᵥ (D • aInt)) i : ℂ) + ((g3WInt *ᵥ bRe) i : ℂ) := by
      have hw' : (g3WInt *ᵥ (D • aInt + bRe)) i =
          (g3WInt *ᵥ (D • aInt)) i + (g3WInt *ᵥ bRe) i := by rw [Matrix.mulVec_add, Pi.add_apply]
      exact_mod_cast hw'
    rw [hw] at hre
    field_simp [hkDenC, hDC]
    push_cast
    linear_combination -hre - (r : ℂ) * Complex.I * him
  · rw [hWT, hexpP, hexpM]
    dsimp only [φ, b]; rw [g3VecC_mulVec]
    ext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g3VecC, a,
      Complex.ofReal_div, Complex.ofReal_intCast]
    have hre := congrArg (Int.cast (R := ℂ)) (congrFun hR2Re l)
    have him := congrArg (Int.cast (R := ℂ)) (congrFun hR2Im l)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_add, Int.cast_mul] at hre him
    have hrC : (rDen : ℂ) * (r : ℂ) ^ 2 = (rNum : ℂ) := by
      have h : (r : ℂ) ^ 2 = (rNum : ℂ) / (rDen : ℂ) := by exact_mod_cast hrSq
      rw [h]; field_simp [hrDenC]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [heDenC, hDC]
    apply mul_left_cancel₀ hrDenC
    linear_combination hre + (rDen : ℂ) * (r : ℂ) * Complex.I * him +
      (rDen : ℂ) * (eIm : ℂ) * (bIm l : ℂ) * (r : ℂ) ^ 2 * hI2 -
      (eIm : ℂ) * (bIm l : ℂ) * hrC

private theorem g3_defect_combine {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ)
    (a : L → ℂ) (F₁ : V → ℂ) (φ₀ φ₁ : V → ℂ) (b₀ b₁ : L → ℂ) (γ : ℂ)
    (h0 : scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ₀ b₀ =
      forcedScatteringBlockRhs attach k a 0)
    (h1 : scatteringBlockMatrix G attach v k *ᵥ Sum.elim φ₁ b₁ =
      forcedScatteringBlockRhs attach k 0 F₁) :
    scatteringBlockMatrix G attach v k *ᵥ Sum.elim (φ₀ + γ • φ₁) (b₀ + γ • b₁) =
      forcedScatteringBlockRhs attach k a (γ • F₁) := by
  have hElim : Sum.elim (φ₀ + γ • φ₁) (b₀ + γ • b₁) = Sum.elim φ₀ b₀ + γ • Sum.elim φ₁ b₁ := by
    ext x; cases x <;> simp
  have hRhs : forcedScatteringBlockRhs attach k a (γ • F₁) =
      forcedScatteringBlockRhs attach k a 0 + γ • forcedScatteringBlockRhs attach k 0 F₁ := by
    ext x; cases x with | inl i => simp [add_comm] | inr l => simp
  rw [hElim, Matrix.mulVec_add, Matrix.mulVec_smul, h0, h1, hRhs]

private def g3Poly (rNum rDen D₀ D₁ : ℤ) (b₀Re b₀Im b₁Re b₁Im : Fin 2 → ℤ) : ℚ × ℚ × ℚ :=
  let rSq : ℚ := (rNum : ℚ) / rDen
  let a0 : ℚ := (b₀Re 0 : ℚ) / D₀; let a1 : ℚ := (b₀Re 1 : ℚ) / D₀
  let c0 : ℚ := (b₀Im 0 : ℚ) / D₀; let c1 : ℚ := (b₀Im 1 : ℚ) / D₀
  let b0 : ℚ := (b₁Re 0 : ℚ) / D₁; let b1 : ℚ := (b₁Re 1 : ℚ) / D₁
  let e0 : ℚ := (b₁Im 0 : ℚ) / D₁; let e1 : ℚ := (b₁Im 1 : ℚ) / D₁
  (a0 ^ 2 + rSq * c0 ^ 2 + (a1 ^ 2 + rSq * c1 ^ 2),
   2 * (a0 * b0 + rSq * c0 * e0 + a1 * b1 + rSq * c1 * e1),
   b0 ^ 2 + rSq * e0 ^ 2 + (b1 ^ 2 + rSq * e1 ^ 2))

private theorem g3_combine_normSq (r : ℝ) (rNum rDen : ℤ) (hrSq : r ^ 2 = (rNum : ℝ) / rDen)
    (D₀ D₁ : ℤ) (b₀Re b₀Im b₁Re b₁Im : Fin 2 → ℤ) (γ : ℝ) :
    let b := g3VecC r D₀ b₀Re b₀Im + (γ : ℂ) • g3VecC r D₁ b₁Re b₁Im
    let p := g3Poly rNum rDen D₀ D₁ b₀Re b₀Im b₁Re b₁Im
    ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 = (p.1 : ℝ) + (p.2.1 : ℝ) * γ + (p.2.2 : ℝ) * γ ^ 2 := by
  dsimp only
  have hcomp : ∀ l : Fin 2,
      (g3VecC r D₀ b₀Re b₀Im + (γ : ℂ) • g3VecC r D₁ b₁Re b₁Im) l =
        (((b₀Re l : ℝ) / D₀ + γ * ((b₁Re l : ℝ) / D₁) : ℝ) : ℂ) +
          ((((b₀Im l : ℝ) / D₀ + γ * ((b₁Im l : ℝ) / D₁) : ℝ) * r : ℝ) : ℂ) * Complex.I := by
    intro l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g3VecC]; push_cast; ring
  have hnorm : ∀ x y : ℝ,
      ‖(x : ℂ) + ((y * r : ℝ) : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + r ^ 2 * y ^ 2 := by
    intro x y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; ring
  rw [hcomp 0, hcomp 1, hnorm, hnorm, hrSq]; simp only [g3Poly]; push_cast; ring

private theorem g3_quad_bounds_neg (p : ℚ × ℚ × ℚ) {lo hi : ℚ} {γ : ℝ}
    (h1 : p.2.1 ≤ 0) (h2 : 0 ≤ p.2.2)
    (hlo0 : (0 : ℚ) ≤ lo) (hlo : (lo : ℝ) ≤ γ) (hhi : γ ≤ (hi : ℝ)) :
    ((p.1 + p.2.1 * hi + p.2.2 * lo ^ 2 : ℚ) : ℝ) ≤
        (p.1 : ℝ) + (p.2.1 : ℝ) * γ + (p.2.2 : ℝ) * γ ^ 2 ∧
      (p.1 : ℝ) + (p.2.1 : ℝ) * γ + (p.2.2 : ℝ) * γ ^ 2 ≤
        ((p.1 + p.2.1 * lo + p.2.2 * hi ^ 2 : ℚ) : ℝ) := by
  have hp1 : (p.2.1 : ℝ) ≤ 0 := by exact_mod_cast h1
  have hp2 : (0 : ℝ) ≤ p.2.2 := by exact_mod_cast h2
  have hlo0R : (0 : ℝ) ≤ lo := by exact_mod_cast hlo0
  have hsq1 : (lo : ℝ) ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) hlo
  have hsq2 : γ ^ 2 ≤ (hi : ℝ) ^ 2 := sq_le_sq' (by linarith) hhi
  push_cast; refine ⟨?_, ?_⟩ <;> nlinarith

private theorem g3_quad_bounds_nonneg (p : ℚ × ℚ × ℚ) {lo hi : ℚ} {γ : ℝ}
    (h1 : 0 ≤ p.2.1) (h2 : 0 ≤ p.2.2)
    (hlo0 : (0 : ℚ) ≤ lo) (hlo : (lo : ℝ) ≤ γ) (hhi : γ ≤ (hi : ℝ)) :
    ((p.1 + p.2.1 * lo + p.2.2 * lo ^ 2 : ℚ) : ℝ) ≤
        (p.1 : ℝ) + (p.2.1 : ℝ) * γ + (p.2.2 : ℝ) * γ ^ 2 ∧
      (p.1 : ℝ) + (p.2.1 : ℝ) * γ + (p.2.2 : ℝ) * γ ^ 2 ≤
        ((p.1 + p.2.1 * hi + p.2.2 * hi ^ 2 : ℚ) : ℝ) := by
  have hp1 : (0 : ℝ) ≤ p.2.1 := by exact_mod_cast h1
  have hp2 : (0 : ℝ) ≤ p.2.2 := by exact_mod_cast h2
  have hlo0R : (0 : ℝ) ≤ lo := by exact_mod_cast hlo0
  have hsq1 : (lo : ℝ) ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith) hlo
  have hsq2 : γ ^ 2 ≤ (hi : ℝ) ^ 2 := sq_le_sq' (by linarith) hhi
  push_cast; refine ⟨?_, ?_⟩ <;> nlinarith

private def g3BoundVec : Fin 9 → ℤ := ![0, 1, -1, 1, 0, -1, -1, 0, 1]

/-- Bound state at `k = 1` on `g3`: `vb = ![0, 1, -1, 1, 0, -1, -1, 0, 1]` lies in the kernel of
both `internalHelmholtz g3Graph (g3Attach 7) 1 1` and `(leadMatrix (g3Attach 7))ᵀ`, making
`interiorMatrix` and `scatteringBlockMatrix` singular at `k = 1`. -/
theorem g3_kOne_boundState :
    let vb : Fin 9 → ℝ := ![0, 1, -1, 1, 0, -1, -1, 0, 1]
    internalHelmholtz g3Graph (g3Attach 7) 1 1 *ᵥ vb = 0 ∧
      (leadMatrix (g3Attach 7))ᵀ *ᵥ vb = 0 ∧
      ¬ IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 1) ∧
      scatteringBlockMatrix g3Graph (g3Attach 7) 1 1 *ᵥ Sum.elim (fun i ↦ (vb i : ℂ)) 0 = 0 ∧
      ¬ IsUnit (scatteringBlockMatrix g3Graph (g3Attach 7) 1 1) := by
  dsimp only
  have hInt : interiorMatrix g3Graph (g3Attach 7) 1 1 =
      (g3InteriorInt 1 1).map (Int.castRingHom ℝ) := by
    rw [g3_interiorMatrix_eq (kNum := 1) (kDen := 1) (by norm_num) (by norm_num)]; simp
  have hkerInt : g3InteriorInt 1 1 *ᵥ g3BoundVec = 0 := by rw [funext_iff]; decide
  have hWTInt : g3WIntᵀ *ᵥ g3BoundVec = 0 := by rw [funext_iff]; decide
  have hFvb : interiorMatrix g3Graph (g3Attach 7) 1 1 *ᵥ (fun i ↦ (g3BoundVec i : ℝ)) = 0 := by
    rw [hInt]; ext i
    simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast (R := ℝ)) (congrFun hkerInt i)
  have hHvb : internalHelmholtz g3Graph (g3Attach 7) 1 1 *ᵥ (fun i ↦ (g3BoundVec i : ℝ)) = 0 := by
    rw [← neg_neg (internalHelmholtz g3Graph (g3Attach 7) 1 1), ← interiorMatrix_def,
      Matrix.neg_mulVec, hFvb, neg_zero]
  have hWTvb : (leadMatrix (g3Attach 7))ᵀ *ᵥ (fun i ↦ (g3BoundVec i : ℝ)) = 0 := by
    rw [g3_leadMatrix_eq, ← Matrix.transpose_map]; ext l
    simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast (R := ℝ)) (congrFun hWTInt l)
  have hvbEq : (![0, 1, -1, 1, 0, -1, -1, 0, 1] : Fin 9 → ℝ) = fun i ↦ (g3BoundVec i : ℝ) := by
    ext i; fin_cases i <;> simp [g3BoundVec]
  have hvbNe : (fun i ↦ ((![0, 1, -1, 1, 0, -1, -1, 0, 1] : Fin 9 → ℝ) i : ℂ)) ≠ 0 := by
    intro h; have h1 := congrFun h 1; norm_num at h1
  have hNotUnitF : ¬ IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 1) := by
    intro hU
    have h0 := (Matrix.mulVec_injective_iff_isUnit.mpr hU) (hFvb.trans (Matrix.mulVec_zero _).symm)
    have h1 := congrFun h0 1; simp [g3BoundVec] at h1
  have hBlk :
      scatteringBlockMatrix g3Graph (g3Attach 7) 1 1 *ᵥ
        Sum.elim (fun i ↦ ((![0, 1, -1, 1, 0, -1, -1, 0, 1] : Fin 9 → ℝ) i : ℂ)) 0 = 0 := by
    rw [scatteringBlockMatrix_mulVec]
    have hH_C : (internalHelmholtz g3Graph (g3Attach 7) 1 1).map Complex.ofReal *ᵥ
        (fun i ↦ ((![0, 1, -1, 1, 0, -1, -1, 0, 1] : Fin 9 → ℝ) i : ℂ)) = 0 := by
      rw [hvbEq]; ext i
      simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hHvb i)
    have hWT_C : (leadMatrix (g3Attach 7))ᵀ.map Complex.ofReal *ᵥ
        (fun i ↦ ((![0, 1, -1, 1, 0, -1, -1, 0, 1] : Fin 9 → ℝ) i : ℂ)) = 0 := by
      ext l
      rw [leadMatrix_transpose_mulVec]
      fin_cases l <;> simp
    rw [hH_C, hWT_C, Matrix.mulVec_zero, smul_zero, add_zero, sub_zero]
    ext x; cases x <;> rfl
  have hNotUnitBlk : ¬ IsUnit (scatteringBlockMatrix g3Graph (g3Attach 7) 1 1) := by
    intro hU
    have h0 := (Matrix.mulVec_injective_iff_isUnit.mpr hU) (hBlk.trans (Matrix.mulVec_zero _).symm)
    exact hvbNe (funext fun i ↦ congrFun h0 (Sum.inl i))
  rw [hvbEq]
  exact ⟨hHvb, hWTvb, hNotUnitF, by simpa [hvbEq] using hBlk, hNotUnitBlk⟩

/-- Fredholm incompatibility at `k = 1`: because the bound state `vb` is supported on `{1, 2, 3,
5, 6, 8}` and vanishes at both leads `{0, 7}`, any nonzero point defect at `i_d ∈ {1, 3, 8}`
renders the `k = 1` forced scattering block system unsolvable. -/
theorem g3_kOne_defect_incompatible {d w_d : ℝ} (hd : d ≠ 0) {i_d : Fin 9}
    (hi : i_d = 1 ∨ i_d = 3 ∨ i_d = 8) (a : Fin 2 → ℂ) (φ : Fin 9 → ℂ) (b : Fin 2 → ℂ) :
    scatteringBlockMatrix g3Graph (g3Attach 7) 1 1 *ᵥ Sum.elim φ b ≠
      forcedScatteringBlockRhs (g3Attach 7) 1 a (defectSource d w_d 1 i_d 1) := by
  intro hSys
  obtain ⟨hHvb, hWTvb, _, _, _⟩ := g3_kOne_boundState
  let vb : Fin 9 → ℝ := ![0, 1, -1, 1, 0, -1, -1, 0, 1]
  let vbC : Fin 9 → ℂ := fun i ↦ (vb i : ℂ)
  rw [scatteringBlockMatrix_mulVec, forcedScatteringBlockRhs_def, sum_elim_eq_iff] at hSys
  have h1 := hSys.1
  have hH_C : ((internalHelmholtz g3Graph (g3Attach 7) 1 1).map Complex.ofReal)ᵀ *ᵥ vbC = 0 := by
    rw [← Matrix.transpose_map, (isSymm_internalHelmholtz g3Graph (g3Attach 7) 1 1).eq]
    ext i; simpa [vbC, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hHvb i)
  have hWT_C : ((leadMatrix (g3Attach 7)).map Complex.ofReal)ᵀ *ᵥ vbC = 0 := by
    rw [← Matrix.transpose_map]
    ext l
    rw [leadMatrix_transpose_mulVec]
    fin_cases l <;> simp [vbC, vb]
  have hdot : vbC ⬝ᵥ defectSource d w_d 1 i_d 1 = 0 := by
    have hFk : defectSource d w_d 1 i_d 1 =
        (internalHelmholtz g3Graph (g3Attach 7) 1 1).map Complex.ofReal *ᵥ φ +
          (leadMatrix (g3Attach 7)).map Complex.ofReal *ᵥ (a + b) := by
      rw [Matrix.mulVec_add]
      calc defectSource d w_d 1 i_d 1
          = ((internalHelmholtz g3Graph (g3Attach 7) 1 1).map Complex.ofReal *ᵥ φ +
              (leadMatrix (g3Attach 7)).map Complex.ofReal *ᵥ b) +
              (leadMatrix (g3Attach 7)).map Complex.ofReal *ᵥ a := by rw [h1]; abel
        _ = _ := by abel
    rw [hFk, dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hH_C, hWT_C, zero_dotProduct,
      zero_dotProduct, add_zero]
  rw [defectSource_at_center, dotProduct_single] at hdot
  have hvb1 : vbC i_d = 1 := by rcases hi with rfl | rfl | rfl <;> simp [vbC, vb]
  rw [hvb1, one_mul, Complex.ofReal_eq_zero] at hdot
  exact hd hdot

private def g3FinvHalf : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-4106025, -6971580, -6971580, -8094240, -7082460, -8094240, -8205120, -6264720, -8205120;
     -6971580, -6109009, -10468496, -9347212, -9565920, -11348288, -11173376, -8205120,
       -10029904;
     -6971580, -10468496, -6109009, -11348288, -9565920, -9347212, -10029904, -8205120,
       -11173376;
     -8094240, -9347212, -11348288, -8263381, -9657900, -11765264, -11348288, -8094240,
       -9347212;
     -7082460, -9565920, -9565920, -9657900, -7427385, -9657900, -9565920, -7082460, -9565920;
     -8094240, -11348288, -9347212, -11765264, -9657900, -8263381, -9347212, -8094240,
       -11348288;
     -8205120, -11173376, -10029904, -11348288, -9565920, -9347212, -6109009, -6971580,
       -10468496;
     -6264720, -8205120, -8205120, -8094240, -7082460, -8094240, -6971580, -4106025, -6971580;
     -8205120, -10029904, -11173376, -9347212, -9565920, -11348288, -10468496, -6971580,
       -6109009]

private def g3FinvThreeHalves : Matrix (Fin 9) (Fin 9) ℤ :=
  !![4655, -5180, -5180, -3360, 420, -3360, 2240, 2800, 2240;
     -5180, -21369, 17904, -7564, -5600, 704, -11776, 2240, 21296;
     -5180, 17904, -21369, 704, -5600, -7564, 21296, 2240, -11776;
     -3360, -7564, 704, 5251, 980, 3184, 704, -3360, -7564;
     420, -5600, -5600, 980, 11935, 980, -5600, 420, -5600;
     -3360, 704, -7564, 3184, 980, 5251, -7564, -3360, 704;
     2240, -11776, 21296, 704, -5600, -7564, -21369, -5180, 17904;
     2800, 2240, 2240, -3360, 420, -3360, -5180, 4655, -5180;
     2240, 21296, -11776, -7564, -5600, 704, 17904, -5180, -21369]

private def g3FinvElevenTenths : Matrix (Fin 9) (Fin 9) ℤ :=
  !![3180656642033997, 3696836694144300, 3696836694144300, -260155653660000, -102761483195700,
       -260155653660000, -4059753831000000, -2947049872830000, -4059753831000000;
     3696836694144300, 4615327988152597, 6031671219170000, -1633847709685700, -332824830660000,
       1068183569000000, -3786797800000000, -4059753831000000, -7207090557830000;
     3696836694144300, 6031671219170000, 4615327988152597, 1068183569000000, -332824830660000,
       -1633847709685700, -7207090557830000, -4059753831000000, -3786797800000000;
     -260155653660000, -1633847709685700, 1068183569000000, -1030584036991703,
       -160170133025700, 1104020673170000, 1068183569000000, -260155653660000,
       -1633847709685700;
     -102761483195700, -332824830660000, -332824830660000, -160170133025700, 378945123203997,
       -160170133025700, -332824830660000, -102761483195700, -332824830660000;
     -260155653660000, 1068183569000000, -1633847709685700, 1104020673170000, -160170133025700,
       -1030584036991703, -1633847709685700, -260155653660000, 1068183569000000;
     -4059753831000000, -3786797800000000, -7207090557830000, 1068183569000000,
       -332824830660000, -1633847709685700, 4615327988152597, 3696836694144300,
       6031671219170000;
     -2947049872830000, -4059753831000000, -4059753831000000, -260155653660000,
       -102761483195700, -260155653660000, 3696836694144300, 3180656642033997, 3696836694144300;
     -4059753831000000, -7207090557830000, -3786797800000000, -1633847709685700,
       -332824830660000, 1068183569000000, 6031671219170000, 3696836694144300, 4615327988152597]

private theorem g3_con2k_case {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    {kNum kDen rNum rDen eRe eIm eDen D_F D₀ D₁ : ℤ}
    (hkDen : (kDen : ℝ) ≠ 0) (hkSq : k ^ 2 = (kNum : ℝ) / kDen)
    (hrDen : (rDen : ℝ) ≠ 0) (hrSq : (4 - k ^ 2) = (rNum : ℝ) / rDen)
    (heDen : (eDen : ℝ) ≠ 0)
    (heRe : 1 - k ^ 2 / 2 = (eRe : ℝ) / eDen) (heIm : k / 2 = (eIm : ℝ) / eDen)
    (hDF : (D_F : ℝ) ≠ 0) (hD₀ : (D₀ : ℝ) ≠ 0) (hD₁ : (D₁ : ℝ) ≠ 0)
    (Finv : Matrix (Fin 9) (Fin 9) ℤ) (hFinv : g3InteriorInt kNum kDen * Finv = D_F • 1)
    (p0Re p0Im p1Re p1Im : Fin 9 → ℤ) (b0Re b0Im b1Re b1Im : Fin 2 → ℤ)
    (hH1Re : g3InteriorInt kNum kDen *ᵥ p0Re - kDen • (g3WInt *ᵥ (D₀ • ![0, 1] + b0Re)) =
      -(kDen * D₀) • 0)
    (hH1Im : g3InteriorInt kNum kDen *ᵥ p0Im - kDen • (g3WInt *ᵥ b0Im) = 0)
    (hH2Re : (eDen * rDen) • (g3WIntᵀ *ᵥ p0Re) -
      ((rDen * eRe) • b0Re + (eIm * rNum) • b0Im) = (D₀ * rDen * eRe) • ![0, 1])
    (hH2Im : eDen • (g3WIntᵀ *ᵥ p0Im) - (eRe • b0Im - eIm • b0Re) = (D₀ * eIm) • ![0, 1])
    (hU1Re : g3InteriorInt kNum kDen *ᵥ p1Re - kDen • (g3WInt *ᵥ (D₁ • 0 + b1Re)) =
      -(kDen * D₁) • Pi.single 1 1)
    (hU1Im : g3InteriorInt kNum kDen *ᵥ p1Im - kDen • (g3WInt *ᵥ b1Im) = 0)
    (hU2Re : (eDen * rDen) • (g3WIntᵀ *ᵥ p1Re) -
      ((rDen * eRe) • b1Re + (eIm * rNum) • b1Im) = (D₁ * rDen * eRe) • 0)
    (hU2Im : eDen • (g3WIntᵀ *ᵥ p1Im) - (eRe • b1Im - eIm • b1Re) = (D₁ * eIm) • 0)
    {val : ℚ}
    (hval : let p := g3Poly rNum rDen D₀ D₁ b0Re b0Im b1Re b1Im
      p.1 + p.2.1 * (3 / 10 : ℚ) + p.2.2 * (3 / 10 : ℚ) ^ 2 = val) :
    IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 k) ∧
      ∃ φ₀ b₀,
        (∀ φ b,
          scatteringBlockMatrix g3Graph (g3Attach 7) 1 k *ᵥ Sum.elim φ b =
            forcedScatteringBlockRhs (g3Attach 7) k ![0, 1] (defectSource (3 / 10) 100 k 1 k) ↔
              φ = φ₀ ∧ b = b₀) ∧
        ‖b₀ 0‖ ^ 2 + ‖b₀ 1‖ ^ 2 = (val : ℝ) := by
  have hF : IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 k) :=
    g3_isUnit_interior hkDen hkSq hDF Finv hFinv
  let r := Real.sqrt (4 - k ^ 2)
  have hrSq' : r ^ 2 = (rNum : ℝ) / rDen := by
    rw [Real.sq_sqrt (by nlinarith [hk0, hk2]), hrSq]
  have hhom := g3_solve_int hk0.le hk2.le hkDen hkSq hrDen hrSq' heDen heRe heIm rfl hD₀
    p0Re p0Im b0Re b0Im ![0, 1] 0 hH1Re hH1Im hH2Re hH2Im
  have hunit := g3_solve_int hk0.le hk2.le hkDen hkSq hrDen hrSq' heDen heRe heIm rfl hD₁
    p1Re p1Im b1Re b1Im 0 (Pi.single 1 1) hU1Re hU1Im hU2Re hU2Im
  have haEq : (fun l : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) l : ℂ)) = ![0, 1] := by
    ext l; fin_cases l <;> simp
  have h0Eq : (fun i : Fin 9 ↦ ((0 : Fin 9 → ℤ) i : ℂ)) = 0 := by ext i; simp
  have hFEq : (fun i : Fin 9 ↦ ((Pi.single 1 (1 : ℤ) : Fin 9 → ℤ) i : ℂ)) = Pi.single 1 1 := by
    ext i; by_cases hi : i = 1 <;> simp [hi]
  have hzEq : (fun l : Fin 2 ↦ ((0 : Fin 2 → ℤ) l : ℂ)) = 0 := by ext l; simp
  rw [haEq, h0Eq] at hhom
  rw [hzEq, hFEq] at hunit
  let φ₀ := g3VecC r D₀ p0Re p0Im + ((3 / 10 : ℝ) : ℂ) • g3VecC r D₁ p1Re p1Im
  let b₀ := g3VecC r D₀ b0Re b0Im + ((3 / 10 : ℝ) : ℂ) • g3VecC r D₁ b1Re b1Im
  have hcomb : scatteringBlockMatrix g3Graph (g3Attach 7) 1 k *ᵥ Sum.elim φ₀ b₀ =
      forcedScatteringBlockRhs (g3Attach 7) k ![0, 1] (defectSource (3 / 10) 100 k 1 k) := by
    have hsrc : ((3 / 10 : ℝ) : ℂ) • (Pi.single 1 (1 : ℂ) : Fin 9 → ℂ) =
        defectSource (3 / 10) 100 k 1 k := by
      rw [defectSource_at_center]; ext i; by_cases hi : i = 1 <;> simp [hi]
    rw [← hsrc]
    exact g3_defect_combine g3Graph (g3Attach 7) 1 k ![0, 1] (Pi.single 1 1)
      (g3VecC r D₀ p0Re p0Im) (g3VecC r D₁ p1Re p1Im)
      (g3VecC r D₀ b0Re b0Im) (g3VecC r D₁ b1Re b1Im) ((3 / 10 : ℝ) : ℂ) hhom hunit
  have huniq : ∀ φ b,
      scatteringBlockMatrix g3Graph (g3Attach 7) 1 k *ᵥ Sum.elim φ b =
        forcedScatteringBlockRhs (g3Attach 7) k ![0, 1] (defectSource (3 / 10) 100 k 1 k) ↔
          φ = φ₀ ∧ b = b₀ := by
    intro φ b
    have h0 := (forcedScattering_superposition hF hk0 hk2 ![0, 1] b₀ φ₀
      (defectSource (3 / 10) 100 k 1 k)).mp hcomb
    rw [forcedScattering_superposition hF hk0 hk2]
    constructor
    · rintro ⟨hb, hφ⟩
      have hb' : b = b₀ := hb.trans h0.1.symm
      exact ⟨by rw [hφ, hb', ← h0.2], hb'⟩
    · rintro ⟨rfl, rfl⟩; exact h0
  refine ⟨hF, φ₀, b₀, huniq, ?_⟩
  have hq := g3_combine_normSq r rNum rDen hrSq' D₀ D₁ b0Re b0Im b1Re b1Im (3 / 10)
  dsimp only at hq hval
  rw [hq]
  have hvalR := congrArg (Rat.cast (K := ℝ)) hval
  push_cast at hvalR ⊢
  exact hvalR

/-- Exact `con2k` frequency-variation solution on `g3` at `k = k_d = 1 / 2` with defect at
vertex `1` (paper vertex `2`): `F(1/2)` is invertible, a unique solution `(φ, b)` exists, and
`‖b 0‖^2 + ‖b 1‖^2 = 13184497 / 15945100 < 1` (negative deviation from `1`). -/
theorem g3_con2k_half :
    let k : ℝ := 1 / 2
    let a : Fin 2 → ℂ := ![0, 1]
    let src := defectSource (3 / 10) 100 (1 / 2) 1 k
    IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 k) ∧
      ∃ φ₀ b₀,
        (∀ φ b,
          scatteringBlockMatrix g3Graph (g3Attach 7) 1 k *ᵥ Sum.elim φ b =
            forcedScatteringBlockRhs (g3Attach 7) k a src ↔ φ = φ₀ ∧ b = b₀) ∧
        ‖b₀ 0‖ ^ 2 + ‖b₀ 1‖ ^ 2 = 13184497 / 15945100 ∧
        ‖b₀ 0‖ ^ 2 + ‖b₀ 1‖ ^ 2 < 1 := by
  dsimp only
  obtain ⟨hF, φ₀, b₀, huniq, hnorm⟩ := g3_con2k_case (k := 1 / 2) (by norm_num) (by norm_num)
    (kNum := 1) (kDen := 4) (rNum := 15) (rDen := 4) (eRe := 7) (eIm := 2) (eDen := 8)
    (D_F := 22512105) (D₀ := 40819456) (D₁ := 2209990860)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    g3FinvHalf (by rw [← Matrix.ext_iff]; decide)
    ![5397524, 1020720, 1020720, -3611264, -3159856, -3611264, -7791840, -10024456, -7791840]
    ![2664344, 7504544, 7504544, 10468608, 9160032, 10468608, 12124096, 10748560, 12124096]
    ![683395020, -521682688, 1190183248, 613651136, 1081629360, 1399425664, 1576607968,
      1359638280, 1127593952]
    ![-228939480, -291503520, -291503520, -281191680, -246042720, -281191680, -235730880,
      -131337360, -235730880]
    ![-18848174, -19460325] ![6898876, -14177830] ![1312812270, 812601405] ![224989380, -29473290]
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (val := 13184497 / 15945100) (by norm_num [g3Poly])
  exact ⟨hF, φ₀, b₀, huniq, by simpa using hnorm, by rw [hnorm]; norm_num⟩

/-- Exact `con2k` frequency-variation solution on `g3` at `k = k_d = 3 / 2` with defect at
vertex `1` (paper vertex `2`): `F(3/2)` is invertible, a unique solution `(φ, b)` exists, and
`‖b 0‖^2 + ‖b 1‖^2 = 453447 / 429460 > 1` (positive deviation from `1`). -/
theorem g3_con2k_threeHalves :
    let k : ℝ := 3 / 2
    let a : Fin 2 → ℂ := ![0, 1]
    let src := defectSource (3 / 10) 100 (3 / 2) 1 k
    IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 k) ∧
      ∃ φ₀ b₀,
        (∀ φ b,
          scatteringBlockMatrix g3Graph (g3Attach 7) 1 k *ᵥ Sum.elim φ b =
            forcedScatteringBlockRhs (g3Attach 7) k a src ↔ φ = φ₀ ∧ b = b₀) ∧
        ‖b₀ 0‖ ^ 2 + ‖b₀ 1‖ ^ 2 = 453447 / 429460 ∧
        1 < ‖b₀ 0‖ ^ 2 + ‖b₀ 1‖ ^ 2 := by
  dsimp only
  obtain ⟨hF, φ₀, b₀, huniq, hnorm⟩ := g3_con2k_case (k := 3 / 2) (by norm_num) (by norm_num)
    (kNum := 9) (kDen := 4) (rNum := 7) (rDen := 4) (eRe := -1) (eIm := 6) (eDen := 8)
    (D_F := 72345) (D₀ := 60467968) (D₁ := 99205260)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    g3FinvThreeHalves (by rw [← Matrix.ext_iff]; decide)
    ![25165972, -31168592, -31168592, -17373824, 2171728, -17373824, 15966496, 13382200, 15966496]
    ![8910216, -7197216, -7197216, -7110912, 888864, -7110912, 975168, 6867120, 975168]
    ![26551980, 119598208, -95818928, 42753728, 30558640, -2597248, 63312352, -13230840,
      -118091552]
    ![3468920, -6815200, -6815200, -1765120, 220640, -1765120, 5270720, 447440, 5270720]
    ![-10685870, 43737939] ![9178260, 29098446] ![1066590, -7871955] ![-9979060, 19480370]
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (val := 453447 / 429460) (by norm_num [g3Poly])
  exact ⟨hF, φ₀, b₀, huniq, by simpa using hnorm, by rw [hnorm]; norm_num⟩

/-- Sign reversal of the deviation `‖b 0‖^2 + ‖b 1‖^2 - 1` between `k_d = 1 / 2` (negative
deviation) and `k_d = 3 / 2` (positive deviation) for a defect at vertex `1` (paper `2`). -/
theorem g3_con2k_sign_reversal :
    ∃ φ₁ b₁ φ₂ b₂,
      scatteringBlockMatrix g3Graph (g3Attach 7) 1 (1 / 2) *ᵥ Sum.elim φ₁ b₁ =
        forcedScatteringBlockRhs (g3Attach 7) (1 / 2) ![0, 1]
          (defectSource (3 / 10) 100 (1 / 2) 1 (1 / 2)) ∧
      scatteringBlockMatrix g3Graph (g3Attach 7) 1 (3 / 2) *ᵥ Sum.elim φ₂ b₂ =
        forcedScatteringBlockRhs (g3Attach 7) (3 / 2) ![0, 1]
          (defectSource (3 / 10) 100 (3 / 2) 1 (3 / 2)) ∧
      ‖b₁ 0‖ ^ 2 + ‖b₁ 1‖ ^ 2 < 1 ∧
      1 < ‖b₂ 0‖ ^ 2 + ‖b₂ 1‖ ^ 2 := by
  obtain ⟨_, φ₁, b₁, h1, _, hlt⟩ := g3_con2k_half
  obtain ⟨_, φ₂, b₂, h2, _, hgt⟩ := g3_con2k_threeHalves
  exact ⟨φ₁, b₁, φ₂, b₂, (h1 φ₁ b₁).mpr ⟨rfl, rfl⟩, (h2 φ₂ b₂).mpr ⟨rfl, rfl⟩, hlt, hgt⟩

private theorem g3_conk1_pt
    (hF : IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 (11 / 10)))
    (p0Re p0Im : Fin 9 → ℤ) (b0Re b0Im : Fin 2 → ℤ)
    (hhom : scatteringBlockMatrix g3Graph (g3Attach 7) 1 (11 / 10) *ᵥ
        Sum.elim (g3VecC (Real.sqrt (4 - (11 / 10 : ℝ) ^ 2)) 21382770870316000000 p0Re p0Im)
          (g3VecC (Real.sqrt (4 - (11 / 10 : ℝ) ^ 2)) 21382770870316000000 b0Re b0Im) =
      forcedScatteringBlockRhs (g3Attach 7) (11 / 10) ![0, 1] 0)
    (i_d : Fin 9) (D₁ : ℤ) (hD₁ : (D₁ : ℝ) ≠ 0)
    (pRe pIm : Fin 9 → ℤ) (uRe uIm : Fin 2 → ℤ)
    (hr1r : g3InteriorInt 121 100 *ᵥ pRe - (100 : ℤ) • (g3WInt *ᵥ (D₁ • 0 + uRe)) =
      -((100 : ℤ) * D₁) • Pi.single i_d 1)
    (hr1i : g3InteriorInt 121 100 *ᵥ pIm - (100 : ℤ) • (g3WInt *ᵥ uIm) = 0)
    (hr2r : ((200 : ℤ) * 100) • (g3WIntᵀ *ᵥ pRe) -
      (((100 : ℤ) * 79) • uRe + (110 * 279) • uIm) = (D₁ * 100 * 79) • 0)
    (hr2i : (200 : ℤ) • (g3WIntᵀ *ᵥ pIm) - ((79 : ℤ) • uIm - 110 • uRe) = (D₁ * 110) • 0) :
    let r : ℝ := Real.sqrt (4 - (11 / 10 : ℝ) ^ 2)
    let γ : ℝ := (3 / 10 : ℝ) * Real.exp (-1)
    let φc := g3VecC r 21382770870316000000 p0Re p0Im + (γ : ℂ) • g3VecC r D₁ pRe pIm
    let bc := g3VecC r 21382770870316000000 b0Re b0Im + (γ : ℂ) • g3VecC r D₁ uRe uIm
    (∀ φ b,
      scatteringBlockMatrix g3Graph (g3Attach 7) 1 (11 / 10) *ᵥ Sum.elim φ b =
        forcedScatteringBlockRhs (g3Attach 7) (11 / 10) ![0, 1]
          (defectSource (3 / 10) 100 1 i_d (11 / 10)) ↔ φ = φc ∧ b = bc) ∧
      ‖bc 0‖ ^ 2 + ‖bc 1‖ ^ 2 =
        let p := g3Poly 279 100 21382770870316000000 D₁ b0Re b0Im uRe uIm
        (p.1 : ℝ) + (p.2.1 : ℝ) * γ + (p.2.2 : ℝ) * γ ^ 2 := by
  let r : ℝ := Real.sqrt (4 - (11 / 10 : ℝ) ^ 2)
  have hrSq : r ^ 2 = ((279 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hunit := g3_solve_int (k := 11 / 10) (r := r) (by norm_num) (by norm_num)
    (kNum := 121) (kDen := 100) (rNum := 279) (rDen := 100) (eRe := 79) (eIm := 110)
    (eDen := 200) (D := D₁) (by norm_num) (by norm_num) (by norm_num) hrSq (by norm_num)
    (by norm_num) (by norm_num) rfl hD₁ pRe pIm uRe uIm 0 (Pi.single i_d 1)
    hr1r hr1i hr2r hr2i
  have hzEq : (fun l : Fin 2 ↦ ((0 : Fin 2 → ℤ) l : ℂ)) = 0 := by ext l; simp
  have hFEq : (fun i : Fin 9 ↦ ((Pi.single i_d (1 : ℤ) : Fin 9 → ℤ) i : ℂ)) =
      Pi.single i_d 1 := by ext i; by_cases hi : i = i_d <;> simp [hi]
  rw [hzEq, hFEq] at hunit
  let γ : ℝ := (3 / 10 : ℝ) * Real.exp (-1)
  have hsrc : (γ : ℂ) • (Pi.single i_d (1 : ℂ) : Fin 9 → ℂ) =
      defectSource (3 / 10) 100 1 i_d (11 / 10) := by
    have hexp : -100 * ((11 / 10 : ℝ) - 1) ^ 2 = -1 := by norm_num
    ext i; by_cases hi : i = i_d <;> simp [defectSource_apply, hi, γ, hexp]
  let φc := g3VecC r 21382770870316000000 p0Re p0Im + (γ : ℂ) • g3VecC r D₁ pRe pIm
  let bc := g3VecC r 21382770870316000000 b0Re b0Im + (γ : ℂ) • g3VecC r D₁ uRe uIm
  have hcomb : scatteringBlockMatrix g3Graph (g3Attach 7) 1 (11 / 10) *ᵥ Sum.elim φc bc =
      forcedScatteringBlockRhs (g3Attach 7) (11 / 10) ![0, 1]
        (defectSource (3 / 10) 100 1 i_d (11 / 10)) := by
    rw [← hsrc]
    exact g3_defect_combine g3Graph (g3Attach 7) 1 (11 / 10) ![0, 1] (Pi.single i_d 1)
      (g3VecC r 21382770870316000000 p0Re p0Im) (g3VecC r D₁ pRe pIm)
      (g3VecC r 21382770870316000000 b0Re b0Im) (g3VecC r D₁ uRe uIm) (γ : ℂ) hhom hunit
  refine ⟨fun φ b ↦ ?_, g3_combine_normSq r 279 100 hrSq 21382770870316000000 D₁
    b0Re b0Im uRe uIm γ⟩
  have h0 := (forcedScattering_superposition hF (by norm_num) (by norm_num) ![0, 1] bc φc
    (defectSource (3 / 10) 100 1 i_d (11 / 10))).mp hcomb
  rw [forcedScattering_superposition hF (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨hb, hφ⟩; have hb' : b = bc := hb.trans h0.1.symm; exact ⟨by rw [hφ, hb', ← h0.2], hb'⟩
  · rintro ⟨rfl, rfl⟩; exact h0

private def g3Conk1P0Re : Fin 9 → ℤ :=
  ![8346606137113786100, 2271194743108590000, 2271194743108590000, -6552362290058000000,
    -2588183104572910000, -6552362290058000000, -11411740137739500000, -2462912418756205000,
    -11411740137739500000]

private def g3Conk1P0Im : Fin 9 → ℤ :=
  ![11767437454419449000, 16232923624303100000, 16232923624303100000, 1056572208780000000,
    417346022468100000, 1056572208780000000, -14759005393055000000, -12716186469293450000,
    -14759005393055000000]

private def g3Conk1B0Re : Fin 2 → ℤ := ![18540137731722098050, -49946129412806781]
private def g3Conk1B0Im : Fin 2 → ℤ := ![-6377495485686825500, -52042773244037290]
private def g3Conk1U1Re : Fin 2 → ℤ := ![-12228148711470346335450, 13449321198386717332689]
private def g3Conk1U1Im : Fin 2 → ℤ := ![3388841763043259659500, -674456262108269994990]
private def g3Conk1U3Re : Fin 2 → ℤ := ![10291019750550, 10291019750550]
private def g3Conk1U3Im : Fin 2 → ℤ := ![22874569399500, 22874569399500]
private def g3Conk1U4Re : Fin 2 → ℤ := ![774276724089, 774276724089]
private def g3Conk1U4Im : Fin 2 → ℤ := ![1721039031010, 1721039031010]
private def g3Conk1U7Re : Fin 2 → ℤ := ![3283115049783026271, -3547816024932872550]
private def g3Conk1U7Im : Fin 2 → ℤ := ![-834660613711378610, 246291241875620500]
private def g3Conk1U8Re : Fin 2 → ℤ := ![13449321198386717332689, -12228148711470346335450]
private def g3Conk1U8Im : Fin 2 → ℤ := ![-674456262108269994990, 3388841763043259659500]

/-- Exact `conk1` position-variation separation on `g3` near `k_d = 1` (evaluated at `k = 11/10`
where `F(11/10)` is invertible): defects at `i_d ∈ {1, 3, 4, 7, 8}` (paper `{2, 4, 5, 8, 9}`)
yield unique solutions whose total outgoing intensities `‖b 0‖^2 + ‖b 1‖^2` are `< 1` for
`1, 3, 4`, `> 1` for `7, 8`, and strictly ordered (`E₁ < E₃ < E₄ < 1 < E₇ < E₈`). -/
theorem g3_conk1_position_variation :
    let k : ℝ := 11 / 10
    let a : Fin 2 → ℂ := ![0, 1]
    let src := fun i_d : Fin 9 ↦ defectSource (3 / 10) 100 1 i_d k
    let sol (i_d : Fin 9) (φ : Fin 9 → ℂ) (b : Fin 2 → ℂ) : Prop :=
      scatteringBlockMatrix g3Graph (g3Attach 7) 1 k *ᵥ Sum.elim φ b =
        forcedScatteringBlockRhs (g3Attach 7) k a (src i_d)
    let E (b : Fin 2 → ℂ) : ℝ := ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2
    IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 k) ∧
      ∃ φ₁ b₁ φ₃ b₃ φ₄ b₄ φ₇ b₇ φ₈ b₈,
        (∀ φ b, sol 1 φ b ↔ φ = φ₁ ∧ b = b₁) ∧
        (∀ φ b, sol 3 φ b ↔ φ = φ₃ ∧ b = b₃) ∧
        (∀ φ b, sol 4 φ b ↔ φ = φ₄ ∧ b = b₄) ∧
        (∀ φ b, sol 7 φ b ↔ φ = φ₇ ∧ b = b₇) ∧
        (∀ φ b, sol 8 φ b ↔ φ = φ₈ ∧ b = b₈) ∧
        E b₁ < E b₃ ∧ E b₃ < E b₄ ∧ E b₄ < 1 ∧ 1 < E b₇ ∧ E b₇ < E b₈ := by
  dsimp only
  have hF : IsUnit (interiorMatrix g3Graph (g3Attach 7) 1 (11 / 10)) :=
    g3_isUnit_interior (kNum := 121) (kDen := 100) (D := 158312012618195163)
      (by norm_num) (by norm_num) (by norm_num) g3FinvElevenTenths
      (by rw [← Matrix.ext_iff]; decide)
  let r : ℝ := Real.sqrt (4 - (11 / 10 : ℝ) ^ 2)
  have hrSq : r ^ 2 = ((279 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hhom := g3_solve_int (k := 11 / 10) (r := r) (by norm_num) (by norm_num)
    (kNum := 121) (kDen := 100) (rNum := 279) (rDen := 100) (eRe := 79) (eIm := 110)
    (eDen := 200) (D := 21382770870316000000) (by norm_num) (by norm_num) (by norm_num) hrSq
    (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    g3Conk1P0Re g3Conk1P0Im g3Conk1B0Re g3Conk1B0Im ![0, 1] 0
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
  have haEq : (fun l : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) l : ℂ)) = ![0, 1] := by
    ext l; fin_cases l <;> simp
  have h0Eq : (fun i : Fin 9 ↦ ((0 : Fin 9 → ℤ) i : ℂ)) = 0 := by ext i; simp
  rw [haEq, h0Eq] at hhom
  let γ : ℝ := (3 / 10 : ℝ) * Real.exp (-1)
  have hγ_lo : ((110363 / 1000000 : ℚ) : ℝ) ≤ γ := by
    have hexp := Real.exp_neg_one_gt_d9; norm_num at hexp; dsimp only [γ]; push_cast; linarith
  have hγ_hi : γ ≤ ((110364 / 1000000 : ℚ) : ℝ) := by
    have hexp := Real.exp_neg_one_lt_d9; norm_num at hexp; dsimp only [γ]; push_cast; linarith
  have hlo0 : (0 : ℚ) ≤ 110363 / 1000000 := by norm_num
  let p1Re : Fin 9 → ℤ :=
    ![4277528739157613039100, 5951002673946016966400, -11483715392910360710000,
      19911450016928443160000, 4017696702827366790000, -13349663899556798000000,
      -16429879690123674500000, 370058944359095145000, 25672796153528529500000]
  let p1Im : Fin 9 → ℤ :=
    ![-7663536882645461181000, -10265309447943393900000, -10265309447943393900000,
      -446057581229820000000, -176192744585778900000, -446057581229820000000,
      9643059122127795000000, 8064074287710778050000, 9643059122127795000000]
  let p3Re : Fin 9 → ℤ :=
    ![39165979545000, 234076867090000, -156937214500000, 145754745456100, 21842410590000,
      -163146379000000, -156937214500000, 39165979545000, 234076867090000]
  let p3Im : Fin 9 → ℤ :=
    ![3375394050000, -5243805000000, -5243805000000, -7518000000000, -2969610000000,
      -7518000000000, -5243805000000, 3375394050000, -5243805000000]
  let p4Re : Fin 9 → ℤ :=
    ![2946773699100, 8996497290000, 8996497290000, 4160459160000, -10545772683600,
      4160459160000, 8996497290000, 2946773699100, 8996497290000]
  let p4Im : Fin 9 → ℤ :=
    ![253958219000, -394533900000, -394533900000, -565640000000, -223427800000, -565640000000,
      -394533900000, 253958219000, -394533900000]
  let p7Re : Fin 9 → ℤ :=
    ![-1023453419190345000, 124615334794500000, 124615334794500000, 1121899533678000000,
      443150315802810000, 1121899533678000000, 1440434514686310000, 16043732924184900,
      1440434514686310000]
  let p7Im : Fin 9 → ℤ :=
    ![2048583854253950000, 2715533113005000000, 2715533113005000000, 96687305020000000,
      38191485482900000, 96687305020000000, -2580654322502100000, -2135404219796659000,
      -2580654322502100000]
  let p8Re : Fin 9 → ℤ :=
    ![370058944359095145000, 25672796153528529500000, -16429879690123674500000,
      19911450016928443160000, 4017696702827366790000, -13349663899556798000000,
      -11483715392910360710000, 4277528739157613039100, 5951002673946016966400]
  let p8Im : Fin 9 → ℤ :=
    ![8064074287710778050000, 9643059122127795000000, 9643059122127795000000,
      -446057581229820000000, -176192744585778900000, -446057581229820000000,
      -10265309447943393900000, -7663536882645461181000, -10265309447943393900000]
  obtain ⟨hs1, hn1⟩ := g3_conk1_pt hF g3Conk1P0Re g3Conk1P0Im g3Conk1B0Re g3Conk1B0Im hhom 1
    19487686643668702795644 (by norm_num) p1Re p1Im g3Conk1U1Re g3Conk1U1Im
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
  obtain ⟨hs3, hn3⟩ := g3_conk1_pt hF g3Conk1P0Re g3Conk1P0Im g3Conk1B0Re g3Conk1B0Im hhom 3
    229095150403581 (by norm_num) p3Re p3Im g3Conk1U3Re g3Conk1U3Im
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
  obtain ⟨hs4, hn4⟩ := g3_conk1_pt hF g3Conk1P0Re g3Conk1P0Im g3Conk1B0Re g3Conk1B0Im hhom 4
    43637171505444 (by norm_num) p4Re p4Im g3Conk1U4Re g3Conk1U4Im
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
  obtain ⟨hs7, hn7⟩ := g3_conk1_pt hF g3Conk1P0Re g3Conk1P0Im g3Conk1B0Re g3Conk1B0Im hhom 7
    6562372380099980400 (by norm_num) p7Re p7Im g3Conk1U7Re g3Conk1U7Im
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
  obtain ⟨hs8, hn8⟩ := g3_conk1_pt hF g3Conk1P0Re g3Conk1P0Im g3Conk1B0Re g3Conk1B0Im hhom 8
    19487686643668702795644 (by norm_num) p8Re p8Im g3Conk1U8Re g3Conk1U8Im
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
    (by rw [funext_iff]; decide) (by rw [funext_iff]; decide)
  let q1 := g3Poly 279 100 21382770870316000000 19487686643668702795644
    g3Conk1B0Re g3Conk1B0Im g3Conk1U1Re g3Conk1U1Im
  let q3 := g3Poly 279 100 21382770870316000000 229095150403581
    g3Conk1B0Re g3Conk1B0Im g3Conk1U3Re g3Conk1U3Im
  let q4 := g3Poly 279 100 21382770870316000000 43637171505444
    g3Conk1B0Re g3Conk1B0Im g3Conk1U4Re g3Conk1U4Im
  let q7 := g3Poly 279 100 21382770870316000000 6562372380099980400
    g3Conk1B0Re g3Conk1B0Im g3Conk1U7Re g3Conk1U7Im
  let q8 := g3Poly 279 100 21382770870316000000 19487686643668702795644
    g3Conk1B0Re g3Conk1B0Im g3Conk1U8Re g3Conk1U8Im
  have hq1 := g3_quad_bounds_neg q1 (by norm_num [q1, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U1Re, g3Conk1U1Im]) (by norm_num [q1, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U1Re, g3Conk1U1Im]) hlo0 hγ_lo hγ_hi
  have hq3 := g3_quad_bounds_neg q3 (by norm_num [q3, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U3Re, g3Conk1U3Im]) (by norm_num [q3, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U3Re, g3Conk1U3Im]) hlo0 hγ_lo hγ_hi
  have hq4 := g3_quad_bounds_neg q4 (by norm_num [q4, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U4Re, g3Conk1U4Im]) (by norm_num [q4, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U4Re, g3Conk1U4Im]) hlo0 hγ_lo hγ_hi
  have hq7 := g3_quad_bounds_nonneg q7 (by norm_num [q7, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U7Re, g3Conk1U7Im]) (by norm_num [q7, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U7Re, g3Conk1U7Im]) hlo0 hγ_lo hγ_hi
  have hq8 := g3_quad_bounds_nonneg q8 (by norm_num [q8, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U8Re, g3Conk1U8Im]) (by norm_num [q8, g3Poly, g3Conk1B0Re, g3Conk1B0Im,
    g3Conk1U8Re, g3Conk1U8Im]) hlo0 hγ_lo hγ_hi
  have h13 : ((q1.1 + q1.2.1 * (110363 / 1000000) + q1.2.2 * (110364 / 1000000) ^ 2 : ℚ) : ℝ) <
      ((q3.1 + q3.2.1 * (110364 / 1000000) + q3.2.2 * (110363 / 1000000) ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast (by norm_num [q1, q3, g3Poly, g3Conk1B0Re, g3Conk1B0Im, g3Conk1U1Re,
      g3Conk1U1Im, g3Conk1U3Re, g3Conk1U3Im] :
      q1.1 + q1.2.1 * (110363 / 1000000) + q1.2.2 * (110364 / 1000000) ^ 2 <
        q3.1 + q3.2.1 * (110364 / 1000000) + q3.2.2 * (110363 / 1000000) ^ 2)
  have h34 : ((q3.1 + q3.2.1 * (110363 / 1000000) + q3.2.2 * (110364 / 1000000) ^ 2 : ℚ) : ℝ) <
      ((q4.1 + q4.2.1 * (110364 / 1000000) + q4.2.2 * (110363 / 1000000) ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast (by norm_num [q3, q4, g3Poly, g3Conk1B0Re, g3Conk1B0Im, g3Conk1U3Re,
      g3Conk1U3Im, g3Conk1U4Re, g3Conk1U4Im] :
      q3.1 + q3.2.1 * (110363 / 1000000) + q3.2.2 * (110364 / 1000000) ^ 2 <
        q4.1 + q4.2.1 * (110364 / 1000000) + q4.2.2 * (110363 / 1000000) ^ 2)
  have h41 : ((q4.1 + q4.2.1 * (110363 / 1000000) + q4.2.2 * (110364 / 1000000) ^ 2 : ℚ) : ℝ) <
      (1 : ℝ) := by
    exact_mod_cast (by norm_num [q4, g3Poly, g3Conk1B0Re, g3Conk1B0Im, g3Conk1U4Re,
      g3Conk1U4Im] :
      q4.1 + q4.2.1 * (110363 / 1000000) + q4.2.2 * (110364 / 1000000) ^ 2 < 1)
  have h17 : (1 : ℝ) <
      ((q7.1 + q7.2.1 * (110363 / 1000000) + q7.2.2 * (110363 / 1000000) ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast (by norm_num [q7, g3Poly, g3Conk1B0Re, g3Conk1B0Im, g3Conk1U7Re,
      g3Conk1U7Im] :
      1 < q7.1 + q7.2.1 * (110363 / 1000000) + q7.2.2 * (110363 / 1000000) ^ 2)
  have h78 : ((q7.1 + q7.2.1 * (110364 / 1000000) + q7.2.2 * (110364 / 1000000) ^ 2 : ℚ) : ℝ) <
      ((q8.1 + q8.2.1 * (110363 / 1000000) + q8.2.2 * (110363 / 1000000) ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast (by norm_num [q7, q8, g3Poly, g3Conk1B0Re, g3Conk1B0Im, g3Conk1U7Re,
      g3Conk1U7Im, g3Conk1U8Re, g3Conk1U8Im] :
      q7.1 + q7.2.1 * (110364 / 1000000) + q7.2.2 * (110364 / 1000000) ^ 2 <
        q8.1 + q8.2.1 * (110363 / 1000000) + q8.2.2 * (110363 / 1000000) ^ 2)
  dsimp only [q1, q3, q4, q7, q8, γ] at hq1 hq3 hq4 hq7 hq8 h13 h34 h41 h17 h78
  refine ⟨hF, _, _, _, _, _, _, _, _, _, _, hs1, hs3, hs4, hs7, hs8, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only at hn1 hn3; rw [hn1, hn3]; linarith [hq1.2, hq3.1, h13]
  · dsimp only at hn3 hn4; rw [hn3, hn4]; linarith [hq3.2, hq4.1, h34]
  · dsimp only at hn4; rw [hn4]; linarith [hq4.2, h41]
  · dsimp only at hn7; rw [hn7]; linarith [hq7.1, h17]
  · dsimp only at hn7 hn8; rw [hn7, hn8]; linarith [hq7.2, hq8.1, h78]

end Papers.arxiv_2508_20781
