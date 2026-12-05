module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2509_06036.SpecializationKernels

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo

/-!
# Non-Cyclotomic Kernel Specializations: Section 4 Examples 1 and 2

Formalization of Examples 1 and 2 in Section 4 (`arXiv:2509.06036v1`, lines 1221–1280):
explicit non-cyclotomic algebraic parameters `r ∈ ℂ` (both on the unit circle `‖r‖ = 1` and on
the negative real axis `r < 0`) at which the specialized representation `Ψ_r` has non-trivial
kernel while its image `PSL₂(ℤ, q = r)` remains infinite.

## Main declarations

* `ModularGroup.ex1Word`, `ModularGroup.ex1QuarticPoly`,
  `ModularGroup.mgoSpecPSLRep_ex1Word_eq_one_iff`,
  `ModularGroup.exists_neg_real_root_ex1QuarticPoly`,
  `ModularGroup.exists_unit_norm_non_cyclotomic_root_ex1QuarticPoly`: Example 1
  (`Ψ_r((T³ S)⁴) = 1 ↔ (1 + r + r²)(r⁴ + 2r³ + r² + 2r + 1) = 0`, negative real root, and
  non-cyclotomic unit-circle root).
* `ModularGroup.ex2Word`, `ModularGroup.ex2PalindromicPoly`, `ModularGroup.ex2Poly`,
  `ModularGroup.mgoSpecPSLRep_ex2Word_eq_one_of_factor_eq_zero`,
  `ModularGroup.mgoSpecPSLRep_ex2Word_eq_one_of_cyclotomic5`,
  `ModularGroup.mgoSpecPSLRep_ex2Word_eq_one_of_root_palindromic`,
  `ModularGroup.ex2PalindromicPoly_reverse`, `ModularGroup.ex2PalindromicPoly_pos_real`,
  `ModularGroup.exists_root_ex2PalindromicPoly`,
  `ModularGroup.infinite_mgoSpecPSLImage_of_not_root_of_unity`: Example 2
  (`(T² S T³ S T⁵ S T⁷ S)⁵` collapsing at fifth roots of unity and at roots of the degree-48
  palindromic factor, positivity on `ℝ`, and infiniteness of `PSL₂(ℤ, q = r)` for every
  non-cyclotomic `r ≠ 0`).

## Source correspondence

* `arXiv:2509.06036v1`, Section 4, Example 1 (`lines 1224–1247`):
  `ModularGroup.ex1Word`, `ModularGroup.ex1QuarticPoly`,
  `ModularGroup.mgoSpecPSLRep_ex1Word_eq_one_iff`,
  `ModularGroup.exists_neg_real_root_ex1QuarticPoly`,
  `ModularGroup.exists_unit_norm_non_cyclotomic_root_ex1QuarticPoly`.
* `arXiv:2509.06036v1`, Section 4, Example 2 (`lines 1249–1280`):
  `ModularGroup.ex2Word`, `ModularGroup.ex2PalindromicPoly`, `ModularGroup.ex2Poly`,
  `ModularGroup.mgoSpecPSLRep_ex2Word_eq_one_of_factor_eq_zero`,
  `ModularGroup.mgoSpecPSLRep_ex2Word_eq_one_of_cyclotomic5`,
  `ModularGroup.mgoSpecPSLRep_ex2Word_eq_one_of_root_palindromic`,
  `ModularGroup.ex2PalindromicPoly_reverse`, `ModularGroup.ex2PalindromicPoly_pos_real`,
  `ModularGroup.exists_root_ex2PalindromicPoly`,
  `ModularGroup.infinite_mgoSpecPSLImage_of_not_root_of_unity`.
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo mkFinTwo_def mkFinTwo_mul
  mkFinTwo_eq_mkFinTwo_iff)

namespace ModularGroup

/-! ### 1. Example 1: non-cyclotomic unit-circle roots for `(T³ S)⁴` (lines 1224–1247) -/

/-- The modular word `(T³ S)⁴` in `PSL(2, ℤ)` from Example 1 (`arXiv:2509.06036v1`, line 1233). -/
noncomputable def ex1Word : PSL(2, ℤ) :=
  (pslT ^ 3 * pslS) ^ 4

/-- The palindromic quartic factor `q⁴ + 2q³ + q² + 2q + 1` in Example 1 (`line 1236`). -/
noncomputable def ex1QuarticPoly : Polynomial ℤ :=
  Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 1

private lemma mgoSpecPSLRep_ex1Word_mat {r : ℂ} (hr : r ≠ 0) :
    mgoSpecPSLRep r hr ex1Word =
      mkFinTwo
        ((1 + r + r ^ 2 + r ^ 3 + r ^ 4) * (r ^ 4 + 3 * r ^ 3 + 3 * r ^ 2 + 3 * r + 1))
        (-(r ^ 2) * (1 + r + r ^ 2) * (r ^ 4 + 2 * r ^ 3 + r ^ 2 + 2 * r + 1))
        ((1 + r + r ^ 2) * (r ^ 4 + 2 * r ^ 3 + r ^ 2 + 2 * r + 1))
        (-(r ^ 2) * (1 + r) ^ 2 * (1 + r ^ 2))
        (by
          have hdet :
              ((1 + r + r ^ 2 + r ^ 3 + r ^ 4) * (r ^ 4 + 3 * r ^ 3 + 3 * r ^ 2 + 3 * r + 1)) *
                  (-(r ^ 2) * (1 + r) ^ 2 * (1 + r ^ 2)) -
                (-(r ^ 2) * (1 + r + r ^ 2) * (r ^ 4 + 2 * r ^ 3 + r ^ 2 + 2 * r + 1)) *
                  ((1 + r + r ^ 2) * (r ^ 4 + 2 * r ^ 3 + r ^ 2 + 2 * r + 1)) =
                r ^ 8 := by ring
          rw [hdet]; exact (pow_ne_zero 8 hr).isUnit) := by
  have ht3s : specT r hr ^ 3 * specS r hr =
      mkFinTwo (1 + r + r ^ 2) (-(r ^ 2)) 1 0
        (by
          have hdet : (1 + r + r ^ 2) * (0 : ℂ) - -(r ^ 2) * 1 = r ^ 2 := by ring
          rw [hdet]; exact (pow_ne_zero 2 hr).isUnit) := by
    have ht3 : specT r hr ^ 3 =
        mkFinTwo (r ^ 3) (1 + r + r ^ 2) 0 1 (by simpa using pow_ne_zero 3 hr) := by
      rw [specT_pow]
      simp [Finset.sum_range_succ, add_comm]
    rw [ht3, specS_def, mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff]
    refine ⟨(Units.mk0 r hr)⁻¹, ?_, ?_, ?_, ?_⟩
    · simp [mul_assoc, mul_inv_cancel₀ hr]
    · simp [show r ^ 3 = r ^ 2 * r by ring, mul_inv_cancel_right₀ hr]
    · simp [mul_inv_cancel₀ hr]
    · simp
  have ht3s2 : (specT r hr ^ 3 * specS r hr) ^ 2 =
      mkFinTwo ((1 + r + r ^ 2) ^ 2 - r ^ 2) (-(r ^ 2) * (1 + r + r ^ 2)) (1 + r + r ^ 2) (-(r ^ 2))
        (by
          have hdet : ((1 + r + r ^ 2) ^ 2 - r ^ 2) * -(r ^ 2) -
              -(r ^ 2) * (1 + r + r ^ 2) * (1 + r + r ^ 2) = r ^ 4 := by ring
          rw [hdet]; exact (pow_ne_zero 4 hr).isUnit) := by
    rw [sq, ht3s, mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff]
    exact ⟨1, by simp; ring, by simp; ring, by simp, by simp⟩
  have hpow4 : (specT r hr ^ 3 * specS r hr) ^ 4 = ((specT r hr ^ 3 * specS r hr) ^ 2) ^ 2 := by
    rw [← pow_mul]
  rw [ex1Word, map_pow, map_mul, map_pow, mgoSpecPSLRep_pslT, mgoSpecPSLRep_pslS, hpow4, sq,
    ht3s2, mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> simp only [Units.val_one, mul_one] <;> ring

/-- Example 1 (`arXiv:2509.06036v1`, line 1240): for `r ≠ 0`,
`Ψ_r((T³ S)⁴) = 1 ↔ (1 + r + r²) (r⁴ + 2r³ + r² + 2r + 1) = 0`. -/
theorem mgoSpecPSLRep_ex1Word_eq_one_iff {r : ℂ} (hr : r ≠ 0) :
    mgoSpecPSLRep r hr ex1Word = 1 ↔
      (1 + r + r ^ 2) * Polynomial.aeval r ex1QuarticPoly = 0 := by
  have hpoly : Polynomial.aeval r ex1QuarticPoly =
      r ^ 4 + 2 * r ^ 3 + r ^ 2 + 2 * r + 1 := by
    simp only [ex1QuarticPoly, map_add, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X]
  rw [mgoSpecPSLRep_ex1Word_mat hr, mkFinTwo_def, _root_.Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries]
  simp only [Matrix.GeneralLinearGroup.coe_mkFinTwo, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hpoly]
  constructor
  · rintro ⟨_, h10, _⟩
    exact h10
  · intro h0
    refine ⟨?_, h0, ?_⟩
    · linear_combination -(r ^ 2) * h0
    · have hdiag :
          (1 + r + r ^ 2 + r ^ 3 + r ^ 4) * (r ^ 4 + 3 * r ^ 3 + 3 * r ^ 2 + 3 * r + 1) -
            -(r ^ 2) * (1 + r) ^ 2 * (1 + r ^ 2) =
            ((1 + r + r ^ 2) * (r ^ 4 + 2 * r ^ 3 + r ^ 2 + 2 * r + 1)) * (r ^ 2 + r + 1) := by
        ring
      exact sub_eq_zero.mp (hdiag.trans (by rw [h0, zero_mul]))

/-- Example 1 (`line 1242`): `q⁴ + 2q³ + q² + 2q + 1` has a real root `r < 0`. -/
theorem exists_neg_real_root_ex1QuarticPoly :
    ∃ r : ℝ, r < 0 ∧ Polynomial.eval r (ex1QuarticPoly.map (Int.castRingHom ℝ)) = 0 := by
  let P : Polynomial ℝ := ex1QuarticPoly.map (Int.castRingHom ℝ)
  have hP (x : ℝ) : P.eval x = x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1 := by
    simp [P, ex1QuarticPoly]
  have hm1 : P.eval (-1) = -1 := by rw [hP]; norm_num
  have h0 : P.eval 0 = 1 := by rw [hP]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (P.eval (-1)) (P.eval 0) := by
    rw [hm1, h0]; norm_num
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) P.continuousOn hmem
  refine ⟨r, ?_, hr0⟩
  rcases eq_or_lt_of_le hrIcc.2 with rfl | hlt
  · exfalso; linarith [h0, hr0]
  · exact hlt

private lemma irreducible_ex1QuarticPoly_rat :
    Irreducible (ex1QuarticPoly.map (Int.castRingHom ℚ)) := by
  have hmonic : ex1QuarticPoly.Monic := by
    dsimp [ex1QuarticPoly]
    monicity!
  change Irreducible (ex1QuarticPoly.map (algebraMap ℤ ℚ))
  rw [← Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hmonic]
  have hdeg4 : ex1QuarticPoly.natDegree = 4 := by
    dsimp [ex1QuarticPoly]
    compute_degree!
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have hdeg_sum : a.natDegree + b.natDegree = 4 := by
      have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hmonic.ne_zero)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hmonic.ne_zero)
      rw [← hdeg4, hab, Polynomial.natDegree_mul ha0 hb0]
    have hno_lin (p q : Polynomial ℤ) (hpq : ex1QuarticPoly = p * q) (hp1 : p.natDegree = 1) :
        False := by
      have h0 : p.coeff 0 * q.coeff 0 = 1 := by
        have := congrArg (fun f : Polynomial ℤ ↦ f.coeff 0) hpq
        simpa [ex1QuarticPoly, Polynomial.mul_coeff_zero] using this.symm
      have hlc : p.coeff 1 * q.leadingCoeff = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hpq
        rw [Polynomial.leadingCoeff_mul, hmonic.leadingCoeff, Polynomial.leadingCoeff, hp1] at h1
        exact h1.symm
      have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
        ext n
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rcases eq_or_ne n 1 with rfl | hn1
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C, one_ne_zero, ↓reduceIte,
              Polynomial.coeff_mul_X, zero_add]
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
            have hm0 : m ≠ 0 := by omega
            have hgt : p.natDegree < m + 1 := by omega
            simp only [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
              Polynomial.coeff_C, Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_mul_X, hm0,
              zero_add]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h0 with ⟨hc0, _⟩ | ⟨hc0, _⟩ <;>
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc with ⟨hc1, _⟩ | ⟨hc1, _⟩
      · have hev := congrArg (Polynomial.eval (-1)) hpq
        rw [hp_eq, hc0, hc1] at hev
        simp [ex1QuarticPoly] at hev
      · have hev := congrArg (Polynomial.eval 1) hpq
        rw [hp_eq, hc0, hc1] at hev
        simp [ex1QuarticPoly] at hev
      · have hev := congrArg (Polynomial.eval 1) hpq
        rw [hp_eq, hc0, hc1] at hev
        simp [ex1QuarticPoly] at hev
      · have hev := congrArg (Polynomial.eval (-1)) hpq
        rw [hp_eq, hc0, hc1] at hev
        simp [ex1QuarticPoly] at hev
    have h0 : a.coeff 0 * b.coeff 0 = 1 := by
      have := congrArg (fun f : Polynomial ℤ ↦ f.coeff 0) hab
      simpa [ex1QuarticPoly, Polynomial.mul_coeff_zero] using this.symm
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      exact Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one (b.coeff 0) h0)
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        exact Polynomial.isUnit_C.mpr
          (IsUnit.of_mul_eq_one (a.coeff 0) (mul_comm (a.coeff 0) _ ▸ h0))
      · exfalso
        by_cases ha1 : a.natDegree = 1
        · exact hno_lin a b hab ha1
        · by_cases hb1 : b.natDegree = 1
          · exact hno_lin b a (hab.trans (mul_comm a b)) hb1
          · have ha2 : a.natDegree = 2 := by omega
            have hb2 : b.natDegree = 2 := by omega
            have h4 : a.coeff 2 * b.coeff 2 = 1 := by
              have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
                rw [← Polynomial.leadingCoeff_mul, ← hab]
                exact hmonic.leadingCoeff
              rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ha2, hb2] at hlc
              exact hlc
            have h1 : a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 = 2 := by
              have := congrArg (fun f : Polynomial ℤ ↦ f.coeff 1) hab
              rw [Polynomial.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a.coeff i * b.coeff j) 1,
                Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at this
              simp [ex1QuarticPoly, Polynomial.coeff_one, Polynomial.coeff_X] at this
              linarith
            have h2 :
                a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1 + a.coeff 2 * b.coeff 0 = 1 := by
              have := congrArg (fun f : Polynomial ℤ ↦ f.coeff 2) hab
              rw [Polynomial.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a.coeff i * b.coeff j) 2,
                Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_zero] at this
              simp [ex1QuarticPoly, Polynomial.coeff_one, Polynomial.coeff_X] at this
              linarith
            have h3 : a.coeff 1 * b.coeff 2 + a.coeff 2 * b.coeff 1 = 2 := by
              have := congrArg (fun f : Polynomial ℤ ↦ f.coeff 3) hab
              have ha3 : a.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hb3 : b.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [Polynomial.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a.coeff i * b.coeff j) 3,
                Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_zero] at this
              simp [ex1QuarticPoly, Polynomial.coeff_one, Polynomial.coeff_X, ha3, hb3] at this
              linarith
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h0 with ⟨ha0v, hb0v⟩ | ⟨ha0v, hb0v⟩ <;>
              rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h4 with ⟨ha2v, hb2v⟩ | ⟨ha2v, hb2v⟩
            · simp only [ha0v, hb0v, ha2v, hb2v, one_mul, mul_one] at h1 h2
              have hb1v : b.coeff 1 = 2 - a.coeff 1 := by linarith
              rw [hb1v] at h2
              generalize hk : a.coeff 1 = k at h2 ⊢
              rcases le_or_gt k (-1) with hlem1 | hgtm1
              · nlinarith
              · rcases le_or_gt 3 k with hge3 | hlt3
                · nlinarith
                · interval_cases k <;> norm_num at h2
            · simp only [ha0v, hb0v, ha2v, hb2v, one_mul, mul_one, neg_mul, mul_neg] at h1 h3
              linarith
            · simp only [ha0v, hb0v, ha2v, hb2v, one_mul, mul_one, neg_mul, mul_neg] at h1 h3
              linarith
            · simp only [ha0v, hb0v, ha2v, hb2v, one_mul, mul_one, neg_mul, mul_neg] at h1 h2
              have hb1v : b.coeff 1 = -2 - a.coeff 1 := by linarith
              rw [hb1v] at h2
              generalize hk : a.coeff 1 = k at h2 ⊢
              rcases le_or_gt k (-3) with hlem3 | hgtm3
              · nlinarith
              · rcases le_or_gt 1 k with hge1 | hlt1
                · nlinarith
                · interval_cases k <;> norm_num at h2

/-- Example 1 (`arXiv:2509.06036v1`, lines 1241–1244): there exists `r ∈ ℂ` on the unit circle
(`‖r‖ = 1`) which is a root of `q⁴ + 2q³ + q² + 2q + 1` (so `Ψ_r((T³ S)⁴) = 1`) and is not a
root of unity (`r ^ n ≠ 1` for all `n ≥ 1`). -/
theorem exists_unit_norm_non_cyclotomic_root_ex1QuarticPoly :
    ∃ r : ℂ, r ≠ 0 ∧ ‖r‖ = 1 ∧ Polynomial.aeval r ex1QuarticPoly = 0 ∧
      (∀ n : ℕ, 1 ≤ n → r ^ n ≠ 1) := by
  let u : ℝ := Real.sqrt 2 - 1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu_pos : 0 < u := by
    have h1lt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hu_lt2 : u < 2 := by
    have hlt3 : Real.sqrt 2 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hu_eq : u ^ 2 + 2 * u - 1 = 0 := by
    dsimp [u]; linear_combination hsq2
  let y : ℝ := Real.sqrt (1 - (u / 2) ^ 2)
  have hy_arg : 0 ≤ 1 - (u / 2) ^ 2 := by nlinarith
  have hy_sq : y ^ 2 = 1 - (u / 2) ^ 2 := Real.sq_sqrt hy_arg
  let r : ℂ := ↑(u / 2) + Complex.I * ↑y
  have hnormSq : Complex.normSq r = 1 := by
    simp only [r, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
    linarith [hy_sq]
  have hnorm : ‖r‖ = 1 := by
    have hsq1 : ‖r‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnormSq]
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exact h1
    · linarith [norm_nonneg r]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hr_quad : r ^ 2 - (u : ℂ) * r + 1 = 0 := by
    apply Complex.ext
    · simp only [r, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.sub_re,
        Complex.one_re, Complex.zero_re]
      linarith [hy_sq]
    · simp only [r, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.add_re, Complex.mul_re, Complex.sub_im,
        Complex.one_im, Complex.zero_im]
      ring
  clear_value r
  have hr_root : Polynomial.aeval r ex1QuarticPoly = 0 := by
    have huC : (u : ℂ) ^ 2 + 2 * (u : ℂ) - 1 = 0 := by exact_mod_cast hu_eq
    have hpow4 : r ^ 4 + 2 * r ^ 3 + r ^ 2 + 2 * r + 1 = 0 := by
      linear_combination (r ^ 2 + ((u : ℂ) + 2) * r + ((u : ℂ) ^ 2 + 2 * (u : ℂ))) * hr_quad +
        ((u : ℂ) * r - 1) * huC
    simp only [ex1QuarticPoly, map_add, map_pow, Polynomial.aeval_X, map_ofNat, map_mul, map_one]
    exact hpow4
  refine ⟨r, hr0, hnorm, hr_root, fun n hn hrn ↦ ?_⟩
  let Pℚ : Polynomial ℚ := ex1QuarticPoly.map (Int.castRingHom ℚ)
  have hPℚ_monic : Pℚ.Monic := by
    have hm : ex1QuarticPoly.Monic := by
      simp only [ex1QuarticPoly]
      monicity!
    exact hm.map (Int.castRingHom ℚ)
  have hmin : minpoly ℚ r = Pℚ :=
    (minpoly.eq_of_irreducible_of_monic irreducible_ex1QuarticPoly_rat
      (by
        change Polynomial.aeval r (ex1QuarticPoly.map (algebraMap ℤ ℚ)) = 0
        rw [Polynomial.aeval_map_algebraMap]
        exact hr_root)
      hPℚ_monic).symm
  have hdvd_rat : Pℚ ∣ Polynomial.X ^ n - 1 := by
    rw [← hmin]
    refine minpoly.dvd ℚ r ?_
    simp [hrn]
  have hdvd_real : ex1QuarticPoly.map (Int.castRingHom ℝ) ∣ Polynomial.X ^ n - 1 := by
    have hdvd_map :
        Pℚ.map (algebraMap ℚ ℝ) ∣ (Polynomial.X ^ n - 1 : Polynomial ℚ).map (algebraMap ℚ ℝ) :=
      Polynomial.map_dvd (algebraMap ℚ ℝ) hdvd_rat
    have heq1 : Pℚ.map (algebraMap ℚ ℝ) = ex1QuarticPoly.map (Int.castRingHom ℝ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [heq1, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] at hdvd_map
    exact hdvd_map
  let Pℝ : Polynomial ℝ := ex1QuarticPoly.map (Int.castRingHom ℝ)
  have hPℝ (x : ℝ) : Pℝ.eval x = x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1 := by
    simp [Pℝ, ex1QuarticPoly]
  have hm2 : Pℝ.eval (-2) = 1 := by rw [hPℝ]; norm_num
  have hm1 : Pℝ.eval (-1) = -1 := by rw [hPℝ]; norm_num
  obtain ⟨r4, hr4Icc, hr4_zero⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1)
    Pℝ.continuousOn (by rw [hm2, hm1]; norm_num : (0 : ℝ) ∈ Set.Icc (Pℝ.eval (-1)) (Pℝ.eval (-2)))
  have hr4_lt : r4 < -1 := by
    rcases eq_or_lt_of_le hr4Icc.2 with rfl | hlt
    · exfalso; linarith [hm1, hr4_zero]
    · exact hlt
  obtain ⟨Q, hQ⟩ := hdvd_real
  have hr4_pow : r4 ^ n = 1 := by
    have hev := congrArg (Polynomial.eval r4) hQ
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_mul, show Pℝ.eval r4 = 0 from hr4_zero, zero_mul, sub_eq_zero] at hev
    exact hev
  have habs_gt : (1 : ℝ) < |r4| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have habs_pow : (1 : ℝ) < |r4| ^ n := one_lt_pow₀ habs_gt (by omega)
  rw [← abs_pow, hr4_pow, abs_one] at habs_pow
  exact lt_irrefl 1 habs_pow

/-! ### 2. Example 2: palindromic polynomial of degree 48 (lines 1249–1280) -/

/-- The modular word `(T² S T³ S T⁵ S T⁷ S)⁵` in `PSL(2, ℤ)` from Example 2
(`arXiv:2509.06036v1`, line 1250). -/
noncomputable def ex2Word : PSL(2, ℤ) :=
  (pslT ^ 2 * pslS * pslT ^ 3 * pslS * pslT ^ 5 * pslS * pslT ^ 7 * pslS) ^ 5

/-- The degree-48 palindromic polynomial factor from Example 2 (`arXiv:2509.06036v1`,
lines 1254–1262). -/
noncomputable def ex2PalindromicPoly : Polynomial ℤ :=
  Polynomial.X ^ 48 + 11 * Polynomial.X ^ 47 + 66 * Polynomial.X ^ 46 +
  286 * Polynomial.X ^ 45 + 997 * Polynomial.X ^ 44 + 2960 * Polynomial.X ^ 43 +
  7743 * Polynomial.X ^ 42 + 18246 * Polynomial.X ^ 41 + 39342 * Polynomial.X ^ 40 +
  78517 * Polynomial.X ^ 39 + 146316 * Polynomial.X ^ 38 + 256331 * Polynomial.X ^ 37 +
  424464 * Polynomial.X ^ 36 + 667281 * Polynomial.X ^ 35 + 999418 * Polynomial.X ^ 34 +
  1430283 * Polynomial.X ^ 33 + 1960540 * Polynomial.X ^ 32 + 2579098 * Polynomial.X ^ 31 +
  3261413 * Polynomial.X ^ 30 + 3969776 * Polynomial.X ^ 29 + 4655997 * Polynomial.X ^ 28 +
  5266354 * Polynomial.X ^ 27 + 5748204 * Polynomial.X ^ 26 + 6057177 * Polynomial.X ^ 25 +
  6163639 * Polynomial.X ^ 24 + 6057177 * Polynomial.X ^ 23 + 5748204 * Polynomial.X ^ 22 +
  5266354 * Polynomial.X ^ 21 + 4655997 * Polynomial.X ^ 20 + 3969776 * Polynomial.X ^ 19 +
  3261413 * Polynomial.X ^ 18 + 2579098 * Polynomial.X ^ 17 + 1960540 * Polynomial.X ^ 16 +
  1430283 * Polynomial.X ^ 15 + 999418 * Polynomial.X ^ 14 + 667281 * Polynomial.X ^ 13 +
  424464 * Polynomial.X ^ 12 + 256331 * Polynomial.X ^ 11 + 146316 * Polynomial.X ^ 10 +
  78517 * Polynomial.X ^ 9 + 39342 * Polynomial.X ^ 8 + 18246 * Polynomial.X ^ 7 +
  7743 * Polynomial.X ^ 6 + 2960 * Polynomial.X ^ 5 + 997 * Polynomial.X ^ 4 +
  286 * Polynomial.X ^ 3 + 66 * Polynomial.X ^ 2 + 11 * Polynomial.X + 1

/-- The full polynomial `P = (q⁴ + q³ + q² + q + 1) · ex2PalindromicPoly · q²⁰` from Example 2
(`arXiv:2509.06036v1`, lines 1253–1262). -/
noncomputable def ex2Poly : Polynomial ℤ :=
  (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
    ex2PalindromicPoly * Polynomial.X ^ 20

private noncomputable def ex2BlockPoly (k : ℕ) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  !![∑ i ∈ Finset.range k, Polynomial.X ^ i, -(Polynomial.X ^ (k - 1)); 1, 0]

private lemma ex2Block_spec {r : ℂ} (hr : r ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    specT r hr ^ k * specS r hr =
      mkFinTwo
        (Polynomial.aeval r (ex2BlockPoly k 0 0))
        (Polynomial.aeval r (ex2BlockPoly k 0 1))
        (Polynomial.aeval r (ex2BlockPoly k 1 0))
        (Polynomial.aeval r (ex2BlockPoly k 1 1))
        (by
          have hdet :
              Polynomial.aeval r (ex2BlockPoly k 0 0) * Polynomial.aeval r (ex2BlockPoly k 1 1) -
                Polynomial.aeval r (ex2BlockPoly k 0 1) * Polynomial.aeval r (ex2BlockPoly k 1 0) =
                r ^ (k - 1) := by
            simp [ex2BlockPoly]
          rw [hdet]; exact (pow_ne_zero (k - 1) hr).isUnit) := by
  rw [specT_pow, specS_def, mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨(Units.mk0 r hr)⁻¹, ?_, ?_, ?_, ?_⟩
  · simp [ex2BlockPoly, mul_assoc, mul_inv_cancel₀ hr]
  · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ex2BlockPoly, map_neg, map_pow, Polynomial.aeval_X,
      Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, add_zero, mul_neg, mul_one]
    rw [← mul_inv_cancel_right₀ hr (r ^ (k - 1)), ← pow_succ, Nat.sub_add_cancel hk, neg_mul]
  · simp [ex2BlockPoly, mul_inv_cancel₀ hr]
  · simp [ex2BlockPoly]

private noncomputable def mat2Mul (A B : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  !![A 0 0 * B 0 0 + A 0 1 * B 1 0, A 0 0 * B 0 1 + A 0 1 * B 1 1;
     A 1 0 * B 0 0 + A 1 1 * B 1 0, A 1 0 * B 0 1 + A 1 1 * B 1 1]

private lemma mat2Mul_eq (A B : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) :
    A * B = mat2Mul A B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2Mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ex2Mat_divisibility :
    let G : Polynomial ℤ :=
      (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
        ex2PalindromicPoly
    let A : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
      (ex2BlockPoly 2 * ex2BlockPoly 3 * ex2BlockPoly 5 * ex2BlockPoly 7) ^ 5
    A 0 1 = G * (-(Polynomial.X ^ 6) - 2 * Polynomial.X ^ 7 - 3 * Polynomial.X ^ 8 -
        4 * Polynomial.X ^ 9 - 5 * Polynomial.X ^ 10 - 4 * Polynomial.X ^ 11 -
        3 * Polynomial.X ^ 12 - Polynomial.X ^ 13) ∧
      A 1 0 = G * (1 + 3 * Polynomial.X + 5 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 +
        10 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 5 + 13 * Polynomial.X ^ 6 +
        13 * Polynomial.X ^ 7 + 11 * Polynomial.X ^ 8 + 9 * Polynomial.X ^ 9 +
        6 * Polynomial.X ^ 10 + 3 * Polynomial.X ^ 11 + Polynomial.X ^ 12) ∧
      A 0 0 - A 1 1 = G * (1 + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 +
        10 * Polynomial.X ^ 3 + 14 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 5 +
        21 * Polynomial.X ^ 6 + 23 * Polynomial.X ^ 7 + 22 * Polynomial.X ^ 8 +
        20 * Polynomial.X ^ 9 + 16 * Polynomial.X ^ 10 + 10 * Polynomial.X ^ 11 +
        5 * Polynomial.X ^ 12 + Polynomial.X ^ 13) := by
  dsimp only
  have hpow5 (M : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) :
      M ^ 5 = mat2Mul M (mat2Mul M (mat2Mul M (mat2Mul M M))) := by
    rw [show (5 : ℕ) = 1 + (1 + (1 + (1 + 1))) by rfl, pow_add, pow_add, pow_add, pow_add,
      pow_one, mat2Mul_eq, mat2Mul_eq, mat2Mul_eq, mat2Mul_eq]
  rw [mat2Mul_eq, mat2Mul_eq, mat2Mul_eq, hpow5]
  simp only [ex2BlockPoly, ex2PalindromicPoly, mat2Mul, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.reduceSub, pow_zero, pow_one, zero_add]
  refine ⟨by ring, by ring, by ring⟩

private lemma mkFinTwo_aeval_mul (r : ℂ) (M N : Matrix (Fin 2) (Fin 2) (Polynomial ℤ))
    (hM : IsUnit (Polynomial.aeval r (M 0 0) * Polynomial.aeval r (M 1 1) -
      Polynomial.aeval r (M 0 1) * Polynomial.aeval r (M 1 0)))
    (hN : IsUnit (Polynomial.aeval r (N 0 0) * Polynomial.aeval r (N 1 1) -
      Polynomial.aeval r (N 0 1) * Polynomial.aeval r (N 1 0))) :
    mkFinTwo (Polynomial.aeval r (M 0 0)) (Polynomial.aeval r (M 0 1))
        (Polynomial.aeval r (M 1 0)) (Polynomial.aeval r (M 1 1)) hM *
      mkFinTwo (Polynomial.aeval r (N 0 0)) (Polynomial.aeval r (N 0 1))
        (Polynomial.aeval r (N 1 0)) (Polynomial.aeval r (N 1 1)) hN =
      mkFinTwo (Polynomial.aeval r ((M * N) 0 0)) (Polynomial.aeval r ((M * N) 0 1))
        (Polynomial.aeval r ((M * N) 1 0)) (Polynomial.aeval r ((M * N) 1 1))
        (by
          have hdet :
              Polynomial.aeval r ((M * N) 0 0) * Polynomial.aeval r ((M * N) 1 1) -
                Polynomial.aeval r ((M * N) 0 1) * Polynomial.aeval r ((M * N) 1 0) =
                (Polynomial.aeval r (M 0 0) * Polynomial.aeval r (M 1 1) -
                  Polynomial.aeval r (M 0 1) * Polynomial.aeval r (M 1 0)) *
                (Polynomial.aeval r (N 0 0) * Polynomial.aeval r (N 1 1) -
                  Polynomial.aeval r (N 0 1) * Polynomial.aeval r (N 1 0)) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, map_add, map_mul]
            ring
          rw [hdet]; exact hM.mul hN) := by
  rw [mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Units.val_one, mul_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      map_add, map_mul]

/-- Example 2 (`arXiv:2509.06036v1`, lines 1269–1273): for `r ≠ 0`, if
`(r⁴ + r³ + r² + r + 1) · ex2PalindromicPoly(r) = 0`, then `Ψ_r(ex2Word) = 1`. -/
theorem mgoSpecPSLRep_ex2Word_eq_one_of_factor_eq_zero {r : ℂ} (hr : r ≠ 0)
    (hfac : (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) * Polynomial.aeval r ex2PalindromicPoly = 0) :
    mgoSpecPSLRep r hr ex2Word = 1 := by
  let B : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
    ex2BlockPoly 2 * ex2BlockPoly 3 * ex2BlockPoly 5 * ex2BlockPoly 7
  have hdetB : B.det = Polynomial.X ^ 13 := by
    simp only [B, Matrix.det_mul, ex2BlockPoly, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.reduceSub]
    ring
  have hBdetR : Polynomial.aeval r (B 0 0) * Polynomial.aeval r (B 1 1) -
      Polynomial.aeval r (B 0 1) * Polynomial.aeval r (B 1 0) = r ^ 13 := by
    have h := congrArg (Polynomial.aeval r) hdetB
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_pow, Polynomial.aeval_X] at h
    exact h
  have hB :
      (specT r hr ^ 2 * specS r hr) * (specT r hr ^ 3 * specS r hr) *
        (specT r hr ^ 5 * specS r hr) * (specT r hr ^ 7 * specS r hr) =
        mkFinTwo
          (Polynomial.aeval r (B 0 0)) (Polynomial.aeval r (B 0 1))
          (Polynomial.aeval r (B 1 0)) (Polynomial.aeval r (B 1 1))
          (by rw [hBdetR]; exact (pow_ne_zero 13 hr).isUnit) := by
    rw [ex2Block_spec hr (by decide), ex2Block_spec hr (by decide),
      ex2Block_spec hr (by decide), ex2Block_spec hr (by decide),
      mkFinTwo_aeval_mul, mkFinTwo_aeval_mul, mkFinTwo_aeval_mul]
  have hrep : mgoSpecPSLRep r hr ex2Word =
      mkFinTwo
        (Polynomial.aeval r ((B ^ 5) 0 0)) (Polynomial.aeval r ((B ^ 5) 0 1))
        (Polynomial.aeval r ((B ^ 5) 1 0)) (Polynomial.aeval r ((B ^ 5) 1 1))
        (by
          have hdet5 : Polynomial.aeval r ((B ^ 5) 0 0) * Polynomial.aeval r ((B ^ 5) 1 1) -
              Polynomial.aeval r ((B ^ 5) 0 1) * Polynomial.aeval r ((B ^ 5) 1 0) = r ^ 65 := by
            have h := congrArg (Polynomial.aeval r) (Matrix.det_pow B 5)
            rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_pow, hdetB,
              map_pow, Polynomial.aeval_X, ← pow_mul] at h
            exact h
          rw [hdet5]; exact (pow_ne_zero 65 hr).isUnit) := by
    rw [ex2Word, map_pow]
    have hword :
        mgoSpecPSLRep r hr (pslT ^ 2 * pslS * pslT ^ 3 * pslS * pslT ^ 5 * pslS * pslT ^ 7 * pslS) =
          (specT r hr ^ 2 * specS r hr) * (specT r hr ^ 3 * specS r hr) *
            (specT r hr ^ 5 * specS r hr) * (specT r hr ^ 7 * specS r hr) := by
      simp only [map_mul, map_pow, mgoSpecPSLRep_pslT, mgoSpecPSLRep_pslS, mul_assoc]
    have hpow5G {G : Type} [Monoid G] (x : G) : x ^ 5 = x * (x * (x * (x * x))) := by
      rw [show (5 : ℕ) = 1 + (1 + (1 + (1 + 1))) by rfl, pow_add, pow_add, pow_add, pow_add,
        pow_one]
    rw [hword, hB]
    conv_lhs => rw [hpow5G]
    simp_rw [hpow5G B]
    rw [mkFinTwo_aeval_mul, mkFinTwo_aeval_mul, mkFinTwo_aeval_mul, mkFinTwo_aeval_mul]
  obtain ⟨h01, h10, hdiag⟩ := ex2Mat_divisibility
  rw [hrep, mkFinTwo_def, _root_.Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries]
  simp only [Matrix.GeneralLinearGroup.coe_mkFinTwo, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hfac_eval :
      Polynomial.aeval r
        ((Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
          ex2PalindromicPoly) = 0 := by
    simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one]
    exact hfac
  have h01r : Polynomial.aeval r ((B ^ 5) 0 1) = 0 := by
    have := congrArg (Polynomial.aeval r) h01
    rw [map_mul, hfac_eval, zero_mul] at this
    exact this
  have h10r : Polynomial.aeval r ((B ^ 5) 1 0) = 0 := by
    have := congrArg (Polynomial.aeval r) h10
    rw [map_mul, hfac_eval, zero_mul] at this
    exact this
  have hdiagr : Polynomial.aeval r ((B ^ 5) 0 0) = Polynomial.aeval r ((B ^ 5) 1 1) := by
    have := congrArg (Polynomial.aeval r) hdiag
    rw [map_sub, map_mul, hfac_eval, zero_mul, sub_eq_zero] at this
    exact this
  exact ⟨h01r, h10r, hdiagr⟩

/-- Example 2 (`line 1270`): `Ψ_r(ex2Word) = 1` at the fifth roots of unity
`r = exp(2π i m / 5)` (`1 ≤ m ≤ 4`). -/
theorem mgoSpecPSLRep_ex2Word_eq_one_of_cyclotomic5 {r : ℂ} (hr : r ≠ 0)
    (hcyc5 : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = 0) :
    mgoSpecPSLRep r hr ex2Word = 1 :=
  mgoSpecPSLRep_ex2Word_eq_one_of_factor_eq_zero hr (by rw [hcyc5, zero_mul])

/-- Example 2 (`line 1273`): `Ψ_r(ex2Word) = 1` at every complex root `r` of
`ex2PalindromicPoly`. -/
theorem mgoSpecPSLRep_ex2Word_eq_one_of_root_palindromic {r : ℂ} (hr : r ≠ 0)
    (hroot : Polynomial.aeval r ex2PalindromicPoly = 0) :
    mgoSpecPSLRep r hr ex2Word = 1 :=
  mgoSpecPSLRep_ex2Word_eq_one_of_factor_eq_zero hr (by rw [hroot, mul_zero])

private def ex2PalindromicCoeffs : Fin 49 → ℤ :=
  ![1, 11, 66, 286, 997, 2960, 7743, 18246, 39342, 78517, 146316, 256331,
    424464, 667281, 999418, 1430283, 1960540, 2579098, 3261413, 3969776, 4655997,
    5266354, 5748204, 6057177, 6163639, 6057177, 5748204, 5266354, 4655997, 3969776,
    3261413, 2579098, 1960540, 1430283, 999418, 667281, 424464, 256331, 146316,
    78517, 39342, 18246, 7743, 2960, 997, 286, 66, 11, 1]

private lemma ex2PalindromicPoly_eq_sum :
    ex2PalindromicPoly = ∑ i : Fin 49, Polynomial.monomial i (ex2PalindromicCoeffs i) := by
  simp only [ex2PalindromicPoly, ex2PalindromicCoeffs, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_ofNat, map_one]
  ring

private lemma ex2PalindromicPoly_coeff (k : ℕ) :
    ex2PalindromicPoly.coeff k =
      if h : k < 49 then ex2PalindromicCoeffs ⟨k, h⟩ else 0 := by
  rw [ex2PalindromicPoly_eq_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hne
      have hne' : (b : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun b _ ↦ by
      simp only [Finsupp.single_apply]
      exact ite_eq_right fun h ↦ absurd (h ▸ b.2) hk

/-- Example 2 (`line 1271`): `ex2PalindromicPoly` is palindromic (`P.reverse = P`). -/
theorem ex2PalindromicPoly_reverse :
    ex2PalindromicPoly.reverse = ex2PalindromicPoly := by
  have hdeg : ex2PalindromicPoly.natDegree = 48 := by
    simp only [ex2PalindromicPoly]
    compute_degree!
  ext n
  rw [Polynomial.coeff_reverse, hdeg]
  rcases le_or_gt n 48 with hn48 | hgt
  · have h48 : 48 - n < 49 := by omega
    have hn49 : n < 49 := by omega
    rw [Polynomial.revAt_le hn48, ex2PalindromicPoly_coeff, ex2PalindromicPoly_coeff,
      dite_eq_left h48, dite_eq_left hn49]
    interval_cases n <;> rfl
  · change ex2PalindromicPoly.coeff (if n ≤ 48 then 48 - n else n) = ex2PalindromicPoly.coeff n
    rw [ite_eq_right (not_le.mpr hgt)]

/-- Example 2 (`line 1272`): `ex2PalindromicPoly` has no real roots (`P(x) > 0` for all `x : ℝ`). -/
theorem ex2PalindromicPoly_pos_real (x : ℝ) :
    0 < Polynomial.eval x (ex2PalindromicPoly.map (Int.castRingHom ℝ)) := by
  let P : Polynomial ℝ := ex2PalindromicPoly.map (Int.castRingHom ℝ)
  have hdegZ : ex2PalindromicPoly.natDegree = 48 := by
    simp only [ex2PalindromicPoly]
    compute_degree!
  have hdeg : P.natDegree = 48 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ))
      ex2PalindromicPoly, hdegZ]
  rcases le_or_gt 0 x with hx_nonneg | hx_neg
  · have hcoeff_nonneg : ∀ i : Fin 49, 0 ≤ ex2PalindromicCoeffs i := by
      intro i
      fin_cases i <;> decide
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ']
    have h0 : 0 < P.coeff 0 := by
      simp [P, ex2PalindromicPoly_coeff, ex2PalindromicCoeffs]
    have hrest : 0 ≤ ∑ k ∈ Finset.range 48, P.coeff (k + 1) * x ^ (k + 1) := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      have hk48 : k < 48 := Finset.mem_range.mp hk
      have hc : 0 ≤ P.coeff (k + 1) := by
        have hk49 : k + 1 < 49 := by omega
        rw [Polynomial.coeff_map, ex2PalindromicPoly_coeff, dite_eq_left hk49]
        exact Int.cast_nonneg (hcoeff_nonneg ⟨k + 1, hk49⟩)
      exact mul_nonneg hc (pow_nonneg hx_nonneg _)
    linarith
  · have hx0 : x ≠ 0 := hx_neg.ne
    let s : ℝ := -((x + 1) ^ 2) / x
    have hs_nonneg : 0 ≤ s :=
      div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr (sq_nonneg _), hx_neg.le⟩)
    let R : ℝ :=
      (1 - 108 * s ^ 2 + 4826 * s ^ 4) +
        s ^ 3 * (882 - 10085 * s ^ 2 + 546178 * s ^ 4) +
        s ^ 4 * (100 - 29981 * s ^ 2 + 3805783 * s ^ 4) +
        (12748979 * s ^ 9 + 27877757 * s ^ 10 + 44067902 * s ^ 11 + 52908193 * s ^ 12 +
          49587034 * s ^ 13 + 36852211 * s ^ 14 + 21895557 * s ^ 15 + 10426810 * s ^ 16 +
          3970157 * s ^ 17 + 1199661 * s ^ 18 + 283764 * s ^ 19 + 51387 * s ^ 20 +
          6875 * s ^ 21 + 640 * s ^ 22 + 37 * s ^ 23 + s ^ 24)
    have hid : P.eval x = x ^ 24 * R := by
      dsimp [P, ex2PalindromicPoly, R, s]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_ofNat]
      field_simp [hx0]
      ring
    have hq1 : 0 < 1 - 108 * s ^ 2 + 4826 * s ^ 4 := by
      nlinarith [sq_nonneg (1 - 54 * s ^ 2), sq_nonneg (s ^ 2)]
    have hq2 : 0 ≤ 882 - 10085 * s ^ 2 + 546178 * s ^ 4 := by
      nlinarith [sq_nonneg (882 - (10085 / 2 : ℝ) * s ^ 2), sq_nonneg (s ^ 2)]
    have hq3 : 0 ≤ 100 - 29981 * s ^ 2 + 3805783 * s ^ 4 := by
      nlinarith [sq_nonneg (100 - (29981 / 2 : ℝ) * s ^ 2), sq_nonneg (s ^ 2)]
    have htail : 0 ≤ 12748979 * s ^ 9 + 27877757 * s ^ 10 + 44067902 * s ^ 11 +
        52908193 * s ^ 12 + 49587034 * s ^ 13 + 36852211 * s ^ 14 + 21895557 * s ^ 15 +
        10426810 * s ^ 16 + 3970157 * s ^ 17 + 1199661 * s ^ 18 + 283764 * s ^ 19 +
        51387 * s ^ 20 + 6875 * s ^ 21 + 640 * s ^ 22 + 37 * s ^ 23 + s ^ 24 := by
      positivity
    have hR_pos : 0 < R := by
      dsimp [R]
      have ht2 : 0 ≤ s ^ 3 * (882 - 10085 * s ^ 2 + 546178 * s ^ 4) :=
        mul_nonneg (pow_nonneg hs_nonneg 3) hq2
      have ht3 : 0 ≤ s ^ 4 * (100 - 29981 * s ^ 2 + 3805783 * s ^ 4) :=
        mul_nonneg (pow_nonneg hs_nonneg 4) hq3
      linarith
    have hx24 : 0 < x ^ 24 := by
      rw [show (24 : ℕ) = 12 * 2 by rfl, pow_mul]
      exact sq_pos_of_ne_zero (pow_ne_zero 12 hx0)
    rw [hid]
    exact mul_pos hx24 hR_pos

/-- Example 2 (`line 1273`): `ex2PalindromicPoly` has at least one nonzero complex root. -/
theorem exists_root_ex2PalindromicPoly :
    ∃ r : ℂ, r ≠ 0 ∧ Polynomial.aeval r ex2PalindromicPoly = 0 := by
  have hnd : ex2PalindromicPoly.natDegree = 48 := by
    simp only [ex2PalindromicPoly]
    compute_degree!
  have hdeg : ex2PalindromicPoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (fun h ↦ by simp [h] at hnd), hnd]
    decide
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_aeval_eq_zero (k := ℂ) ex2PalindromicPoly hdeg
  refine ⟨r, fun hr0 ↦ ?_, hr_root⟩
  rw [hr0] at hr_root
  simp [ex2PalindromicPoly] at hr_root

/-- Example 2 (`lines 1277–1278`): whenever `r ≠ 0` is not a root of unity, `PSL₂(ℤ, q = r)` is
infinite (via Proposition 4.2, since `T_r` has infinite order). -/
theorem infinite_mgoSpecPSLImage_of_not_root_of_unity {r : ℂ} (hr : r ≠ 0)
    (hroot : ∀ m : ℕ, 1 ≤ m → r ^ m ≠ 1) :
    Infinite (mgoSpecPSLImage r hr) := by
  let gT : mgoSpecPSLImage r hr :=
    ⟨specT r hr, mgoSpecPSLImage_eq_closure r hr ▸ Subgroup.subset_closure (by simp)⟩
  refine Infinite.of_injective (fun m : ℕ ↦ gT ^ m) fun a b hab ↦ ?_
  wlog hle : a ≤ b generalizing a b
  · exact (this b a hab.symm (Nat.le_of_not_ge hle)).symm
  dsimp only at hab
  have hba : gT ^ (b - a) * gT ^ a = 1 * gT ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hle, hab, one_mul]
  have hpow1 : gT ^ (b - a) = 1 := mul_right_cancel hba
  have hspec1 : (specT r hr) ^ (b - a) = 1 := by
    simpa [gT] using congrArg Subtype.val hpow1
  by_contra hne
  exact hroot (b - a) (by omega) ((specT_pow_eq_one_iff hr (by omega)).mp hspec1).2

end ModularGroup

end Papers.arxiv_2509_06036
