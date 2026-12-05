module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.AppendixB.CaseN2EvenReduce

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Appendix B.3: `N = 2` Even Real-Zeros Theorems and Sharpness Counterexamples

Formalizes the main `N = 2` even real-zeros theorems (`caseN2Even_ker_roots_real_via_reduction`,
`caseN2Even_ker_roots_real`, `caseN2Even_intervalFourier_roots_real`), the active non-vacuity
witness `exists_active_caseN2Even`, and the strict-positivity / kernel-dimension sharpness
counterexamples (`not_caseN2Even_of_ker_dim_gt_one`, `not_caseN2Even_of_weak_posSemidef`) from
Appendix B.3 of Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of
the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`, lines 1937–1975).

## Main declarations

- **Main `N = 2` even real-zeros theorems & non-vacuity witness**:
  `caseN2Even_ker_roots_real_via_reduction`, `caseN2Even_ker_roots_real`,
  `caseN2Even_intervalFourier_roots_real`, `exists_active_caseN2Even`.
- **Sharpness counterexamples**: `not_caseN2Even_of_ker_dim_gt_one`,
  `not_caseN2Even_of_weak_posSemidef`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, lines 1937–1975.

## Formalization notes

`not_caseN2Even_of_weak_posSemidef` witnesses why strict `dim ker(μ) = 1` (not merely `μ ≥ 0` /
weak `≥ 0` in conditions (1)–(4)) is required for real zeros.
-/

public section

noncomputable section

open Complex Matrix
open scoped Real

namespace Papers.arxiv_2511_23257.AppendixB

open Papers.arxiv_2511_23257

private lemma sqrt2_pos'' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt2_ne0'' : Real.sqrt 2 ≠ 0 := sqrt2_pos''.ne'
private lemma sqrt2_sq'' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt2_pow_three'' : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  rw [pow_succ, sqrt2_sq'']
private lemma sqrt2_pow_four'' : Real.sqrt 2 ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sqrt2_sq'']; norm_num
private lemma sqrt2_pow_five'' : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
  rw [pow_succ, sqrt2_pow_four'']
private lemma one_lt_sqrt2'' : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma sqrt2_lt_two'' : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma fin5EquivIcc2_symm_val (i : IccInt 2) :
    ((fin5EquivIcc2.symm i : Fin 5) : ℤ) = (i : ℤ) + 2 := by
  rcases i with ⟨k, hk⟩
  have h1 := (Finset.mem_Icc.mp hk).1
  have h2 := (Finset.mem_Icc.mp hk).2
  norm_num at h1 h2
  interval_cases k <;> rfl

private lemma fin5EquivIcc2_symm_neg (i : IccInt 2) :
    fin5EquivIcc2.symm (negIccInt i) = ⟨4 - (fin5EquivIcc2.symm i).1, by omega⟩ := by
  ext
  have hi := fin5EquivIcc2_symm_val i
  have hni := fin5EquivIcc2_symm_val (negIccInt i)
  rw [negIccInt_val] at hni
  dsimp only
  zify
  rw [Nat.cast_sub (by have := (fin5EquivIcc2.symm i).isLt; omega)]
  omega

/-! ### 4. Main `N = 2` even real-zeros theorems and strict-positivity counterexamples -/

/-- Appendix B.3 explicit reduction proof of real zeros for `N = 2` even kernel vectors
with nonzero components `u, v, w ≠ 0`. -/
theorem caseN2Even_ker_roots_real_via_reduction {a b y z t u v w : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hpsd : (mu5 a b y z t).PosSemidef)
    (hker : Module.finrank ℝ (LinearMap.ker (mu5 a b y z t).mulVecLin) = 1)
    (hsig : sigma5 a b y z t *ᵥ ![u, v, w] = 0) :
    ∀ s : ℂ, polyP5 u v w s = 0 → s.im = 0 := by
  let u' := u / w
  let v' := v / w
  have hu' : u' ≠ 0 := div_ne_zero hu hw
  have hv' : v' ≠ 0 := div_ne_zero hv hw
  have hvec : w⁻¹ • ![u, v, w] = ![u', v', 1] := by
    ext i; fin_cases i <;> simp [u', v', div_eq_inv_mul, inv_mul_cancel₀ hw]
  have hsig' : sigma5 a b y z t *ᵥ ![u', v', 1] = 0 := by
    rw [← hvec, Matrix.mulVec_smul, hsig, smul_zero]
  obtain ⟨hy, hz, ht⟩ := (sigma5_mulVec_eq_zero_iff_K hu' hv' one_ne_zero).mp hsig'
  have h4 := (strictPos_mu5_of_K_iff (a := a) (b := b) hu' hv' one_ne_zero).mp
    ⟨by rwa [← hy, ← hz, ← ht], by rwa [← hy, ← hz, ← ht]⟩
  have hred := (positivityReductionEven_iff hu' hv').mp ⟨a, b, h4⟩
  have hreal' := (positivityReductionEven_implies_real_roots hred).2.2
  intro s hs
  have hscale : polyP5 u v w s = (w : ℂ) * polyP5 u' v' 1 s := by
    simp only [polyP5_def, u', v', Complex.ofReal_div, Complex.ofReal_one]
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    field_simp [hwC]
  rw [hscale, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr hw)] at hs
  exact hreal' s hs

/-- Full `N = 2` even real-zeros theorem for any nonzero `ξ = u e_1 + v e_2 + w e_3 ∈ ker μ`
(including degenerate boundary cases `u = 0 ∨ v = 0 ∨ w = 0`), proved via the `N = 2`
spectral-action matrix realization (`mu5_eq_specActionMatrix`) and `finmain_i`. -/
theorem caseN2Even_ker_roots_real {a b y z t u v w : ℝ} (huvw : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (hpsd : (mu5 a b y z t).PosSemidef)
    (hker : Module.finrank ℝ (LinearMap.ker (mu5 a b y z t).mulVecLin) = 1)
    (hsig : sigma5 a b y z t *ᵥ ![u, v, w] = 0) :
    ∀ s : ℂ, polyP5 u v w s = 0 → s.im = 0 := by
  let e : IccInt 2 ≃ Fin 5 := fin5EquivIcc2.symm
  let aVec : IccInt 2 → ℝ := ![t + z, t + y, t, t + y, t + z] ∘ e
  let bVec : IccInt 2 → ℝ := ![-b, -a, 0, a, b] ∘ e
  let Q := specActionMatrix (diracSpec 2) aVec bVec
  let ξ : IccInt 2 → ℝ := evenXi5 u v w ∘ e
  have hQ_eq : Q = (mu5 a b y z t).submatrix e e := (mu5_eq_specActionMatrix a b y z t).symm
  have hsub (j k : IccInt 2) : Q j k = mu5 a b y z t (e j) (e k) := by rw [hQ_eq]; rfl
  have hb_odd : ∀ i : IccInt 2, bVec (negIccInt i) = -bVec i := fun i ↦ by
    dsimp only [bVec, Function.comp_apply]
    change ![-b, -a, 0, a, b] (fin5EquivIcc2.symm (negIccInt i)) =
      - ![-b, -a, 0, a, b] (fin5EquivIcc2.symm i)
    rw [fin5EquivIcc2_symm_neg]
    have hidx : ∀ idx : Fin 5,
        ![-b, -a, 0, a, b] ⟨4 - idx.1, by have := idx.isLt; omega⟩ = -![-b, -a, 0, a, b] idx :=
      fun idx ↦ by fin_cases idx <;> norm_num
    exact hidx (fin5EquivIcc2.symm i)
  have hQ_psd : Q.PosSemidef := by rw [hQ_eq]; exact hpsd.submatrix e
  have hQ_ker : Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 1 := by
    let eqv : LinearMap.ker Q.mulVecLin ≃ₗ[ℝ] LinearMap.ker (mu5 a b y z t).mulVecLin :=
      { toFun := fun x ↦ ⟨x.1 ∘ e.symm, by
          have hx := LinearMap.mem_ker.mp x.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext i
          have hxi := congrFun hx (e.symm i)
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hxi
          simp only [hsub, Equiv.apply_symm_apply] at hxi
          rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← e.sum_comp]
          simpa [Function.comp_apply] using hxi⟩
        invFun := fun yv ↦ ⟨yv.1 ∘ e, by
          have hy := LinearMap.mem_ker.mp yv.2
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext i
          have hyi := congrFun hy (e i)
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
            ← e.sum_comp] at hyi
          rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
          simpa [hsub, Function.comp_apply] using hyi⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp)
        right_inv := fun yv ↦ Subtype.ext (funext fun i ↦ by simp) }
    rw [LinearEquiv.finrank_eq eqv, hker]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have h2 : ξ (e.symm 2) = 0 := congrFun h0 _
    have h1 : ξ (e.symm 1) = 0 := congrFun h0 _
    have h0' : ξ (e.symm 0) = 0 := congrFun h0 _
    simp only [ξ, Function.comp_apply, e.apply_symm_apply, evenXi5_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h2 h1 h0'
    rcases huvw with hu | hv | hw
    · exact hu h2
    · exact hv (by exact (div_eq_zero_iff.mp h1).resolve_right sqrt2_ne0'')
    · exact hw (by exact (div_eq_zero_iff.mp h0').resolve_right sqrt2_ne0'')
  have hξ_ker : Q *ᵥ ξ = 0 := by
    have hmu : mu5 a b y z t *ᵥ evenXi5 u v w = 0 := by
      have h0 := mu5_mulVec_decomp a b y z t ![u, v, w] 0
      simp only [evenBasis5_mulVec, hsig, Matrix.mulVec_zero, add_zero] at h0
      exact h0
    ext i
    have hi := congrFun hmu (e i)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← e.sum_comp] at hi
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simpa [hsub, ξ, Function.comp_apply] using hi
  have hξ_even : gradingMap 2 *ᵥ ξ = ξ := by
    ext i
    rw [gradingMap_mulVec_apply]
    dsimp only [ξ, Function.comp_apply]
    change evenXi5 u v w (fin5EquivIcc2.symm (negIccInt i)) =
      evenXi5 u v w (fin5EquivIcc2.symm i)
    rw [fin5EquivIcc2_symm_neg]
    have hidx : ∀ idx : Fin 5,
        evenXi5 u v w ⟨4 - idx.1, by have := idx.isLt; omega⟩ = evenXi5 u v w idx :=
      fun idx ↦ by fin_cases idx <;> rfl
    exact hidx (fin5EquivIcc2.symm i)
  have hfin := finmain_i hb_odd hQ_psd hQ_ker hξ_ne hξ_ker hξ_even
  intro s hs
  rw [polyP5_eq_lagrange5] at hs
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hlag_scale :
      lagrange5 (evenXi5 u v w) s =
        (2 * (Real.pi : ℂ)) ^ 4 * lagrangeKernelPoly (diracSpec 2) ξ (s / (2 * Real.pi)) := by
    rw [lagrange5_def, lagrangeKernelPoly_def, ← e.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcard : (Finset.univ.erase i : Finset (IccInt 2)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),
        show (Finset.univ : Finset (IccInt 2)).card = 5 from by decide]
    have hprod :
        ∏ j ∈ Finset.univ.erase (e i), (s - 2 * Real.pi * ((j : ℤ) - 2)) =
          (2 * (Real.pi : ℂ)) ^ 4 *
            ∏ j ∈ Finset.univ.erase i, ((diracSpec 2 j : ℂ) - s / (2 * Real.pi)) := by
      have himg : Finset.image e (Finset.univ.erase i) = Finset.univ.erase (e i) := by
        ext x; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨by rintro ⟨j, hj, rfl⟩; exact fun heq ↦ hj (e.injective heq),
          fun hx ↦ ⟨e.symm x, fun heq ↦ hx (by rw [← heq, e.apply_symm_apply]),
            e.apply_symm_apply x⟩⟩
      rw [← himg, Finset.prod_image (fun _ _ _ _ h ↦ e.injective h)]
      conv_rhs => rw [show (2 * (Real.pi : ℂ)) ^ 4 = (-2 * (Real.pi : ℂ)) ^ 4 by ring,
        ← hcard, ← Finset.prod_const]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj_eq : ((((e j : Fin 5) : ℤ) : ℂ) - 2) = ((j : ℤ) : ℂ) := by
        exact_mod_cast (by linarith [fin5EquivIcc2_symm_val j] : ((e j : Fin 5) : ℤ) - 2 = j)
      rw [hj_eq, diracSpec_apply]; push_cast; field_simp [h2pi]; ring
    rw [show ξ i = evenXi5 u v w (e i) from rfl, hprod]
    ring
  rw [hlag_scale, mul_eq_zero, or_iff_right (pow_ne_zero 4 h2pi)] at hs
  have him0 := hfin (s / (2 * Real.pi)) hs
  have hmul : s = ((2 * Real.pi : ℝ) : ℂ) * (s / (2 * Real.pi)) := by
    push_cast; field_simp [h2pi]
  rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him0, mul_zero, zero_mul,
    add_zero]

/-- All complex zeros of `intervalFourier 2 (evenXi5 u v w)` are real under the hypotheses of
`caseN2Even_ker_roots_real`. -/
theorem caseN2Even_intervalFourier_roots_real {a b y z t u v w : ℝ}
    (huvw : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) (hpsd : (mu5 a b y z t).PosSemidef)
    (hker : Module.finrank ℝ (LinearMap.ker (mu5 a b y z t).mulVecLin) = 1)
    (hsig : sigma5 a b y z t *ᵥ ![u, v, w] = 0) :
    ∀ s : ℂ, intervalFourier 2 (evenXi5 u v w) s = 0 → s.im = 0 := by
  refine intervalFourier_roots_real_of_lagrange fun s hs ↦
    caseN2Even_ker_roots_real huvw hpsd hker hsig s ?_
  rw [polyP5_eq_lagrange5]; exact hs

/-- Sharpness witness 1 (`a = b = 0`): dropping `dim ker(μ) = 1` (`mu5 0 0 1 0 0`,
`dim ker = 3`) allows `e_1 - e_3` in the kernel while `polyP5 1 0 (-1)` has a non-real root. -/
theorem not_caseN2Even_of_ker_dim_gt_one :
    (mu5 0 0 1 0 0).PosSemidef ∧
      Module.finrank ℝ (LinearMap.ker (mu5 0 0 1 0 0).mulVecLin) ≠ 1 ∧
      sigma5 0 0 1 0 0 *ᵥ ![1, 0, -1] = 0 ∧
      ∃ s₀ : ℂ, polyP5 1 0 (-1) s₀ = 0 ∧ s₀.im ≠ 0 := by
  have hpsd : (mu5 0 0 1 0 0).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (mu5_isHermitian _ _ _ _ _) fun x ↦ ?_
    have hq : star x ⬝ᵥ (mu5 0 0 1 0 0 *ᵥ x) = x 1 ^ 2 + x 3 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, mu5_def]; ring
    rw [hq]; positivity
  have hdim : Module.finrank ℝ (LinearMap.ker (mu5 0 0 1 0 0).mulVecLin) ≠ 1 := by
    have hge2 : 2 ≤ Module.finrank ℝ (LinearMap.ker (mu5 0 0 1 0 0).mulVecLin) := by
      let v1 : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
      let v2 : Fin 5 → ℝ := ![0, 0, 1, 0, 0]
      have hv1 : v1 ∈ LinearMap.ker (mu5 0 0 1 0 0).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, mu5_def, v1]
      have hv2 : v2 ∈ LinearMap.ker (mu5 0 0 1 0 0).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, mu5_def, v2]
      let f : (Fin 2 → ℝ) →ₗ[ℝ] LinearMap.ker (mu5 0 0 1 0 0).mulVecLin :=
        { toFun := fun c ↦ c 0 • ⟨v1, hv1⟩ + c 1 • ⟨v2, hv2⟩
          map_add' := fun _ _ ↦ Subtype.ext (by ext i; simp; ring)
          map_smul' := fun _ _ ↦ Subtype.ext (by ext i; simp; ring) }
      have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun c hc ↦ by
        have h0 := congrFun (congrArg Subtype.val hc) 0
        have h2 := congrFun (congrArg Subtype.val hc) 2
        simp [f, v1, v2] at h0 h2
        ext i; fin_cases i <;> simp [h0, h2]
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hsig : sigma5 0 0 1 0 0 *ᵥ ![1, 0, -1] = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sigma5_def]
  let A : ℝ := 1 - Real.sqrt 2
  let B : ℝ := 5 - Real.sqrt 2
  let C : ℝ := 4
  let D : ℝ := 11 + 6 * Real.sqrt 2
  have hA : A < 0 := sub_neg.mpr one_lt_sqrt2''
  have hD : 0 < D := by positivity [sqrt2_pos'']
  have hBD : 0 < B + Real.sqrt D := add_pos (by linarith [sqrt2_lt_two'']) (Real.sqrt_pos.mpr hD)
  let t₀ : ℝ := (B + Real.sqrt D) / (2 * A)
  have ht₀ : t₀ < 0 := div_neg_of_pos_of_neg hBD (by linarith)
  let r : ℝ := -(4 * Real.pi ^ 2 * t₀)
  have hr : 0 < r := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) ht₀)
  let s₀ : ℂ := Real.sqrt r * Complex.I
  have hs₀_sq : s₀ ^ 2 = ((4 * Real.pi ^ 2 * t₀ : ℝ) : ℂ) := by
    simp only [s₀, mul_pow, Complex.I_sq, mul_neg, mul_one, ← Complex.ofReal_pow,
      Real.sq_sqrt hr.le]
    dsimp [r]; push_cast; ring
  have hquad : A * t₀ ^ 2 - B * t₀ + C = 0 := by
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
    dsimp [t₀]; field_simp [hA.ne]
    nlinarith [hsqD, sqrt2_sq'', show A = 1 - Real.sqrt 2 from rfl,
      show B = 5 - Real.sqrt 2 from rfl, show C = 4 from rfl,
      show D = 11 + 6 * Real.sqrt 2 from rfl]
  have hs₀_root : polyP5 1 0 (-1) s₀ = 0 := by
    have hpoly : polyP5 1 0 (-1) s₀ =
        16 * (Real.pi : ℂ) ^ 4 * (((A : ℂ) * (t₀ : ℂ) ^ 2 - (B : ℂ) * (t₀ : ℂ) + (C : ℂ))) := by
      rw [polyP5_def, show s₀ ^ 4 = (s₀ ^ 2) ^ 2 by ring, hs₀_sq]; dsimp [A, B, C]; push_cast; ring
    rw [hpoly, show ((A : ℂ) * (t₀ : ℂ) ^ 2 - (B : ℂ) * (t₀ : ℂ) + (C : ℂ)) = 0 from by
      exact_mod_cast hquad, mul_zero]
  have hs₀_im : s₀.im ≠ 0 := by
    have him : s₀.im = Real.sqrt r := by simp [s₀]
    rw [him]; exact (Real.sqrt_pos.mpr hr).ne'
  exact ⟨hpsd, hdim, hsig, s₀, hs₀_root, hs₀_im⟩

/-- Sharpness witness 2 (weak PSD `≥ 0`): `μ(1, -1, 5/2, 1, 1/2)` is rank-2 PSD with all four
positivity conditions nonnegative (`cond1 = 4`, `cond2 = 0`, `cond3 = 11/2`, `cond4 = 0`), yet
`(-√2, 1, 1) ∈ ker σ` gives the non-real root `2√2 π i` of `polyP5 (-√2) 1 1`. -/
theorem not_caseN2Even_of_weak_posSemidef :
    (mu5 1 (-1) (5 / 2) 1 (1 / 2)).PosSemidef ∧
      sigma5 1 (-1) (5 / 2) 1 (1 / 2) *ᵥ ![-Real.sqrt 2, 1, 1] = 0 ∧
      0 < cond1TraceAlpha 1 (-1) (-Real.sqrt 2) 1 1 ∧
      cond2DetAlpha 1 (-1) (-Real.sqrt 2) 1 1 = 0 ∧
      0 < cond3TraceSigma 1 (-1) (-Real.sqrt 2) 1 1 ∧
      cond4MinorsSigma 1 (-1) (-Real.sqrt 2) 1 1 = 0 ∧
      polyP5 (-Real.sqrt 2) 1 1 (2 * Real.sqrt 2 * Real.pi * Complex.I) = 0 ∧
      (2 * Real.sqrt 2 * Real.pi * Complex.I : ℂ).im ≠ 0 := by
  have hpsd : (mu5 1 (-1) (5 / 2) 1 (1 / 2)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (mu5_isHermitian _ _ _ _ _) fun x ↦ ?_
    have hq : 2 * (star x ⬝ᵥ (mu5 1 (-1) (5 / 2) 1 (1 / 2) *ᵥ x)) =
        2 * (x 0 - x 1 + x 3 - x 4) ^ 2 + (x 0 - 2 * x 1 - x 2 - 2 * x 3 + x 4) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, mu5_def]; ring
    have hnn : 0 ≤ 2 * (star x ⬝ᵥ (mu5 1 (-1) (5 / 2) 1 (1 / 2) *ᵥ x)) := by
      rw [hq]; positivity
    linarith
  have hsig : sigma5 1 (-1) (5 / 2) 1 (1 / 2) *ᵥ ![-Real.sqrt 2, 1, 1] = 0 := by
    have hs0 := sqrt2_ne0''; have hs2 := sqrt2_sq''
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sigma5_def]
      field_simp; ring_nf; norm_num [hs2]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sigma5_def]
      field_simp; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sigma5_def]
      field_simp; ring
  have hc1 : 0 < cond1TraceAlpha 1 (-1) (-Real.sqrt 2) 1 1 := by
    rw [cond1TraceAlpha_eq]; ring_nf; rw [sqrt2_sq'']; norm_num
  have hc2 : cond2DetAlpha 1 (-1) (-Real.sqrt 2) 1 1 = 0 := by
    rw [cond2DetAlpha_eq]; ring_nf; rw [sqrt2_sq'']; norm_num
  have hc3 : 0 < cond3TraceSigma 1 (-1) (-Real.sqrt 2) 1 1 := by
    rw [cond3TraceSigma_eq]; field_simp [sqrt2_ne0'']; ring_nf; rw [sqrt2_sq'']; norm_num
  have hc4 : cond4MinorsSigma 1 (-1) (-Real.sqrt 2) 1 1 = 0 := by
    rw [cond4MinorsSigma_eq]; ring_nf
  have hroot : polyP5 (-Real.sqrt 2) 1 1 (2 * Real.sqrt 2 * Real.pi * Complex.I) = 0 := by
    rw [polyP5_def]
    have hs2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by exact_mod_cast sqrt2_sq''
    have hs3 : ((Real.sqrt 2 : ℂ) ^ 3) = 2 * Real.sqrt 2 := by exact_mod_cast sqrt2_pow_three''
    have hs4 : ((Real.sqrt 2 : ℂ) ^ 4) = 4 := by exact_mod_cast sqrt2_pow_four''
    have hs5 : ((Real.sqrt 2 : ℂ) ^ 5) = 4 * Real.sqrt 2 := by exact_mod_cast sqrt2_pow_five''
    ring_nf; rw [Complex.I_sq, show (Complex.I : ℂ) ^ 4 = 1 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num]
    ring_nf; push_cast; simp only [hs2, hs3, hs4, hs5]; ring
  have him : (2 * Real.sqrt 2 * Real.pi * Complex.I : ℂ).im ≠ 0 := by
    simp [Complex.mul_im]
  exact ⟨hpsd, hsig, hc1, hc2, hc3, hc4, hroot, him⟩

/-- Non-vacuity witness for the `N = 2` even kernel hypotheses at `(a, b) = (0, -1)` and
`(u, v, w) = (1, 1, 1)`. -/
theorem exists_active_caseN2Even :
    ∃ a b y z t u v w : ℝ, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ (mu5 a b y z t).PosSemidef ∧
      Module.finrank ℝ (LinearMap.ker (mu5 a b y z t).mulVecLin) = 1 ∧
      sigma5 a b y z t *ᵥ ![u, v, w] = 0 ∧
      (∀ s : ℂ, polyP5 u v w s = 0 → s.im = 0) ∧
      (∀ s : ℂ, intervalFourier 2 (evenXi5 u v w) s = 0 → s.im = 0) := by
  let y : ℝ := ySolK 0 (-1) 1 1 1
  let z : ℝ := zSolK 0 (-1) 1 1 1
  let t : ℝ := tSolK 0 (-1) 1 1 1
  have h1 : 0 < cond1TraceAlpha 0 (-1) 1 1 1 := by
    rw [cond1TraceAlpha_eq]; linarith [sqrt2_pos'']
  have h2 : 0 < cond2DetAlpha 0 (-1) 1 1 1 := by
    rw [cond2DetAlpha_eq]; ring_nf; linarith [sqrt2_pos'']
  have h3 : 0 < cond3TraceSigma 0 (-1) 1 1 1 := by
    have hs := sqrt2_pos''
    rw [cond3TraceSigma_eq]
    exact div_pos (by ring_nf; linarith) (by positivity)
  have h4 : 0 < cond4MinorsSigma 0 (-1) 1 1 1 := by
    rw [cond4MinorsSigma_eq]; ring_nf; linarith [sqrt2_pos'']
  obtain ⟨hpsd, hker⟩ :=
    (strictPos_mu5_of_K_iff (a := 0) (b := -1) one_ne_zero one_ne_zero one_ne_zero).mpr
      ⟨h1, h2, h3, h4⟩
  have hsig : sigma5 0 (-1) y z t *ᵥ ![1, 1, 1] = 0 :=
    (sigma5_mulVec_eq_zero_iff_K one_ne_zero one_ne_zero one_ne_zero).mpr ⟨rfl, rfl, rfl⟩
  exact ⟨0, -1, y, z, t, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, hpsd, hker, hsig,
    caseN2Even_ker_roots_real (Or.inl one_ne_zero) hpsd hker hsig,
    caseN2Even_intervalFourier_roots_real (Or.inl one_ne_zero) hpsd hker hsig⟩

end Papers.arxiv_2511_23257.AppendixB
end
