module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Díaz Fuentes, J. Estrada Sarlabous, V.
   Hernández Mederos, "ConicCurv: A curvature estimation algorithm for planar polygons",
   arXiv:2503.20938v1, https://arxiv.org/abs/2503.20938. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20938.ConvexSplit
public import Papers.arxiv_2503_20938.RescaledConicCurv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Counterexamples and Non-Conic Fourth-Order Witness for `ConicCurv`

Formalization of the Section 4 (`sec:apporder`, `arXiv:2503.20938v1`) sharpness counterexamples
and non-conic `O(h ^ 4)` uniform arc-length witness for the 7-point `ConicCurv` curvature
estimator, under standard Lean axioms.

## Main declarations

* **Flat-point quartic counterexample (`κ = 0`)**: `flatQuarticCurve`, `flatQuarticCurve_def`,
  `conicCurv_flatQuartic_counterexample` — showing `s ↦ (s, s ^ 4)` is `C^∞` and regular at `0`
  with vanishing curvature, yet uniform sampling yields `conicCurv = (380 / 273) * h ^ 2` so
  `O(h ^ 3)` convergence fails for both signed and unsigned curvature.
* **Exact unit-speed quartic-phase curve**: `quarticPhaseCurve`, `quarticPhaseCurve_def`,
  `hasDerivAt_quarticPhaseCurve`, `contDiff_quarticPhaseCurve`, `norm_deriv_quarticPhaseCurve`,
  `planarSignedCurvature_quarticPhaseCurve_zero`.
* **3-point uniform arc-length counterexample**:
  `conicCurv_threePointUniformArcLength_counterexample` — showing uniform arc-length distribution of
  only the three middle points `(P_{i-1}, P_i, P_{i+1})` yields error `-(6 / 5) * h ^ 3 + O(h ^ 4)`
  and fails to be `O(h ^ 4)`.
* **Non-conic 7-point uniform arc-length witness**:
  `conicCurv_nonConic_uniformArcLength_order_four_witness` — proving `quarticPhaseCurve` does not
  lie locally on any nonsingular symmetric conic near `0`, yet symmetric uniform arc-length sampling
  achieves `O(h ^ 4)` curvature error.

## Source correspondence

* Section 4 (`sec:apporder`, Theorem 4.1, lines 553–655) of `arXiv:2503.20938v1`.

## Formalization Notes

* At a flat point `κ(P_i) = 0`, the literal `C^3` `O(h ^ 3)` claim fails on `flatQuarticCurve`.
* Uniform arc-length distribution of only the three middle points `(P_{i-1}, P_i, P_{i+1})` does not
  suffice for `O(h ^ 4)` convergence (`conicCurv_threePointUniformArcLength_counterexample`).
-/

public section

namespace Papers.arxiv_2503_20938

open Matrix Filter Topology Asymptotics
open scoped Matrix Real ContDiff InnerProductSpace EuclideanSpace

/-! ### Section 1: Flat-Point Quartic Counterexample (`κ = 0`) -/

section FlatQuartic

/-- Smooth planar quartic curve `s ↦ (s, s ^ 4)` having a flat point of vanishing curvature at
`s = 0`. -/
noncomputable def flatQuarticCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s, s ^ 4]

/-- Definitional unfolding of `flatQuarticCurve`. -/
theorem flatQuarticCurve_def (s : ℝ) :
    flatQuarticCurve s = WithLp.toLp 2 ![s, s ^ 4] := by rfl

private lemma flatQuarticCurve_eq_basis :
    flatQuarticCurve = fun s : ℝ ↦
      s • EuclideanSpace.basisFun (Fin 2) ℝ 0 + (s ^ 4) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext s i; fin_cases i <;> simp [flatQuarticCurve_def, EuclideanSpace.basisFun_apply]

private lemma hasDerivAt_flatQuarticCurve (s : ℝ) :
    HasDerivAt flatQuarticCurve (WithLp.toLp 2 ![1, 4 * s ^ 3]) s := by
  rw [flatQuarticCurve_eq_basis]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ 4) • EuclideanSpace.basisFun (Fin 2) ℝ 1)
      ((4 * s ^ 3) • EuclideanSpace.basisFun (Fin 2) ℝ 1) s := by
    convert ((hasDerivAt_id' s).pow 4).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1) using 2
    simp
  convert ((hasDerivAt_id' s).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add h1 using 1
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma planarSignedCurvature_flatQuarticCurve_zero :
    EuclideanGeometry.planarSignedCurvature flatQuarticCurve 0 = 0 := by
  have hd_eq : deriv flatQuarticCurve = fun s ↦
      (1 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (4 * s ^ 3) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := funext fun s ↦ by
    rw [(hasDerivAt_flatQuarticCurve s).deriv]
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hd2 : HasDerivAt (deriv flatQuarticCurve) (WithLp.toLp 2 ![0, 0]) 0 := by
    rw [hd_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ (4 * s ^ 3) • EuclideanSpace.basisFun (Fin 2) ℝ 1)
        ((0 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul 4).smul_const
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) using 2; simp
    convert (hasDerivAt_const (0 : ℝ) ((1 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0)).add h1
      using 1
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [EuclideanGeometry.planarSignedCurvature_def, (hasDerivAt_flatQuarticCurve 0).deriv,
    hd2.deriv, EuclideanGeometry.planarCross_def]; norm_num

private lemma signedAreaCW_quartic_neg {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    signedAreaCW (flatQuarticCurve x₁) (flatQuarticCurve x₂) (flatQuarticCurve x₃) < 0 := by
  have hfac : signedAreaCW (flatQuarticCurve x₁) (flatQuarticCurve x₂) (flatQuarticCurve x₃) =
      -((x₂ - x₁) * (x₃ - x₁) * (x₃ - x₂) *
        ((x₁ + x₂) ^ 2 + (x₁ + x₃) ^ 2 + (x₂ + x₃) ^ 2)) / 4 := by
    simp only [signedAreaCW_def, flatQuarticCurve_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hsum : 0 < (x₁ + x₂) ^ 2 + (x₁ + x₃) ^ 2 + (x₂ + x₃) ^ 2 := by
    by_contra hle
    have h1 : x₁ + x₂ = 0 := by nlinarith [sq_nonneg (x₁+x₂), sq_nonneg (x₁+x₃), sq_nonneg (x₂+x₃)]
    have h2 : x₁ + x₃ = 0 := by nlinarith [sq_nonneg (x₁+x₂), sq_nonneg (x₁+x₃), sq_nonneg (x₂+x₃)]
    linarith
  have hpos : 0 < (x₂ - x₁) * (x₃ - x₁) * (x₃ - x₂) *
      ((x₁ + x₂) ^ 2 + (x₁ + x₃) ^ 2 + (x₂ + x₃) ^ 2) / 4 := by
    have : 0 < x₂ - x₁ := sub_pos.mpr h12
    have : 0 < x₃ - x₁ := sub_pos.mpr (h12.trans h23)
    have : 0 < x₃ - x₂ := sub_pos.mpr h23
    positivity
  linarith [hfac]

private lemma flatQuarticCurve_sample_noThreeCollinear {h : ℝ} (hh : 0 < h) :
    NoThreeCollinear (fun k : Fin 7 ↦ flatQuarticCurve (((k : ℝ) - 3) * h)) := by
  intro i j k hij hjk hik hcol; rw [← signedAreaCW_eq_zero_iff_collinear] at hcol
  have hx : StrictMono (fun m : Fin 7 ↦ ((m : ℝ) - 3) * h) := fun _ _ hab ↦
    mul_lt_mul_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hab) 3) hh
  have hne : ∀ a b c : Fin 7, a < b → b < c → signedAreaCW (flatQuarticCurve (((a : ℝ) - 3) * h))
      (flatQuarticCurve (((b : ℝ) - 3) * h)) (flatQuarticCurve (((c : ℝ) - 3) * h)) ≠ 0 :=
    fun a b c hab hbc ↦ (signedAreaCW_quartic_neg (hx hab) (hx hbc)).ne
  rcases lt_or_gt_of_ne hij with hij' | hij' <;> rcases lt_or_gt_of_ne hjk with hjk' | hjk'
  · exact hne i j k hij' hjk' hcol
  · rcases lt_or_gt_of_ne hik with hik' | hik'
    · rw [signedAreaCW_swap_right] at hcol; exact hne i k j hik' hjk' (neg_eq_zero.mp hcol)
    · rw [signedAreaCW_cycle] at hcol; exact hne k i j hik' hij' hcol
  · rcases lt_or_gt_of_ne hik with hik' | hik'
    · rw [signedAreaCW_swap_left] at hcol; exact hne j i k hij' hik' (neg_eq_zero.mp hcol)
    · rw [← signedAreaCW_cycle] at hcol; exact hne j k i hjk' hik' hcol
  · rw [signedAreaCW_swap_left, signedAreaCW_cycle] at hcol
    exact hne k j i hjk' hij' (neg_eq_zero.mp hcol)

private lemma flatQuarticCurve_sample_hasConstantTurnSign {h : ℝ} (hh : 0 < h) :
    HasConstantTurnSign (List.ofFn fun k : Fin 7 ↦ flatQuarticCurve (((k : ℝ) - 3) * h)) := by
  let P : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ flatQuarticCurve (((k : ℝ) - 3) * h)
  refine ⟨1, Or.inr rfl, fun k hk ↦ ?_⟩; simp only [List.length_ofFn] at hk
  simp only [List.getElem_ofFn]
  have hx : StrictMono (fun m : Fin 7 ↦ ((m : ℝ) - 3) * h) := fun _ _ hab ↦
    mul_lt_mul_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr hab) 3) hh
  have hneg := signedAreaCW_quartic_neg
    (hx (by simp [Fin.lt_def] : (⟨k, by omega⟩ : Fin 7) < ⟨k + 1, by omega⟩))
    (hx (by simp [Fin.lt_def] : (⟨k + 1, by omega⟩ : Fin 7) < ⟨k + 2, by omega⟩))
  have hs := signedAreaCW_eq_neg_half_planarCross (P ⟨k, by omega⟩) (P ⟨k + 1, by omega⟩)
    (P ⟨k + 2, by omega⟩)
  exact turnSign_of_pos (by rw [turnIndicator_eq_planarCross]; linarith)

private lemma conicCurv_flatQuartic_val {h : ℝ} (hh : 0 < h) :
    let P : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ flatQuarticCurve (((k : ℝ) - 3) * h)
    conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) = (380 / 273) * h ^ 2 := by
  intro P; let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![h, 0], ![0, h ^ 4]]
  let P₁ : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ flatQuarticCurve ((k : ℝ) - 3)
  have hP_map : ∀ k : Fin 7, WithLp.toLp 2 (M.mulVec (P₁ k).ofLp) + 0 = P k := fun k ↦ by
    ext i; fin_cases i <;> simp only [M, P, P₁, flatQuarticCurve_def, add_zero, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hMdet : M.det = h ^ 5 := by rw [Matrix.det_fin_two]; simp [M]; ring
  have hr_sc : ∀ k₀ k₁ k₂ k₃ k₄ : Fin 7,
      let r := abfhTangentLine (P₁ k₀) (P₁ k₁) (P₁ k₂) (P₁ k₃) (P₁ k₄)
      abfhTangentLine (P k₀) (P k₁) (P k₂) (P k₃) (P k₄) =
        h ^ 15 • ![h ^ 4 * r 0, h * r 1, h ^ 5 * r 2] := fun k₀ k₁ k₂ k₃ k₄ ↦ by
    intro r; have hcov :=
      abfhTangentLine_affine_covariant M 0 (P₁ k₀) (P₁ k₁) (P₁ k₂) (P₁ k₃) (P₁ k₄)
    simp only [hP_map, hMdet] at hcov; rw [hcov]; ext i; fin_cases i <;>
      simp only [affineHomogMatrix_def, M, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.transpose_apply, PiLp.zero_apply, Pi.smul_apply, smul_eq_mul, r] <;> ring
  have hr2_1 : abfhTangentLine (P₁ 0) (P₁ 1) (P₁ 2) (P₁ 3) (P₁ 4) = ![-547200, -154080, -393120] :=
    by ext i; fin_cases i <;>
      simp [abfhTangentLine_def, projLine_apply, P₁, flatQuarticCurve_def, cross_apply] <;> norm_num
  have hr3_1 : abfhTangentLine (P₁ 1) (P₁ 2) (P₁ 3) (P₁ 4) (P₁ 5) = ![0, -30240, 0] := by
    ext i; fin_cases i <;>
      simp [abfhTangentLine_def, projLine_apply, P₁, flatQuarticCurve_def, cross_apply] <;> norm_num
  have hr4_1 : abfhTangentLine (P₁ 2) (P₁ 3) (P₁ 4) (P₁ 5) (P₁ 6) = ![547200, -154080, -393120] :=
    by ext i; fin_cases i <;>
      simp [abfhTangentLine_def, projLine_apply, P₁, flatQuarticCurve_def, cross_apply] <;> norm_num
  have hQ2 : projLineMeet (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4))
      (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5)) = WithLp.toLp 2 ![-(273 / 380) * h, 0] := by
    rw [hr_sc 0 1 2 3 4, hr_sc 1 2 3 4 5, hr2_1, hr3_1,
      projLineMeet_smul_left (pow_ne_zero 15 hh.ne'),
      projLineMeet_smul_right (pow_ne_zero 15 hh.ne')]
    ext i; fin_cases i <;> simp [projLineMeet_def, dehomog_def, cross_apply]
    · field_simp [hh.ne']; norm_num
  have hQ3 : projLineMeet (abfhTangentLine (P 1) (P 2) (P 3) (P 4) (P 5))
      (abfhTangentLine (P 2) (P 3) (P 4) (P 5) (P 6)) = WithLp.toLp 2 ![(273 / 380) * h, 0] := by
    rw [hr_sc 1 2 3 4 5, hr_sc 2 3 4 5 6, hr3_1, hr4_1,
      projLineMeet_smul_left (pow_ne_zero 15 hh.ne'),
      projLineMeet_smul_right (pow_ne_zero 15 hh.ne')]
    ext i; fin_cases i <;> simp [projLineMeet_def, dehomog_def, cross_apply]
    · field_simp [hh.ne']; norm_num
  have hP24 : P 2 = WithLp.toLp 2 ![-h, h ^ 4] ∧ P 3 = 0 ∧ P 4 = WithLp.toLp 2 ![h, h ^ 4] :=
    ⟨by ext i; fin_cases i <;> simp [P, flatQuarticCurve_def] <;> ring,
     by ext i; fin_cases i <;> simp [P, flatQuarticCurve_def],
     by ext i; fin_cases i <;> simp [P, flatQuarticCurve_def] <;> ring⟩
  have hnorm : ∀ sx : ℝ, sx = -1 ∨ sx = 1 →
      ‖(WithLp.toLp 2 ![sx * ((273 / 380) * h), 0] : EuclideanSpace ℝ (Fin 2)) - P 3‖ =
        (273 / 380) * h := fun sx hsx ↦ by
    rw [hP24.2.1, sub_zero, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero]
    rw [show sx * ((273 / 380) * h) * (sx * ((273 / 380) * h)) = ((273 / 380) * h) ^ 2 by
      rcases hsx with rfl | rfl <;> ring, Real.sqrt_sq (by positivity)]
  rw [conicCurv_def, conicCurvGivenTangents_def, conicCurvLeftGivenTangents_def,
    conicCurvRightGivenTangents_def]; dsimp only
  rw [hQ2, hQ3, show ‖WithLp.toLp 2 ![-(273 / 380) * h, 0] - P 3‖ = (273 / 380) * h from by
      rw [show -(273 / 380) * h = -1 * ((273 / 380) * h) by ring]; exact hnorm (-1) (Or.inl rfl),
    show ‖WithLp.toLp 2 ![(273 / 380) * h, 0] - P 3‖ = (273 / 380) * h from by
      simpa using hnorm 1 (Or.inr rfl), hP24.1, hP24.2.1, hP24.2.2]
  simp only [signedAreaCW_def, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hh.ne']; ring

/-- **Flat-point quartic counterexample (`κ(P_i) = 0` failure of `O(h ^ 3)`)**: the smooth regular
curve `flatQuarticCurve s = (s, s ^ 4)` has vanishing curvature at `0`, uniform spacing
`τ_k = k - 3` gives noncollinear points with constant turn sign for every `h > 0`, yet
`conicCurv = (380 / 273) * h ^ 2` so neither signed nor unsigned curvature error is `O(h ^ 3)`. -/
theorem conicCurv_flatQuartic_counterexample :
    ContDiff ℝ ∞ flatQuarticCurve ∧
      deriv flatQuarticCurve 0 ≠ 0 ∧
      EuclideanGeometry.planarSignedCurvature flatQuarticCurve 0 = 0 ∧
      (∀ h : ℝ, 0 < h →
        let P : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ flatQuarticCurve (((k : ℝ) - 3) * h)
        NoThreeCollinear P ∧ HasConstantTurnSign (List.ofFn P) ∧
          conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) = (380 / 273) * h ^ 2) ∧
      ¬ ((fun h : ℝ ↦
          EuclideanGeometry.planarSignedCurvature flatQuarticCurve 0 -
            conicCurv (flatQuarticCurve (-3 * h)) (flatQuarticCurve (-2 * h))
              (flatQuarticCurve (-1 * h)) (flatQuarticCurve (0 * h))
              (flatQuarticCurve (1 * h)) (flatQuarticCurve (2 * h))
              (flatQuarticCurve (3 * h))) =O[𝓝[>] 0] fun h ↦ h ^ 3) ∧
      ¬ ((fun h : ℝ ↦
          EuclideanGeometry.planarCurvature flatQuarticCurve 0 -
            |conicCurv (flatQuarticCurve (-3 * h)) (flatQuarticCurve (-2 * h))
              (flatQuarticCurve (-1 * h)) (flatQuarticCurve (0 * h))
              (flatQuarticCurve (1 * h)) (flatQuarticCurve (2 * h))
              (flatQuarticCurve (3 * h))|) =O[𝓝[>] 0] fun h ↦ h ^ 3) := by
  have hκ0 := planarSignedCurvature_flatQuarticCurve_zero
  have hcd : ContDiff ℝ ∞ flatQuarticCurve := by
    rw [flatQuarticCurve_eq_basis]
    exact (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 4).smul contDiff_const)
  have hd0 : deriv flatQuarticCurve 0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    rw [(hasDerivAt_flatQuarticCurve 0).deriv] at this; simp at this
  have hval : ∀ h : ℝ, 0 < h →
      conicCurv (flatQuarticCurve (-3 * h)) (flatQuarticCurve (-2 * h))
        (flatQuarticCurve (-1 * h)) (flatQuarticCurve (0 * h)) (flatQuarticCurve (1 * h))
        (flatQuarticCurve (2 * h)) (flatQuarticCurve (3 * h)) = (380 / 273) * h ^ 2 := fun h hh ↦
    by have hv := conicCurv_flatQuartic_val hh; dsimp only at hv
       have hk : ∀ (k : Fin 7) (c : ℝ), (k : ℝ) - 3 = c →
           (((k : Fin 7) : ℝ) - 3) * h = c * h := fun k c hc ↦ by rw [hc]
       rwa [hk 0 (-3) (by norm_num), hk 1 (-2) (by norm_num), hk 2 (-1) (by norm_num),
         hk 3 0 (by norm_num), hk 4 1 (by norm_num), hk 5 2 (by norm_num),
         hk 6 3 (by norm_num)] at hv
  have hnot : ∀ f : ℝ → ℝ, (∀ᶠ h in 𝓝[>] (0 : ℝ), |f h| = (380 / 273) * h ^ 2) →
      ¬ (f =O[𝓝[>] 0] fun h ↦ h ^ 3) := by
    intro f hf hO; obtain ⟨C, hC⟩ := hO.bound
    have hcomb : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        0 < h ∧ |f h| = (380 / 273) * h ^ 2 ∧ |f h| ≤ C * |h ^ 3| := by
      filter_upwards [self_mem_nhdsWithin, hf, hC] with h h1 h2 h3 using ⟨h1, h2, h3⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hcomb
    obtain ⟨δ, hδ, hball⟩ := hcomb
    let h := min (δ / 2) ((380 / 273) / (2 * max C 1))
    have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
    obtain ⟨_, hfeq, hfle⟩ := hball h (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact (min_le_left _ _).trans_lt (by linarith))) hh_pos
    have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hCmax : C * |h ^ 3| ≤ max C 1 * h ^ 3 := (abs_of_pos (pow_pos hh_pos 3)).symm ▸
      mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hh_pos.le 3)
    have hle : 380 / 273 ≤ max C 1 * h := by nlinarith [sq_pos_of_pos hh_pos]
    have hmul : max C 1 * h ≤ (380 / 273) / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
      hmax_pos.le).trans_eq (by field_simp [hmax_pos.ne'])
    linarith
  refine ⟨hcd, hd0, hκ0,
    fun h hh ↦ ⟨flatQuarticCurve_sample_noThreeCollinear hh,
      flatQuarticCurve_sample_hasConstantTurnSign hh, conicCurv_flatQuartic_val hh⟩, ?_, ?_⟩
  · exact hnot _ (Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by
      rw [hκ0, hval h hh, zero_sub, abs_neg, abs_of_nonneg (by positivity)])
  · exact hnot _ (Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) ↦ by
      rw [EuclideanGeometry.planarCurvature_def, hκ0, abs_zero, hval h hh, zero_sub, abs_neg,
        abs_abs, abs_of_nonneg (by positivity)])

end FlatQuartic

/-! ### Section 2: Exact Unit-Speed Quartic-Phase Curve -/

section QuarticPhaseCurve

/-- Exact unit-speed planar curve whose tangent angle is `u + u ^ 4`. -/
noncomputable def quarticPhaseCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![∫ u in (0 : ℝ)..s, Real.cos (u + u ^ 4), ∫ u in (0 : ℝ)..s, Real.sin (u + u ^ 4)]

/-- Definitional unfolding of `quarticPhaseCurve`. -/
theorem quarticPhaseCurve_def (s : ℝ) :
    quarticPhaseCurve s = WithLp.toLp 2
      ![∫ u in (0 : ℝ)..s, Real.cos (u + u ^ 4), ∫ u in (0 : ℝ)..s, Real.sin (u + u ^ 4)] := by
  rfl

private lemma quarticPhaseCurve_eq_basis :
    quarticPhaseCurve = fun s : ℝ ↦
      (∫ u in (0 : ℝ)..s, Real.cos (u + u ^ 4)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (∫ u in (0 : ℝ)..s, Real.sin (u + u ^ 4)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext s i; fin_cases i <;> simp [quarticPhaseCurve_def, EuclideanSpace.basisFun_apply]

/-- Derivative of `quarticPhaseCurve` at every `s : ℝ` equals `(cos (s + s ^ 4), sin (s + s ^ 4))`.
-/
theorem hasDerivAt_quarticPhaseCurve (s : ℝ) :
    HasDerivAt quarticPhaseCurve
      (WithLp.toLp 2 ![Real.cos (s + s ^ 4), Real.sin (s + s ^ 4)]) s := by
  have hc : Continuous (fun u : ℝ ↦ Real.cos (u + u ^ 4)) := by fun_prop
  have hs : Continuous (fun u : ℝ ↦ Real.sin (u + u ^ 4)) := by fun_prop
  rw [quarticPhaseCurve_eq_basis]
  convert ((hc.integral_hasStrictDerivAt 0 s).hasDerivAt.smul_const
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
    ((hs.integral_hasStrictDerivAt 0 s).hasDerivAt.smul_const
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)) using 1
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- `quarticPhaseCurve` is `C^∞` smooth on all of `ℝ`. -/
theorem contDiff_quarticPhaseCurve : ContDiff ℝ ∞ quarticPhaseCurve := by
  have hd_eq : deriv quarticPhaseCurve = fun s : ℝ ↦
      Real.cos (s + s ^ 4) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.sin (s + s ^ 4) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := funext fun s ↦ by
    rw [(hasDerivAt_quarticPhaseCurve s).deriv]
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hθ : ContDiff ℝ ∞ (fun s : ℝ ↦ s + s ^ 4) := contDiff_id.add (contDiff_id.pow 4)
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_quarticPhaseCurve s).differentiableAt, ?_⟩
  rw [hd_eq]
  exact ((Real.contDiff_cos.comp hθ).smul contDiff_const).add
    ((Real.contDiff_sin.comp hθ).smul contDiff_const)

/-- `quarticPhaseCurve` has unit speed `‖deriv quarticPhaseCurve s‖ = 1` at every `s : ℝ`. -/
theorem norm_deriv_quarticPhaseCurve (s : ℝ) : ‖deriv quarticPhaseCurve s‖ = 1 := by
  rw [(hasDerivAt_quarticPhaseCurve s).deriv, ← Real.sqrt_sq (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.cos (s + s ^ 4) * Real.cos (s + s ^ 4) +
      Real.sin (s + s ^ 4) * Real.sin (s + s ^ 4) = 1 by
    linear_combination Real.cos_sq_add_sin_sq (s + s ^ 4), Real.sqrt_one]

/-- At `s = 0`, `quarticPhaseCurve` has signed curvature `1`. -/
theorem planarSignedCurvature_quarticPhaseCurve_zero :
    EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 = 1 := by
  have hd_eq : deriv quarticPhaseCurve = fun s : ℝ ↦
      (1 : ℝ) • EuclideanGeometry.planarRot (s + s ^ 4) (WithLp.toLp 2 ![1, 0]) := funext fun s ↦ by
    rw [(hasDerivAt_quarticPhaseCurve s).deriv]; ext i; fin_cases i <;> simp
  rw [EuclideanGeometry.planarSignedCurvature_eq_deriv_angle_div_norm
    (Eventually.of_forall (congrFun hd_eq)) (differentiableAt_const 1) (by fun_prop) one_pos
    (by intro h0; simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0),
    norm_deriv_quarticPhaseCurve]
  have hdθ : HasDerivAt (fun s : ℝ ↦ s + s ^ 4) 1 0 := by
    convert (hasDerivAt_id' (0 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).pow 4) using 1; simp
  rw [hdθ.deriv, div_one]

private lemma arcLength_quarticPhaseCurve (a b : ℝ) :
    ∫ u in a..b, ‖deriv quarticPhaseCurve u‖ = b - a := by
  simp only [norm_deriv_quarticPhaseCurve, intervalIntegral.integral_const, smul_eq_mul, mul_one]

end QuarticPhaseCurve

/-! ### Section 3: Comparison with Osculating Unit Circle & 5th-Order Jet Expansion -/

section OsculatingUnitCircle

private noncomputable def unitCircleFrenet (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin s, 1 - Real.cos s]

private lemma hasDerivAt_unitCircleFrenet (s : ℝ) :
    HasDerivAt unitCircleFrenet (WithLp.toLp 2 ![Real.cos s, Real.sin s]) s := by
  rw [show unitCircleFrenet = fun s : ℝ ↦ Real.sin s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (1 - Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 from funext fun x ↦ by
    ext i; fin_cases i <;> simp [unitCircleFrenet, EuclideanSpace.basisFun_apply]]
  convert ((Real.hasDerivAt_sin s).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
    (((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).smul_const
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)) using 1
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma planarSignedCurvature_unitCircleFrenet_zero :
    EuclideanGeometry.planarSignedCurvature unitCircleFrenet 0 = 1 := by
  have hd_eq : deriv unitCircleFrenet = fun s : ℝ ↦
      (1 : ℝ) • EuclideanGeometry.planarRot s (WithLp.toLp 2 ![1, 0]) := funext fun s ↦ by
    rw [(hasDerivAt_unitCircleFrenet s).deriv]; ext i; fin_cases i <;> simp
  rw [EuclideanGeometry.planarSignedCurvature_eq_deriv_angle_div_norm
    (Eventually.of_forall (congrFun hd_eq)) (differentiableAt_const 1) differentiableAt_id
    one_pos (by intro h0; simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0),
    (hasDerivAt_unitCircleFrenet 0).deriv, deriv_id'', ← Real.sqrt_sq (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  norm_num [dotProduct, Fin.sum_univ_two]

private noncomputable def scaledSample (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : Fin 7 → ℝ) (h : ℝ) :
    Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ parabolicScale h⁻¹ (γ (τ k * h))

private noncomputable def quarticPhasePerturb (τ : Fin 7 → ℝ) :
    Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ WithLp.toLp 2 ![0, (τ k) ^ 5 / 5]

private lemma abs_one_sub_cos_le_half_sq (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have hid : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hcos := Real.cos_two_mul (x / 2); have hcs := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos; linarith
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
    rwa [sq_abs, sq_abs] at h2
  rw [hid, abs_of_nonneg (by positivity)]; linarith

private lemma abs_sin_sub_self_le_sq_cube (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  wlog hx : 0 ≤ x
  · have hneg := this (-x) (by linarith)
    rwa [Real.sin_neg, abs_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at hneg
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have h1 := (Real.sin_lt hpos).le; have h2 := Real.sin_gt_sub_cube hpos
    rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg hx]; linarith

private lemma abs_mem_uIoc_le {u s : ℝ} (hu : u ∈ Set.uIoc (0 : ℝ) s) : |u| ≤ |s| := by
  rcases le_total 0 s with hs0 | hs0
  · rw [Set.uIoc_of_le hs0, Set.mem_Ioc] at hu
    rw [abs_of_pos hu.1, abs_of_nonneg hs0]; exact hu.2
  · rw [Set.uIoc_of_ge hs0, Set.mem_Ioc] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos hs0]; linarith [hu.1]

private lemma integral_abs_le_const_pow6 {s C : ℝ} (hC : 0 ≤ C) (hs : |s| ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ u : ℝ, |u| ≤ 1 → |f u| ≤ C * |u| ^ 5) :
    |∫ u in (0 : ℝ)..s, f u| ≤ C * |s| ^ 6 := by
  have hf_uIoc : ∀ u ∈ Set.uIoc (0 : ℝ) s, ‖f u‖ ≤ C * |s| ^ 5 := fun u hu ↦ by
    rw [Real.norm_eq_abs]; have hus := abs_mem_uIoc_le hu
    exact (hf u (hus.trans hs)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hus 5) hC)
  calc |∫ u in (0 : ℝ)..s, f u| = ‖∫ u in (0 : ℝ)..s, f u‖ := (Real.norm_eq_abs _).symm
    _ ≤ (C * |s| ^ 5) * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hf_uIoc
    _ = C * |s| ^ 6 := by rw [sub_zero]; ring

private lemma integral_sub_eq_of_hasDerivAt {F f : ℝ → ℝ} {s : ℝ}
    (hF : ∀ u, HasDerivAt F (f u) u) (hF0 : F 0 = 0) (hf : Continuous f) :
    F s = ∫ u in (0 : ℝ)..s, f u := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
    (fun u _ ↦ hF u) (hf.intervalIntegrable _ _)
  rwa [hF0, sub_zero, eq_comm] at h

private lemma quarticPhaseCurve_sub_unitCircleFrenet_bounds {s : ℝ} (hs : |s| ≤ 1) :
    |quarticPhaseCurve s 0 - unitCircleFrenet s 0| ≤ 2 * |s| ^ 6 ∧
      |quarticPhaseCurve s 1 - unitCircleFrenet s 1 - s ^ 5 / 5| ≤ 3 * |s| ^ 6 := by
  have h_sin : Real.sin s = ∫ u in (0 : ℝ)..s, Real.cos u :=
    integral_sub_eq_of_hasDerivAt Real.hasDerivAt_sin Real.sin_zero Real.continuous_cos
  have h_cos : 1 - Real.cos s = ∫ u in (0 : ℝ)..s, Real.sin u :=
    integral_sub_eq_of_hasDerivAt (fun u ↦ by
      convert (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u) using 1; ring)
      (by simp) Real.continuous_sin
  have h_pow : s ^ 5 / 5 = ∫ u in (0 : ℝ)..s, u ^ 4 :=
    integral_sub_eq_of_hasDerivAt (fun u ↦ by
      convert ((hasDerivAt_id' u).pow 5).div_const (5 : ℝ) using 1; ring)
      (by norm_num) (continuous_pow 4)
  have hx_eq : quarticPhaseCurve s 0 - unitCircleFrenet s 0 =
      ∫ u in (0 : ℝ)..s, (Real.cos (u + u ^ 4) - Real.cos u) := by
    simp only [quarticPhaseCurve_def, unitCircleFrenet, Matrix.cons_val_zero]
    rw [h_sin, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.cos (u + u ^ 4)).intervalIntegrable _ _)
      (Real.continuous_cos.intervalIntegrable _ _)]
  have hy_eq : quarticPhaseCurve s 1 - unitCircleFrenet s 1 - s ^ 5 / 5 =
      ∫ u in (0 : ℝ)..s, (Real.sin (u + u ^ 4) - Real.sin u - u ^ 4) := by
    have hcs : IntervalIntegrable (fun u : ℝ ↦ Real.sin (u + u ^ 4)) MeasureTheory.volume 0 s :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.sin (u + u ^ 4)).intervalIntegrable _ _
    have hsi := Real.continuous_sin.intervalIntegrable (μ := MeasureTheory.volume) 0 s
    simp only [quarticPhaseCurve_def, unitCircleFrenet, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h_cos, h_pow, ← intervalIntegral.integral_sub hcs hsi,
      ← intervalIntegral.integral_sub (hcs.sub hsi) ((continuous_pow 4).intervalIntegrable _ _)]
  have hpow : ∀ m {n : ℕ} {u : ℝ}, |u| ≤ 1 → m ≤ n → |u| ^ n ≤ |u| ^ m := fun _ _ _ hu hmn ↦
    pow_le_pow_of_le_one (abs_nonneg _) hu hmn
  have hrem : ∀ u : ℝ, |1 - Real.cos (u ^ 4)| ≤ |u| ^ 8 := fun u ↦ by
    have := abs_one_sub_cos_le_half_sq (u ^ 4)
    rw [show (u ^ 4) ^ 2 = |u| ^ 8 by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs]; ring]
      at this
    linarith [pow_nonneg (abs_nonneg u) 8]
  have hx_pt : ∀ u : ℝ, |u| ≤ 1 → |Real.cos (u + u ^ 4) - Real.cos u| ≤ 2 * |u| ^ 5 := fun u hu ↦ by
    rw [show Real.cos (u + u ^ 4) - Real.cos u = Real.cos u * (Real.cos (u ^ 4) - 1) -
      Real.sin u * Real.sin (u ^ 4) by rw [Real.cos_add]; ring]
    have h1 : |Real.cos u * (Real.cos (u ^ 4) - 1)| ≤ |u| ^ 5 := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul (Real.abs_cos_le_one u) ((hrem u).trans (hpow 5 hu (by norm_num)))
        (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h2 : |Real.sin u * Real.sin (u ^ 4)| ≤ |u| ^ 5 := by
      rw [abs_mul, show |u| ^ 5 = |u| * |u ^ 4| by rw [abs_pow]; ring]
      exact mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
    exact (abs_sub _ _).trans (by linarith)
  have hy_pt : ∀ u : ℝ, |u| ≤ 1 →
      |Real.sin (u + u ^ 4) - Real.sin u - u ^ 4| ≤ 3 * |u| ^ 5 := fun u hu ↦ by
    rw [show Real.sin (u + u ^ 4) - Real.sin u - u ^ 4 = Real.sin u * (Real.cos (u ^ 4) - 1) +
      Real.cos u * (Real.sin (u ^ 4) - u ^ 4) + (Real.cos u - 1) * u ^ 4 by rw [Real.sin_add]; ring]
    have h1 : |Real.sin u * (Real.cos (u ^ 4) - 1)| ≤ |u| ^ 5 := by
      rw [abs_mul, abs_sub_comm]
      have h9 := mul_le_mul_of_nonneg_left ((hrem u).trans (hpow 4 hu (by norm_num))) (abs_nonneg u)
      exact (mul_le_mul_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)).trans
        (h9.trans (by ring_nf; rfl))
    have h2 : |Real.cos u * (Real.sin (u ^ 4) - u ^ 4)| ≤ |u| ^ 5 := by
      rw [abs_mul]
      have h12 : |Real.sin (u ^ 4) - u ^ 4| ≤ |u| ^ 5 :=
        ((abs_sin_sub_self_le_sq_cube (u ^ 4)).trans (by
          rw [abs_pow]; linarith [pow_nonneg (abs_nonneg u) 12] : |u ^ 4| ^ 3 / 6 ≤ |u| ^ 12)).trans
          (hpow 5 hu (by norm_num))
      exact (mul_le_mul (Real.abs_cos_le_one u) h12 (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have h3 : |(Real.cos u - 1) * u ^ 4| ≤ |u| ^ 5 := by
      rw [abs_mul, abs_sub_comm, abs_pow]
      have h6 : u ^ 2 / 2 * |u| ^ 4 ≤ |u| * |u| ^ 4 := mul_le_mul_of_nonneg_right
        ((by rw [← sq_abs]; linarith [sq_nonneg |u|] : u ^ 2 / 2 ≤ |u| ^ 2).trans
          (hpow 1 hu (by norm_num) |>.trans (by simp))) (by positivity)
      exact (mul_le_mul_of_nonneg_right (abs_one_sub_cos_le_half_sq u) (by positivity)).trans
        (h6.trans (by ring_nf; rfl))
    have htri := (abs_add_le (Real.sin u * (Real.cos (u ^ 4) - 1) +
        Real.cos u * (Real.sin (u ^ 4) - u ^ 4)) ((Real.cos u - 1) * u ^ 4)).trans
      (add_le_add (abs_add_le (Real.sin u * (Real.cos (u ^ 4) - 1))
        (Real.cos u * (Real.sin (u ^ 4) - u ^ 4))) le_rfl)
    linarith
  exact ⟨hx_eq ▸ integral_abs_le_const_pow6 (by norm_num) hs hx_pt,
    hy_eq ▸ integral_abs_le_const_pow6 (by norm_num) hs hy_pt⟩

private lemma abs_one_sub_cos_sub_half_sq (x : ℝ) :
    |1 - Real.cos x - x ^ 2 / 2| ≤ |x| ^ 4 / 6 := by
  have h1 := integral_sub_eq_of_hasDerivAt (fun u ↦ by
    convert (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u) using 1; ring)
    (by simp) Real.continuous_sin (s := x)
  have h2 := integral_sub_eq_of_hasDerivAt (fun u ↦ by
    convert ((hasDerivAt_id' u).pow 2).div_const (2 : ℝ) using 1; simp)
    (by norm_num) continuous_id (s := x)
  have hid : 1 - Real.cos x - x ^ 2 / 2 = ∫ u in (0 : ℝ)..x, (Real.sin u - u) :=
    (congrArg₂ (· - ·) h1 h2).trans (intervalIntegral.integral_sub
      (Real.continuous_sin.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
      (continuous_id.intervalIntegrable (μ := MeasureTheory.volume) 0 x)).symm
  have hbnd : ∀ u ∈ Set.uIoc (0 : ℝ) x, ‖Real.sin u - u‖ ≤ |x| ^ 3 / 6 := fun u hu ↦ by
    rw [Real.norm_eq_abs]; exact (abs_sin_sub_self_le_sq_cube u).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_mem_uIoc_le hu) 3)
        (by norm_num))
  calc |1 - Real.cos x - x ^ 2 / 2| = ‖∫ u in (0 : ℝ)..x, (Real.sin u - u)‖ := by
        rw [hid, Real.norm_eq_abs]
    _ ≤ (|x| ^ 3 / 6) * |x - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    _ = |x| ^ 4 / 6 := by rw [sub_zero]; ring

private lemma norm_euclid2_le (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two]
    nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

private lemma isBigO_pow_nhdsWithin_zero {m k : ℕ} (hmk : m ≤ k) :
    (fun h : ℝ ↦ h ^ k) =O[𝓝[>] 0] fun h : ℝ ↦ h ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with h hh hlt
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [pow_add, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, abs_of_pos hh, one_mul]
  exact mul_le_of_le_one_right (pow_nonneg hh.le m) (pow_le_one₀ hh.le hlt.2.le)

private lemma scaledSample_unitCircle_sub_parabola_isBigO (τ : Fin 7 → ℝ) :
    (fun h : ℝ ↦ scaledSample unitCircleFrenet τ h - parabolaSample 1 τ) =O[𝓝[>] 0]
      fun h ↦ h ^ 2 := by
  refine IsBigO.of_bound (∑ k : Fin 7, (|τ k| ^ 3 / 6 + |τ k| ^ 4 / 6)) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
  have h0 : |scaledSample unitCircleFrenet τ h k 0 - parabolaSample 1 τ k 0| ≤
      (|τ k| ^ 3 / 6) * h ^ 2 := by
    simp only [scaledSample, parabolicScale_apply_zero, unitCircleFrenet, parabolaSample_def,
      WithLp.ofLp_toLp, Matrix.cons_val_zero]
    rw [show h⁻¹ * Real.sin (τ k * h) - τ k = (Real.sin (τ k * h) - τ k * h) / h by
      field_simp [hh.ne'], abs_div, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right (abs_sin_sub_self_le_sq_cube _) hh.le).trans_eq
      (by rw [abs_mul, abs_of_pos hh]; field_simp [hh.ne'])
  have h1 : |scaledSample unitCircleFrenet τ h k 1 - parabolaSample 1 τ k 1| ≤
      (|τ k| ^ 4 / 6) * h ^ 2 := by
    simp only [scaledSample, parabolicScale_apply_one, unitCircleFrenet, parabolaSample_def,
      WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (h⁻¹) ^ 2 * (1 - Real.cos (τ k * h)) - 1 / 2 * τ k ^ 2 =
      (1 - Real.cos (τ k * h) - (τ k * h) ^ 2 / 2) / h ^ 2 by field_simp [hh.ne'],
      abs_div, abs_pow, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right (abs_one_sub_cos_sub_half_sq _) (sq_nonneg h)).trans_eq
      (by rw [abs_mul, abs_of_pos hh]; field_simp [hh.ne'])
  rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hh)]
  exact ((norm_euclid2_le _).trans (add_le_add h0 h1)).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun j : Fin 7 ↦ |τ j| ^ 3 / 6 + |τ j| ^ 4 / 6)
      (fun j _ ↦ by positivity) (Finset.mem_univ k)) (sq_nonneg h))

private lemma scaledSample_unitCircle_tendsto (τ : Fin 7 → ℝ) :
    Tendsto (fun h : ℝ ↦ (h ^ 2, scaledSample unitCircleFrenet τ h)) (𝓝[>] 0)
      (𝓝 (0, parabolaSample 1 τ)) := by
  have hsq : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
  have hadd := ((scaledSample_unitCircle_sub_parabola_isBigO τ).trans_tendsto hsq).add
    (tendsto_const_nhds (x := parabolaSample 1 τ))
  exact hsq.prodMk_nhds (by simpa only [sub_add_cancel, zero_add] using hadd)

private lemma scaledSample_quarticPhase_sub_unitCircle_isBigO (τ : Fin 7 → ℝ) :
    (fun h : ℝ ↦ scaledSample quarticPhaseCurve τ h - scaledSample unitCircleFrenet τ h -
      h ^ 3 • quarticPhasePerturb τ) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
  let B : ℝ := 1 + ∑ k : Fin 7, |τ k|
  have hB : 0 < B := by positivity
  refine IsBigO.of_bound (∑ k : Fin 7, (2 * |τ k| ^ 6 + 3 * |τ k| ^ 6)) ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos one_pos hB),
    Ioo_mem_nhdsGT zero_lt_one] with h (hh : 0 < h) hltB hlt1
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
  have hsbnd : |τ k * h| ≤ 1 := by
    have hk := Finset.single_le_sum (fun j _ ↦ abs_nonneg (τ j)) (Finset.mem_univ k)
    rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right (by linarith) hh.le).trans
      ((mul_le_mul_of_nonneg_left hltB.2.le hB.le).trans (by rw [mul_div_cancel₀ 1 hB.ne']))
  obtain ⟨hb0, hb1⟩ := quarticPhaseCurve_sub_unitCircleFrenet_bounds hsbnd
  have h0 : |(scaledSample quarticPhaseCurve τ h - scaledSample unitCircleFrenet τ h -
      h ^ 3 • quarticPhasePerturb τ) k 0| ≤ (2 * |τ k| ^ 6) * h ^ 4 := by
    simp only [scaledSample, quarticPhasePerturb, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, parabolicScale_apply_zero, Matrix.cons_val_zero, mul_zero,
      sub_zero, ← mul_sub]; rw [abs_mul, abs_inv, abs_of_pos hh]
    have h5 := (mul_le_mul_of_nonneg_left hb0 (inv_nonneg.mpr hh.le)).trans_eq
      (by rw [abs_mul, abs_of_pos hh, mul_pow]; field_simp [hh.ne'] :
        h⁻¹ * (2 * |τ k * h| ^ 6) = (2 * |τ k| ^ 6) * h ^ 5)
    have h54 : h ^ 5 ≤ h ^ 4 := (pow_succ h 4).symm ▸ mul_le_of_le_one_right (by positivity)
      hlt1.2.le
    exact h5.trans (mul_le_mul_of_nonneg_left h54 (by positivity))
  have h1 : |(scaledSample quarticPhaseCurve τ h - scaledSample unitCircleFrenet τ h -
      h ^ 3 • quarticPhasePerturb τ) k 1| ≤ (3 * |τ k| ^ 6) * h ^ 4 := by
    simp only [scaledSample, quarticPhasePerturb, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, parabolicScale_apply_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (h⁻¹) ^ 2 * quarticPhaseCurve (τ k * h) 1 -
        (h⁻¹) ^ 2 * unitCircleFrenet (τ k * h) 1 - h ^ 3 * (τ k ^ 5 / 5) =
      (quarticPhaseCurve (τ k * h) 1 - unitCircleFrenet (τ k * h) 1 - (τ k * h) ^ 5 / 5) /
        h ^ 2 by field_simp [hh.ne'], abs_div, abs_pow, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right hb1 (sq_nonneg h)).trans_eq
      (by rw [abs_mul, abs_of_pos hh, mul_pow]; field_simp [hh.ne'])
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos hh 4)]
  exact ((norm_euclid2_le _).trans (add_le_add h0 h1)).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun j : Fin 7 ↦ 2 * |τ j| ^ 6 + 3 * |τ j| ^ 6)
      (fun j _ ↦ by positivity) (Finset.mem_univ k)) (pow_nonneg hh.le 4))

private lemma continuous_cross3 {α : Type*} [TopologicalSpace α] {u v : α → Fin 3 → ℝ}
    (hu : ∀ i, Continuous fun x ↦ u x i) (hv : ∀ i, Continuous fun x ↦ v x i) :
    ∀ i, Continuous fun x ↦ (u x ⨯₃ v x) i := fun i ↦ by
  fin_cases i <;> simp only [cross_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact ((hu 1).fun_mul (hv 2)).fun_sub ((hu 2).fun_mul (hv 1))
  · exact ((hu 2).fun_mul (hv 0)).fun_sub ((hu 0).fun_mul (hv 2))
  · exact ((hu 0).fun_mul (hv 1)).fun_sub ((hu 1).fun_mul (hv 0))

private lemma continuous_abfhTangentLine_coord (i₀ i₁ i₂ i₃ i₄ : Fin 7) (j : Fin 3) :
    Continuous (fun Z : Fin 7 → EuclideanSpace ℝ (Fin 2) ↦
      abfhTangentLine (Z i₀) (Z i₁) (Z i₂) (Z i₃) (Z i₄) j) := by
  have hc2 : ∀ k : Fin 7, ∀ i : Fin 3, Continuous fun Z : Fin 7 → EuclideanSpace ℝ (Fin 2) ↦
      EuclideanGeometry.affineToProj (Z k) i := fun k i ↦ by
    have hk := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 7 ↦ EuclideanSpace ℝ (Fin 2)) k).continuous
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hk).congr fun _ ↦ by simp
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hk).congr fun _ ↦ by simp
    · exact (continuous_const : Continuous fun _ : Fin 7 → EuclideanSpace ℝ (Fin 2) ↦
        (1 : ℝ)).congr fun _ ↦ by simp
  simpa only [abfhTangentLine_eq_homog, abfhHomogTangentLine_def] using
    continuous_cross3 (continuous_cross3 (continuous_cross3 (hc2 i₀) (hc2 i₄))
      (continuous_cross3 (continuous_cross3 (continuous_cross3 (hc2 i₀) (hc2 i₁))
        (continuous_cross3 (hc2 i₂) (hc2 i₃)))
        (continuous_cross3 (continuous_cross3 (hc2 i₁) (hc2 i₂))
          (continuous_cross3 (hc2 i₃) (hc2 i₄))))) (hc2 i₂) j

private lemma continuousAt_projLineMeet_coord {i₀ i₁ i₂ i₃ i₄ j₀ j₁ j₂ j₃ j₄ : Fin 7}
    {Z₀ : Fin 7 → EuclideanSpace ℝ (Fin 2)}
    (hne : (abfhTangentLine (Z₀ i₀) (Z₀ i₁) (Z₀ i₂) (Z₀ i₃) (Z₀ i₄) ⨯₃
      abfhTangentLine (Z₀ j₀) (Z₀ j₁) (Z₀ j₂) (Z₀ j₃) (Z₀ j₄)) 2 ≠ 0) (c : Fin 2) :
    ContinuousAt (fun Z : Fin 7 → EuclideanSpace ℝ (Fin 2) ↦
      projLineMeet (abfhTangentLine (Z i₀) (Z i₁) (Z i₂) (Z i₃) (Z i₄))
        (abfhTangentLine (Z j₀) (Z j₁) (Z j₂) (Z j₃) (Z j₄)) c) Z₀ := by
  have hc := continuous_cross3 (continuous_abfhTangentLine_coord i₀ i₁ i₂ i₃ i₄)
    (continuous_abfhTangentLine_coord j₀ j₁ j₂ j₃ j₄)
  fin_cases c <;> simp only [projLineMeet_def, dehomog_def, WithLp.ofLp_toLp, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (hc 0).continuousAt.div (hc 2).continuousAt hne
  · exact (hc 1).continuousAt.div (hc 2).continuousAt hne

private lemma parabolaSample_nondeg {τ : Fin 7 → ℝ} (hτ : StrictMono τ) (hτ3 : τ 3 = 0) :
    let Z := parabolaSample 1 τ
    let r₂ := abfhTangentLine (Z 0) (Z 1) (Z 2) (Z 3) (Z 4)
    let r₃ := abfhTangentLine (Z 1) (Z 2) (Z 3) (Z 4) (Z 5)
    let r₄ := abfhTangentLine (Z 2) (Z 3) (Z 4) (Z 5) (Z 6)
    (r₂ ⨯₃ r₃) 2 ≠ 0 ∧ (r₃ ⨯₃ r₄) 2 ≠ 0 ∧ signedAreaCW (Z 2) (Z 3) (Z 4) ≠ 0 := by
  intro Z r₂ r₃ r₄
  have htan : ∀ (t : Fin 5 → ℝ), StrictMono t → ∃ c ≠ (0 : ℝ),
      abfhTangentLine (WithLp.toLp 2 ![t 0, 1 / 2 * t 0 ^ 2])
        (WithLp.toLp 2 ![t 1, 1 / 2 * t 1 ^ 2]) (WithLp.toLp 2 ![t 2, 1 / 2 * t 2 ^ 2])
        (WithLp.toLp 2 ![t 3, 1 / 2 * t 3 ^ 2]) (WithLp.toLp 2 ![t 4, 1 / 2 * t 4 ^ 2]) =
          c • ![2 * (1 / 2) * t 2, -1, -(1 / 2 * t 2 ^ 2)] := fun t ht ↦ by
    have hp : ∀ i j : Fin 5, i < j → t j - t i ≠ 0 := fun _ _ h ↦ sub_ne_zero.mpr (ht h).ne'
    exact ⟨_, mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hp 0 1 (by decide)) (hp 0 2 (by decide))) (hp 0 3 (by decide))) (hp 0 4 (by decide)))
        (hp 1 2 (by decide))) (hp 1 3 (by decide))) (hp 1 4 (by decide))) (hp 2 3 (by decide)))
        (hp 2 4 (by decide))) (hp 3 4 (by decide))), abfhTangentLine_parabola (1 / 2) t⟩
  have hZpt : ∀ k : Fin 7, Z k = WithLp.toLp 2 ![τ k, (1 / 2 : ℝ) * τ k ^ 2] := fun k ↦ by
    simp [Z, parabolaSample_def]
  obtain ⟨cL, hcL, hr2⟩ := htan (fun k : Fin 5 ↦ τ ⟨k.1, by omega⟩) (fun _ _ h ↦ hτ h)
  obtain ⟨cM, hcM, hr3⟩ := htan (fun k : Fin 5 ↦ τ ⟨k.1 + 1, by omega⟩)
    (fun i j hij ↦ hτ (by change i.1 + 1 < j.1 + 1; omega))
  obtain ⟨cR, hcR, hr4⟩ := htan (fun k : Fin 5 ↦ τ ⟨k.1 + 2, by omega⟩)
    (fun i j hij ↦ hτ (by change i.1 + 2 < j.1 + 2; omega))
  have hr2' : r₂ = cL • ![2 * (1 / 2) * τ 2, -1, -(1 / 2 * τ 2 ^ 2)] := by
    dsimp only [r₂]; simp only [hZpt]; exact hr2
  have hr3' : r₃ = cM • ![2 * (1 / 2) * 0, -1, -(1 / 2 * 0 ^ 2)] := by
    dsimp only [r₃]; simp only [hZpt]; rw [← hτ3]; exact hr3
  have hr4' : r₄ = cR • ![2 * (1 / 2) * τ 4, -1, -(1 / 2 * τ 4 ^ 2)] := by
    dsimp only [r₄]; simp only [hZpt]; exact hr4
  have hτ2_ne : τ 2 ≠ 0 := (hτ3 ▸ hτ (by decide : (2 : Fin 7) < 3)).ne
  have hτ4_ne : τ 4 ≠ 0 := (hτ3 ▸ hτ (by decide : (3 : Fin 7) < 4)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [hr2', hr3']; simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show 2 * (1 / 2) * τ 2 * -1 - -1 * (2 * (1 / 2) * 0) = -τ 2 by ring]
    exact mul_ne_zero hcM (mul_ne_zero hcL (neg_ne_zero.mpr hτ2_ne))
  · rw [hr3', hr4']; simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show 2 * (1 / 2) * 0 * -1 - -1 * (2 * (1 / 2) * τ 4) = τ 4 by ring]
    exact mul_ne_zero hcR (mul_ne_zero hcM hτ4_ne)
  · simp only [Z, parabolaSample_def, signedAreaCW_def, hτ3, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show ((1 / 2 * τ 2 ^ 2 - 1 / 2 * 0 ^ 2) * (τ 2 - τ 4) -
        (τ 2 - 0) * (1 / 2 * τ 2 ^ 2 - 1 / 2 * τ 4 ^ 2)) / 2 =
      (1 / 4) * τ 2 * τ 4 * (τ 4 - τ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hτ2_ne) hτ4_ne)
      (sub_ne_zero.mpr (hτ (by decide : (2 : Fin 7) < 4)).ne')

private lemma conicCurv_isOnConic_eventually_one
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {τ : Fin 7 → ℝ} (hτ : StrictMono τ) (hτ3 : τ 3 = 0)
    (hγ0 : γ 0 = 0) (hγd : deriv γ 0 = WithLp.toLp 2 ![1, 0])
    (hγcd : ContDiffAt ℝ 2 γ 0) (hγκ : EuclideanGeometry.planarSignedCurvature γ 0 = 1)
    {r : ℝ} (hr : 0 < r) (hInj : Set.InjOn γ (Set.Ioo (-r) r))
    (hOn : ∀ᶠ t in 𝓝 (0 : ℝ), EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (γ t)))
    (hZ : Tendsto (fun h : ℝ ↦ scaledSample γ τ h) (𝓝[>] 0) (𝓝 (parabolaSample 1 τ))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let P : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ γ (τ k * h)
      conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) = 1 := by
  let B : ℝ := 1 + ∑ k : Fin 7, |τ k|
  have hB_pos : 0 < B := by positivity
  obtain ⟨hQ2_par, hQ3_par, _⟩ := parabolaSample_mem_rescaledConicCurvDomain one_ne_zero hτ hτ3
  obtain ⟨hm23_0, hm34_0, hArea_0⟩ := parabolaSample_nondeg hτ hτ3
  have hτ2_neg : τ 2 < 0 := hτ3 ▸ hτ (by decide : (2 : Fin 7) < 3)
  have hτ4_pos : 0 < τ 4 := hτ3 ▸ hτ (by decide : (3 : Fin 7) < 4)
  rw [Metric.eventually_nhds_iff_ball] at hOn; obtain ⟨δ, hδ, hOn_ball⟩ := hOn
  have hcont_cross : ∀ i₀ i₁ i₂ i₃ i₄ j₀ j₁ j₂ j₃ j₄ : Fin 7,
      Continuous fun Z : Fin 7 → EuclideanSpace ℝ (Fin 2) ↦
        (abfhTangentLine (Z i₀) (Z i₁) (Z i₂) (Z i₃) (Z i₄) ⨯₃
          abfhTangentLine (Z j₀) (Z j₁) (Z j₂) (Z j₃) (Z j₄)) 2 := fun _ _ _ _ _ _ _ _ _ _ ↦
    continuous_cross3 (continuous_abfhTangentLine_coord _ _ _ _ _)
      (continuous_abfhTangentLine_coord _ _ _ _ _) 2
  have hcA : Continuous fun Z : Fin 7 → EuclideanSpace ℝ (Fin 2) ↦
      signedAreaCW (Z 2) (Z 3) (Z 4) := by
    have hc : ∀ m : Fin 7, ∀ c : Fin 2, Continuous fun Z : Fin 7 → EuclideanSpace ℝ (Fin 2) ↦
        Z m c := fun m c ↦ (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ EuclideanSpace ℝ (Fin 2))
        m).continuous
    simpa only [signedAreaCW_def] using
      ((((hc 2 1).fun_sub (hc 3 1)).fun_mul ((hc 2 0).fun_sub (hc 4 0))).fun_sub
        (((hc 2 0).fun_sub (hc 3 0)).fun_mul ((hc 2 1).fun_sub (hc 4 1)))).div_const 2
  have hQ2_lt0 : projLineMeet (abfhTangentLine (parabolaSample 1 τ 0) (parabolaSample 1 τ 1)
      (parabolaSample 1 τ 2) (parabolaSample 1 τ 3) (parabolaSample 1 τ 4))
      (abfhTangentLine (parabolaSample 1 τ 1) (parabolaSample 1 τ 2)
        (parabolaSample 1 τ 3) (parabolaSample 1 τ 4) (parabolaSample 1 τ 5)) 0 < 0 := by
    rw [hQ2_par]; simp only [Matrix.cons_val_zero]; linarith
  have hQ3_gt0 : 0 < projLineMeet (abfhTangentLine (parabolaSample 1 τ 1) (parabolaSample 1 τ 2)
      (parabolaSample 1 τ 3) (parabolaSample 1 τ 4) (parabolaSample 1 τ 5))
      (abfhTangentLine (parabolaSample 1 τ 2) (parabolaSample 1 τ 3)
        (parabolaSample 1 τ 4) (parabolaSample 1 τ 5) (parabolaSample 1 τ 6)) 0 := by
    rw [hQ3_par]; simp only [Matrix.cons_val_zero]; linarith
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min (div_pos hr hB_pos)
    (div_pos hδ hB_pos)),
    ((hcont_cross 0 1 2 3 4 1 2 3 4 5).continuousAt.tendsto.comp hZ).eventually_ne hm23_0,
    ((hcont_cross 1 2 3 4 5 2 3 4 5 6).continuousAt.tendsto.comp hZ).eventually_ne hm34_0,
    (hcA.continuousAt.tendsto.comp hZ).eventually_ne hArea_0,
    ((continuousAt_projLineMeet_coord hm23_0 0).tendsto.comp hZ).eventually
      (Iio_mem_nhds hQ2_lt0),
    ((continuousAt_projLineMeet_coord hm34_0 0).tendsto.comp hZ).eventually
      (Ioi_mem_nhds hQ3_gt0)] with h (hh : 0 < h) hlt hm23 hm34 hArea hQ2_lt hQ3_gt
  have hh10 : h ^ 10 ≠ 0 := pow_ne_zero 10 hh.ne'
  let Z := scaledSample γ τ h
  let P : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ γ (τ k * h)
  have hP_sc : ∀ k : Fin 7, P k = parabolicScale h (Z k) := fun k ↦ by
    simpa [P, Z, scaledSample] using (parabolicScale_inv_cancel hh.ne' (γ (τ k * h))).symm
  have htk_bnd : ∀ {u : ℝ}, 0 < u → h < u / B → ∀ k : Fin 7, |τ k * h| < u := fun hu hhu k ↦ by
    have htk : |τ k| ≤ B :=
      le_trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (τ j)) (Finset.mem_univ k)) (by linarith)
    rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right htk hh.le).trans_lt <|
      (mul_lt_mul_of_pos_left hhu hB_pos).trans_eq (mul_div_cancel₀ _ hB_pos.ne')
  have hP_inj : Function.Injective P := fun i j hij ↦ hτ.injective (mul_right_cancel₀ hh.ne'
    (hInj (abs_lt.mp (htk_bnd hr (hlt.2.trans_le (min_le_left _ _)) i))
      (abs_lt.mp (htk_bnd hr (hlt.2.trans_le (min_le_left _ _)) j)) hij))
  have hP3 : P 3 = 0 := by simp [P, hτ3, hγ0]
  have hr_sc : ∀ k₀ k₁ k₂ k₃ k₄ : Fin 7,
      let r := abfhTangentLine (Z k₀) (Z k₁) (Z k₂) (Z k₃) (Z k₄)
      abfhTangentLine (P k₀) (P k₁) (P k₂) (P k₃) (P k₄) =
        h ^ 10 • ![h * r 0, r 1, h ^ 2 * r 2] := fun k₀ k₁ k₂ k₃ k₄ ↦ by
    rw [hP_sc k₀, hP_sc k₁, hP_sc k₂, hP_sc k₃, hP_sc k₄]; exact abfhTangentLine_parabolicScale ..
  let r2Z := abfhTangentLine (Z 0) (Z 1) (Z 2) (Z 3) (Z 4)
  let r3Z := abfhTangentLine (Z 1) (Z 2) (Z 3) (Z 4) (Z 5)
  let r4Z := abfhTangentLine (Z 2) (Z 3) (Z 4) (Z 5) (Z 6)
  have hOrient_eq : ∀ Q : EuclideanSpace ℝ (Fin 2),
      ⟪deriv γ 0, parabolicScale h Q - P 3⟫_ℝ = h * Q 0 := fun Q ↦ by
    rw [hγd, hP3, sub_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, parabolicScale_apply_zero, mul_comm]
  exact (conicCurv_eq_planarSignedCurvature_of_isOnConic hMsym hMdet hP_inj
    (fun k ↦ hOn_ball _ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact htk_bnd hδ (hlt.2.trans_le (min_le_right _ _)) k))
    (by rw [hP_sc 2, hP_sc 3, hP_sc 4, signedAreaCW_parabolicScale]
        exact mul_ne_zero (pow_ne_zero 3 hh.ne') hArea)
    (by rw [hr_sc 0 1 2 3 4, hr_sc 1 2 3 4 5]
        simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [(projLineMeet_parabolicScale hh.ne' r2Z r3Z).1]
        exact mul_ne_zero hh10 (mul_ne_zero hh10 (mul_ne_zero hh.ne' hm23)))
    (by rw [hr_sc 1 2 3 4 5, hr_sc 2 3 4 5 6]
        simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [(projLineMeet_parabolicScale hh.ne' r3Z r4Z).1]
        exact mul_ne_zero hh10 (mul_ne_zero hh10 (mul_ne_zero hh.ne' hm34)))
    hγcd (hγ0.trans hP3.symm)
    (by rw [hγd]; intro h0; simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0)
    (Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, hOn_ball⟩)
    (by rw [hr_sc 0 1 2 3 4, hr_sc 1 2 3 4 5, projLineMeet_smul_left hh10,
            projLineMeet_smul_right hh10, (projLineMeet_parabolicScale hh.ne' r2Z r3Z).2,
            hOrient_eq]; exact mul_neg_of_pos_of_neg hh hQ2_lt)
    (by rw [hr_sc 1 2 3 4 5, hr_sc 2 3 4 5 6, projLineMeet_smul_left hh10,
            projLineMeet_smul_right hh10, (projLineMeet_parabolicScale hh.ne' r3Z r4Z).2,
            hOrient_eq]; exact mul_pos hh hQ3_gt)).trans hγκ

private lemma conicCurv_unitCircleFrenet_eventually_one {τ : Fin 7 → ℝ}
    (hτ : StrictMono τ) (hτ3 : τ 3 = 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let P : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ unitCircleFrenet (τ k * h)
      conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) = 1 := by
  have hcd : ContDiff ℝ 2 unitCircleFrenet := by
    rw [show unitCircleFrenet = fun s : ℝ ↦ Real.sin s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (1 - Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 from funext fun x ↦ by
      ext i; fin_cases i <;> simp [unitCircleFrenet, EuclideanSpace.basisFun_apply]]
    exact (Real.contDiff_sin.smul contDiff_const).add
      ((contDiff_const.sub Real.contDiff_cos).smul contDiff_const)
  have hinj : Set.InjOn unitCircleFrenet (Set.Ioo (-1) 1) := fun a ha b hb hab ↦
    Real.strictMonoOn_sin.injOn
      ⟨by linarith [Real.two_le_pi, ha.1], by linarith [Real.two_le_pi, ha.2]⟩
      ⟨by linarith [Real.two_le_pi, hb.1], by linarith [Real.two_le_pi, hb.2]⟩
      (by simpa [unitCircleFrenet] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hab)
  have hon : ∀ s : ℝ, EuclideanGeometry.IsOnConic (frenetConicMatrix 1 0 1)
      (EuclideanGeometry.affineToProj (unitCircleFrenet s)) := fun s ↦ by
    rw [isOnConic_frenetConicMatrix_iff]
    simp only [unitCircleFrenet, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    linear_combination -(Real.sin_sq_add_cos_sq s) / 2
  exact conicCurv_isOnConic_eventually_one (frenetConicMatrix_isSymm 1 0 1) (by simp) hτ hτ3
    (by ext i; fin_cases i <;> simp [unitCircleFrenet])
    (by simpa using (hasDerivAt_unitCircleFrenet 0).deriv) hcd.contDiffAt
    planarSignedCurvature_unitCircleFrenet_zero one_pos hinj (Eventually.of_forall hon)
    (continuous_snd.continuousAt.tendsto.comp (scaledSample_unitCircle_tendsto τ))

private lemma rescaled_fderiv_linear_part
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p₀ : E} {l : Filter ℝ}
    (hF : ContDiffAt ℝ 2 F p₀) {X Y : ℝ → E} {gX gY gD : ℝ → ℝ}
    (hXp : Tendsto X l (𝓝 p₀)) (hYp : Tendsto Y l (𝓝 p₀))
    (hXo : (fun h ↦ X h - p₀) =O[l] gX) (hYo : (fun h ↦ Y h - p₀) =O[l] gY)
    (hDo : (fun h ↦ X h - Y h) =O[l] gD) :
    (fun h ↦ F (X h) - F (Y h) - fderiv ℝ F p₀ (X h - Y h)) =O[l]
      fun h ↦ (|gX h| + |gY h|) * |gD h| := by
  let DF := fderiv ℝ F
  obtain ⟨L, hL_nn, hL⟩ :=
    ((hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero).isBigO_sub.exists_nonneg
  have hcomb : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ F p ∧ ‖DF p - DF p₀‖ ≤ L * ‖p - p₀‖ :=
    ((hF.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)).and hL.bound
  rw [Metric.eventually_nhds_iff_ball] at hcomb; obtain ⟨δ, hδ, hball⟩ := hcomb
  obtain ⟨CX, hCX⟩ := hXo.bound; obtain ⟨CY, hCY⟩ := hYo.bound; obtain ⟨CD, hCD⟩ := hDo.bound
  refine IsBigO.of_bound (L * (max CX 0 + max CY 0) * max CD 0) ?_
  filter_upwards [hXp (Metric.ball_mem_nhds p₀ hδ), hYp (Metric.ball_mem_nhds p₀ hδ),
    hCX, hCY, hCD] with h hXb hYb hbX hbY hbD
  let r := max ‖X h - p₀‖ ‖Y h - p₀‖
  have hrδ : r < δ := max_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hXb)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hYb)
  have hmvt := (convex_closedBall p₀ r).norm_image_sub_le_of_norm_fderiv_le'
    (fun p hp ↦ (hball p (by rw [Metric.mem_ball, dist_eq_norm]; exact
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp : ‖p - p₀‖ ≤ r).trans_lt hrδ)).1)
    (fun p hp ↦ by
      have hp_d : ‖p - p₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
      exact (hball p (by rw [Metric.mem_ball, dist_eq_norm]; exact hp_d.trans_lt hrδ)).2.trans
        (mul_le_mul_of_nonneg_left hp_d hL_nn))
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _)
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _)
  rw [Real.norm_eq_abs] at hbX hbY hbD
  have hD_bnd : ‖X h - Y h‖ ≤ max CD 0 * |gD h| :=
    hbD.trans (mul_le_mul_of_nonneg_right (le_max_left CD (0 : ℝ)) (abs_nonneg _))
  have hr_bnd2 : r ≤ (max CX 0 + max CY 0) * (|gX h| + |gY h|) := by
    have hX := hbX.trans (mul_le_mul_of_nonneg_right (le_max_left CX (0 : ℝ)) (abs_nonneg _))
    have hY := hbY.trans (mul_le_mul_of_nonneg_right (le_max_left CY (0 : ℝ)) (abs_nonneg _))
    have hr1 : r ≤ max CX 0 * |gX h| + max CY 0 * |gY h| :=
      max_le (le_add_of_le_of_nonneg hX (by positivity)) (le_add_of_nonneg_of_le (by positivity) hY)
    nlinarith [le_max_right CX (0 : ℝ), le_max_right CY (0 : ℝ),
      abs_nonneg (gX h), abs_nonneg (gY h)]
  calc ‖F (X h) - F (Y h) - DF p₀ (X h - Y h)‖ ≤ (L * r) * ‖X h - Y h‖ := hmvt
    _ ≤ (L * ((max CX 0 + max CY 0) * (|gX h| + |gY h|))) * (max CD 0 * |gD h|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_bnd2 hL_nn) hD_bnd (norm_nonneg _)
          (mul_nonneg hL_nn (by positivity))
    _ = L * (max CX 0 + max CY 0) * max CD 0 * ‖(|gX h| + |gY h|) * |gD h|‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg (gD h)))]; ring

private lemma conicCurv_scaledSample_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {τ : Fin 7 → ℝ}
    {h : ℝ} (hh : 0 < h) :
    let P : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ γ (τ k * h)
    conicCurv (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) =
      rescaledConicCurv (h ^ 2) (scaledSample γ τ h) := by
  intro P; have hP : ∀ k : Fin 7, P k = parabolicScale h (scaledSample γ τ h k) := fun k ↦ by
    simp only [P, scaledSample, parabolicScale_inv_cancel hh.ne']
  rw [hP 0, hP 1, hP 2, hP 3, hP 4, hP 5, hP 6]
  exact conicCurv_parabolicScale_eq_rescaledConicCurv hh (scaledSample γ τ h)

private lemma scaledSample_quarticPhase_sub_unitCircle_isBigO_three (τ : Fin 7 → ℝ) :
    (fun h ↦ scaledSample quarticPhaseCurve τ h - scaledSample unitCircleFrenet τ h) =O[𝓝[>] 0]
      fun h ↦ h ^ 3 := by
  have hV3 : (fun h : ℝ ↦ h ^ 3 • quarticPhasePerturb τ) =O[𝓝[>] 0] fun h ↦ h ^ 3 :=
    IsBigO.of_bound ‖quarticPhasePerturb τ‖ (Eventually.of_forall fun _ ↦ by
      rw [norm_smul, mul_comm])
  simpa only [sub_add_cancel] using ((scaledSample_quarticPhase_sub_unitCircle_isBigO τ).trans
    (isBigO_pow_nhdsWithin_zero (by norm_num))).add hV3

private lemma rescaledConicCurv_quarticPhase_expansion {τ : Fin 7 → ℝ}
    (hτ : StrictMono τ) (hτ3 : τ 3 = 0) :
    let F : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun q ↦ rescaledConicCurv q.1 q.2
    let p₀ : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) := (0, parabolaSample 1 τ)
    (fun h : ℝ ↦
      conicCurv (quarticPhaseCurve (τ 0 * h)) (quarticPhaseCurve (τ 1 * h))
        (quarticPhaseCurve (τ 2 * h)) (quarticPhaseCurve (τ 3 * h))
        (quarticPhaseCurve (τ 4 * h)) (quarticPhaseCurve (τ 5 * h))
        (quarticPhaseCurve (τ 6 * h)) - 1 -
        h ^ 3 * fderiv ℝ F p₀ (0, quarticPhasePerturb τ)) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
  intro F p₀
  have hF : ContDiffAt ℝ 2 F p₀ := contDiffAt_rescaledConicCurv
    (parabolaSample_mem_rescaledConicCurvDomain one_ne_zero hτ hτ3).2.2
  let X : ℝ → ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) :=
    fun h ↦ (h ^ 2, scaledSample quarticPhaseCurve τ h)
  let Y : ℝ → ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) :=
    fun h ↦ (h ^ 2, scaledSample unitCircleFrenet τ h)
  have hY_par : (fun h ↦ Y h - p₀) =O[𝓝[>] 0] fun h ↦ h ^ 2 := by
    simpa only [Y, p₀, Prod.mk_sub_mk, sub_zero] using
      (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0)).prod_left
        (scaledSample_unitCircle_sub_parabola_isBigO τ)
  have hXY : (fun h ↦ X h - Y h) =O[𝓝[>] 0] fun h ↦ h ^ 3 :=
    ((isBigO_zero _ _).prod_left (scaledSample_quarticPhase_sub_unitCircle_isBigO_three τ)).congr'
      (Eventually.of_forall fun h ↦ by simp [X, Y]) EventuallyEq.rfl
  have hX_par : (fun h ↦ X h - p₀) =O[𝓝[>] 0] fun h ↦ h ^ 2 := by
    simpa only [sub_add_sub_cancel] using
      (hXY.trans (isBigO_pow_nhdsWithin_zero (by norm_num))).add hY_par
  have hYp : Tendsto Y (𝓝[>] 0) (𝓝 p₀) := scaledSample_unitCircle_tendsto τ
  have hXp : Tendsto X (𝓝[>] 0) (𝓝 p₀) := by
    simpa only [sub_add_cancel, zero_add] using (hXY.trans_tendsto
      (((continuous_pow 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp))).add
        hYp
  have hmvt5 : (fun h ↦ F (X h) - F (Y h) - fderiv ℝ F p₀ (X h - Y h)) =O[𝓝[>] 0]
      fun h ↦ h ^ 4 := by
    refine (rescaled_fderiv_linear_part hF hXp hYp hX_par hY_par hXY).trans (IsBigO.of_bound 2 ?_)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with h (hh : 0 < h) hlt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh 4),
      abs_of_nonneg (by positivity), abs_of_pos (sq_pos_of_pos hh), abs_of_pos (pow_pos hh 3)]
    have h54 : h ^ 5 ≤ h ^ 4 :=
      (pow_succ h 4).symm ▸ mul_le_of_le_one_right (by positivity) hlt.2.le
    linarith [show (h ^ 2 + h ^ 2) * h ^ 3 = 2 * h ^ 5 by ring]
  have hlin_err : (fun h : ℝ ↦ fderiv ℝ F p₀ (X h - Y h) -
      h ^ 3 * fderiv ℝ F p₀ (0, quarticPhasePerturb τ)) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
    have heq : ∀ h : ℝ, fderiv ℝ F p₀ (X h - Y h) -
        h ^ 3 * fderiv ℝ F p₀ (0, quarticPhasePerturb τ) =
        fderiv ℝ F p₀ (0, scaledSample quarticPhaseCurve τ h -
          scaledSample unitCircleFrenet τ h - h ^ 3 • quarticPhasePerturb τ) := fun h ↦ by
      rw [← smul_eq_mul, ← map_smul, ← map_sub]; congr 1; ext <;> simp [X, Y]
    simp_rw [heq]; exact ((fderiv ℝ F p₀).isBigO_comp _ _).trans
      ((isBigO_zero _ _).prod_left (scaledSample_quarticPhase_sub_unitCircle_isBigO τ))
  have hY_one : (fun h : ℝ ↦ F (Y h) - 1) =O[𝓝[>] 0] fun h ↦ h ^ 4 :=
    (isBigO_zero _ _).congr' (by
      filter_upwards [self_mem_nhdsWithin, conicCurv_unitCircleFrenet_eventually_one hτ hτ3]
        with h (hh : 0 < h) h1
      have hsc := conicCurv_scaledSample_eq (γ := unitCircleFrenet) (τ := τ) hh
      change (0 : ℝ) = F (Y h) - 1
      dsimp only [F, Y] at hsc h1 ⊢; rw [← hsc, h1, sub_self]) EventuallyEq.rfl
  refine ((hmvt5.add hlin_err).add hY_one).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [conicCurv_scaledSample_eq hh]; ring

end OsculatingUnitCircle

/-! ### Section 4: 3-Point Counterexample & Non-Conic `O(h ^ 4)` Witness -/

section CounterexamplesAndWitness

private noncomputable def tauAsym : Fin 7 → ℝ := ![-3, -2, -1, 0, 1, 3, 5]
private noncomputable def tauSym : Fin 7 → ℝ := ![-3, -2, -1, 0, 1, 2, 3]

private lemma strictMono_tauAsym : StrictMono tauAsym := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [tauAsym] <;> norm_num

private lemma strictMono_tauSym : StrictMono tauSym := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [tauSym] <;> norm_num

private lemma tauAsym_three : tauAsym 3 = 0 := by simp [tauAsym]
private lemma tauSym_three : tauSym 3 = 0 := by simp [tauSym]

private lemma hasDerivAt_cross3 {u v : ℝ → Fin 3 → ℝ} {du dv : Fin 3 → ℝ}
    (hu : ∀ i, HasDerivAt (fun t ↦ u t i) (du i) 0)
    (hv : ∀ i, HasDerivAt (fun t ↦ v t i) (dv i) 0) :
    ∀ i, HasDerivAt (fun t ↦ (u t ⨯₃ v t) i) ((du ⨯₃ v 0 + u 0 ⨯₃ dv) i) 0 := fun i ↦ by
  fin_cases i <;> simp only [cross_apply, Pi.add_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · convert ((hu 1).fun_mul (hv 2)).fun_sub ((hu 2).fun_mul (hv 1)) using 1; ring
  · convert ((hu 2).fun_mul (hv 0)).fun_sub ((hu 0).fun_mul (hv 2)) using 1; ring
  · convert ((hu 0).fun_mul (hv 1)).fun_sub ((hu 1).fun_mul (hv 0)) using 1; ring

private lemma hasDerivAt_signedAreaCW {A B C : ℝ → EuclideanSpace ℝ (Fin 2)}
    {dA dB dC : EuclideanSpace ℝ (Fin 2)}
    (hA : ∀ j, HasDerivAt (fun t ↦ A t j) (dA j) 0)
    (hB : ∀ j, HasDerivAt (fun t ↦ B t j) (dB j) 0)
    (hC : ∀ j, HasDerivAt (fun t ↦ C t j) (dC j) 0) :
    HasDerivAt (fun t ↦ signedAreaCW (A t) (B t) (C t))
      ((((dA 1 - dB 1) * (A 0 0 - C 0 0) + (A 0 1 - B 0 1) * (dA 0 - dC 0)) -
        ((dA 0 - dB 0) * (A 0 1 - C 0 1) + (A 0 0 - B 0 0) * (dA 1 - dC 1))) / 2) 0 := by
  simp only [signedAreaCW_def]
  exact (((((hA 1).fun_sub (hB 1)).fun_mul ((hA 0).fun_sub (hC 0))).fun_sub
    (((hA 0).fun_sub (hB 0)).fun_mul ((hA 1).fun_sub (hC 1))))).div_const 2

private lemma hasDerivAt_projLineMeet {r₁ r₂ : ℝ → Fin 3 → ℝ} {dr₁ dr₂ : Fin 3 → ℝ}
    (h1 : ∀ i, HasDerivAt (fun t ↦ r₁ t i) (dr₁ i) 0)
    (h2 : ∀ i, HasDerivAt (fun t ↦ r₂ t i) (dr₂ i) 0)
    (hne : (r₁ 0 ⨯₃ r₂ 0) 2 ≠ 0) :
    let dc := dr₁ ⨯₃ r₂ 0 + r₁ 0 ⨯₃ dr₂
    let c := r₁ 0 ⨯₃ r₂ 0
    ∀ j : Fin 2, HasDerivAt (fun t ↦ projLineMeet (r₁ t) (r₂ t) j)
      ((dc ⟨j.1, by omega⟩ * c 2 - c ⟨j.1, by omega⟩ * dc 2) / c 2 ^ 2) 0 := by
  have hc := hasDerivAt_cross3 h1 h2; intro dc c j; fin_cases j <;> simp only [projLineMeet_def,
    dehomog_def, WithLp.ofLp_toLp, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  · exact (hc 0).fun_div (hc 2) hne
  · exact (hc 1).fun_div (hc 2) hne

private lemma hasDerivAt_abfhTangentLine_tauAsym
    (Z : ℝ → Fin 7 → EuclideanSpace ℝ (Fin 2)) (hZ0 : Z 0 = parabolaSample 1 tauAsym)
    (hZk : ∀ k : Fin 7, ∀ j : Fin 2,
      HasDerivAt (fun t ↦ Z t k j) (quarticPhasePerturb tauAsym k j) 0) :
    (∀ i, HasDerivAt (fun t ↦ abfhTangentLine (Z t 0) (Z t 1) (Z t 2) (Z t 3) (Z t 4) i)
      (![7596 / 5, 1512, 756] i) 0) ∧
    (∀ i, HasDerivAt (fun t ↦ abfhTangentLine (Z t 1) (Z t 2) (Z t 3) (Z t 4) (Z t 5) i)
      (![-216, -2448, 0] i) 0) ∧
    (∀ i, HasDerivAt (fun t ↦ abfhTangentLine (Z t 2) (Z t 3) (Z t 4) (Z t 5) (Z t 6) i)
      (![249120, -252288, -122688] i) 0) := by
  have hp : ∀ k : Fin 7, ∀ i : Fin 3, HasDerivAt (fun t ↦ EuclideanGeometry.affineToProj (Z t k) i)
      (![0, (tauAsym k) ^ 5 / 5, 0] i) 0 := fun k i ↦ by
    fin_cases i
    · simpa [EuclideanGeometry.affineToProj_def, quarticPhasePerturb] using hZk k 0
    · simpa [EuclideanGeometry.affineToProj_def, quarticPhasePerturb] using hZk k 1
    · simpa [EuclideanGeometry.affineToProj_def] using hasDerivAt_const 0 (1 : ℝ)
  have hval : ∀ k : Fin 7, EuclideanGeometry.affineToProj (Z 0 k) =
      ![tauAsym k, (1 / 2 : ℝ) * tauAsym k ^ 2, 1] := fun k ↦ by
    rw [hZ0]; ext i; fin_cases i <;> simp [parabolaSample_def]
  have hstep : ∀ (k₀ k₁ k₂ k₃ k₄ : Fin 7) (target : Fin 3 → ℝ),
      let a := fun k ↦ ![tauAsym k, (1 / 2 : ℝ) * tauAsym k ^ 2, 1]
      let d := fun k ↦ ![0, (tauAsym k) ^ 5 / 5, 0]
      let dl := fun u v ↦ d u ⨯₃ a v + a u ⨯₃ d v; let l := fun u v ↦ a u ⨯₃ a v
      let qa := l k₀ k₁ ⨯₃ l k₂ k₃; let dqa := dl k₀ k₁ ⨯₃ l k₂ k₃ + l k₀ k₁ ⨯₃ dl k₂ k₃
      let qb := l k₁ k₂ ⨯₃ l k₃ k₄; let dqb := dl k₁ k₂ ⨯₃ l k₃ k₄ + l k₁ k₂ ⨯₃ dl k₃ k₄
      let qab := qa ⨯₃ qb; let dqab := dqa ⨯₃ qb + qa ⨯₃ dqb
      let qc := l k₀ k₄ ⨯₃ qab; let dqc := dl k₀ k₄ ⨯₃ qab + l k₀ k₄ ⨯₃ dqab
      dqc ⨯₃ a k₂ + qc ⨯₃ d k₂ = target →
      ∀ i, HasDerivAt (fun t ↦ abfhTangentLine (Z t k₀) (Z t k₁) (Z t k₂) (Z t k₃) (Z t k₄) i)
        (target i) 0 := by
    intro k₀ k₁ k₂ k₃ k₄ target a d dl l qa dqa qb dqb qab dqab qc dqc htarg
    have qr := hasDerivAt_cross3 (hasDerivAt_cross3 (hasDerivAt_cross3 (hp k₀) (hp k₄))
      (hasDerivAt_cross3 (hasDerivAt_cross3 (hasDerivAt_cross3 (hp k₀) (hp k₁))
        (hasDerivAt_cross3 (hp k₂) (hp k₃))) (hasDerivAt_cross3 (hasDerivAt_cross3 (hp k₁) (hp k₂))
        (hasDerivAt_cross3 (hp k₃) (hp k₄))))) (hp k₂)
    intro j; have hqr := qr j
    simp only [← abfhHomogTangentLine_def, ← abfhTangentLine_eq_homog] at hqr
    convert hqr using 2; rw [← htarg, hval k₀, hval k₁, hval k₂, hval k₃, hval k₄]
  refine ⟨hstep 0 1 2 3 4 _ ?_, hstep 1 2 3 4 5 _ ?_, hstep 2 3 4 5 6 _ ?_⟩ <;>
    · ext i; fin_cases i <;> simp [tauAsym, cross_apply] <;> norm_num

private lemma hasDerivAt_rescaledConicCurv_line
    {τ : Fin 7 → ℝ} (hτ : StrictMono τ) (hτ3 : τ 3 = 0) :
    let F : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun q ↦ rescaledConicCurv q.1 q.2
    let p₀ : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) := (0, parabolaSample 1 τ)
    let v : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) := (0, quarticPhasePerturb τ)
    HasDerivAt (fun t : ℝ ↦ rescaledConicCurv 0 (parabolaSample 1 τ + t • quarticPhasePerturb τ))
      (fderiv ℝ F p₀ v) 0 := by
  intro F p₀ v
  have hF : ContDiffAt ℝ 2 F p₀ := contDiffAt_rescaledConicCurv
    (parabolaSample_mem_rescaledConicCurvDomain one_ne_zero hτ hτ3).2.2
  have hline : HasDerivAt (fun t : ℝ ↦ p₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p₀
  have hFd : HasFDerivAt F (fderiv ℝ F p₀) (p₀ + (0 : ℝ) • v) := by
    simpa using (hF.differentiableAt (by norm_num)).hasFDerivAt
  refine (hFd.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  rw [Function.comp_apply, show p₀ + t • v = (0, parabolaSample 1 τ + t • quarticPhasePerturb τ) by
    ext <;> simp [p₀, v]]

private lemma fderiv_rescaledConicCurv_tauAsym :
    let F : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun q ↦ rescaledConicCurv q.1 q.2
    fderiv ℝ F (0, parabolaSample 1 tauAsym) (0, quarticPhasePerturb tauAsym) = 6 / 5 := by
  intro F; let Z : ℝ → Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ parabolaSample 1 tauAsym + t • quarticPhasePerturb tauAsym
  have hZ_cont : Continuous Z := continuous_const.add (continuous_id.smul continuous_const)
  have hZ0 : Z 0 = parabolaSample 1 tauAsym := by simp [Z]
  obtain ⟨hQ2_0, hQ3_0, _⟩ :=
    parabolaSample_mem_rescaledConicCurvDomain one_ne_zero strictMono_tauAsym tauAsym_three
  obtain ⟨hm23_0, hm34_0, _⟩ := parabolaSample_nondeg strictMono_tauAsym tauAsym_three
  have hQ2_0_pt : projLineMeet (abfhTangentLine (Z 0 0) (Z 0 1) (Z 0 2) (Z 0 3) (Z 0 4))
      (abfhTangentLine (Z 0 1) (Z 0 2) (Z 0 3) (Z 0 4) (Z 0 5)) =
      WithLp.toLp 2 ![-(1 / 2 : ℝ), 0] := by
    rw [hZ0, hQ2_0]; ext i; fin_cases i <;> norm_num [tauAsym]
  have hQ3_0_pt : projLineMeet (abfhTangentLine (Z 0 1) (Z 0 2) (Z 0 3) (Z 0 4) (Z 0 5))
      (abfhTangentLine (Z 0 2) (Z 0 3) (Z 0 4) (Z 0 5) (Z 0 6)) =
      WithLp.toLp 2 ![1 / 2, 0] := by rw [hZ0, hQ3_0]; ext i; fin_cases i <;> norm_num [tauAsym]
  have hZk_hd : ∀ k : Fin 7, ∀ j : Fin 2,
      HasDerivAt (fun t ↦ Z t k j) (quarticPhasePerturb tauAsym k j) 0 := fun k j ↦ by
    rw [show (fun t ↦ Z t k j) = fun t ↦ parabolaSample 1 tauAsym k j +
        t * quarticPhasePerturb tauAsym k j from funext fun t ↦ by simp [Z]]
    convert (hasDerivAt_const 0 (parabolaSample 1 tauAsym k j)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (quarticPhasePerturb tauAsym k j)) using 1; simp
  obtain ⟨hr2_hd, hr3_hd, hr4_hd⟩ := hasDerivAt_abfhTangentLine_tauAsym Z hZ0 hZk_hd
  have hr_val : abfhTangentLine (Z 0 0) (Z 0 1) (Z 0 2) (Z 0 3) (Z 0 4) = ![-36, -36, -18] ∧
      abfhTangentLine (Z 0 1) (Z 0 2) (Z 0 3) (Z 0 4) (Z 0 5) = ![0, -180, 0] ∧
      abfhTangentLine (Z 0 2) (Z 0 3) (Z 0 4) (Z 0 5) (Z 0 6) = ![1440, -1440, -720] := by
    refine ⟨?_, ?_, ?_⟩ <;> · rw [hZ0]; ext i; fin_cases i <;>
      simp [abfhTangentLine_def, projLine_apply, parabolaSample_def, tauAsym, cross_apply] <;>
      norm_num
  rcases hr_val with ⟨hr2_0, hr3_0, hr4_0⟩
  have hQ2_hd : ∀ j : Fin 2, HasDerivAt (fun t ↦ projLineMeet
      (abfhTangentLine (Z t 0) (Z t 1) (Z t 2) (Z t 3) (Z t 4))
      (abfhTangentLine (Z t 1) (Z t 2) (Z t 3) (Z t 4) (Z t 5)) j)
      (![-(7 / 10 : ℝ), 3 / 5] j) 0 := fun j ↦ by
    convert hasDerivAt_projLineMeet hr2_hd hr3_hd (by rw [hr2_0, hr3_0]; simp [cross_apply]) j
      using 1
    rw [hr2_0, hr3_0]; fin_cases j <;> simp [cross_apply] <;> norm_num
  have hQ3_hd : ∀ j : Fin 2, HasDerivAt (fun t ↦ projLineMeet
      (abfhTangentLine (Z t 1) (Z t 2) (Z t 3) (Z t 4) (Z t 5))
      (abfhTangentLine (Z t 2) (Z t 3) (Z t 4) (Z t 5) (Z t 6)) j)
      (![-(19 / 10 : ℝ), -(3 / 5)] j) 0 := fun j ↦ by
    convert hasDerivAt_projLineMeet hr3_hd hr4_hd (by rw [hr3_0, hr4_0]; simp [cross_apply]) j
      using 1
    rw [hr3_0, hr4_0]; fin_cases j <;> simp [cross_apply] <;> norm_num
  have hZ3_eq : ∀ t : ℝ, Z t 3 = 0 := fun t ↦ by
    ext j; fin_cases j <;> simp [Z, parabolaSample_def, quarticPhasePerturb, tauAsym]
  have hArea0 : signedAreaCW (Z 0 2) (Z 0 3) (Z 0 4) = -(1 / 2) := by
    rw [hZ0]; simp [signedAreaCW_def, parabolaSample_def, tauAsym]; norm_num
  have hQ2_lt0_0 : projLineMeet (abfhTangentLine (Z 0 0) (Z 0 1) (Z 0 2) (Z 0 3) (Z 0 4))
      (abfhTangentLine (Z 0 1) (Z 0 2) (Z 0 3) (Z 0 4) (Z 0 5)) 0 < 0 := by rw [hQ2_0_pt]; norm_num
  have hQ3_gt0_0 : 0 < projLineMeet (abfhTangentLine (Z 0 1) (Z 0 2) (Z 0 3) (Z 0 4) (Z 0 5))
      (abfhTangentLine (Z 0 2) (Z 0 3) (Z 0 4) (Z 0 5) (Z 0 6)) 0 := by rw [hQ3_0_pt]; norm_num
  have hQ2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (-1 : ℝ) * projLineMeet
      (abfhTangentLine (Z t 0) (Z t 1) (Z t 2) (Z t 3) (Z t 4))
      (abfhTangentLine (Z t 1) (Z t 2) (Z t 3) (Z t 4) (Z t 5)) 0 > 0 :=
    (((continuousAt_projLineMeet_coord hm23_0 0).comp_of_eq hZ_cont.continuousAt hZ0).eventually
      (Iio_mem_nhds hQ2_lt0_0)).mono fun _ h ↦ by dsimp only [Function.comp_apply] at h; linarith
  have hQ3_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 : ℝ) * projLineMeet
      (abfhTangentLine (Z t 1) (Z t 2) (Z t 3) (Z t 4) (Z t 5))
      (abfhTangentLine (Z t 2) (Z t 3) (Z t 4) (Z t 5) (Z t 6)) 0 > 0 :=
    (((continuousAt_projLineMeet_coord hm34_0 0).comp_of_eq hZ_cont.continuousAt hZ0).eventually
      (Ioi_mem_nhds hQ3_gt0_0)).mono fun _ h ↦ by dsimp only [Function.comp_apply] at h; linarith
  have hbranch_hd : ∀ (Q : ℝ → EuclideanSpace ℝ (Fin 2)) (dQ : Fin 2 → ℝ) (sx : ℝ),
      (sx = -1 ∨ sx = 1) → Q 0 = WithLp.toLp 2 ![sx / 2, 0] →
      (∀ j, HasDerivAt (fun t ↦ Q t j) (dQ j) 0) → (∀ᶠ t in 𝓝 (0 : ℝ), sx * Q t 0 > 0) →
      HasDerivAt (fun t ↦ rescaledConicCurvPoint 0 (Z t 3) (Z t 2) (Z t 4) (Q t))
        (sx / 5 - 2 * sx * dQ 0 - 2 * dQ 1) 0 := by
    intro Q dQ sx hsx hQ0 hdQ hpos
    have hden_ne : signedAreaCW (Z 0 2) (Z 0 3) (Z 0 4) ^ 2 * (sx * Q 0 0) ^ 3 ≠ 0 := by
      rw [hArea0, hQ0]; rcases hsx with rfl | rfl <;> norm_num
    have hq := ((((hasDerivAt_signedAreaCW (hZk_hd 3) (hZk_hd 4) hdQ).const_mul 4).fun_mul
      (hasDerivAt_signedAreaCW (hZk_hd 2) (hZk_hd 4) hdQ)).fun_mul
      (hasDerivAt_signedAreaCW (hZk_hd 2) hdQ (hZk_hd 3))).fun_div
      (((hasDerivAt_signedAreaCW (hZk_hd 2) (hZk_hd 3) (hZk_hd 4)).fun_pow 2).fun_mul
        (((hdQ 0).const_mul sx).fun_pow 3)) hden_ne
    refine (hq.congr_of_eventuallyEq (hpos.mono fun t ht ↦ ?_)).congr_deriv ?_
    · dsimp only; rw [rescaledConicCurvPoint_def, hZ3_eq t, sub_zero]
      simp only [rescaledNormSq_def, zero_mul, add_zero]
      rw [show Q t 0 ^ 2 = (sx * Q t 0) ^ 2 by rcases hsx with rfl | rfl <;> ring,
        Real.sqrt_sq ht.le]
    · rw [hZ0, hQ0, show parabolaSample 1 tauAsym 2 = WithLp.toLp 2 ![-1, 1 / 2] from
          by ext i; fin_cases i <;> simp [parabolaSample_def, tauAsym],
        show parabolaSample 1 tauAsym 3 = 0 from
          by ext i; fin_cases i <;> simp [parabolaSample_def, tauAsym],
        show parabolaSample 1 tauAsym 4 = WithLp.toLp 2 ![1, 1 / 2] from
          by ext i; fin_cases i <;> simp [parabolaSample_def, tauAsym]]
      simp only [signedAreaCW_def, quarticPhasePerturb, tauAsym, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply]
      rcases hsx with rfl | rfl <;> ring
  have hK2 := hbranch_hd _ ![-(7 / 10 : ℝ), 3 / 5] (-1) (Or.inl rfl)
    (by rw [hQ2_0_pt]; ext i; fin_cases i <;> norm_num) hQ2_hd hQ2_ev
  have hK3 := hbranch_hd _ ![-(19 / 10 : ℝ), -(3 / 5)] 1 (Or.inr rfl) hQ3_0_pt hQ3_hd hQ3_ev
  have hsum : HasDerivAt (fun t ↦ rescaledConicCurv 0 (Z t)) (6 / 5) 0 := by
    convert (hK2.fun_add hK3).div_const 2 using 1
    · ext t; rw [rescaledConicCurv_def]
    · norm_num
  exact (hasDerivAt_rescaledConicCurv_line strictMono_tauAsym tauAsym_three).unique hsum

private lemma tendsto_div_pow_three_of_isBigO_pow_four {f : ℝ → ℝ}
    (hf : f =O[𝓝[>] 0] fun h ↦ h ^ 4) :
    Tendsto (fun h : ℝ ↦ f h / h ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlo : (fun h : ℝ ↦ h ^ 4) =o[𝓝[>] 0] fun h ↦ h ^ 3 := isLittleO_of_tendsto'
    (by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) h0
        exact ((pow_pos hh 3).ne' h0).elim)
    (hid.congr' (by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); field_simp [hh.ne']))
  exact (hf.trans_isLittleO hlo).tendsto_div_nhds_zero

private lemma unsigned_eq_signed_eventually {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : (fun h : ℝ ↦ 1 - f h) =O[𝓝[>] 0] fun h ↦ h ^ k) :
    (fun h : ℝ ↦ EuclideanGeometry.planarCurvature quarticPhaseCurve 0 - |f h|) =ᶠ[𝓝[>] 0]
      fun h ↦ EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 - f h := by
  have hk0 : Tendsto (fun h : ℝ ↦ h ^ k) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hpow : Tendsto (fun h : ℝ ↦ h ^ k) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ k)) :=
      (continuous_pow k : Continuous fun h : ℝ ↦ h ^ k).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [zero_pow (by omega : k ≠ 0)] at hpow
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hf.trans_tendsto hk0)
  filter_upwards [h1.eventually (Ioi_mem_nhds zero_lt_one)] with h hp
  rw [EuclideanGeometry.planarCurvature_def, planarSignedCurvature_quarticPhaseCurve_zero,
    abs_one, abs_of_pos hp]

/-- **3-point uniform arc-length counterexample**: on the smooth unit-speed curve
`quarticPhaseCurve` (`κ(0) = 1`), the non-symmetric stencil `tauAsym = (-3, -2, -1, 0, 1, 3, 5)`
satisfies quasi-uniformity AND exact equal arc length `h` between the middle three points
`P_2, P_3, P_4`, yet `(κ(0) - conicCurv) / h^3 → -(6 / 5)`, so `O(h^4)` fails for both signed
and unsigned curvature. -/
theorem conicCurv_threePointUniformArcLength_counterexample :
    ContDiff ℝ ∞ quarticPhaseCurve ∧
      (∀ s : ℝ, ‖deriv quarticPhaseCurve s‖ = 1) ∧
      EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 = 1 ∧
      (∀ h : ℝ, 0 < h →
        let s : Fin 7 → ℝ := fun k ↦ ![-3, -2, -1, 0, 1, 3, 5] k * h
        StrictMono s ∧ (∀ k : Fin 7, |s k| ≤ 5 * h) ∧
          (∀ i j : Fin 7, i < j → 1 * h ≤ s j - s i) ∧
          (∫ u in s 2..s 3, ‖deriv quarticPhaseCurve u‖ = h ∧
           ∫ u in s 3..s 4, ‖deriv quarticPhaseCurve u‖ = h)) ∧
      Tendsto (fun h : ℝ ↦ (EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
        conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
          (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
          (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
          (quarticPhaseCurve (5 * h))) / h ^ 3) (𝓝[>] 0) (𝓝 (-(6 / 5))) ∧
      ((fun h : ℝ ↦ EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
        conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
          (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
          (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
          (quarticPhaseCurve (5 * h))) =O[𝓝[>] 0] fun h ↦ h ^ 3) ∧
      ¬ ((fun h : ℝ ↦ EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
        conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
          (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
          (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
          (quarticPhaseCurve (5 * h))) =O[𝓝[>] 0] fun h ↦ h ^ 4) ∧
      ¬ ((fun h : ℝ ↦ EuclideanGeometry.planarCurvature quarticPhaseCurve 0 -
        |conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
          (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
          (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
          (quarticPhaseCurve (5 * h))|) =O[𝓝[>] 0] fun h ↦ h ^ 4) := by
  have hexp := rescaledConicCurv_quarticPhase_expansion strictMono_tauAsym tauAsym_three
  dsimp only at hexp; rw [fderiv_rescaledConicCurv_tauAsym] at hexp
  have htend : Tendsto (fun h : ℝ ↦ (EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
      conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
        (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
        (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
        (quarticPhaseCurve (5 * h))) / h ^ 3) (𝓝[>] 0) (𝓝 (-(6 / 5))) := by
    have hsub := (tendsto_const_nhds (x := -(6 / 5 : ℝ))).sub
      (tendsto_div_pow_three_of_isBigO_pow_four hexp)
    rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have ht : tauAsym 0 * h = -3 * h ∧ tauAsym 1 * h = -2 * h ∧ tauAsym 2 * h = -1 * h ∧
        tauAsym 3 * h = 0 * h ∧ tauAsym 4 * h = 1 * h ∧ tauAsym 5 * h = 3 * h ∧
        tauAsym 6 * h = 5 * h := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [planarSignedCurvature_quarticPhaseCurve_zero, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
      ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2]; field_simp [hh.ne']; ring
  have hO3 : (fun h : ℝ ↦ EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
      conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
        (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
        (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
        (quarticPhaseCurve (5 * h))) =O[𝓝[>] 0] fun h ↦ h ^ 3 := by
    refine ((htend.norm.isBoundedUnder_le.isBigO_one ℝ).mul
      (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝[>] 0))).congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); field_simp [hh.ne']
  have hnot : ∀ f : ℝ → ℝ, Tendsto (fun h : ℝ ↦ f h / h ^ 3) (𝓝[>] 0) (𝓝 (-(6 / 5 : ℝ))) →
      ¬ (f =O[𝓝[>] 0] fun h ↦ h ^ 4) := fun f ht hO ↦ (by norm_num : -(6 / 5 : ℝ) ≠ 0)
    (tendsto_nhds_unique ht (tendsto_div_pow_three_of_isBigO_pow_four hO))
  have hnot_unsigned : ¬ ((fun h : ℝ ↦ EuclideanGeometry.planarCurvature quarticPhaseCurve 0 -
      |conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
        (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
        (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
        (quarticPhaseCurve (5 * h))|) =O[𝓝[>] 0] fun h ↦ h ^ 4) := by
    have hev := unsigned_eq_signed_eventually (by norm_num : 1 ≤ 3) (by
      simpa only [planarSignedCurvature_quarticPhaseCurve_zero] using hO3)
    exact hnot _ (htend.congr' (hev.mono fun h he ↦ by dsimp only at he ⊢; rw [he]))
  refine ⟨contDiff_quarticPhaseCurve, norm_deriv_quarticPhaseCurve,
    planarSignedCurvature_quarticPhaseCurve_zero, fun h hh ↦ ?_, htend, hO3, hnot _ htend,
    hnot_unsigned⟩
  refine ⟨fun i j hij ↦ mul_lt_mul_of_pos_right (strictMono_tauAsym hij) hh,
    fun k ↦ by dsimp only; rw [abs_mul, abs_of_pos hh]
               exact mul_le_mul_of_nonneg_right (by fin_cases k <;> norm_num) hh.le,
    fun i j hij ↦ (mul_le_mul_of_nonneg_right
      (by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num) hh.le).trans_eq (sub_mul _ _ _),
    ?_, ?_⟩ <;> · dsimp only; rw [arcLength_quarticPhaseCurve]; simp

private lemma fderiv_rescaledConicCurv_tauSym :
    let F : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun q ↦ rescaledConicCurv q.1 q.2
    fderiv ℝ F (0, parabolaSample 1 tauSym) (0, quarticPhasePerturb tauSym) = 0 := by
  intro F; let p₀ : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) := (0, parabolaSample 1 tauSym)
  let v : ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 2)) := (0, quarticPhasePerturb tauSym)
  let g : ℝ → ℝ := fun t ↦ rescaledConicCurv 0
    (parabolaSample 1 tauSym + t • quarticPhasePerturb tauSym)
  have hg_hd : HasDerivAt g (fderiv ℝ F p₀ v) 0 :=
    hasDerivAt_rescaledConicCurv_line strictMono_tauSym tauSym_three
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    have htau_rev : ∀ k : Fin 7, tauSym (Fin.rev k) = -tauSym k := fun k ↦ by
      fin_cases k <;> norm_num [tauSym]
    have hrevZ : reverseReflect (parabolaSample 1 tauSym + t • quarticPhasePerturb tauSym) =
        parabolaSample 1 tauSym + (-t) • quarticPhasePerturb tauSym := by
      ext k j; fin_cases j <;>
        simp [reverseReflect_def, reflectX_def, parabolaSample_def, quarticPhasePerturb, htau_rev k]
      ring
    dsimp only [g]; rw [← hrevZ, rescaledConicCurv_reverseReflect]
  have hg_neg : HasDerivAt g (-(fderiv ℝ F p₀ v)) 0 := by
    have h1 := (by simpa only [neg_zero] using hg_hd :
      HasDerivAt g (fderiv ℝ F p₀ v) (-0)).comp 0 (hasDerivAt_neg 0)
    rw [show (g ∘ Neg.neg) = g from funext hg_even] at h1; simpa using h1
  linarith [hg_hd.unique hg_neg]

private lemma quarticPhaseCurve_nonconic :
    ¬ ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.IsSymm ∧ M.det ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ),
        EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (quarticPhaseCurve s)) := by
  rintro ⟨M, hMsym, hMdet, hOn_ev⟩
  have h_inj : Set.InjOn quarticPhaseCurve (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    have hc : ∀ s : ℝ, HasDerivAt (fun x ↦ quarticPhaseCurve x 0) (Real.cos (s + s ^ 4)) s :=
      fun s ↦ by
        rw [show (fun x ↦ quarticPhaseCurve x 0) = fun x ↦ ∫ u in (0 : ℝ)..x, Real.cos (u + u ^ 4)
          from funext fun x ↦ by simp [quarticPhaseCurve_def]]
        exact ((by fun_prop : Continuous fun u : ℝ ↦
          Real.cos (u + u ^ 4)).integral_hasStrictDerivAt 0 s).hasDerivAt
    have hpos : ∀ s ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), 0 < Real.cos (s + s ^ 4) := fun s hs ↦ by
      have hsabs : |s| < 1 / 2 := abs_lt.mpr hs
      have h2 : |s| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg s]
      have h4 : |s| ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg (|s| ^ 2)]
      have h1 : |s + s ^ 4| ≤ |s| + |s| ^ 4 := (abs_add_le s (s ^ 4)).trans_eq (by rw [abs_pow])
      exact Real.cos_pos_of_mem_Ioo (abs_lt.mp (by linarith [Real.two_le_pi]))
    have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo (-(1 / 2 : ℝ)) (1 / 2))
      (fun s _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        contDiff_quarticPhaseCurve.continuous).continuousWithinAt)
      (fun s _ ↦ (hc s).hasDerivWithinAt) (fun s hs ↦ hpos s (interior_subset hs))
    exact fun a ha b hb hab ↦ hmono.injOn ha hb (congrArg (fun p ↦ p 0) hab)
  have hZ : Tendsto (fun h : ℝ ↦ scaledSample quarticPhaseCurve tauAsym h) (𝓝[>] 0)
      (𝓝 (parabolaSample 1 tauAsym)) := by
    have hdiff0 := (scaledSample_quarticPhase_sub_unitCircle_isBigO_three tauAsym).trans_tendsto
      (((continuous_pow 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp))
    have hYt : Tendsto (fun h : ℝ ↦ scaledSample unitCircleFrenet tauAsym h) (𝓝[>] 0)
        (𝓝 (parabolaSample 1 tauAsym)) :=
      continuous_snd.continuousAt.tendsto.comp (scaledSample_unitCircle_tendsto tauAsym)
    simpa only [sub_add_cancel, zero_add] using hdiff0.add hYt
  have hcone := conicCurv_isOnConic_eventually_one hMsym hMdet strictMono_tauAsym tauAsym_three
    (by ext i; fin_cases i <;> simp [quarticPhaseCurve_def])
    (by simpa using (hasDerivAt_quarticPhaseCurve 0).deriv)
    (contDiff_quarticPhaseCurve.contDiffAt.of_le (by norm_num))
    planarSignedCurvature_quarticPhaseCurve_zero (by norm_num : (0 : ℝ) < 1 / 2) h_inj hOn_ev hZ
  have hO4_false : (fun h : ℝ ↦ EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
      conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
        (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
        (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
        (quarticPhaseCurve (5 * h))) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
    have hev : (fun h : ℝ ↦ EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
        conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
          (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
          (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
          (quarticPhaseCurve (5 * h))) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := hcone.mono fun h h1 ↦ by
      have h1' : conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
          (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
          (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (3 * h))
          (quarticPhaseCurve (5 * h)) = 1 := by simpa [tauAsym] using h1
      dsimp only; rw [planarSignedCurvature_quarticPhaseCurve_zero, h1', sub_self]
    exact (isBigO_zero _ _).congr' hev.symm EventuallyEq.rfl
  exact conicCurv_threePointUniformArcLength_counterexample.2.2.2.2.2.2.1 hO4_false

/-- **Non-conic 7-point uniform arc-length `O(h^4)` witness**: `quarticPhaseCurve` is smooth,
unit-speed with `κ(0) = 1`, does not lie locally near `0` on any nonsingular symmetric conic, yet
symmetric uniform arc-length sampling achieves `O(h^4)` error for both signed and unsigned
curvature. -/
theorem conicCurv_nonConic_uniformArcLength_order_four_witness :
    ContDiff ℝ ∞ quarticPhaseCurve ∧
      (∀ s : ℝ, ‖deriv quarticPhaseCurve s‖ = 1) ∧
      EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 = 1 ∧
      (¬ ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.IsSymm ∧ M.det ≠ 0 ∧
        ∀ᶠ s in 𝓝 (0 : ℝ),
          EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (quarticPhaseCurve s))) ∧
      (∀ h : ℝ, 0 < h → ∀ k : Fin 6,
        ∫ u in (((k : ℝ) - 3) * h)..((((k : ℕ) + 1 : ℝ) - 3) * h),
          ‖deriv quarticPhaseCurve u‖ = h) ∧
      ((fun h : ℝ ↦ EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
        conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
          (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
          (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (2 * h))
          (quarticPhaseCurve (3 * h))) =O[𝓝[>] 0] fun h ↦ h ^ 4) ∧
      ((fun h : ℝ ↦ EuclideanGeometry.planarCurvature quarticPhaseCurve 0 -
        |conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
          (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
          (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (2 * h))
          (quarticPhaseCurve (3 * h))|) =O[𝓝[>] 0] fun h ↦ h ^ 4) := by
  have hexp := rescaledConicCurv_quarticPhase_expansion strictMono_tauSym tauSym_three
  dsimp only at hexp; rw [fderiv_rescaledConicCurv_tauSym] at hexp
  have hO4_signed : (fun h : ℝ ↦ EuclideanGeometry.planarSignedCurvature quarticPhaseCurve 0 -
      conicCurv (quarticPhaseCurve (-3 * h)) (quarticPhaseCurve (-2 * h))
        (quarticPhaseCurve (-1 * h)) (quarticPhaseCurve (0 * h))
        (quarticPhaseCurve (1 * h)) (quarticPhaseCurve (2 * h))
        (quarticPhaseCurve (3 * h))) =O[𝓝[>] 0] fun h ↦ h ^ 4 := by
    refine hexp.neg_left.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    have ht : tauSym 0 * h = -3 * h ∧ tauSym 1 * h = -2 * h ∧ tauSym 2 * h = -1 * h ∧
        tauSym 3 * h = 0 * h ∧ tauSym 4 * h = 1 * h ∧ tauSym 5 * h = 2 * h ∧
        tauSym 6 * h = 3 * h := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only; rw [planarSignedCurvature_quarticPhaseCurve_zero, ht.1, ht.2.1, ht.2.2.1,
      ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2]; ring
  have hO4_unsigned := hO4_signed.congr' (unsigned_eq_signed_eventually (by norm_num : 1 ≤ 4) (by
    simpa only [planarSignedCurvature_quarticPhaseCurve_zero] using hO4_signed)).symm
    EventuallyEq.rfl
  refine ⟨contDiff_quarticPhaseCurve, norm_deriv_quarticPhaseCurve,
    planarSignedCurvature_quarticPhaseCurve_zero, quarticPhaseCurve_nonconic, ?_, hO4_signed,
    hO4_unsigned⟩
  intro h _ k; rw [arcLength_quarticPhaseCurve]; ring

end CounterexamplesAndWitness

end Papers.arxiv_2503_20938
