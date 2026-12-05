module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lehavi, Brian Osserman, "A polynomial
   formula for the perspective four points problem", arXiv:2501.13058v2,
   https://arxiv.org/abs/2501.13058, DOI: https://doi.org/10.1007/s11263-025-02660-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2501_13058.Algorithm
public import Papers.arxiv_2501_13058.Coefficients
public import Papers.arxiv_2501_13058.Elimination
public import Papers.arxiv_2501_13058.Example
public import Papers.arxiv_2501_13058.Geometry
public import Papers.arxiv_2501_13058.Variety

import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Four-Point Algorithm, Polynomial Degrees, Minimal-LCM Variety Constraints, and Example
Completions

Formalization of the remaining algorithmic, univariate polynomial, `\tau_{0,2}` elimination,
minimal-LCM cleared-denominator variety constraint, and Example `\label{ex:example}` / Remark
`\label{rmr:solution}` details from Sections 3 and 5 of David Lehavi and Brian Osserman,
*A polynomial formula for the perspective four points problem* (`arXiv:2501.13058v2`), using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2501_13058.fourPointAlgorithm`,
  `Papers.arxiv_2501_13058.fourPointAlgorithm_spec`,
  `Papers.arxiv_2501_13058.fourPointAlgorithm_example`,
  `Papers.arxiv_2501_13058.algorithm_recovers_depths_of_neg`,
  `Papers.arxiv_2501_13058.example_algorithm_recovers_depths_of_neg`,
  `Papers.arxiv_2501_13058.algorithm_sign_obstruction_of_mixed_signs`,
  `Papers.arxiv_2501_13058.example_algorithm_sign_obstruction_of_mixed_signs`
* `Papers.arxiv_2501_13058.elimQuadPoly`,
  `Papers.arxiv_2501_13058.elimQuadPoly_natDegree_eq_two`,
  `Papers.arxiv_2501_13058.elimLinearPoly`,
  `Papers.arxiv_2501_13058.elimLinearPoly_natDegree_eq_one`,
  `Papers.arxiv_2501_13058.linearPoly`,
  `Papers.arxiv_2501_13058.linearPoly_natDegree_eq_one`
* `Papers.arxiv_2501_13058.quadPolyAtDepthSq_three_cancel_swap_zero_two_mem_ideal`,
  `Papers.arxiv_2501_13058.evalLinearSlope_three_swap_zero_two_ex_ne_zero`
* `Papers.arxiv_2501_13058.coeffPolySlope`, `Papers.arxiv_2501_13058.halfOffDenFactor`,
  `Papers.arxiv_2501_13058.reducedVarMinor1Poly`,
  `Papers.arxiv_2501_13058.reducedVarMinor2Poly`,
  `Papers.arxiv_2501_13058.varMinor1Poly_eq_mul_reduced`,
  `Papers.arxiv_2501_13058.varMinor2Poly_eq_mul_reduced`,
  `Papers.arxiv_2501_13058.ReducedSatisfiesVarietyConstraints`,
  `Papers.arxiv_2501_13058.reducedSatisfiesVarietyConstraints_of_satisfiesIncidence`,
  `Papers.arxiv_2501_13058.prp_var_eqs_reduced`,
  `Papers.arxiv_2501_13058.example_reducedSatisfiesVarietyConstraints`
* `Papers.arxiv_2501_13058.affineIndependent_exampleP3D`,
  `Papers.arxiv_2501_13058.exampleZ_rotated_dist_sq_eq`,
  `Papers.arxiv_2501_13058.example_early_rejection_witness`

## Source correspondence

* `four_point_correspondence.tex`
  (Section `\label{s:algorithm}` and Section `\label{s:solving}`):
  - Algorithm Steps 1--6 & Corollary `\label{cor:algorithm-works}` (lines 224--254, 676--715):
    `fourPointAlgorithm`, `fourPointAlgorithm_spec`, `fourPointAlgorithm_example`,
    `algorithm_recovers_depths_of_neg`, `example_algorithm_recovers_depths_of_neg`,
    `algorithm_sign_obstruction_of_mixed_signs`,
    `example_algorithm_sign_obstruction_of_mixed_signs`.
  - Theorem `\label{thm:main-qi}` & Lemma `\label{lma:linear}` (lines 537--623):
    `elimQuadPoly`, `elimQuadPoly_natDegree_eq_two`, `elimLinearPoly`,
    `elimLinearPoly_natDegree_eq_one`, `linearPoly`, `linearPoly_natDegree_eq_one`,
    `quadPolyAtDepthSq_three_cancel_swap_zero_two_mem_ideal`,
    `evalLinearSlope_three_swap_zero_two_ex_ne_zero`.
  - Proposition `\label{prp:var-eqs}` (lines 741--815): `reducedVarMinor1Poly`,
    `reducedVarMinor2Poly`, `varMinor1Poly_eq_mul_reduced`,
    `ReducedSatisfiesVarietyConstraints`,
    `reducedSatisfiesVarietyConstraints_of_satisfiesIncidence`, `prp_var_eqs_reduced`,
    `example_reducedSatisfiesVarietyConstraints`.
  - Example `\label{ex:example}` & Remark `\label{rmr:solution}` (lines 625--661):
    `affineIndependent_exampleP3D`, `exampleZ_rotated_dist_sq_eq`,
    `fourPointAlgorithm_example`, `example_reducedSatisfiesVarietyConstraints`,
    `example_algorithm_recovers_depths_of_neg`,
    `example_algorithm_sign_obstruction_of_mixed_signs`,
    `example_early_rejection_witness`.

## Formalization notes

In the proof of Lemma `\label{lma:linear}` (`four_point_correspondence.tex:615`,
`arXiv:2501.13058v2`), the text writes `\tau_{1,2}` for `Q_3` (which leaves `Q_3`
skew-symmetric). Here `quadPolyAtDepthSq_three_cancel_swap_zero_two_mem_ideal` and
`evalLinearSlope_three_swap_zero_two_ex_ne_zero` confirm that `\tau_{0,2} = Equiv.swap 0 2` (like
`\tau_{0,1} = Equiv.swap 0 1` in `Elimination.lean`) produces a nonzero linear elimination equation
for `z_3^2`.
-/

public section

namespace Papers.arxiv_2501_13058

open scoped RealInnerProductSpace LinearAlgebra.Projectivization Polynomial
open MvPolynomial

/-! ### 1. Explicit four-point algorithm (`\S\ref{s:algorithm}`, Steps 1--6) -/

/-- Explicit six-step four-point perspective algorithm (`\S\ref{s:algorithm}`, Steps 1--6):
selects a candidate depth tuple `(z₀, z₁, z₂, z₃)` in `candidateDepthTuplesFinset P pOrig`
minimizing `incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)` when nonempty,
and rescales to original-canvas depths via `originalCanvasDepth pOrig` (returning `0` if empty). -/
@[expose] noncomputable def fourPointAlgorithm (P pOrig : Fin 4 → Euc3) : Fin 4 → ℝ :=
  if h : (candidateDepthTuplesFinset P pOrig).Nonempty then
    originalCanvasDepth pOrig
      (Classical.choose
        (Finset.exists_min_image (candidateDepthTuplesFinset P pOrig)
          (incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)) h))
  else
    0

/-- Definitional unfolding of `fourPointAlgorithm`. -/
theorem fourPointAlgorithm_def (P pOrig : Fin 4 → Euc3) :
    fourPointAlgorithm P pOrig =
      if h : (candidateDepthTuplesFinset P pOrig).Nonempty then
        originalCanvasDepth pOrig
          (Classical.choose
            (Finset.exists_min_image (candidateDepthTuplesFinset P pOrig)
              (incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)) h))
      else
        0 := by rfl

/-- If `zbar ∈ candidateDepthTuplesFinset P pOrig` has zero `incidenceError` and is the unique
candidate with zero `incidenceError`, then `fourPointAlgorithm P pOrig` equals
`originalCanvasDepth pOrig zbar`. -/
theorem fourPointAlgorithm_eq_of_unique_zero {P pOrig : Fin 4 → Euc3} {zbar : Fin 4 → ℝ}
    (hzbar_mem : zbar ∈ candidateDepthTuplesFinset P pOrig)
    (hz_err : incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) zbar = 0)
    (hz_uniq : ∀ w ∈ candidateDepthTuplesFinset P pOrig,
      w ≠ zbar → 0 < incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) w) :
    fourPointAlgorithm P pOrig = originalCanvasDepth pOrig zbar := by
  have hne : (candidateDepthTuplesFinset P pOrig).Nonempty := ⟨zbar, hzbar_mem⟩
  rw [fourPointAlgorithm_def]
  split_ifs
  set zMin := Classical.choose
    (Finset.exists_min_image (candidateDepthTuplesFinset P pOrig)
      (incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)) hne)
  have hzMin_spec := Classical.choose_spec
    (Finset.exists_min_image (candidateDepthTuplesFinset P pOrig)
      (incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)) hne)
  have hzMin_eq : zMin = zbar := by
    by_contra hneq
    have hpos := hz_uniq zMin hzMin_spec.1 hneq
    have hle := hzMin_spec.2 zbar hzbar_mem
    linarith
  rw [hzMin_eq]

/-- Correctness specification of `fourPointAlgorithm`: under the
hypotheses of `algorithm_recovers_depths`, `zOrig := fourPointAlgorithm P pOrig` satisfies
`0 < zOrig i`, `T (P i) = zOrig i • pOrig i`, and
`‖zOrig i • pOrig i - zOrig j • pOrig j‖ = ‖P i - P j‖`. -/
theorem fourPointAlgorithm_spec (P pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i : Fin 4, IsOnCanvas (pOrig i))
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0)
    (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (hTmem : ∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i)
    (hfront : ∀ i : Fin 4, 0 < (T (P i)) 2)
    (hgen : ∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) :
    let zOrig := fourPointAlgorithm P pOrig
    (∀ i : Fin 4, 0 < zOrig i) ∧
    (∀ i : Fin 4, T (P i) = zOrig i • pOrig i) ∧
    (∀ i j : Fin 4, ‖zOrig i • pOrig i - zOrig j • pOrig j‖ = ‖P i - P j‖) := by
  obtain ⟨_, zbar, hzbar_mem, hz_err, hz_uniq, hzpos, hT_eq, _⟩ :=
    algorithm_recovers_depths P pOrig hpOrig hno T hTmem hfront hgen
  have halg : fourPointAlgorithm P pOrig = originalCanvasDepth pOrig zbar :=
    fourPointAlgorithm_eq_of_unique_zero hzbar_mem hz_err hz_uniq
  dsimp only
  rw [halg]
  refine ⟨hzpos, hT_eq, fun i j ↦ ?_⟩
  rw [← hT_eq i, ← hT_eq j, ← dist_eq_norm, ← dist_eq_norm, T.dist_map]

/-- Back-of-camera recovery (`\S\ref{s:algorithm}`, Step 4 & `\label{cor:algorithm-works}`):
when all four transformed points `T (P i)` lie strictly behind the camera (`(T (P i)) 2 < 0`),
the negated rigid motion `Tneg = T.trans (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv`
places every `Tneg (P i) = -(T (P i))` in front of the camera (`0 < (-(T (P i))) 2`), so
`zOrig := fourPointAlgorithm P pOrig` satisfies `0 < zOrig i`, `-(T (P i)) = zOrig i • pOrig i`,
and `‖zOrig i • pOrig i - zOrig j • pOrig j‖ = ‖P i - P j‖`. -/
theorem algorithm_recovers_depths_of_neg (P pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i : Fin 4, IsOnCanvas (pOrig i))
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0)
    (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (hTmem : ∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i)
    (hback : ∀ i : Fin 4, (T (P i)) 2 < 0)
    (hgen : ∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) :
    let zOrig := fourPointAlgorithm P pOrig
    (∀ i : Fin 4, 0 < zOrig i) ∧
    (∀ i : Fin 4, -(T (P i)) = zOrig i • pOrig i) ∧
    (∀ i j : Fin 4, ‖zOrig i • pOrig i - zOrig j • pOrig j‖ = ‖P i - P j‖) := by
  let Tneg : Euc3 ≃ᵃⁱ[ℝ] Euc3 :=
    T.trans (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have hTneg_apply : ∀ x : Euc3, Tneg x = -(T x) := fun _ ↦ rfl
  have hTmem' : ∀ i : Fin 4, ∃ lam : ℝ, Tneg (P i) = lam • pOrig i := by
    intro i
    rcases hTmem i with ⟨lam, hlam⟩
    refine ⟨-lam, ?_⟩
    rw [hTneg_apply, hlam, neg_smul]
  have hfront' : ∀ i : Fin 4, 0 < (Tneg (P i)) 2 := by
    intro i
    rw [hTneg_apply, PiLp.neg_apply]
    linarith [hback i]
  have hspec := fourPointAlgorithm_spec P pOrig hpOrig hno Tneg hTmem' hfront' hgen
  simpa only [hTneg_apply] using hspec

/-- Mixed-sign depth obstruction (`four_point_correspondence.tex`, line 702): if `pOrig` lies on
`z = 1` with `0 < ⟪pOrig i, pOrig 3⟫` for all `i`, a rigid transformation `T` maps
`T (P i) = zOrig i • pOrig i` with mixed signs `0 < zOrig 0` and `zOrig 3 < 0`, and
`∀ i, evalLinearSlope i ≠ 0`, then every candidate in `candidateDepthTuplesFinset P pOrig` has
strictly positive `incidenceError`. -/
theorem algorithm_sign_obstruction_of_mixed_signs (P pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i : Fin 4, IsOnCanvas (pOrig i))
    (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (zOrig : Fin 4 → ℝ)
    (hT : ∀ i : Fin 4, T (P i) = zOrig i • pOrig i)
    (hz0 : 0 < zOrig 0) (hz3 : zOrig 3 < 0)
    (hdot : ∀ i : Fin 4, 0 < ⟪pOrig i, pOrig 3⟫)
    (hgen : ∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) :
    ∀ w ∈ candidateDepthTuplesFinset P pOrig,
      0 < incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) w := by
  have hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0 := fun i ↦ (hdot i).ne'
  let L : Fin 4 → ℙ ℝ Euc3 := fun i ↦ Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero
  have hnoL : IsNonOrthogonalLines L := fun i ↦
    (nonOrthogonalLine_mk_iff (hpOrig i).ne_zero (hpOrig 3).ne_zero).mpr (hno i)
  obtain ⟨R, hR3⟩ := exists_oriented_rotation_opticalAxis (pOrig 3) (hpOrig 3).ne_zero
  have hnorm3 : 0 < ‖pOrig 3‖ := norm_pos_iff.mpr (hpOrig 3).ne_zero
  have hR3_line : mapLine R (L 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero := by
    rw [mapLine_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 ‖pOrig 3‖ hnorm3.ne', hR3.symm⟩
  let p : Fin 4 → Euc3 := fun i ↦ rotatedCanvasPoint R (L i)
  have hp_on : ∀ i : Fin 4, IsOnCanvas (p i) :=
    fun i ↦ (rotatedCanvasPoint_spec hR3_line (hnoL i)).1
  have hRp : ∀ i : Fin 4, R (pOrig i) = (R (pOrig i) 2) • p i := by
    intro i
    have hmk1 : Projectivization.mk ℝ (R (pOrig i)) (R.map_ne_zero_iff.mpr (hpOrig i).ne_zero) =
        mapLine R (L i) := rfl
    have hmk : Projectivization.mk ℝ (R (pOrig i)) (R.map_ne_zero_iff.mpr (hpOrig i).ne_zero) =
        Projectivization.mk ℝ (p i) (hp_on i).ne_zero :=
      hmk1.trans (rotatedCanvasPoint_spec hR3_line (hnoL i)).2.symm
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨u, hu⟩
    have hcoord : (u : ℝ) = R (pOrig i) 2 := by
      have h2 := congrArg (fun v : Euc3 ↦ v 2) hu
      change (u : ℝ) * p i 2 = R (pOrig i) 2 at h2
      rw [(hp_on i : p i 2 = 1), mul_one] at h2
      exact h2
    rw [← hcoord]; exact hu.symm
  let zbar : Fin 4 → ℝ := fun i ↦ (R (T (P i))) 2
  have hRT : ∀ i : Fin 4, R (T (P i)) = zbar i • p i := by
    intro i
    have h1 : R (T (P i)) = (zOrig i * R (pOrig i) 2) • p i := by
      calc
        R (T (P i)) = zOrig i • R (pOrig i) := by rw [hT i, map_smul]
        _ = zOrig i • ((R (pOrig i) 2) • p i) := congrArg (zOrig i • ·) (hRp i)
        _ = (zOrig i * R (pOrig i) 2) • p i := smul_smul _ _ _
    have h2 : zbar i = zOrig i * R (pOrig i) 2 := by
      have hc := congrArg (fun v : Euc3 ↦ v 2) h1
      change zbar i = (zOrig i * R (pOrig i) 2) * p i 2 at hc
      rw [(hp_on i : p i 2 = 1), mul_one] at hc
      exact hc
    rw [h2]; exact h1
  have hinc_zbar : SatisfiesIncidence (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) zbar := by
    have hb : linesB L = canvasB pOrig :=
      funext fun i ↦ (canvasB_eq_linesB pOrig (fun k ↦ (hpOrig k).ne_zero) i).symm
    have hd : linesD L = canvasD pOrig :=
      funext fun i ↦ (canvasD_eq_linesD pOrig (fun k ↦ (hpOrig k).ne_zero) i).symm
    rw [← hb, ← hd, satisfiesIncidence_iff_rotated_dist_sq_eq P L hnoL R hR3_line zbar]
    intro i j
    rw [← hRT i, ← hRT j, ← map_sub, R.norm_map, ← dist_eq_norm,
      ← T.dist_map (P i) (P j), dist_eq_norm]
  have hzbar3_neg : zbar 3 < 0 := by
    have h3 : zbar 3 = zOrig 3 * ‖pOrig 3‖ := by
      change (R (T (P 3))) 2 = zOrig 3 * ‖pOrig 3‖
      rw [hT 3, map_smul, hR3, smul_smul]
      change (zOrig 3 * ‖pOrig 3‖) * opticalAxis 2 = zOrig 3 * ‖pOrig 3‖
      rw [opticalAxis_apply]; simp
    rw [h3]
    exact mul_neg_of_neg_of_pos hz3 hnorm3
  have hzbar0_pos : 0 < zbar 0 := by
    have hdot0 : ⟪pOrig 0, pOrig 3⟫ = ‖pOrig 3‖ * R (pOrig 0) 2 := by
      calc
        ⟪pOrig 0, pOrig 3⟫ = ⟪R (pOrig 0), R (pOrig 3)⟫ := (R.inner_map_map _ _).symm
        _ = ⟪R (pOrig 0), ‖pOrig 3‖ • opticalAxis⟫ := by rw [hR3]
        _ = ‖pOrig 3‖ * ⟪R (pOrig 0), opticalAxis⟫ := real_inner_smul_right _ _ _
        _ = ‖pOrig 3‖ * R (pOrig 0) 2 := by rw [inner_opticalAxis_right]
    have hR0_pos : 0 < R (pOrig 0) 2 := by
      have hm := hdot 0
      rw [hdot0] at hm
      exact pos_of_mul_pos_right hm hnorm3.le
    have h0 : zbar 0 = zOrig 0 * R (pOrig 0) 2 := by
      change (R (T (P 0))) 2 = zOrig 0 * R (pOrig 0) 2
      rw [hT 0, map_smul]; rfl
    rw [h0]
    exact mul_pos hz0 hR0_pos
  intro w hw
  refine lt_of_le_of_ne (incidenceError_nonneg _ _ _ _ w) fun herr0 ↦ ?_
  have hinc_w : SatisfiesIncidence (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) w :=
    (incidenceError_eq_zero_iff _ _ _ _ w).mp herr0.symm
  have hw0_sq : w 0 ^ 2 = zbar 0 ^ 2 := sq_eq_of_satisfiesIncidence hgen hinc_w hinc_zbar 0
  have hw3_sq : w 3 ^ 2 = zbar 3 ^ 2 := sq_eq_of_satisfiesIncidence hgen hinc_w hinc_zbar 3
  rw [mem_candidateDepthTuplesFinset_iff] at hw
  rcases hw with ⟨α, _, rfl⟩
  have hw0_nn : 0 ≤ signedDepth pOrig 0 (α 0) := by
    rw [signedDepth_def, ite_eq_left_iff.mpr (fun h ↦ absurd (hdot 0).le h), one_mul]
    exact Real.sqrt_nonneg _
  have hw3_nn : 0 ≤ signedDepth pOrig 3 (α 3) := by
    rw [signedDepth_three]; exact Real.sqrt_nonneg _
  have hw0_eq : signedDepth pOrig 0 (α 0) = zbar 0 :=
    (sq_eq_sq₀ hw0_nn hzbar0_pos.le).mp hw0_sq
  have hw3_eq : signedDepth pOrig 3 (α 3) = -zbar 3 :=
    (sq_eq_sq₀ hw3_nn (by linarith)).mp (by linear_combination hw3_sq)
  have hc0_z := hinc_zbar.2 0
  have hc0_w := hinc_w.2 0
  change ptsC P 0 = zbar 3 ^ 2 + canvasB pOrig 0 * zbar 0 ^ 2 - 2 * zbar 0 * zbar 3 at hc0_z
  change ptsC P 0 = signedDepth pOrig 3 (α 3) ^ 2 +
    canvasB pOrig 0 * signedDepth pOrig 0 (α 0) ^ 2 -
    2 * signedDepth pOrig 0 (α 0) * signedDepth pOrig 3 (α 3) at hc0_w
  rw [hw0_eq, hw3_eq] at hc0_w
  have hzero : 4 * zbar 0 * zbar 3 = 0 := by linarith
  have hneg : 4 * zbar 0 * zbar 3 < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) hzbar0_pos) hzbar3_neg
  linarith

/-! ### 2. Univariate polynomial wrappers (`\label{thm:main-qi}` & `\label{lma:linear}`) -/

/-- Univariate quadratic elimination polynomial
`Qᵢ(x) = X_{i,2} x² + X_{i,1} x + X_{i,0} ∈ (R[a, c, b, d])[x]` over `MvPolynomial CoordVar R`
(Theorem `\label{thm:main-qi}`). -/
@[expose] noncomputable def elimQuadPoly (R : Type*) [CommRing R] (i : Fin 4) :
    Polynomial (MvPolynomial CoordVar R) :=
  Polynomial.C (MvPolynomial.map (Int.castRingHom R) (coeffPoly i 2)) * Polynomial.X ^ 2 +
    Polynomial.C (MvPolynomial.map (Int.castRingHom R) (coeffPoly i 1)) * Polynomial.X +
    Polynomial.C (MvPolynomial.map (Int.castRingHom R) (coeffPoly i 0))

/-- Definitional unfolding of `elimQuadPoly`. -/
theorem elimQuadPoly_def (R : Type*) [CommRing R] (i : Fin 4) :
    elimQuadPoly R i =
      Polynomial.C (MvPolynomial.map (Int.castRingHom R) (coeffPoly i 2)) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.map (Int.castRingHom R) (coeffPoly i 1)) * Polynomial.X +
        Polynomial.C (MvPolynomial.map (Int.castRingHom R) (coeffPoly i 0)) := rfl

private lemma map_coeffPoly_two_ne_zero (R : Type*) [CommRing R] [CharZero R] (i : Fin 4) :
    MvPolynomial.map (Int.castRingHom R) (coeffPoly i 2) ≠ 0 := by
  intro h0
  have hint : coeffPoly i 2 = 0 :=
    MvPolynomial.map_injective (Int.castRingHom R) Int.cast_injective (by simpa using h0)
  have hev := congrArg (MvPolynomial.aeval (coordVal exA exC exB exD)) hint
  rw [aeval_coeffPoly, map_zero] at hev
  exact evalCoeff_two_ex_ne_zero i hev

/-- Over any integral domain `R` of characteristic `0`, `elimQuadPoly R i` has exact
`natDegree = 2` (Theorem `\label{thm:main-qi}`). -/
theorem elimQuadPoly_natDegree_eq_two (R : Type*) [CommRing R] [CharZero R] [NoZeroDivisors R]
    (i : Fin 4) : (elimQuadPoly R i).natDegree = 2 := by
  rw [elimQuadPoly_def]
  refine le_antisymm ?_ ?_
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C]))
        (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C]))))
      (by simp [Polynomial.natDegree_C]))
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    simp [map_coeffPoly_two_ne_zero R i]

/-- Univariate linear elimination polynomial
`ℓᵢ(x) = L_{i,1} x + L_{i,0} ∈ (R[a, c, b, d])[x]` over `MvPolynomial CoordVar R`
(Lemma `\label{lma:linear}`). -/
@[expose] noncomputable def elimLinearPoly (R : Type*) [CommRing R] (i : Fin 4) :
    Polynomial (MvPolynomial CoordVar R) :=
  Polynomial.C (linearElimSlope R i) * Polynomial.X + Polynomial.C (linearElimConst R i)

/-- Definitional unfolding of `elimLinearPoly`. -/
theorem elimLinearPoly_def (R : Type*) [CommRing R] (i : Fin 4) :
    elimLinearPoly R i =
      Polynomial.C (linearElimSlope R i) * Polynomial.X + Polynomial.C (linearElimConst R i) := rfl

private lemma linearElimSlope_ne_zero (R : Type*) [CommRing R] [CharZero R] (i : Fin 4) :
    linearElimSlope R i ≠ 0 := by
  intro h0
  have hmap : MvPolynomial.map (Int.castRingHom R) (linearElimSlope ℤ i) =
      linearElimSlope R i := by
    have hcomm : ∀ p : MvPolynomial CoordVar ℤ,
        MvPolynomial.map (Int.castRingHom R) (permCoordAlgEquiv ℤ (linearSwap i) p) =
          permCoordAlgEquiv R (linearSwap i) (MvPolynomial.map (Int.castRingHom R) p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C n => simp only [MvPolynomial.map_C, permCoordAlgEquiv_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, permCoordAlgEquiv_X, hp]
    have hid : ∀ p : MvPolynomial CoordVar ℤ, MvPolynomial.map (Int.castRingHom ℤ) p = p :=
      fun p ↦ by
      have : Int.castRingHom ℤ = RingHom.id ℤ := by ext; simp
      rw [this, MvPolynomial.map_id]
    simp only [linearElimSlope_def, map_sub, map_mul, hid, hcomm]
  rw [← hmap] at h0
  have hint : linearElimSlope ℤ i = 0 :=
    MvPolynomial.map_injective (Int.castRingHom R) Int.cast_injective (by simpa using h0)
  have hev := congrArg (MvPolynomial.aeval (coordVal exA exC exB exD)) hint
  have hslope_eq : MvPolynomial.aeval (coordVal exA exC exB exD) (linearElimSlope ℤ i) =
      evalLinearSlope i exA exC exB exD := by
    rw [← eval_linearElimSlope (R := ℚ) i exA exC exB exD]
    have hmapQ : MvPolynomial.map (Int.castRingHom ℚ) (linearElimSlope ℤ i) =
        linearElimSlope ℚ i := by
      have hcomm : ∀ p : MvPolynomial CoordVar ℤ,
          MvPolynomial.map (Int.castRingHom ℚ) (permCoordAlgEquiv ℤ (linearSwap i) p) =
            permCoordAlgEquiv ℚ (linearSwap i) (MvPolynomial.map (Int.castRingHom ℚ) p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C n => simp only [MvPolynomial.map_C, permCoordAlgEquiv_C]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, permCoordAlgEquiv_X, hp]
      have hid : ∀ p : MvPolynomial CoordVar ℤ, MvPolynomial.map (Int.castRingHom ℤ) p = p :=
        fun p ↦ by
        have : Int.castRingHom ℤ = RingHom.id ℤ := by ext; simp
        rw [this, MvPolynomial.map_id]
      simp only [linearElimSlope_def, map_sub, map_mul, hid, hcomm]
    rw [← hmapQ, MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl
  rw [hslope_eq, map_zero] at hev
  exact evalLinearSlope_ex_ne_zero i hev

/-- Over any commutative ring `R` of characteristic `0`, `elimLinearPoly R i` has exact
`natDegree = 1` (Lemma `\label{lma:linear}`). -/
theorem elimLinearPoly_natDegree_eq_one (R : Type*) [CommRing R] [CharZero R]
    (i : Fin 4) : (elimLinearPoly R i).natDegree = 1 := by
  rw [elimLinearPoly_def]
  refine le_antisymm ?_ ?_
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C]))
      (by simp [Polynomial.natDegree_C]))
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    simp [linearElimSlope_ne_zero R i]

/-- Evaluated univariate linear elimination polynomial
`ℓᵢ(x) = evalLinearSlope i a c b d * x + evalLinearConst i a c b d ∈ ℝ[X]`. -/
@[expose] noncomputable def linearPoly (a c b d : Fin 3 → ℝ) (i : Fin 4) : Polynomial ℝ :=
  Polynomial.C (evalLinearSlope i a c b d) * Polynomial.X +
    Polynomial.C (evalLinearConst i a c b d)

/-- Definitional unfolding of `linearPoly`. -/
theorem linearPoly_def (a c b d : Fin 3 → ℝ) (i : Fin 4) :
    linearPoly a c b d i =
      Polynomial.C (evalLinearSlope i a c b d) * Polynomial.X +
        Polynomial.C (evalLinearConst i a c b d) := rfl

/-- Evaluation of `linearPoly a c b d i` at `x : ℝ`. -/
@[simp, grind =]
theorem linearPoly_eval (a c b d : Fin 3 → ℝ) (i : Fin 4) (x : ℝ) :
    (linearPoly a c b d i).eval x =
      evalLinearSlope i a c b d * x + evalLinearConst i a c b d := by
  rw [linearPoly_def]; simp

/-- Whenever `evalLinearSlope i a c b d ≠ 0`, `linearPoly a c b d i` has `natDegree = 1`. -/
theorem linearPoly_natDegree_eq_one {a c b d : Fin 3 → ℝ} {i : Fin 4}
    (hslope : evalLinearSlope i a c b d ≠ 0) : (linearPoly a c b d i).natDegree = 1 := by
  rw [linearPoly_def]
  refine le_antisymm ?_ ?_
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C]))
      (by simp [Polynomial.natDegree_C]))
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    simp [hslope]

/-! ### 3. Alternative repair `\tau_{0,2} = Equiv.swap 0 2` on `Q_3` -/

/-- Alternative repair for `ℓ₃` (`four_point_correspondence.tex:615`, `arXiv:2501.13058v2`):
cancelling the `z₃⁴` leading terms between `quadPolyAtDepthSq R 3` and its image under
`τ₀₂ = Equiv.swap 0 2` yields an element of `incidenceIdeal R`. -/
theorem quadPolyAtDepthSq_three_cancel_swap_zero_two_mem_ideal (R : Type*) [CommRing R] :
    let c2 := MvPolynomial.map (Int.castRingHom R) (coordToFullAlgHom ℤ (coeffPoly 3 2))
    let c2' := permFullAlgEquiv R (Equiv.swap 0 2) c2
    c2' * quadPolyAtDepthSq R 3 -
      c2 * permFullAlgEquiv R (Equiv.swap 0 2) (quadPolyAtDepthSq R 3) ∈ incidenceIdeal R := by
  intro c2 c2'
  exact (incidenceIdeal R).sub_mem
    ((incidenceIdeal R).mul_mem_left c2' (quadPolyAtDepthSq_mem_ideal R 3))
    ((incidenceIdeal R).mul_mem_left c2
      (permFullAlgEquiv_mem_incidenceIdeal (Equiv.swap 0 2) (quadPolyAtDepthSq_mem_ideal R 3)))

/-- On Example `\label{ex:example}`, cancelling `Q₃` with its image under `τ₀₂ = Equiv.swap 0 2`
yields a strictly nonzero linear slope (confirming both `τ₀₁` and `τ₀₂` repair
`four_point_correspondence.tex:615`). -/
theorem evalLinearSlope_three_swap_zero_two_ex_ne_zero :
    let τ := Equiv.swap (0 : Fin 3) 2
    evalCoeff 3 2 (exA ∘ τ) (exC ∘ τ) (exB ∘ τ) (exD ∘ τ) * evalCoeff 3 1 exA exC exB exD -
      evalCoeff 3 2 exA exC exB exD *
        evalCoeff 3 1 (exA ∘ τ) (exC ∘ τ) (exB ∘ τ) (exD ∘ τ) ≠ 0 := by
  intro τ
  have hτ : ∀ f : Fin 3 → ℚ, f ∘ τ = ![f 2, f 1, f 0] := fun f ↦ by
    ext k; fin_cases k <;> rfl
  rw [hτ exA, hτ exC, hτ exB, hτ exD, evalCoeff_ex 3 2, evalCoeff_ex 3 1]
  simp only [evalCoeff_def, evalX32_def, evalX31_def, exA_def, exC_def, exB_def, exD_def]
  norm_num

/-! ### 4. Minimal-LCM cleared-denominator minor constraints -/

/-- Multivariate polynomial slope `L_{i,1} ∈ MvPolynomial CoordVar ℤ` of the linear elimination
equation `ℓᵢ = L_{i,1} zᵢ² + L_{i,0}` (denominator of `g_{i,i}`). -/
@[expose] noncomputable def coeffPolySlope (i : Fin 4) : MvPolynomial CoordVar ℤ :=
  linearElimSlope ℤ i

/-- Definitional unfolding of `coeffPolySlope`. -/
theorem coeffPolySlope_def (i : Fin 4) :
    coeffPolySlope i = linearElimSlope ℤ i := rfl

/-- Evaluating `coeffPolySlope i` at `(a, c, b, d)` via `MvPolynomial.aeval` equals
`evalLinearSlope i a c b d`. -/
theorem aeval_coeffPolySlope {R : Type*} [CommRing R] (i : Fin 4) (a c b d : Fin 3 → R) :
    MvPolynomial.aeval (coordVal a c b d) (coeffPolySlope i) = evalLinearSlope i a c b d := by
  rw [coeffPolySlope_def, ← eval_linearElimSlope (R := R) i a c b d]
  have hmap : MvPolynomial.map (Int.castRingHom R) (linearElimSlope ℤ i) =
      linearElimSlope R i := by
    have hcomm : ∀ p : MvPolynomial CoordVar ℤ,
        MvPolynomial.map (Int.castRingHom R) (permCoordAlgEquiv ℤ (linearSwap i) p) =
          permCoordAlgEquiv R (linearSwap i) (MvPolynomial.map (Int.castRingHom R) p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C n => simp only [MvPolynomial.map_C, permCoordAlgEquiv_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, permCoordAlgEquiv_X, hp]
    have hid : ∀ p : MvPolynomial CoordVar ℤ, MvPolynomial.map (Int.castRingHom ℤ) p = p :=
      fun p ↦ by
      have : Int.castRingHom ℤ = RingHom.id ℤ := by ext; simp
      rw [this, MvPolynomial.map_id]
    simp only [linearElimSlope_def, map_sub, map_mul, hid, hcomm]
  rw [← hmap, MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl

/-- Off-diagonal denominator factor `h_{i,j} ∈ MvPolynomial CoordVar ℤ` (`d₀` for `{1,2}`,
`d₁` for `{0,2}`, `d₂` for `{0,1}`, and `1` when `3 ∈ {i, j}` with `i ≠ j`), satisfying
`gMatDenPoly i j = 2 * halfOffDenFactor i j * coeffPolySlope i * coeffPolySlope j` for `i ≠ j`. -/
@[expose] noncomputable def halfOffDenFactor (i j : Fin 4) : MvPolynomial CoordVar ℤ :=
  match i.val, j.val with
  | 1, 2 | 2, 1 => X (.d 0)
  | 2, 0 | 0, 2 => X (.d 1)
  | 0, 1 | 1, 0 => X (.d 2)
  | _, _ => 1

/-- Definitional unfolding of `halfOffDenFactor`. -/
theorem halfOffDenFactor_def (i j : Fin 4) :
    halfOffDenFactor i j =
      match i.val, j.val with
      | 1, 2 | 2, 1 => X (.d 0)
      | 2, 0 | 0, 2 => X (.d 1)
      | 0, 1 | 1, 0 => X (.d 2)
      | _, _ => 1 := rfl

private lemma coeffPolySlope_eq_evalGDiagDen (i : Fin 4) :
    coeffPolySlope i =
      evalGDiagDen (fun m ↦ X (.a m)) (fun m ↦ X (.c m)) (fun m ↦ X (.b m))
        (fun m ↦ X (.d m)) i := by
  have hev := aeval_coeffPolySlope i (fun m ↦ (X (.a m) : MvPolynomial CoordVar ℤ))
    (fun m ↦ X (.c m)) (fun m ↦ X (.b m)) (fun m ↦ X (.d m))
  have hval : coordVal (fun m ↦ (X (.a m) : MvPolynomial CoordVar ℤ))
      (fun m ↦ X (.c m)) (fun m ↦ X (.b m)) (fun m ↦ X (.d m)) = X := by
    funext v; cases v <;> rfl
  have heval_eta : ∀ (f : ℤ →+* MvPolynomial CoordVar ℤ) (p : MvPolynomial CoordVar ℤ),
      MvPolynomial.eval₂ f X p = p := by
    intro f p
    have hf : f = MvPolynomial.C := RingHom.ext fun n ↦ by
      have h1 := map_intCast f n
      have h2 := map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial CoordVar ℤ) n
      rw [Int.cast_id] at h1 h2
      exact h1.trans h2.symm
    rw [hf, MvPolynomial.eval₂_eta]
  rw [hval, MvPolynomial.aeval_def, heval_eta] at hev
  rw [hev, evalGDiagDen_def]

private lemma gMatDenPoly_diag (i : Fin 4) :
    gMatDenPoly i i = coeffPolySlope i := by
  rw [gMatDenPoly_def, coeffPolySlope_eq_evalGDiagDen]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [evalGMatDen_def, show (0 : Fin 4).val = 0 from rfl,
      show (1 : Fin 4).val = 1 from rfl, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl]

private lemma gMatDenPoly_eq_offDen {i j : Fin 4} (hij : i ≠ j) :
    gMatDenPoly i j = 2 * halfOffDenFactor i j * coeffPolySlope i * coeffPolySlope j := by
  rw [gMatDenPoly_def, halfOffDenFactor_def, coeffPolySlope_eq_evalGDiagDen i,
    coeffPolySlope_eq_evalGDiagDen j]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hij) <;>
    simp only [evalGMatDen_def, show (0 : Fin 4).val = 0 from rfl,
      show (1 : Fin 4).val = 1 from rfl, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl] <;>
    ring

/-- Minimal-LCM cleared-denominator principal minor polynomial for `g_{i,i} g_{j,j} = (g_{i,j})²`
(`i < j`) in Proposition `\label{prp:var-eqs}`, obtained after dividing out the common factor
`coeffPolySlope i * coeffPolySlope j` from `varMinor1Poly i j`. -/
@[expose] noncomputable def reducedVarMinor1Poly (i j : Fin 4) : MvPolynomial CoordVar ℤ :=
  gMatNumPoly i i * gMatNumPoly j j * (2 * halfOffDenFactor i j) ^ 2 *
      coeffPolySlope i * coeffPolySlope j -
    gMatNumPoly i j ^ 2

/-- Definitional unfolding of `reducedVarMinor1Poly`. -/
theorem reducedVarMinor1Poly_def (i j : Fin 4) :
    reducedVarMinor1Poly i j =
      gMatNumPoly i i * gMatNumPoly j j * (2 * halfOffDenFactor i j) ^ 2 *
          coeffPolySlope i * coeffPolySlope j -
        gMatNumPoly i j ^ 2 := rfl

/-- Minimal-LCM cleared-denominator off-diagonal minor polynomial for
`g_{i,j} g_{j,k} = g_{i,k} g_{j,j}` (`i, j, k` distinct) in Proposition `\label{prp:var-eqs}`,
obtained after dividing out `2 * coeffPolySlope i * coeffPolySlope j * coeffPolySlope k` from
`varMinor2Poly i j k`. -/
@[expose] noncomputable def reducedVarMinor2Poly (i j k : Fin 4) : MvPolynomial CoordVar ℤ :=
  gMatNumPoly i j * gMatNumPoly j k * halfOffDenFactor i k -
    gMatNumPoly i k * gMatNumPoly j j *
      (2 * halfOffDenFactor i j * halfOffDenFactor j k * coeffPolySlope j)

/-- Definitional unfolding of `reducedVarMinor2Poly`. -/
theorem reducedVarMinor2Poly_def (i j k : Fin 4) :
    reducedVarMinor2Poly i j k =
      gMatNumPoly i j * gMatNumPoly j k * halfOffDenFactor i k -
        gMatNumPoly i k * gMatNumPoly j j *
          (2 * halfOffDenFactor i j * halfOffDenFactor j k * coeffPolySlope j) := rfl

/-- Factorization of `varMinor1Poly i j` (`i < j`) via `reducedVarMinor1Poly i j`. -/
theorem varMinor1Poly_eq_mul_reduced {i j : Fin 4} (hij : i < j) :
    varMinor1Poly i j =
      coeffPolySlope i * coeffPolySlope j * reducedVarMinor1Poly i j := by
  rw [varMinor1Poly_def, reducedVarMinor1Poly_def,
    gMatDenPoly_diag i, gMatDenPoly_diag j, gMatDenPoly_eq_offDen hij.ne]
  ring

/-- Factorization of `varMinor2Poly i j k` (`i, j, k` distinct) via
`reducedVarMinor2Poly i j k`. -/
theorem varMinor2Poly_eq_mul_reduced {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    varMinor2Poly i j k =
      2 * coeffPolySlope i * coeffPolySlope j * coeffPolySlope k *
        reducedVarMinor2Poly i j k := by
  rw [varMinor2Poly_def, reducedVarMinor2Poly_def,
    gMatDenPoly_diag j, gMatDenPoly_eq_offDen hij, gMatDenPoly_eq_offDen hjk,
    gMatDenPoly_eq_offDen hik]
  ring

/-- Minimal-LCM cleared-denominator variety constraints of Proposition `\label{prp:var-eqs}`
evaluated on `(a, c, b, d) : (Fin 3 → R)⁴`. -/
def ReducedSatisfiesVarietyConstraints {R : Type*} [CommRing R] (a c b d : Fin 3 → R) : Prop :=
  (∀ i j : Fin 4, i < j →
    MvPolynomial.aeval (coordVal a c b d) (reducedVarMinor1Poly i j) = 0) ∧
  (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
    MvPolynomial.aeval (coordVal a c b d) (reducedVarMinor2Poly i j k) = 0)

/-- Definitional unfolding of `ReducedSatisfiesVarietyConstraints`. -/
theorem reducedSatisfiesVarietyConstraints_def {R : Type*} [CommRing R]
    (a c b d : Fin 3 → R) :
    ReducedSatisfiesVarietyConstraints a c b d ↔
      (∀ i j : Fin 4, i < j →
        MvPolynomial.aeval (coordVal a c b d) (reducedVarMinor1Poly i j) = 0) ∧
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
        MvPolynomial.aeval (coordVal a c b d) (reducedVarMinor2Poly i j k) = 0) := Iff.rfl

private lemma gMatNum_eq_of_satisfiesIncidence {a c b d : Fin 3 → ℝ} {z : Fin 4 → ℝ}
    (hinc : SatisfiesIncidence a c b d z) :
    (∀ i : Fin 4,
      evalGMatNum a c b d i i = evalLinearSlope i a c b d * z i ^ 2) ∧
    (∀ i j : Fin 4, i ≠ j →
      evalGMatNum a c b d i j =
        2 * MvPolynomial.aeval (coordVal a c b d) (halfOffDenFactor i j) *
          evalLinearSlope i a c b d * evalLinearSlope j a c b d * (z i * z j)) := by
  have h1 : ∀ m : Fin 3, b (m + 1) * z (m + 1).castSucc ^ 2 +
      b (m + 2) * z (m + 2).castSucc ^ 2 -
      2 * d m * z (m + 1).castSucc * z (m + 2).castSucc = a m := fun m ↦ by
    simpa only [cyclicNext_def, cyclicPrev_def] using (hinc.1 m).symm
  have h2 : ∀ m : Fin 3, z 3 ^ 2 + b m * z m.castSucc ^ 2 - 2 * z m.castSucc * z 3 = c m :=
    fun m ↦ (hinc.2 m).symm
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hlin := eval_linearElim_eq_zero a c b d z h1 h2 i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [evalGMatNum_def, evalGDiagNum_def, show (0 : Fin 4).val = 0 from rfl,
        show (1 : Fin 4).val = 1 from rfl, show (2 : Fin 4).val = 2 from rfl,
        show (3 : Fin 4).val = 3 from rfl] <;>
      linarith
  · have haev : evalGMatDen a c b d i j =
        2 * MvPolynomial.aeval (coordVal a c b d) (halfOffDenFactor i j) *
          evalLinearSlope i a c b d * evalLinearSlope j a c b d := by
      rw [← aeval_gMatDenPoly, gMatDenPoly_eq_offDen hij]
      simp only [map_mul, map_ofNat, aeval_coeffPolySlope]
    rw [← haev]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hij) <;>
      simp only [evalGMatDen_def, evalGMatNum_def, evalGDiagNum_def, evalGDiagDen_def,
        show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
        show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]
    · have hl0 := eval_linearElim_eq_zero a c b d z h1 h2 0
      have hl1 := eval_linearElim_eq_zero a c b d z h1 h2 1
      have ha2 : b 0 * z 0 ^ 2 + b 1 * z 1 ^ 2 - 2 * d 2 * z 0 * z 1 = a 2 := by simpa using h1 2
      linear_combination
        -(b 0 * evalLinearSlope 1 a c b d) * hl0 - (b 1 * evalLinearSlope 0 a c b d) * hl1 +
          (evalLinearSlope 0 a c b d * evalLinearSlope 1 a c b d) * ha2
    · have hl0 := eval_linearElim_eq_zero a c b d z h1 h2 0
      have hl2 := eval_linearElim_eq_zero a c b d z h1 h2 2
      have ha1 : b 2 * z 2 ^ 2 + b 0 * z 0 ^ 2 - 2 * d 1 * z 2 * z 0 = a 1 := by simpa using h1 1
      linear_combination
        -(b 2 * evalLinearSlope 0 a c b d) * hl2 - (b 0 * evalLinearSlope 2 a c b d) * hl0 +
          (evalLinearSlope 2 a c b d * evalLinearSlope 0 a c b d) * ha1
    · have hl0 := eval_linearElim_eq_zero a c b d z h1 h2 0
      have hl3 := eval_linearElim_eq_zero a c b d z h1 h2 3
      have hc0 : z 3 ^ 2 + b 0 * z 0 ^ 2 - 2 * z 0 * z 3 = c 0 := by simpa using h2 0
      linear_combination
        -evalLinearSlope 0 a c b d * hl3 - (b 0 * evalLinearSlope 3 a c b d) * hl0 +
          (evalLinearSlope 0 a c b d * evalLinearSlope 3 a c b d) * hc0
    · have hl0 := eval_linearElim_eq_zero a c b d z h1 h2 0
      have hl1 := eval_linearElim_eq_zero a c b d z h1 h2 1
      have ha2 : b 0 * z 0 ^ 2 + b 1 * z 1 ^ 2 - 2 * d 2 * z 0 * z 1 = a 2 := by simpa using h1 2
      linear_combination
        -(b 0 * evalLinearSlope 1 a c b d) * hl0 - (b 1 * evalLinearSlope 0 a c b d) * hl1 +
          (evalLinearSlope 0 a c b d * evalLinearSlope 1 a c b d) * ha2
    · have hl1 := eval_linearElim_eq_zero a c b d z h1 h2 1
      have hl2 := eval_linearElim_eq_zero a c b d z h1 h2 2
      have ha0 : b 1 * z 1 ^ 2 + b 2 * z 2 ^ 2 - 2 * d 0 * z 1 * z 2 = a 0 := by simpa using h1 0
      linear_combination
        -(b 1 * evalLinearSlope 2 a c b d) * hl1 - (b 2 * evalLinearSlope 1 a c b d) * hl2 +
          (evalLinearSlope 1 a c b d * evalLinearSlope 2 a c b d) * ha0
    · have hl1 := eval_linearElim_eq_zero a c b d z h1 h2 1
      have hl3 := eval_linearElim_eq_zero a c b d z h1 h2 3
      have hc1 : z 3 ^ 2 + b 1 * z 1 ^ 2 - 2 * z 1 * z 3 = c 1 := by simpa using h2 1
      linear_combination
        -evalLinearSlope 1 a c b d * hl3 - (b 1 * evalLinearSlope 3 a c b d) * hl1 +
          (evalLinearSlope 1 a c b d * evalLinearSlope 3 a c b d) * hc1
    · have hl0 := eval_linearElim_eq_zero a c b d z h1 h2 0
      have hl2 := eval_linearElim_eq_zero a c b d z h1 h2 2
      have ha1 : b 2 * z 2 ^ 2 + b 0 * z 0 ^ 2 - 2 * d 1 * z 2 * z 0 = a 1 := by simpa using h1 1
      linear_combination
        -(b 2 * evalLinearSlope 0 a c b d) * hl2 - (b 0 * evalLinearSlope 2 a c b d) * hl0 +
          (evalLinearSlope 2 a c b d * evalLinearSlope 0 a c b d) * ha1
    · have hl1 := eval_linearElim_eq_zero a c b d z h1 h2 1
      have hl2 := eval_linearElim_eq_zero a c b d z h1 h2 2
      have ha0 : b 1 * z 1 ^ 2 + b 2 * z 2 ^ 2 - 2 * d 0 * z 1 * z 2 = a 0 := by simpa using h1 0
      linear_combination
        -(b 1 * evalLinearSlope 2 a c b d) * hl1 - (b 2 * evalLinearSlope 1 a c b d) * hl2 +
          (evalLinearSlope 1 a c b d * evalLinearSlope 2 a c b d) * ha0
    · have hl2 := eval_linearElim_eq_zero a c b d z h1 h2 2
      have hl3 := eval_linearElim_eq_zero a c b d z h1 h2 3
      have hc2 : z 3 ^ 2 + b 2 * z 2 ^ 2 - 2 * z 2 * z 3 = c 2 := by simpa using h2 2
      linear_combination
        -evalLinearSlope 2 a c b d * hl3 - (b 2 * evalLinearSlope 3 a c b d) * hl2 +
          (evalLinearSlope 2 a c b d * evalLinearSlope 3 a c b d) * hc2
    · have hl0 := eval_linearElim_eq_zero a c b d z h1 h2 0
      have hl3 := eval_linearElim_eq_zero a c b d z h1 h2 3
      have hc0 : z 3 ^ 2 + b 0 * z 0 ^ 2 - 2 * z 0 * z 3 = c 0 := by simpa using h2 0
      linear_combination
        -evalLinearSlope 0 a c b d * hl3 - (b 0 * evalLinearSlope 3 a c b d) * hl0 +
          (evalLinearSlope 0 a c b d * evalLinearSlope 3 a c b d) * hc0
    · have hl1 := eval_linearElim_eq_zero a c b d z h1 h2 1
      have hl3 := eval_linearElim_eq_zero a c b d z h1 h2 3
      have hc1 : z 3 ^ 2 + b 1 * z 1 ^ 2 - 2 * z 1 * z 3 = c 1 := by simpa using h2 1
      linear_combination
        -evalLinearSlope 1 a c b d * hl3 - (b 1 * evalLinearSlope 3 a c b d) * hl1 +
          (evalLinearSlope 1 a c b d * evalLinearSlope 3 a c b d) * hc1
    · have hl2 := eval_linearElim_eq_zero a c b d z h1 h2 2
      have hl3 := eval_linearElim_eq_zero a c b d z h1 h2 3
      have hc2 : z 3 ^ 2 + b 2 * z 2 ^ 2 - 2 * z 2 * z 3 = c 2 := by simpa using h2 2
      linear_combination
        -evalLinearSlope 2 a c b d * hl3 - (b 2 * evalLinearSlope 3 a c b d) * hl2 +
          (evalLinearSlope 2 a c b d * evalLinearSlope 3 a c b d) * hc2

/-- Every solution `z` of `SatisfiesIncidence a c b d z` satisfies all minimal-LCM variety
constraints `ReducedSatisfiesVarietyConstraints a c b d` (without requiring nonvanishing
hypotheses). -/
theorem reducedSatisfiesVarietyConstraints_of_satisfiesIncidence {a c b d : Fin 3 → ℝ}
    {z : Fin 4 → ℝ} (hinc : SatisfiesIncidence a c b d z) :
    ReducedSatisfiesVarietyConstraints a c b d := by
  obtain ⟨hdiag, hoff⟩ := gMatNum_eq_of_satisfiesIncidence hinc
  rw [reducedSatisfiesVarietyConstraints_def]
  refine ⟨fun i j hij ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
  · rw [reducedVarMinor1Poly_def]
    simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_gMatNumPoly, aeval_coeffPolySlope]
    rw [hdiag i, hdiag j, hoff i j hij.ne]
    ring
  · rw [reducedVarMinor2Poly_def]
    simp only [map_sub, map_mul, map_ofNat, aeval_gMatNumPoly, aeval_coeffPolySlope]
    rw [hoff i j hij, hoff j k hjk, hoff i k hik, hdiag j]
    ring

/-- Equivalence between `ReducedSatisfiesVarietyConstraints` and `SatisfiesVarietyConstraints`
over any field `K` of characteristic `0` when `∀ i, evalLinearSlope i a c b d ≠ 0`. -/
theorem reducedSatisfiesVarietyConstraints_iff_satisfiesVarietyConstraints {K : Type*} [Field K]
    [CharZero K] {a c b d : Fin 3 → K}
    (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0) :
    ReducedSatisfiesVarietyConstraints a c b d ↔ SatisfiesVarietyConstraints a c b d := by
  rw [reducedSatisfiesVarietyConstraints_def, satisfiesVarietyConstraints_iff_aeval]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun i j ↦ imp_congr_right fun hij ↦ ?_
    rw [varMinor1Poly_eq_mul_reduced hij]
    simp only [map_mul, aeval_coeffPolySlope, mul_eq_zero, or_iff_right (hsl j),
      or_iff_right (hsl i)]
  · refine forall₃_congr fun i j k ↦ imp_congr_right fun hij ↦ imp_congr_right fun hjk ↦
      imp_congr_right fun hik ↦ ?_
    rw [varMinor2Poly_eq_mul_reduced hij hjk hik, map_mul]
    have hpre : MvPolynomial.aeval (coordVal a c b d)
        (2 * coeffPolySlope i * coeffPolySlope j * coeffPolySlope k) ≠ 0 := by
      simp only [map_mul, map_ofNat, aeval_coeffPolySlope]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hsl i)) (hsl j)) (hsl k)
    rw [mul_eq_zero, or_iff_right hpre]

/-- Rational-function equivalence for `ReducedSatisfiesVarietyConstraints` when `∀ m, d m ≠ 0`
and `∀ i, evalLinearSlope i a c b d ≠ 0`. -/
theorem reducedSatisfiesVarietyConstraints_iff_gMat {K : Type*} [Field K] [CharZero K]
    {a c b d : Fin 3 → K} (hd : ∀ m : Fin 3, d m ≠ 0)
    (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0) :
    ReducedSatisfiesVarietyConstraints a c b d ↔
      (∀ i j : Fin 4, i < j →
        evalGMat a c b d i i * evalGMat a c b d j j = evalGMat a c b d i j ^ 2) ∧
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
        evalGMat a c b d i j * evalGMat a c b d j k =
          evalGMat a c b d i k * evalGMat a c b d j j) :=
  (reducedSatisfiesVarietyConstraints_iff_satisfiesVarietyConstraints hsl).trans
    (satisfiesVarietyConstraints_iff_gMat hd hsl)

/-- Minimal-LCM form of Proposition `\label{prp:var-eqs}`:
1. Over any field `K` of characteristic `0` with `∀ i, evalLinearSlope i ≠ 0`,
   `ReducedSatisfiesVarietyConstraints` is equivalent to `SatisfiesVarietyConstraints`.
2. When in addition `∀ m, d m ≠ 0`, `ReducedSatisfiesVarietyConstraints` is equivalent to the
   rational minor equations `g_{i,i} g_{j,j} = (g_{i,j})²` (`i < j`) and
   `g_{i,j} g_{j,k} = g_{i,k} g_{j,j}` (`i, j, k` distinct).
3. Over `ℝ`, on `z = 1` canvas points `pOrig` with `⟪pOrig i, pOrig 3⟫ ≠ 0`,
   `ReducedSatisfiesVarietyConstraints` is necessary for rigid realizability and generically
   complete whenever `∀ m, canvasD pOrig m ≠ 0` and `∀ i, evalLinearSlope i ≠ 0`. -/
theorem prp_var_eqs_reduced :
    (∀ {K : Type*} [Field K] [CharZero K] (a c b d : Fin 3 → K),
      (∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0) →
      (ReducedSatisfiesVarietyConstraints a c b d ↔ SatisfiesVarietyConstraints a c b d)) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (a c b d : Fin 3 → K),
      (∀ m : Fin 3, d m ≠ 0) →
      (∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0) →
      (ReducedSatisfiesVarietyConstraints a c b d ↔
        (∀ i j : Fin 4, i < j →
          evalGMat a c b d i i * evalGMat a c b d j j = evalGMat a c b d i j ^ 2) ∧
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
          evalGMat a c b d i j * evalGMat a c b d j k =
            evalGMat a c b d i k * evalGMat a c b d j j))) ∧
    (∀ (P pOrig : Fin 4 → Euc3),
      (∀ i : Fin 4, IsOnCanvas (pOrig i)) →
      (∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) →
      ((∃ (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (zOrig : Fin 4 → ℝ),
          (∀ i : Fin 4, zOrig i ≠ 0) ∧ (∀ i : Fin 4, T (P i) = zOrig i • pOrig i)) →
        ReducedSatisfiesVarietyConstraints (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)) ∧
      ((∀ m : Fin 3, canvasD pOrig m ≠ 0) →
        (∀ i : Fin 4,
          evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) →
        ReducedSatisfiesVarietyConstraints (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) →
        ∃ (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (zOrig : Fin 4 → ℝ),
          (∀ i : Fin 4, T (P i) = zOrig i • pOrig i) ∧
          ((∀ i : Fin 4,
              evalLinearConst i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) →
            ∀ i : Fin 4, zOrig i ≠ 0 ∧ T (P i) ≠ 0))) := by
  refine ⟨fun _ _ _ _ hsl ↦ reducedSatisfiesVarietyConstraints_iff_satisfiesVarietyConstraints hsl,
    fun _ _ _ _ hd hsl ↦ reducedSatisfiesVarietyConstraints_iff_gMat hd hsl,
    fun P pOrig hpOrig hno ↦ ?_⟩
  have hvar := prp_var_eqs_canvas P pOrig hpOrig hno
  refine ⟨?_, fun hd hsl hred ↦ hvar.2 hd hsl
    ((reducedSatisfiesVarietyConstraints_iff_satisfiesVarietyConstraints hsl).mp hred)⟩
  rintro ⟨T, zOrig, hzOrig, hT⟩
  let L : Fin 4 → ℙ ℝ Euc3 := fun i ↦ Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero
  have hnoL : IsNonOrthogonalLines L := fun i ↦
    (nonOrthogonalLine_mk_iff (hpOrig i).ne_zero (hpOrig 3).ne_zero).mpr (hno i)
  have hTne : ∀ i : Fin 4, T (P i) ≠ 0 := fun i ↦ by
    rw [hT i]; exact smul_ne_zero (hzOrig i) (hpOrig i).ne_zero
  have hTmem : ∀ i : Fin 4, T (P i) ∈ (L i).submodule := fun i ↦ by
    rw [hT i, Projectivization.submodule_mk, Submodule.mem_span_singleton]; exact ⟨zOrig i, rfl⟩
  obtain ⟨z, _, hinc⟩ := exists_depths_satisfiesIncidence P L hnoL T hTne hTmem
  have hb : linesB L = canvasB pOrig :=
    funext fun m ↦ (canvasB_eq_linesB pOrig (fun k ↦ (hpOrig k).ne_zero) m).symm
  have hd_eq : linesD L = canvasD pOrig :=
    funext fun m ↦ (canvasD_eq_linesD pOrig (fun k ↦ (hpOrig k).ne_zero) m).symm
  rw [hb, hd_eq] at hinc
  exact reducedSatisfiesVarietyConstraints_of_satisfiesIncidence hinc

/-! ### 5. Example `\label{ex:example}` and Remark `\label{rmr:solution}` completions -/

private lemma affineIndependent_tet_z3 {h : ℝ} (hh : h ≠ 0) :
    AffineIndependent ℝ
      (![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
         WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 0, h]] : Fin 4 → Euc3) := by
  let P : Fin 4 → Euc3 :=
    ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
      WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 0, h]]
  change AffineIndependent ℝ P
  rw [affineIndependent_iff_linearIndependent_vsub ℝ P (0 : Fin 4), Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hg
  have h0 := congrArg (fun v : Euc3 ↦ v 0) hg
  have h1 := congrArg (fun v : Euc3 ↦ v 1) hg
  have h2 := congrArg (fun v : Euc3 ↦ v 2) hg
  simp only [P, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
  norm_num at h0 h1 h2
  have hg3 : g ⟨3, by decide⟩ = 0 := h2.resolve_right hh
  have hg2 : g ⟨2, by decide⟩ = 0 := h1
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact hg1
  · exact hg2
  · exact hg3

/-- The four 3D points `exampleP3D` of Example `\label{ex:example}` are affinely independent
(forming a nondegenerate tetrahedron in `ℝ³`). -/
theorem affineIndependent_exampleP3D : AffineIndependent ℝ exampleP3D := by
  rw [exampleP3D_def]
  exact affineIndependent_tet_z3 (by norm_num)

/-- Example `\label{ex:example}` distance reproduction (`four_point_correspondence.tex`,
lines 659--661): for any linear isometry `R : Euc3 ≃ₗᵢ[ℝ] Euc3` rotating `exampleLines 3` onto
`opticalAxis`, the rotated points `exampleZ i • rotatedCanvasPoint R (exampleLines i)` reproduce
all pairwise squared distances of `exampleP3D`. -/
theorem exampleZ_rotated_dist_sq_eq (R : Euc3 ≃ₗᵢ[ℝ] Euc3)
    (hR3 : mapLine R (exampleLines 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero)
    (i j : Fin 4) :
    ‖exampleP3D i - exampleP3D j‖ ^ 2 =
      ‖exampleZ i • rotatedCanvasPoint R (exampleLines i) -
        exampleZ j • rotatedCanvasPoint R (exampleLines j)‖ ^ 2 :=
  ((satisfiesIncidence_iff_rotated_dist_sq_eq exampleP3D exampleLines
    exampleLines_isNonOrthogonalLines R hR3 exampleZ).mp exampleZ_satisfiesIncidence_lines) i j

private def badC : Fin 3 → ℚ := ![16, 17, 18]

private lemma comp_swap01_q (f : Fin 3 → ℚ) :
    f ∘ Equiv.swap 0 1 = ![f 1, f 0, f 2] := by ext k; fin_cases k <;> rfl

private lemma comp_swap02_q (f : Fin 3 → ℚ) :
    f ∘ Equiv.swap 0 2 = ![f 2, f 1, f 0] := by ext k; fin_cases k <;> rfl

private lemma comp_swap12_q (f : Fin 3 → ℚ) :
    f ∘ Equiv.swap 1 2 = ![f 0, f 2, f 1] := by ext k; fin_cases k <;> rfl

private lemma comp_swap02_01_q (f : Fin 3 → ℚ) :
    (f ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 1 = ![f 1, f 2, f 0] := by ext k; fin_cases k <;> rfl

private lemma comp_swap01_02_q (f : Fin 3 → ℚ) :
    (f ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2 = ![f 2, f 0, f 1] := by ext k; fin_cases k <;> rfl

private lemma evalLinearSlope_bad_zero : evalLinearSlope 0 exA badC exB exD ≠ 0 := by
  rw [evalLinearSlope_def, linearSwap_zero, comp_swap12_q, comp_swap12_q,
    comp_swap12_q, comp_swap12_q]
  simp only [evalCoeff_def, evalX02_def, evalX01_def, exA_def, exB_def, exD_def, badC]
  norm_num

private lemma evalLinearSlope_bad_one : evalLinearSlope 1 exA badC exB exD ≠ 0 := by
  rw [evalLinearSlope_def, linearSwap_one, evalCoeff_one, evalCoeff_one,
    evalCoeff_one, evalCoeff_one, comp_swap02_01_q, comp_swap02_01_q, comp_swap02_01_q,
    comp_swap02_01_q, comp_swap01_q, comp_swap01_q, comp_swap01_q, comp_swap01_q]
  simp only [evalCoeff_def, evalX02_def, evalX01_def, exA_def, exB_def, exD_def, badC]
  norm_num

private lemma evalLinearSlope_bad_two : evalLinearSlope 2 exA badC exB exD ≠ 0 := by
  rw [evalLinearSlope_def, linearSwap_two, evalCoeff_two, evalCoeff_two,
    evalCoeff_two, evalCoeff_two, comp_swap01_02_q, comp_swap01_02_q, comp_swap01_02_q,
    comp_swap01_02_q, comp_swap02_q, comp_swap02_q, comp_swap02_q, comp_swap02_q]
  simp only [evalCoeff_def, evalX02_def, evalX01_def, exA_def, exB_def, exD_def, badC]
  norm_num

private lemma evalLinearSlope_bad_three : evalLinearSlope 3 exA badC exB exD ≠ 0 := by
  rw [evalLinearSlope_def, linearSwap_three, comp_swap01_q, comp_swap01_q,
    comp_swap01_q, comp_swap01_q]
  simp only [evalCoeff_def, evalX32_def, evalX31_def, exA_def, exB_def, exD_def, badC]
  norm_num

private lemma evalLinearSlope_bad (i : Fin 4) : evalLinearSlope i exA badC exB exD ≠ 0 := by
  fin_cases i
  · exact evalLinearSlope_bad_zero
  · exact evalLinearSlope_bad_one
  · exact evalLinearSlope_bad_two
  · exact evalLinearSlope_bad_three

private lemma evalQuad_at_linearRoot_bad_zero :
    let s := evalLinearSlope 0 exA badC exB exD
    let c := evalLinearConst 0 exA badC exB exD
    evalCoeff 0 2 exA badC exB exD * (-c / s) ^ 2 +
      evalCoeff 0 1 exA badC exB exD * (-c / s) +
      evalCoeff 0 0 exA badC exB exD ≠ 0 := by
  dsimp only
  rw [evalLinearSlope_def, evalLinearConst_def, linearSwap_zero,
    comp_swap12_q, comp_swap12_q, comp_swap12_q, comp_swap12_q]
  simp only [evalCoeff_def, evalX02_def, evalX01_def, evalX00_def,
    exA_def, exB_def, exD_def, badC]
  norm_num

/-- Non-vacuity witness for early configuration rejection (`\label{rmr:solution}` &
`not_exists_rigid_pos_of_forall_incidenceError_pos`): perturbing `exampleP3D 3` from `(0, 0, 3)`
to `(0, 0, 4)` yields a nondegenerate tetrahedron `P` paired with `examplePCanvas` satisfying
all hypotheses of `not_exists_rigid_pos_of_forall_incidenceError_pos`, with strictly positive
`incidenceError` on every candidate tuple and no positive-depth rigid alignment. -/
theorem example_early_rejection_witness :
    let P : Fin 4 → Euc3 :=
      ![exampleP3D 0, exampleP3D 1, exampleP3D 2, WithLp.toLp 2 ![0, 0, 4]]
    AffineIndependent ℝ P ∧
    (∀ i : Fin 4, IsOnCanvas (examplePCanvas i)) ∧
    (∀ i : Fin 4, ⟪examplePCanvas i, examplePCanvas 3⟫ ≠ 0) ∧
    (∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0) ∧
    (∀ w ∈ candidateDepthTuplesFinset P examplePCanvas,
      0 < incidenceError (ptsA P) (ptsC P) (canvasB examplePCanvas) (canvasD examplePCanvas) w) ∧
    ¬ ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3,
      (∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • examplePCanvas i) ∧
      (∀ i : Fin 4, 0 < (T (P i)) 2) := by
  intro P
  have hP_eq : P = ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0],
      WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![0, 0, 4]] := by
    ext i k; dsimp only [P]; rw [exampleP3D_def]; fin_cases i <;> fin_cases k <;> rfl
  have haff : AffineIndependent ℝ P := by
    rw [hP_eq]; exact affineIndependent_tet_z3 (by norm_num)
  have hA : ptsA P = fun i ↦ (exA i : ℝ) := by
    ext i; rw [ptsA_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hP_eq, exA_def]
    fin_cases i <;> norm_num [Real.norm_eq_abs, sq_abs]
  have hC : ptsC P = fun i ↦ (badC i : ℝ) := by
    ext i; rw [ptsC_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hP_eq]
    dsimp only [badC]; fin_cases i <;> norm_num [Real.norm_eq_abs, sq_abs]
  have hcast_slope : ∀ i : Fin 4,
      evalLinearSlope i (fun k ↦ (exA k : ℝ)) (fun k ↦ (badC k : ℝ))
        (fun k ↦ (exB k : ℝ)) (fun k ↦ (exD k : ℝ)) =
      ((evalLinearSlope i exA badC exB exD : ℚ) : ℝ) := fun i ↦
    (map_evalLinearSlope (Rat.castHom ℝ) i exA badC exB exD).symm
  have hcast_const0 :
      evalLinearConst 0 (fun k ↦ (exA k : ℝ)) (fun k ↦ (badC k : ℝ))
        (fun k ↦ (exB k : ℝ)) (fun k ↦ (exD k : ℝ)) =
      ((evalLinearConst 0 exA badC exB exD : ℚ) : ℝ) :=
    (map_evalLinearConst (Rat.castHom ℝ) 0 exA badC exB exD).symm
  have hcast_coeff0 : ∀ j : Fin 3,
      evalCoeff 0 j (fun k ↦ (exA k : ℝ)) (fun k ↦ (badC k : ℝ))
        (fun k ↦ (exB k : ℝ)) (fun k ↦ (exD k : ℝ)) =
      ((evalCoeff 0 j exA badC exB exD : ℚ) : ℝ) := fun j ↦
    (map_evalCoeff (Rat.castHom ℝ) 0 j exA badC exB exD).symm
  have hgen : ∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB examplePCanvas) (canvasD examplePCanvas) ≠
        0 := by
    intro i
    rw [hA, hC, canvasB_examplePCanvas, canvasD_examplePCanvas, hcast_slope i]
    exact (Rat.cast_ne_zero (α := ℝ)).mpr (evalLinearSlope_bad i)
  have hpos : ∀ w ∈ candidateDepthTuplesFinset P examplePCanvas,
      0 < incidenceError (ptsA P) (ptsC P) (canvasB examplePCanvas) (canvasD examplePCanvas) w := by
    intro w _
    refine lt_of_le_of_ne (incidenceError_nonneg _ _ _ _ w) fun herr0 ↦ ?_
    have hinc : SatisfiesIncidence (ptsA P) (ptsC P) (canvasB examplePCanvas)
        (canvasD examplePCanvas) w :=
      (incidenceError_eq_zero_iff _ _ _ _ w).mp herr0.symm
    have hw0_sq : w 0 ^ 2 =
        ((-evalLinearConst 0 exA badC exB exD / evalLinearSlope 0 exA badC exB exD : ℚ) : ℝ) := by
      have hlin := eval_linearElim_eq_zero (ptsA P) (ptsC P) (canvasB examplePCanvas)
        (canvasD examplePCanvas) w
        (fun m ↦ by simpa only [cyclicNext_def, cyclicPrev_def] using (hinc.1 m).symm)
        (fun m ↦ (hinc.2 m).symm) 0
      rw [hA, hC, canvasB_examplePCanvas, canvasD_examplePCanvas,
        hcast_slope 0, hcast_const0] at hlin
      have hsl0 : ((evalLinearSlope 0 exA badC exB exD : ℚ) : ℝ) ≠ 0 :=
        (Rat.cast_ne_zero (α := ℝ)).mpr evalLinearSlope_bad_zero
      push_cast
      rw [eq_div_iff hsl0]
      linarith
    have hq0 := eval_quadPoly_eq_zero (ptsA P) (ptsC P) (canvasB examplePCanvas)
      (canvasD examplePCanvas) w
      (fun m ↦ by simpa only [cyclicNext_def, cyclicPrev_def] using (hinc.1 m).symm)
      (fun m ↦ (hinc.2 m).symm) 0
    rw [show w 0 ^ 4 = (w 0 ^ 2) ^ 2 by ring, hw0_sq, hA, hC, canvasB_examplePCanvas,
      canvasD_examplePCanvas, hcast_coeff0 2, hcast_coeff0 1, hcast_coeff0 0] at hq0
    have hq0_q :
        evalCoeff 0 2 exA badC exB exD *
          (-evalLinearConst 0 exA badC exB exD / evalLinearSlope 0 exA badC exB exD) ^ 2 +
        evalCoeff 0 1 exA badC exB exD *
          (-evalLinearConst 0 exA badC exB exD / evalLinearSlope 0 exA badC exB exD) +
        evalCoeff 0 0 exA badC exB exD = 0 := by
      exact_mod_cast hq0
    exact evalQuad_at_linearRoot_bad_zero hq0_q
  exact ⟨haff, examplePCanvas_isOnCanvas, examplePCanvas_inner_three_ne_zero, hgen, hpos,
    not_exists_rigid_pos_of_forall_incidenceError_pos P examplePCanvas
      examplePCanvas_isOnCanvas examplePCanvas_inner_three_ne_zero hgen hpos⟩

/-- Evaluating `fourPointAlgorithm` on `(exampleP3D, examplePCanvas)` recovers `exampleZOrig`. -/
theorem fourPointAlgorithm_example :
    fourPointAlgorithm exampleP3D examplePCanvas = exampleZOrig := by
  obtain ⟨_, hmem, herr, huniq, hres, _⟩ := example_algorithm_recovers_depths
  exact (fourPointAlgorithm_eq_of_unique_zero hmem herr huniq).trans (funext hres)

/-- Minimal-LCM variety constraints hold on the Example `\label{ex:example}` data
`(exampleP3D, examplePCanvas)`. -/
theorem example_reducedSatisfiesVarietyConstraints :
    ReducedSatisfiesVarietyConstraints (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) :=
  reducedSatisfiesVarietyConstraints_of_satisfiesIncidence exampleZ_satisfiesIncidence

/-- Non-vacuity witness for `algorithm_recovers_depths_of_neg` (`\S\ref{s:algorithm}`, Step 4 &
`\label{cor:algorithm-works}`): negating the rigid transformation `T` from
`example_exists_rigid_transform` via
`Tneg := T.trans (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv` places all four points
behind the camera while satisfying every hypothesis and conclusion of
`algorithm_recovers_depths_of_neg`, with
`fourPointAlgorithm exampleP3D examplePCanvas = exampleZOrig`. -/
theorem example_algorithm_recovers_depths_of_neg :
    (∀ i : Fin 4, IsOnCanvas (examplePCanvas i)) ∧
    (∀ i : Fin 4, ⟪examplePCanvas i, examplePCanvas 3⟫ ≠ 0) ∧
    (∀ i : Fin 4,
      evalLinearSlope i (ptsA exampleP3D) (ptsC exampleP3D)
        (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0) ∧
    ∃ Tneg : Euc3 ≃ᵃⁱ[ℝ] Euc3,
      (∀ i : Fin 4, ∃ lam : ℝ, Tneg (exampleP3D i) = lam • examplePCanvas i) ∧
      (∀ i : Fin 4, (Tneg (exampleP3D i)) 2 < 0) ∧
      let zOrig := fourPointAlgorithm exampleP3D examplePCanvas
      zOrig = exampleZOrig ∧
      (∀ i : Fin 4, 0 < zOrig i) ∧
      (∀ i : Fin 4, -(Tneg (exampleP3D i)) = zOrig i • examplePCanvas i) ∧
      (∀ i j : Fin 4,
        ‖zOrig i • examplePCanvas i - zOrig j • examplePCanvas j‖ =
          ‖exampleP3D i - exampleP3D j‖) := by
  obtain ⟨T, hT, hfront⟩ := example_exists_rigid_transform
  let Tneg : Euc3 ≃ᵃⁱ[ℝ] Euc3 :=
    T.trans (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have hTneg_apply : ∀ x : Euc3, Tneg x = -(T x) := fun _ ↦ rfl
  have hTmem : ∀ i : Fin 4, ∃ lam : ℝ, Tneg (exampleP3D i) = lam • examplePCanvas i := fun i ↦
    ⟨-exampleZOrig i, by rw [hTneg_apply, hT i, neg_smul]⟩
  have hback : ∀ i : Fin 4, (Tneg (exampleP3D i)) 2 < 0 := fun i ↦ by
    rw [hTneg_apply, PiLp.neg_apply]
    linarith [hfront i]
  obtain ⟨hzpos, hTneg_eq, hdist⟩ := algorithm_recovers_depths_of_neg exampleP3D examplePCanvas
    examplePCanvas_isOnCanvas examplePCanvas_inner_three_ne_zero Tneg hTmem hback
    remark_coplanar_nonvanishing.2.2.1
  exact ⟨examplePCanvas_isOnCanvas, examplePCanvas_inner_three_ne_zero,
    remark_coplanar_nonvanishing.2.2.1, Tneg, hTmem, hback, fourPointAlgorithm_example, hzpos,
    hTneg_eq, hdist⟩

private def mixedC : Fin 3 → ℚ := ![21, 30, 27]

private lemma evalLinearSlope_mixed_zero : evalLinearSlope 0 exA mixedC exB exD ≠ 0 := by
  rw [evalLinearSlope_def, linearSwap_zero, comp_swap12_q, comp_swap12_q,
    comp_swap12_q, comp_swap12_q]
  simp only [evalCoeff_def, evalX02_def, evalX01_def, exA_def, exB_def, exD_def, mixedC]
  norm_num

private lemma evalLinearSlope_mixed_one : evalLinearSlope 1 exA mixedC exB exD ≠ 0 := by
  rw [evalLinearSlope_def, linearSwap_one, evalCoeff_one, evalCoeff_one,
    evalCoeff_one, evalCoeff_one, comp_swap02_01_q, comp_swap02_01_q, comp_swap02_01_q,
    comp_swap02_01_q, comp_swap01_q, comp_swap01_q, comp_swap01_q, comp_swap01_q]
  simp only [evalCoeff_def, evalX02_def, evalX01_def, exA_def, exB_def, exD_def, mixedC]
  norm_num

private lemma evalLinearSlope_mixed_two : evalLinearSlope 2 exA mixedC exB exD ≠ 0 := by
  rw [evalLinearSlope_def, linearSwap_two, evalCoeff_two, evalCoeff_two,
    evalCoeff_two, evalCoeff_two, comp_swap01_02_q, comp_swap01_02_q, comp_swap01_02_q,
    comp_swap01_02_q, comp_swap02_q, comp_swap02_q, comp_swap02_q, comp_swap02_q]
  simp only [evalCoeff_def, evalX02_def, evalX01_def, exA_def, exB_def, exD_def, mixedC]
  norm_num

private lemma evalLinearSlope_mixed_three : evalLinearSlope 3 exA mixedC exB exD ≠ 0 := by
  rw [evalLinearSlope_def, linearSwap_three, comp_swap01_q, comp_swap01_q,
    comp_swap01_q, comp_swap01_q]
  simp only [evalCoeff_def, evalX32_def, evalX31_def, exA_def, exB_def, exD_def, mixedC]
  norm_num

private lemma evalLinearSlope_mixed (i : Fin 4) : evalLinearSlope i exA mixedC exB exD ≠ 0 := by
  fin_cases i
  · exact evalLinearSlope_mixed_zero
  · exact evalLinearSlope_mixed_one
  · exact evalLinearSlope_mixed_two
  · exact evalLinearSlope_mixed_three

/-- Non-vacuity witness for `algorithm_sign_obstruction_of_mixed_signs`
(`four_point_correspondence.tex`, line 702): taking `pOrig := examplePCanvas`, mixed-sign depths
`zOrig := ![1, 13 / 7, 15 / 7, -(16 / 7)]`, `P i := zOrig i • pOrig i`, and
`T := AffineIsometryEquiv.refl ℝ Euc3`, all hypotheses of
`algorithm_sign_obstruction_of_mixed_signs` hold simultaneously and every candidate in
`candidateDepthTuplesFinset P examplePCanvas` has strictly positive `incidenceError`. -/
theorem example_algorithm_sign_obstruction_of_mixed_signs :
    let pOrig : Fin 4 → Euc3 := examplePCanvas
    let zOrig : Fin 4 → ℝ := ![1, 13 / 7, 15 / 7, -(16 / 7)]
    let P : Fin 4 → Euc3 := fun i ↦ zOrig i • pOrig i
    let T : Euc3 ≃ᵃⁱ[ℝ] Euc3 := AffineIsometryEquiv.refl ℝ Euc3
    (∀ i : Fin 4, IsOnCanvas (pOrig i)) ∧
    (∀ i : Fin 4, T (P i) = zOrig i • pOrig i) ∧
    0 < zOrig 0 ∧
    zOrig 3 < 0 ∧
    (∀ i : Fin 4, 0 < ⟪pOrig i, pOrig 3⟫) ∧
    (∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) ∧
    (∀ w ∈ candidateDepthTuplesFinset P examplePCanvas,
      0 < incidenceError (ptsA P) (ptsC P) (canvasB examplePCanvas)
        (canvasD examplePCanvas) w) := by
  intro pOrig zOrig P T
  have hT : ∀ i : Fin 4, T (P i) = zOrig i • pOrig i := fun _ ↦ rfl
  have hz0 : 0 < zOrig 0 := by dsimp only [zOrig]; norm_num
  have hz3 : zOrig 3 < 0 := by dsimp only [zOrig]; norm_num
  have hdot : ∀ i : Fin 4, 0 < ⟪pOrig i, pOrig 3⟫ := by
    intro i
    have hcomp : ⟪pOrig i, pOrig 3⟫ =
        pOrig i 0 * pOrig 3 0 + pOrig i 1 * pOrig 3 1 + pOrig i 2 * pOrig 3 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
    rw [hcomp]; dsimp only [pOrig]; rw [examplePCanvas_def]
    fin_cases i <;> norm_num
  have hP_eq : P =
      ![WithLp.toLp 2 ![2, 1, 1],
        WithLp.toLp 2 ![17 / 7, 9 / 7, 13 / 7],
        WithLp.toLp 2 ![11 / 7, 12 / 7, 15 / 7],
        WithLp.toLp 2 ![-(8 / 7), 11 / 7, -(16 / 7)]] := by
    ext i k
    simp only [P, zOrig, pOrig, PiLp.smul_apply, smul_eq_mul, examplePCanvas_def]
    fin_cases i <;> fin_cases k <;> norm_num
  have hA : ptsA P = fun i ↦ (exA i : ℝ) := by
    ext i; rw [ptsA_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hP_eq, exA_def]
    fin_cases i <;> norm_num [Real.norm_eq_abs, sq_abs]
  have hC : ptsC P = fun i ↦ (mixedC i : ℝ) := by
    ext i; rw [ptsC_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hP_eq]
    dsimp only [mixedC]; fin_cases i <;> norm_num [Real.norm_eq_abs, sq_abs]
  have hgen : ∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0 := by
    intro i
    dsimp only [pOrig]
    rw [hA, hC, canvasB_examplePCanvas, canvasD_examplePCanvas]
    have hcast :
        evalLinearSlope i (fun k ↦ (exA k : ℝ)) (fun k ↦ (mixedC k : ℝ))
          (fun k ↦ (exB k : ℝ)) (fun k ↦ (exD k : ℝ)) =
        ((evalLinearSlope i exA mixedC exB exD : ℚ) : ℝ) :=
      (map_evalLinearSlope (Rat.castHom ℝ) i exA mixedC exB exD).symm
    rw [hcast]
    exact (Rat.cast_ne_zero (α := ℝ)).mpr (evalLinearSlope_mixed i)
  exact ⟨examplePCanvas_isOnCanvas, hT, hz0, hz3, hdot, hgen,
    algorithm_sign_obstruction_of_mixed_signs P pOrig examplePCanvas_isOnCanvas T zOrig
      hT hz0 hz3 hdot hgen⟩

end Papers.arxiv_2501_13058
