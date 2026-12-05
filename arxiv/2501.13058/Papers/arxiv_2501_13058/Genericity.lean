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

public import Mathlib.Analysis.Complex.Trigonometric
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Papers.arxiv_2501_13058.Algorithm
public import Papers.arxiv_2501_13058.Coefficients
public import Papers.arxiv_2501_13058.Dimension
public import Papers.arxiv_2501_13058.Elimination
public import Papers.arxiv_2501_13058.Example
public import Papers.arxiv_2501_13058.Geometry
public import Papers.arxiv_2501_13058.Variety

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim

/-!
# Invariant Theory, Non-Density, Generic Nonvanishing, and Erratum Witness

This module completes Section 5 (`\S\ref{s:solving}`) of David Lehavi and Brian Osserman,
*A polynomial formula for the perspective four points problem* (`arXiv:2501.13058v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Invariant-theory remarks**: complete orbit-separation of
  `(ptsA, ptsC)` under rigid motions `E(3)` (`ptsDists_eq_iff`), explicit optical-axis `SO(2)`
  rotations `rotOpticalAxis`, and full `O(2)` optical-axis-stabilizer separation of
  `(canvasB, canvasD)` (`normalized_canvasBD_eq_iff`).
* **Non-density and Cayley--Menger inclusion (`lines 826--830`)**: `vSet K` is not Zariski dense
  (`not_dense_affineZariski_vSet`), and the realizable perspective locus `perspectiveCoordSet` is
  strictly contained in `vSet ℝ` (`perspectiveCoordSet_ssubset_vSet`), with an explicit
  non-realizable witness `nonrealizable_vSet_witness` violating both the 3D and planar
  Cayley--Menger conditions.
* **Algebraically closed completeness and codimension-2 nontriviality (`lines 844--851`)**:
  solvability of `SatisfiesVarietyConstraints` over `[IsAlgClosed K]`
  (`exists_depths_of_varietyConstraints_algClosed`) and abstract proof that at least one minor
  polynomial `varMinor1Poly`/`varMinor2Poly` is nonzero (`not_all_varMinor_vanish_of_codim_two`).
* **Generic nonvanishing (`clearBD`)**: denominator-cleared Zariski and Euclidean open-dense
  nonvanishing on
  both the 20-dimensional unconstrained configuration space `(P, pOrig)`
  (`generic_nonvanishing_config_space`) and the 12-dimensional front-of-camera solvable
  parameter space `(pOrig, zOrig)` (`generic_nonvanishing_solvable_params`), jointly firing
  `algorithm_recovers_depths` and `prp_var_eqs_canvas`.
* **Source erratum witness (`four_point_correspondence.tex:615`)**: explicit verification on
  Example `\label{ex:example}` that applying `τ₁₂ = Equiv.swap 1 2` to `Q₃` cancels identically
  to zero, while `τ₀₁ = linearSwap 3` produces the nonzero linear equation `ℓ₃`
  (`errata_tau12_Q3_vanishes_on_example`).

## Main declarations

* `Papers.arxiv_2501_13058.ptsDists_eq_iff`
* `Papers.arxiv_2501_13058.rotOpticalAxis`, `Papers.arxiv_2501_13058.rotOpticalAxis_apply`,
  `Papers.arxiv_2501_13058.rotOpticalAxis_opticalAxis`,
  `Papers.arxiv_2501_13058.rotOpticalAxis_isOnCanvas`,
  `Papers.arxiv_2501_13058.rotOpticalAxis_zero`,
  `Papers.arxiv_2501_13058.rotOpticalAxis_add`,
  `Papers.arxiv_2501_13058.canvasBD_rotOpticalAxis`,
  `Papers.arxiv_2501_13058.normalized_canvasBD_eq_iff`
* `Papers.arxiv_2501_13058.not_dense_affineZariski_vSet`,
  `Papers.arxiv_2501_13058.perspectiveCoordSet`,
  `Papers.arxiv_2501_13058.perspectiveCoordSet_subset_vSet`,
  `Papers.arxiv_2501_13058.nonrealizable_vSet_witness`,
  `Papers.arxiv_2501_13058.perspectiveCoordSet_ssubset_vSet`
* `Papers.arxiv_2501_13058.exists_depths_of_varietyConstraints_algClosed`,
  `Papers.arxiv_2501_13058.not_all_varMinor_vanish_of_codim_two`
* `Papers.arxiv_2501_13058.clearBD`, `Papers.arxiv_2501_13058.aeval_clearBD`,
  `Papers.arxiv_2501_13058.open_dense_aeval_ne_zero`,
  `Papers.arxiv_2501_13058.configPoints3D`, `Papers.arxiv_2501_13058.configCanvas`,
  `Papers.arxiv_2501_13058.exConfig20`,
  `Papers.arxiv_2501_13058.generic_nonvanishing_config_space`,
  `Papers.arxiv_2501_13058.solvableCanvas`, `Papers.arxiv_2501_13058.solvableDepths`,
  `Papers.arxiv_2501_13058.solvableBase3D`, `Papers.arxiv_2501_13058.exSolvable12`,
  `Papers.arxiv_2501_13058.generic_nonvanishing_solvable_params`
* `Papers.arxiv_2501_13058.errata_tau12_Q3_vanishes_on_example`

## Source correspondence

* `four_point_correspondence.tex` (Section `\label{s:solving}`):
  - Remark `\label{rmr:algebraic_comments}` (lines 869--887): `ptsDists_eq_iff`,
    `rotOpticalAxis`, `canvasBD_rotOpticalAxis`, `normalized_canvasBD_eq_iff`.
  - Remark (lines 820--842): `not_dense_affineZariski_vSet`, `perspectiveCoordSet`,
    `perspectiveCoordSet_subset_vSet`, `nonrealizable_vSet_witness`,
    `perspectiveCoordSet_ssubset_vSet`.
  - Remark (lines 844--851): `exists_depths_of_varietyConstraints_algClosed`,
    `not_all_varMinor_vanish_of_codim_two`.
  - Lemma `\label{lma:linear}`, Corollary `\label{cor:algorithm-works}`, and Proposition
    `\label{prp:var-eqs}` (generic nonvanishing): `clearBD`, `aeval_clearBD`,
    `open_dense_aeval_ne_zero`, `generic_nonvanishing_config_space`,
    `generic_nonvanishing_solvable_params`.

## Formalization Notes

In the proof of Lemma `\label{lma:linear}` (`four_point_correspondence.tex:615`,
`arXiv:2501.13058v2`), the text states that `ℓ₃` is obtained by applying `τ₁₂` to `Q₃` and
cancelling leading terms; `errata_tau12_Q3_vanishes_on_example` confirms on Example
`\label{ex:example}` that this produces zero slope and constant term, whereas `linearSwap 3`
(`τ₀₁`) produces nonzero slope and uniquely recovers `z₃² = 9`.
-/

public section

namespace Papers.arxiv_2501_13058

open scoped RealInnerProductSpace LinearAlgebra.Projectivization Matrix
open MvPolynomial AlgebraicGeometry

/-! ### 1. Invariant-theory orbit separation -/

/-- Exact `E(3)` orbit separation: two quadruples `P, Q : Fin 4 → ℝ³` have the same
squared-distance invariants `ptsDists P = ptsDists Q` if and only if they differ by a global
affine isometry equivalence `T : ℝ³ ≃ᵃⁱ[ℝ] ℝ³`. -/
theorem ptsDists_eq_iff (P Q : Fin 4 → Euc3) :
    ptsDists P = ptsDists Q ↔ ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3, ∀ i : Fin 4, T (P i) = Q i := by
  constructor
  · intro h
    have hC : ∀ i : Fin 3, ptsC P i = ptsC Q i := fun i ↦ congrFun (congrArg Prod.fst h) i
    have hA : ∀ i : Fin 3, ptsA P i = ptsA Q i := fun i ↦ congrFun (congrArg Prod.snd h) i
    refine tetrahedron_determined_up_to_rigid_of_dist_sq_eq P Q fun i j ↦ ?_
    simp only [dist_eq_norm]
    have hci : ∀ m : Fin 3, ‖P m.castSucc - P 3‖ ^ 2 = ‖Q m.castSucc - Q 3‖ ^ 2 := fun m ↦
      (ptsC_def P m).symm.trans ((hC m).trans (ptsC_def Q m))
    have hai : ∀ m : Fin 3,
        ‖P (cyclicNext m).castSucc - P (cyclicPrev m).castSucc‖ ^ 2 =
          ‖Q (cyclicNext m).castSucc - Q (cyclicPrev m).castSucc‖ ^ 2 := fun m ↦
      (ptsA_def P m).symm.trans ((hA m).trans (ptsA_def Q m))
    have hcs0 : (0 : Fin 3).castSucc = 0 := rfl
    have hcs1 : (1 : Fin 3).castSucc = 1 := rfl
    have hcs2 : (2 : Fin 3).castSucc = 2 := rfl
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simp
    · simpa [cyclicNext_two, cyclicPrev_two, hcs0, hcs1] using hai 2
    · rw [norm_sub_rev (P 0), norm_sub_rev (Q 0)]
      simpa [cyclicNext_one, cyclicPrev_one, hcs2, hcs0] using hai 1
    · simpa [hcs0] using hci 0
    · rw [norm_sub_rev (P 1), norm_sub_rev (Q 1)]
      simpa [cyclicNext_two, cyclicPrev_two, hcs0, hcs1] using hai 2
    · simp
    · simpa [cyclicNext_zero, cyclicPrev_zero, hcs1, hcs2] using hai 0
    · simpa [hcs1] using hci 1
    · simpa [cyclicNext_one, cyclicPrev_one, hcs2, hcs0] using hai 1
    · rw [norm_sub_rev (P 2), norm_sub_rev (Q 2)]
      simpa [cyclicNext_zero, cyclicPrev_zero, hcs1, hcs2] using hai 0
    · simp
    · simpa [hcs2] using hci 2
    · rw [norm_sub_rev (P 3), norm_sub_rev (Q 3)]
      simpa [hcs0] using hci 0
    · rw [norm_sub_rev (P 3), norm_sub_rev (Q 3)]
      simpa [hcs1] using hci 1
    · rw [norm_sub_rev (P 3), norm_sub_rev (Q 3)]
      simpa [hcs2] using hci 2
    · simp
  · rintro ⟨T, hT⟩
    have hcomp : Q = T ∘ P := funext fun i ↦ (hT i).symm
    rw [hcomp, ptsDists_map_affineIsometryEquiv]

private noncomputable def rotOpticalAxisMap (θ : ℝ) : Euc3 →ₗ[ℝ] Euc3 where
  toFun v := WithLp.toLp 2
    ![Real.cos θ * v 0 - Real.sin θ * v 1,
      Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp <;> ring

private noncomputable def rotOpticalAxisEquiv (θ : ℝ) : Euc3 ≃ₗ[ℝ] Euc3 :=
  LinearEquiv.ofLinearMap (rotOpticalAxisMap θ) (rotOpticalAxisMap (-θ))
    (by
      ext v k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rotOpticalAxisMap, LinearMap.coe_mk,
        AddHom.coe_mk, Real.cos_neg, Real.sin_neg]
      have hcs := Real.cos_sq_add_sin_sq θ
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
      · linear_combination v 0 * hcs
      · linear_combination v 1 * hcs)
    (by
      ext v k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rotOpticalAxisMap, LinearMap.coe_mk,
        AddHom.coe_mk, Real.cos_neg, Real.sin_neg]
      have hcs := Real.cos_sq_add_sin_sq θ
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
      · linear_combination v 0 * hcs
      · linear_combination v 1 * hcs)

/-- Planar rotation by angle `θ` about the optical axis `opticalAxis = (0, 0, 1)` as a linear
isometry equivalence of `ℝ³`. -/
noncomputable def rotOpticalAxis (θ : ℝ) : Euc3 ≃ₗᵢ[ℝ] Euc3 where
  toLinearEquiv := rotOpticalAxisEquiv θ
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have hcs := Real.cos_sq_add_sin_sq θ
    change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
        (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 + v 2 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hcs

/-- Coordinate evaluation of `rotOpticalAxis θ v`. -/
theorem rotOpticalAxis_apply (θ : ℝ) (v : Euc3) (k : Fin 3) :
    rotOpticalAxis θ v k =
      match k.val with
      | 0 => Real.cos θ * v 0 - Real.sin θ * v 1
      | 1 => Real.sin θ * v 0 + Real.cos θ * v 1
      | _ => v 2 := by
  fin_cases k <;> rfl

/-- `rotOpticalAxis θ` fixes the optical axis `(0, 0, 1)`. -/
@[simp, grind =]
theorem rotOpticalAxis_opticalAxis (θ : ℝ) : rotOpticalAxis θ opticalAxis = opticalAxis := by
  ext k; fin_cases k <;> simp [rotOpticalAxis_apply]

/-- `rotOpticalAxis θ` preserves the `z = 1` canvas predicate `IsOnCanvas`. -/
theorem rotOpticalAxis_isOnCanvas (θ : ℝ) {p : Euc3} (hp : IsOnCanvas p) :
    IsOnCanvas (rotOpticalAxis θ p) := by
  simpa only [isOnCanvas_def, rotOpticalAxis_apply] using hp

/-- `rotOpticalAxis 0` is the identity linear isometry equivalence. -/
theorem rotOpticalAxis_zero : rotOpticalAxis 0 = LinearIsometryEquiv.refl ℝ Euc3 := by
  ext v k; fin_cases k <;> simp [rotOpticalAxis_apply]

/-- Composition law `rotOpticalAxis (θ₁ + θ₂) = (rotOpticalAxis θ₂).trans (rotOpticalAxis θ₁)`. -/
theorem rotOpticalAxis_add (θ₁ θ₂ : ℝ) :
    rotOpticalAxis (θ₁ + θ₂) = (rotOpticalAxis θ₂).trans (rotOpticalAxis θ₁) := by
  ext v k
  rw [LinearIsometryEquiv.trans_apply, rotOpticalAxis_apply, rotOpticalAxis_apply]
  fin_cases k <;> simp [rotOpticalAxis_apply, Real.cos_add, Real.sin_add] <;> ring

/-- `rotOpticalAxis θ` preserves both `canvasB` and `canvasD`. -/
theorem canvasBD_rotOpticalAxis (θ : ℝ) (p : Fin 4 → Euc3) :
    canvasB (rotOpticalAxis θ ∘ p) = canvasB p ∧
      canvasD (rotOpticalAxis θ ∘ p) = canvasD p := by
  refine ⟨funext fun m ↦ ?_, funext fun m ↦ ?_⟩
  · simp [canvasB_def, lineRatioB_map_linearIsometryEquiv]
  · simp [canvasD_def, lineRatioD_map_linearIsometryEquiv]

/-- Exact `O(2)` optical-axis-stabilizer separation on normalized canvas points (`IsOnCanvas`
and `p 3 = opticalAxis`): `(canvasB p, canvasD p) = (canvasB q, canvasD q)` if and only if there
exists an orthogonal transformation `R : Euc3 ≃ₗᵢ[ℝ] Euc3` fixing `opticalAxis` and mapping each
`p i` to `q i` (stabilizer `O(2)`, extending the `SO(2)` subgroup `rotOpticalAxis θ`). -/
theorem normalized_canvasBD_eq_iff (p q : Fin 4 → Euc3)
    (hp : ∀ i : Fin 4, IsOnCanvas (p i)) (hp3 : p 3 = opticalAxis)
    (hq : ∀ i : Fin 4, IsOnCanvas (q i)) (hq3 : q 3 = opticalAxis) :
    (canvasB p = canvasB q ∧ canvasD p = canvasD q) ↔
      ∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3, R opticalAxis = opticalAxis ∧ ∀ i : Fin 4, R (p i) = q i := by
  constructor
  · rintro ⟨hb, hd⟩
    have hinner : ∀ i j : Fin 4, ⟪p i, p j⟫ = ⟪q i, q j⟫ := by
      have hbp : ∀ m : Fin 3, ⟪p m.castSucc, p m.castSucc⟫ = canvasB p m := fun m ↦ by
        rw [canvasB_eq_linesB p (fun k ↦ (hp k).ne_zero) m, linesB_of_canvas_normalized p hp hp3 m]
      have hbq : ∀ m : Fin 3, ⟪q m.castSucc, q m.castSucc⟫ = canvasB q m := fun m ↦ by
        rw [canvasB_eq_linesB q (fun k ↦ (hq k).ne_zero) m, linesB_of_canvas_normalized q hq hq3 m]
      have hdp : ∀ m : Fin 3,
          ⟪p (cyclicNext m).castSucc, p (cyclicPrev m).castSucc⟫ = canvasD p m := fun m ↦ by
        rw [canvasD_eq_linesD p (fun k ↦ (hp k).ne_zero) m, linesD_of_canvas_normalized p hp hp3 m]
      have hdq : ∀ m : Fin 3,
          ⟪q (cyclicNext m).castSucc, q (cyclicPrev m).castSucc⟫ = canvasD q m := fun m ↦ by
        rw [canvasD_eq_linesD q (fun k ↦ (hq k).ne_zero) m, linesD_of_canvas_normalized q hq hq3 m]
      have hp_three : ∀ i : Fin 4, ⟪p i, p 3⟫ = 1 := fun i ↦ by
        rw [hp3, (hp i).inner_opticalAxis]
      have hq_three : ∀ i : Fin 4, ⟪q i, q 3⟫ = 1 := fun i ↦ by
        rw [hq3, (hq i).inner_opticalAxis]
      have hcs0 : (0 : Fin 3).castSucc = 0 := rfl
      have hcs1 : (1 : Fin 3).castSucc = 1 := rfl
      have hcs2 : (2 : Fin 3).castSucc = 2 := rfl
      intro i j
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · simpa [hcs0] using (hbp 0).trans ((congrFun hb 0).trans (hbq 0).symm)
      · simpa [cyclicNext_two, cyclicPrev_two, hcs0, hcs1] using
          (hdp 2).trans ((congrFun hd 2).trans (hdq 2).symm)
      · rw [real_inner_comm (p 2) (p 0), real_inner_comm (q 2) (q 0)]
        simpa [cyclicNext_one, cyclicPrev_one, hcs2, hcs0] using
          (hdp 1).trans ((congrFun hd 1).trans (hdq 1).symm)
      · exact (hp_three 0).trans (hq_three 0).symm
      · rw [real_inner_comm (p 0) (p 1), real_inner_comm (q 0) (q 1)]
        simpa [cyclicNext_two, cyclicPrev_two, hcs0, hcs1] using
          (hdp 2).trans ((congrFun hd 2).trans (hdq 2).symm)
      · simpa [hcs1] using (hbp 1).trans ((congrFun hb 1).trans (hbq 1).symm)
      · simpa [cyclicNext_zero, cyclicPrev_zero, hcs1, hcs2] using
          (hdp 0).trans ((congrFun hd 0).trans (hdq 0).symm)
      · exact (hp_three 1).trans (hq_three 1).symm
      · simpa [cyclicNext_one, cyclicPrev_one, hcs2, hcs0] using
          (hdp 1).trans ((congrFun hd 1).trans (hdq 1).symm)
      · rw [real_inner_comm (p 1) (p 2), real_inner_comm (q 1) (q 2)]
        simpa [cyclicNext_zero, cyclicPrev_zero, hcs1, hcs2] using
          (hdp 0).trans ((congrFun hd 0).trans (hdq 0).symm)
      · simpa [hcs2] using (hbp 2).trans ((congrFun hb 2).trans (hbq 2).symm)
      · exact (hp_three 2).trans (hq_three 2).symm
      · rw [real_inner_comm (p 0) (p 3), real_inner_comm (q 0) (q 3)]
        exact (hp_three 0).trans (hq_three 0).symm
      · rw [real_inner_comm (p 1) (p 3), real_inner_comm (q 1) (q 3)]
        exact (hp_three 1).trans (hq_three 1).symm
      · rw [real_inner_comm (p 2) (p 3), real_inner_comm (q 2) (q 3)]
        exact (hp_three 2).trans (hq_three 2).symm
      · exact (hp_three 3).trans (hq_three 3).symm
    obtain ⟨R, hR⟩ := EuclideanGeometry.exists_linearIsometryEquiv_of_inner_eq p q hinner
    refine ⟨R, ?_, hR⟩
    calc
      R opticalAxis = R (p 3) := congrArg R hp3.symm
      _ = q 3 := hR 3
      _ = opticalAxis := hq3
  · rintro ⟨R, _, hR⟩
    have hcomp : q = R ∘ p := funext fun i ↦ (hR i).symm
    rw [hcomp]
    exact ⟨funext fun m ↦ by simp [canvasB_def, lineRatioB_map_linearIsometryEquiv],
      funext fun m ↦ by simp [canvasD_def, lineRatioD_map_linearIsometryEquiv]⟩

/-! ### 2. Non-density, Cayley--Menger strict inclusion, and codimension-2 nontriviality -/

/-- Over any field `K` of characteristic `0`, `vSet K` is not Zariski dense in `CoordVar → K`. -/
theorem not_dense_affineZariski_vSet (K : Type*) [Field K] [CharZero K] :
    ¬ @Dense (CoordVar → K) (affineZariskiTopology K CoordVar) (vSet K) := by
  let _ : Finite CoordVar := Finite.of_equiv (Fin 12) coordVarEquivFin.symm
  refine not_dense_affineZariski_of_topologicalKrullDim_zariskiClosure_lt ?_
  rw [topologicalKrullDim_zariskiClosure_vSet_eq K, natCard_coordVar]
  decide

/-- Realizable coordinate tuples `coordVal (ptsA P) (ptsC P) (linesB L) (linesD L)` arising from
solvable perspective problems `(P, L, T)` with `IsNonOrthogonalLines L`. -/
def perspectiveCoordSet : Set (CoordVar → ℝ) :=
  {y : CoordVar → ℝ |
    ∃ (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3),
      IsNonOrthogonalLines L ∧ (∀ i : Fin 4, T (P i) ≠ 0) ∧
        (∀ i : Fin 4, T (P i) ∈ (L i).submodule) ∧
        y = coordVal (ptsA P) (ptsC P) (linesB L) (linesD L)}

/-- Every solvable perspective coordinate tuple lies in `vSet ℝ`. -/
theorem perspectiveCoordSet_subset_vSet : perspectiveCoordSet ⊆ vSet ℝ := by
  rintro y ⟨P, L, T, hno, hTne, hTmem, rfl⟩
  obtain ⟨z, _, hinc⟩ := exists_depths_satisfiesIncidence P L hno T hTne hTmem
  exact (mem_vSet_coordVal_iff _ _ _ _).mpr ⟨z, hinc⟩

/-- Remark (`lines 826--830`): the tuple `a = (2,2,2), c = (0,0,0), b = (1,1,1), d = (0,0,0)`
(with `z = (1,1,1,1)`) lies in `vSet ℝ`, yet violates both the 3D Cayley--Menger nonnegativity
condition (`det = -16 < 0`) and the planar Cayley--Menger vanishing condition (`det = -16 ≠ 0`),
so neither `(a, c)` arises from four points in `ℝ³` nor `(b, d)` arises from four non-orthogonal
projective lines in `ℝℙ²`. -/
theorem nonrealizable_vSet_witness :
    let a : Fin 3 → ℝ := ![2, 2, 2]
    let c : Fin 3 → ℝ := ![0, 0, 0]
    let b : Fin 3 → ℝ := ![1, 1, 1]
    let d : Fin 3 → ℝ := ![0, 0, 0]
    coordVal a c b d ∈ vSet ℝ ∧
      (cayleyMengerMatrixOfDists c a).det = -16 ∧
      (¬ ∃ P : Fin 4 → Euc3, ptsA P = a ∧ ptsC P = c) ∧
      (planarCayleyMengerMatrix b d).det = -16 ∧
      (¬ ∃ L : Fin 4 → ℙ ℝ Euc3, IsNonOrthogonalLines L ∧ linesB L = b ∧ linesD L = d) := by
  intro a c b d
  let z : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hinc : SatisfiesIncidence a c b d z := by
    rw [satisfiesIncidence_def]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num [a, c, b, d, z]
  have hy_v : coordVal a c b d ∈ vSet ℝ := (mem_vSet_coordVal_iff a c b d).mpr ⟨z, hinc⟩
  have hcm3d : (cayleyMengerMatrixOfDists c a).det = -16 := by
    let G := gramMatrixOfDists c a
    have hG : G = Matrix.of ![![0, -1, -1], ![-1, 0, -1], ![-1, -1, 0]] := by
      ext i j
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rfl
      · change (c 0 + c 1 - a 2) / 2 = -1; norm_num [a, c]
      · change (c 0 + c 2 - a 1) / 2 = -1; norm_num [a, c]
      · change (c 0 + c 1 - a 2) / 2 = -1; norm_num [a, c]
      · rfl
      · change (c 1 + c 2 - a 0) / 2 = -1; norm_num [a, c]
      · change (c 0 + c 2 - a 1) / 2 = -1; norm_num [a, c]
      · change (c 1 + c 2 - a 0) / 2 = -1; norm_num [a, c]
      · rfl
    rw [cayleyMengerMatrixOfDists_det_eq]
    change 8 * G.det = -16
    rw [hG, Matrix.det_fin_three]
    norm_num
  have hnoP : ¬ ∃ P : Fin 4 → Euc3, ptsA P = a ∧ ptsC P = c := by
    rintro ⟨P, haP, hcP⟩
    have hcmP := cayleyMengerDet_nonneg P
    rw [cayleyMengerMatrix_eq_ofDists, haP, hcP, hcm3d] at hcmP
    norm_num at hcmP
  have hcm2d : (planarCayleyMengerMatrix b d).det = -16 := by
    let L5 : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of ![![1, 0, 0, -1, 0], ![0, 1, 0, -1, 0], ![0, 0, 1, -1, 0],
        ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
    have hL5_tri : L5.IsUpperTriangular := by
      intro i j hij; have hlt : j < i := hij; fin_cases i <;> fin_cases j <;> simp_all [L5]
    have hL5_det : L5.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hL5_tri, Fin.prod_univ_five]; simp [L5]
    let split32 : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
      { toFun := fun | Sum.inl i => i.castAdd 2 | Sum.inr j => ⟨j.val + 3, by omega⟩
        invFun := fun k ↦
          if h : k.val < 3 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - 3, by omega⟩
        left_inv := fun x ↦ by
          rcases x with i | j
          · fin_cases i <;> rfl
          · fin_cases j <;> rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 2, 2], ![2, 0, 2], ![2, 2, 0]]
    let C21 : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![1, 1, 1]]
    let D22 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    have hs_inl (k : Fin 3) : split32 (Sum.inl k) = k.castAdd 2 := rfl
    have hs_inr (k : Fin 2) : split32 (Sum.inr k) = ⟨k.val + 3, by omega⟩ := rfl
    have hsub : (L5 * planarCayleyMengerMatrix b d).submatrix split32 split32 =
        Matrix.fromBlocks B3 0 C21 D22 := by
      ext x y
      rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_five, planarCayleyMengerMatrix_def]
      rcases x with i | i <;> rcases y with j | j
      · fin_cases i <;> fin_cases j <;> simp [hs_inl, L5, B3, b, d] <;> norm_num
      · fin_cases i <;> fin_cases j <;> simp [hs_inl, hs_inr, L5, b, d]
      · fin_cases i <;> fin_cases j <;> simp [hs_inl, hs_inr, L5, C21, b, d]
      · fin_cases i <;> fin_cases j <;> simp [hs_inr, L5, D22]
    rw [← one_mul (planarCayleyMengerMatrix b d).det, ← hL5_det, ← Matrix.det_mul,
      ← Matrix.det_submatrix_equiv_self split32 (L5 * planarCayleyMengerMatrix b d), hsub,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_three, Matrix.det_fin_two]
    norm_num [B3, D22]
  have hnoL :
      ¬ ∃ L : Fin 4 → ℙ ℝ Euc3, IsNonOrthogonalLines L ∧ linesB L = b ∧ linesD L = d := by
    rintro ⟨L, hLno, hbL, hdL⟩
    have h0 := planarCayleyMengerDet_eq_zero L hLno
    rw [hbL, hdL, hcm2d] at h0
    norm_num at h0
  exact ⟨hy_v, hcm3d, hnoP, hcm2d, hnoL⟩

/-- Remark (`lines 826--830`): `perspectiveCoordSet` is strictly contained in `vSet ℝ`, witnessed
by `nonrealizable_vSet_witness`. -/
theorem perspectiveCoordSet_ssubset_vSet : perspectiveCoordSet ⊂ vSet ℝ := by
  refine ⟨perspectiveCoordSet_subset_vSet, ?_⟩
  obtain ⟨hy_v, _, hnoP, _, _⟩ := nonrealizable_vSet_witness
  intro hsub
  rcases hsub hy_v with ⟨P, _, _, _, _, _, hy_eq⟩
  refine hnoP ⟨P, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa [coordVal_a] using (congrFun hy_eq (.a i)).symm
  · simpa [coordVal_c] using (congrFun hy_eq (.c i)).symm

/-- Over any algebraically closed field `K` of characteristic `0`, whenever `∀ m, d m ≠ 0`,
`∀ i, evalLinearSlope i a c b d ≠ 0`, and `SatisfiesVarietyConstraints a c b d`, there exists
`z : Fin 4 → K` realizing `evalGMat a c b d i j = z i * z j` and placing `coordVal a c b d`
in `vSet K`. -/
theorem exists_depths_of_varietyConstraints_algClosed {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {a c b d : Fin 3 → K} (hd : ∀ m : Fin 3, d m ≠ 0)
    (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0)
    (hcon : SatisfiesVarietyConstraints a c b d) :
    ∃ z : Fin 4 → K,
      (∀ i j : Fin 4, z i * z j = evalGMat a c b d i j) ∧
      fullVal a c b d z ∈ wSet K ∧
      coordVal a c b d ∈ vSet K := by
  let g := evalGMat a c b d
  obtain ⟨hm1, hm2⟩ := (satisfiesVarietyConstraints_iff_gMat hd hsl).mp hcon
  have hg_symm : ∀ i j : Fin 4, g i j = g j i := evalGMat_symm a c b d
  have hsq : ∀ i j : Fin 4, g i i * g j j = g i j ^ 2 := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hm1 i j hij
    · rw [sq]
    · rw [mul_comm, hg_symm i j]; exact hm1 j i hij
  have hminor : ∀ i j k : Fin 4, g i j * g j k = g i k * g j j := fun i j k ↦ by
    by_cases hij : i = j
    · subst hij; ring
    · by_cases hjk : j = k
      · subst hjk; ring
      · by_cases hik : i = k
        · subst hik; rw [hg_symm j i, ← sq, hsq i j]
        · exact hm2 i j k hij hjk hik
  have hcyc : ∀ m : Fin 3, g (cyclicNext m).castSucc (cyclicPrev m).castSucc =
      (b (cyclicNext m) * g (cyclicNext m).castSucc (cyclicNext m).castSucc +
        b (cyclicPrev m) * g (cyclicPrev m).castSucc (cyclicPrev m).castSucc - a m) /
        (2 * d m) := evalGMat_off_cyclic hd hsl
  have hthree : ∀ m : Fin 3,
      g m.castSucc 3 = (g 3 3 + b m * g m.castSucc m.castSucc - c m) / 2 :=
    evalGMat_off_three hsl
  have hz_exists : ∃ z : Fin 4 → K, ∀ i k : Fin 4, z i * z k = g i k := by
    by_cases hex : ∃ j₀ : Fin 4, g j₀ j₀ ≠ 0
    · obtain ⟨j₀, hj0⟩ := hex
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (g j₀ j₀) two_pos
      refine ⟨fun i ↦ g i j₀ / r, fun i k ↦ ?_⟩
      rw [div_mul_div_comm, hg_symm k j₀, hminor i j₀ k, ← sq, hr,
        mul_div_cancel_right₀ _ hj0]
    · push Not at hex
      have hgoff : ∀ i k : Fin 4, g i k = 0 := fun i k ↦ by
        have := hsq i k; rw [hex i, zero_mul] at this
        exact sq_eq_zero_iff.mp this.symm
      exact ⟨0, fun i k ↦ by simp [hgoff i k]⟩
  obtain ⟨z, hz_mul⟩ := hz_exists
  have hw : fullVal a c b d z ∈ wSet K := by
    rw [mem_wSet_iff]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · simp only [fullVal_coord, coordVal_a, coordVal_b, coordVal_d, fullVal_z]
      have hm := hcyc m
      rw [← hz_mul (cyclicNext m).castSucc (cyclicPrev m).castSucc,
        ← hz_mul (cyclicNext m).castSucc (cyclicNext m).castSucc,
        ← hz_mul (cyclicPrev m).castSucc (cyclicPrev m).castSucc] at hm
      have hm2' : 2 * d m ≠ 0 := mul_ne_zero (by norm_num) (hd m)
      rw [eq_div_iff hm2'] at hm
      linear_combination hm
    · simp only [fullVal_coord, coordVal_c, coordVal_b, fullVal_z]
      have hm := hthree m
      rw [← hz_mul m.castSucc 3, ← hz_mul 3 3, ← hz_mul m.castSucc m.castSucc] at hm
      linear_combination 2 * hm
  rw [vSet_def]
  exact ⟨z, hz_mul, hw, fullVal a c b d z, hw, funext fun v ↦ projToCoord_def _ v⟩

/-- Remark (`lines 844--851`): because `vSet ℂ` has codimension `2` in `CoordVar → ℂ`, it cannot be
Zariski dense; hence not all minor polynomials `varMinor1Poly i j` (`i < j`) and
`varMinor2Poly i j k` (`i, j, k` distinct) vanish identically (without needing explicit expansion
of the minor polynomials). -/
theorem not_all_varMinor_vanish_of_codim_two :
    ¬ ((∀ i j : Fin 4, i < j → varMinor1Poly i j = 0) ∧
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → varMinor2Poly i j k = 0)) := by
  rintro ⟨hm1, hm2⟩
  let _ : TopologicalSpace (CoordVar → ℂ) := affineZariskiTopology ℂ CoordVar
  let H : MvPolynomial CoordVar ℂ :=
    (∏ m : Fin 3, MvPolynomial.X (.d m)) * (∏ i : Fin 4, linearElimSlope ℂ i)
  let U : Set (CoordVar → ℂ) := {y : CoordVar → ℂ | MvPolynomial.aeval y H ≠ 0}
  have hU_open : IsOpen U := isOpen_affineZariski_basicOpen H
  let yEx : CoordVar → ℂ :=
    coordVal (fun m ↦ (exA m : ℂ)) (fun m ↦ (exC m : ℂ))
      (fun m ↦ (exB m : ℂ)) (fun m ↦ (exD m : ℂ))
  have hyEx_mem : yEx ∈ U := by
    have hd : ∀ m : Fin 3, (exD m : ℂ) ≠ 0 := fun m ↦ by
      rw [exD_def]; fin_cases m <;> norm_num
    have hsl : ∀ i : Fin 4, evalLinearSlope i (fun m ↦ (exA m : ℂ)) (fun m ↦ (exC m : ℂ))
        (fun m ↦ (exB m : ℂ)) (fun m ↦ (exD m : ℂ)) ≠ 0 := fun i ↦ by
      have heq : evalLinearSlope i (fun m ↦ (exA m : ℂ)) (fun m ↦ (exC m : ℂ))
            (fun m ↦ (exB m : ℂ)) (fun m ↦ (exD m : ℂ)) =
          ((evalLinearSlope i exA exC exB exD : ℚ) : ℂ) :=
        (map_evalLinearSlope (Rat.castHom ℂ) i exA exC exB exD).symm
      rw [heq]
      exact (Rat.cast_ne_zero (α := ℂ)).mpr (evalLinearSlope_ex_ne_zero i)
    dsimp only [U, Set.mem_ofPred_eq, H, yEx]
    rw [map_mul, map_prod, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.prod_ne_zero_iff]
    refine ⟨fun m _ ↦ ?_, fun i _ ↦ ?_⟩
    · rw [MvPolynomial.aeval_X, coordVal_d]; exact hd m
    · rw [MvPolynomial.aeval_eq_eval, eval_linearElimSlope]; exact hsl i
  have hU_sub : U ⊆ vSet ℂ := by
    intro y hy
    let a : Fin 3 → ℂ := fun m ↦ y (.a m)
    let c : Fin 3 → ℂ := fun m ↦ y (.c m)
    let b : Fin 3 → ℂ := fun m ↦ y (.b m)
    let d : Fin 3 → ℂ := fun m ↦ y (.d m)
    have hy_eq : coordVal a c b d = y := funext fun v ↦ by cases v <;> rfl
    dsimp only [U, Set.mem_ofPred_eq, H] at hy
    rw [map_mul, map_prod, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.prod_ne_zero_iff] at hy
    have hd : ∀ m : Fin 3, d m ≠ 0 := fun m ↦ by
      have hm := hy.1 m (Finset.mem_univ m)
      rwa [MvPolynomial.aeval_X] at hm
    have hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0 := fun i ↦ by
      have hi := hy.2 i (Finset.mem_univ i)
      rwa [← hy_eq, MvPolynomial.aeval_eq_eval, eval_linearElimSlope] at hi
    have hcon : SatisfiesVarietyConstraints a c b d := by
      rw [satisfiesVarietyConstraints_iff_aeval]
      refine ⟨fun i j hij ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
      · rw [hm1 i j hij, map_zero]
      · rw [hm2 i j k hij hjk hik, map_zero]
    rw [← hy_eq]
    obtain ⟨_, _, _, hmem⟩ := exists_depths_of_varietyConstraints_algClosed hd hsl hcon
    exact hmem
  have hU_dense : @Dense (CoordVar → ℂ) (affineZariskiTopology ℂ CoordVar) U := by
    have _ : PreirreducibleSpace (CoordVar → ℂ) :=
      ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
    exact hU_open.dense ⟨yEx, hyEx_mem⟩
  exact not_dense_affineZariski_vSet ℂ (hU_dense.mono hU_sub)

/-! ### 3. Denominator clearing (`clearBD`) and generic nonvanishing -/

private noncomputable def coordDegBD (e : CoordVar →₀ ℕ) : ℕ :=
  ∑ m : Fin 3, (e (.b m) + e (.d m))

private def embCoordA : Fin 3 ↪ CoordVar := ⟨.a, fun _ _ h ↦ by injection h⟩
private def embCoordC : Fin 3 ↪ CoordVar := ⟨.c, fun _ _ h ↦ by injection h⟩
private def embCoordB : Fin 3 ↪ CoordVar := ⟨.b, fun _ _ h ↦ by injection h⟩
private def embCoordD : Fin 3 ↪ CoordVar := ⟨.d, fun _ _ h ↦ by injection h⟩

private lemma univ_coordVar_partition :
    let _ : Fintype CoordVar := Fintype.ofEquiv (Fin 12) coordVarEquivFin.symm
    (Finset.univ : Finset CoordVar) =
      Finset.univ.map embCoordA ∪ Finset.univ.map embCoordC ∪
        Finset.univ.map embCoordB ∪ Finset.univ.map embCoordD := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
  cases v with
  | a m => exact Or.inl (Or.inl (Or.inl ⟨m, rfl⟩))
  | c m => exact Or.inl (Or.inl (Or.inr ⟨m, rfl⟩))
  | b m => exact Or.inl (Or.inr ⟨m, rfl⟩)
  | d m => exact Or.inr ⟨m, rfl⟩

private lemma sum_coordVar {M : Type*} [AddCommMonoid M] (f : CoordVar → M) :
    let _ : Fintype CoordVar := Fintype.ofEquiv (Fin 12) coordVarEquivFin.symm
    ∑ v : CoordVar, f v =
      (∑ m : Fin 3, f (.a m)) + (∑ m : Fin 3, f (.c m)) +
        (∑ m : Fin 3, f (.b m)) + (∑ m : Fin 3, f (.d m)) := by
  intro _
  rw [univ_coordVar_partition, Finset.sum_union, Finset.sum_union, Finset.sum_union]
  · simp only [Finset.sum_map]; rfl
  · rw [Finset.disjoint_left]; intro v hv
    simp only [Finset.mem_map, embCoordA, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨m, rfl⟩; simp [embCoordC]
  · rw [Finset.disjoint_left]; intro v hv; simp only [Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, true_and] at hv
    rcases hv with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [embCoordA, embCoordC, embCoordB]
  · rw [Finset.disjoint_left]; intro v hv; simp only [Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, true_and] at hv
    rcases hv with (⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩ <;>
      simp [embCoordA, embCoordC, embCoordB, embCoordD]

private lemma prod_coordVar {M : Type*} [CommMonoid M] (f : CoordVar → M) :
    let _ : Fintype CoordVar := Fintype.ofEquiv (Fin 12) coordVarEquivFin.symm
    ∏ v : CoordVar, f v =
      ∏ m : Fin 3, (f (.a m) * f (.c m) * f (.b m) * f (.d m)) := by
  intro _
  rw [univ_coordVar_partition, Finset.prod_union, Finset.prod_union, Finset.prod_union]
  · simp only [Finset.prod_map, Finset.prod_mul_distrib]; rfl
  · rw [Finset.disjoint_left]; intro v hv
    simp only [Finset.mem_map, embCoordA, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨m, rfl⟩; simp [embCoordC]
  · rw [Finset.disjoint_left]; intro v hv; simp only [Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, true_and] at hv
    rcases hv with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [embCoordA, embCoordC, embCoordB]
  · rw [Finset.disjoint_left]; intro v hv; simp only [Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, true_and] at hv
    rcases hv with (⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩ <;>
      simp [embCoordA, embCoordC, embCoordB, embCoordD]

private lemma coordDegBD_le_totalDegree {F : MvPolynomial CoordVar ℝ} {e : CoordVar →₀ ℕ}
    (he : e ∈ F.support) : coordDegBD e ≤ F.totalDegree := by
  let _ : Fintype CoordVar := Fintype.ofEquiv (Fin 12) coordVarEquivFin.symm
  have hdeg : (e.sum fun _ k ↦ k) ≤ F.totalDegree := MvPolynomial.le_totalDegree he
  have hsum : (e.sum fun _ k ↦ k) = ∑ v : CoordVar, e v :=
    Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)
  rw [hsum, sum_coordVar] at hdeg
  rw [coordDegBD, Finset.sum_add_distrib]
  omega

/-- Clear denominators of a polynomial `F : MvPolynomial CoordVar ℝ` with respect to rational
functions `(aVal, cVal, bNum / D, dNum / D)` sharing a common denominator `D`. -/
noncomputable def clearBD {σ : Type*}
    (aVal cVal bNum dNum : Fin 3 → MvPolynomial σ ℝ) (D : MvPolynomial σ ℝ)
    (F : MvPolynomial CoordVar ℝ) : MvPolynomial σ ℝ :=
  ∑ e ∈ F.support,
    MvPolynomial.C (F.coeff e) *
      (∏ m : Fin 3,
        aVal m ^ e (.a m) * cVal m ^ e (.c m) * bNum m ^ e (.b m) * dNum m ^ e (.d m)) *
      D ^ (F.totalDegree - coordDegBD e)

/-- Fundamental evaluation identity for `clearBD` whenever `MvPolynomial.aeval w D ≠ 0`. -/
theorem aeval_clearBD {σ : Type*} (aVal cVal bNum dNum : Fin 3 → MvPolynomial σ ℝ)
    (D : MvPolynomial σ ℝ) (F : MvPolynomial CoordVar ℝ) {w : σ → ℝ}
    (hD : MvPolynomial.aeval w D ≠ 0) :
    MvPolynomial.aeval w (clearBD aVal cVal bNum dNum D F) =
      MvPolynomial.aeval w D ^ F.totalDegree *
        MvPolynomial.aeval (coordVal
          (fun m ↦ MvPolynomial.aeval w (aVal m))
          (fun m ↦ MvPolynomial.aeval w (cVal m))
          (fun m ↦ MvPolynomial.aeval w (bNum m) / MvPolynomial.aeval w D)
          (fun m ↦ MvPolynomial.aeval w (dNum m) / MvPolynomial.aeval w D)) F := by
  let _ : Fintype CoordVar := Fintype.ofEquiv (Fin 12) coordVarEquivFin.symm
  let a : Fin 3 → ℝ := fun m ↦ MvPolynomial.aeval w (aVal m)
  let c : Fin 3 → ℝ := fun m ↦ MvPolynomial.aeval w (cVal m)
  let b : Fin 3 → ℝ := fun m ↦ MvPolynomial.aeval w (bNum m) / MvPolynomial.aeval w D
  let d : Fin 3 → ℝ := fun m ↦ MvPolynomial.aeval w (dNum m) / MvPolynomial.aeval w D
  let wD : ℝ := MvPolynomial.aeval w D
  rw [clearBD, map_sum]
  have hF_eval : MvPolynomial.aeval (coordVal a c b d) F =
      ∑ e ∈ F.support, F.coeff e *
        ∏ m : Fin 3, a m ^ e (.a m) * c m ^ e (.c m) * b m ^ e (.b m) * d m ^ e (.d m) := by
    conv_lhs => rw [F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply,
      map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    simp only [map_pow, MvPolynomial.aeval_X]
    rw [prod_coordVar]
    simp only [coordVal_a, coordVal_c, coordVal_b, coordVal_d]
  rw [hF_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hb_mul : ∀ m : Fin 3, MvPolynomial.aeval w (bNum m) = b m * wD := fun m ↦
    (div_mul_cancel₀ _ hD).symm
  have hd_mul : ∀ m : Fin 3, MvPolynomial.aeval w (dNum m) = d m * wD := fun m ↦
    (div_mul_cancel₀ _ hD).symm
  simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  have hprod : (∏ m : Fin 3,
        MvPolynomial.aeval w (aVal m) ^ e (.a m) *
          MvPolynomial.aeval w (cVal m) ^ e (.c m) *
          MvPolynomial.aeval w (bNum m) ^ e (.b m) *
          MvPolynomial.aeval w (dNum m) ^ e (.d m)) =
      (∏ m : Fin 3, a m ^ e (.a m) * c m ^ e (.c m) * b m ^ e (.b m) * d m ^ e (.d m)) *
        wD ^ coordDegBD e := by
    have hsplit : ∀ m : Fin 3,
        MvPolynomial.aeval w (aVal m) ^ e (.a m) *
          MvPolynomial.aeval w (cVal m) ^ e (.c m) *
          MvPolynomial.aeval w (bNum m) ^ e (.b m) *
          MvPolynomial.aeval w (dNum m) ^ e (.d m) =
        (a m ^ e (.a m) * c m ^ e (.c m) * b m ^ e (.b m) * d m ^ e (.d m)) *
          wD ^ (e (.b m) + e (.d m)) := fun m ↦ by
      rw [hb_mul m, hd_mul m, mul_pow, mul_pow, pow_add]; dsimp only [a, c]; ring
    rw [Finset.prod_congr rfl (fun m _ ↦ hsplit m), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le (coordDegBD_le_totalDegree he)]
  dsimp only [wD]; ring

/-- Over `ℝ`, for any nonzero polynomial `G : MvPolynomial (Fin n) ℝ`, the nonvanishing locus
`{w : Fin n → ℝ | MvPolynomial.aeval w G ≠ 0}` is both Euclidean open/dense (intersecting every
nonempty Euclidean-open set) and Zariski open/dense. -/
theorem open_dense_aeval_ne_zero {n : ℕ} {G : MvPolynomial (Fin n) ℝ} (hG : G ≠ 0) :
    let U : Set (Fin n → ℝ) := {w : Fin n → ℝ | MvPolynomial.aeval w G ≠ 0}
    IsOpen U ∧ Dense U ∧
      (∀ O : Set (Fin n → ℝ), IsOpen O → O.Nonempty → (O ∩ U).Nonempty) ∧
      @IsOpen (Fin n → ℝ) (affineZariskiTopology ℝ (Fin n)) U ∧
      @Dense (Fin n → ℝ) (affineZariskiTopology ℝ (Fin n)) U := by
  intro U
  have hU_euc : IsOpen U := isOpen_compl_iff.mpr (isClosed_eq (continuous_aeval G) continuous_const)
  have hO_inter : ∀ O : Set (Fin n → ℝ), IsOpen O → O.Nonempty → (O ∩ U).Nonempty := by
    intro O hO hOne
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hO_sub : O ⊆ {w : Fin n → ℝ | MvPolynomial.aeval w G = 0} := fun w hw ↦ by
      by_contra hne
      have hwU : w ∈ U := hne
      have hmem : w ∈ O ∩ U := ⟨hw, hwU⟩
      rw [hnot] at hmem
      exact hmem
    have hO_int : O ⊆ interior {w : Fin n → ℝ | MvPolynomial.aeval w G = 0} :=
      interior_maximal hO_sub hO
    have hne_int : (interior {w : Fin n → ℝ | MvPolynomial.aeval w G = 0}).Nonempty :=
      hOne.mono hO_int
    exact hG (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hne_int fun w hw ↦ by
      simpa [MvPolynomial.aeval_eq_eval] using hw)
  have hU_dense : Dense U := dense_iff_inter_open.mpr hO_inter
  have hU_zar_open : @IsOpen (Fin n → ℝ) (affineZariskiTopology ℝ (Fin n)) U :=
    isOpen_affineZariski_basicOpen G
  have hU_zar_ne : U.Nonempty := by
    obtain ⟨w, _, hwU⟩ := hO_inter Set.univ isOpen_univ ⟨0, Set.mem_univ _⟩
    exact ⟨w, hwU⟩
  have hU_zar_dense : @Dense (Fin n → ℝ) (affineZariskiTopology ℝ (Fin n)) U := by
    let _ : TopologicalSpace (Fin n → ℝ) := affineZariskiTopology ℝ (Fin n)
    have _ : PreirreducibleSpace (Fin n → ℝ) := ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
    exact hU_zar_open.dense hU_zar_ne
  exact ⟨hU_euc, hU_dense, hO_inter, hU_zar_open, hU_zar_dense⟩

private noncomputable def nonvanishBundle {σ : Type*}
    (aVal cVal bNum dNum : Fin 3 → MvPolynomial σ ℝ) (D : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  D *
    (∏ m : Fin 3, clearBD aVal cVal bNum dNum D (MvPolynomial.X (.d m))) *
    (∏ i : Fin 4, clearBD aVal cVal bNum dNum D (linearElimSlope ℝ i)) *
    (∏ i : Fin 4, clearBD aVal cVal bNum dNum D (linearElimConst ℝ i)) *
    (∏ i : Fin 4,
      clearBD aVal cVal bNum dNum D (MvPolynomial.map (Int.castRingHom ℝ) (coeffPoly i 2)))

private lemma aeval_map_coeffPoly (a c b d : Fin 3 → ℝ) (i : Fin 4) (j : Fin 3) :
    MvPolynomial.aeval (coordVal a c b d)
        (MvPolynomial.map (Int.castRingHom ℝ) (coeffPoly i j)) =
      evalCoeff i j a c b d := by
  rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map]
  exact aeval_coeffPoly i j a c b d

private lemma aeval_nonvanishBundle_ne_zero {σ : Type*}
    (aVal cVal bNum dNum : Fin 3 → MvPolynomial σ ℝ) (D : MvPolynomial σ ℝ) (w : σ → ℝ) :
    MvPolynomial.aeval w (nonvanishBundle aVal cVal bNum dNum D) ≠ 0 ↔
      let a m := MvPolynomial.aeval w (aVal m)
      let c m := MvPolynomial.aeval w (cVal m)
      let b m := MvPolynomial.aeval w (bNum m) / MvPolynomial.aeval w D
      let d m := MvPolynomial.aeval w (dNum m) / MvPolynomial.aeval w D
      MvPolynomial.aeval w D ≠ 0 ∧ (∀ m : Fin 3, d m ≠ 0) ∧
        (∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0) ∧
        (∀ i : Fin 4, evalLinearConst i a c b d ≠ 0) ∧
        (∀ i : Fin 4, evalCoeff i 2 a c b d ≠ 0) := by
  dsimp only
  rw [nonvanishBundle]
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies]
  constructor
  · rintro ⟨⟨⟨⟨hD, hd⟩, hsl⟩, hco⟩, hc2⟩
    refine ⟨hD, fun m ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := hd m; rw [aeval_clearBD _ _ _ _ _ _ hD, mul_ne_zero_iff] at h
      simpa [coordVal_d] using h.2
    · have h := hsl i; rw [aeval_clearBD _ _ _ _ _ _ hD, mul_ne_zero_iff,
        MvPolynomial.aeval_eq_eval (coordVal _ _ _ _), eval_linearElimSlope] at h
      exact h.2
    · have h := hco i; rw [aeval_clearBD _ _ _ _ _ _ hD, mul_ne_zero_iff,
        MvPolynomial.aeval_eq_eval (coordVal _ _ _ _), eval_linearElimConst] at h
      exact h.2
    · have h := hc2 i; rw [aeval_clearBD _ _ _ _ _ _ hD, mul_ne_zero_iff,
        aeval_map_coeffPoly] at h
      exact h.2
  · rintro ⟨hD, hd, hsl, hco, hc2⟩
    refine ⟨⟨⟨⟨hD, fun m ↦ ?_⟩, fun i ↦ ?_⟩, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [aeval_clearBD _ _ _ _ _ _ hD]
      exact mul_ne_zero (pow_ne_zero _ hD) (by simpa [coordVal_d] using hd m)
    · rw [aeval_clearBD _ _ _ _ _ _ hD, MvPolynomial.aeval_eq_eval (coordVal _ _ _ _),
        eval_linearElimSlope]
      exact mul_ne_zero (pow_ne_zero _ hD) (hsl i)
    · rw [aeval_clearBD _ _ _ _ _ _ hD, MvPolynomial.aeval_eq_eval (coordVal _ _ _ _),
        eval_linearElimConst]
      exact mul_ne_zero (pow_ne_zero _ hD) (hco i)
    · rw [aeval_clearBD _ _ _ _ _ _ hD, aeval_map_coeffPoly]
      exact mul_ne_zero (pow_ne_zero _ hD) (hc2 i)

private noncomputable def canvasFromEight (w : Fin 8 → ℝ) (i : Fin 4) : Euc3 :=
  WithLp.toLp 2 ![w ⟨2 * i.val, by omega⟩, w ⟨2 * i.val + 1, by omega⟩, 1]

private lemma canvasFromEight_isOnCanvas (w : Fin 8 → ℝ) (i : Fin 4) :
    IsOnCanvas (canvasFromEight w i) := by
  fin_cases i <;> rfl

private lemma canvasFromEight_inner (w : Fin 8 → ℝ) (i j : Fin 4) :
    ⟪canvasFromEight w i, canvasFromEight w j⟫ =
      w ⟨2 * i.val, by omega⟩ * w ⟨2 * j.val, by omega⟩ +
        w ⟨2 * i.val + 1, by omega⟩ * w ⟨2 * j.val + 1, by omega⟩ + 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.inner_apply,
    RCLike.inner_apply, conj_trivial, conj_trivial, conj_trivial]
  change w ⟨2 * j.val, by omega⟩ * w ⟨2 * i.val, by omega⟩ +
      w ⟨2 * j.val + 1, by omega⟩ * w ⟨2 * i.val + 1, by omega⟩ + 1 * 1 = _
  ring

private noncomputable def dot3Poly8 (i : Fin 4) : MvPolynomial (Fin 8) ℝ :=
  MvPolynomial.X ⟨2 * i.val, by omega⟩ * MvPolynomial.X 6 +
    MvPolynomial.X ⟨2 * i.val + 1, by omega⟩ * MvPolynomial.X 7 + 1

private noncomputable def selfDotPoly8 (i : Fin 4) : MvPolynomial (Fin 8) ℝ :=
  MvPolynomial.X ⟨2 * i.val, by omega⟩ ^ 2 +
    MvPolynomial.X ⟨2 * i.val + 1, by omega⟩ ^ 2 + 1

private noncomputable def pairDotPoly8 (i j : Fin 4) : MvPolynomial (Fin 8) ℝ :=
  MvPolynomial.X ⟨2 * i.val, by omega⟩ * MvPolynomial.X ⟨2 * j.val, by omega⟩ +
    MvPolynomial.X ⟨2 * i.val + 1, by omega⟩ * MvPolynomial.X ⟨2 * j.val + 1, by omega⟩ + 1

private noncomputable def commonDenPoly8 : MvPolynomial (Fin 8) ℝ :=
  (dot3Poly8 0 * dot3Poly8 1 * dot3Poly8 2) ^ 2

private noncomputable def bNumPoly8 (m : Fin 3) : MvPolynomial (Fin 8) ℝ :=
  match m.val with
  | 0 => selfDotPoly8 0 * selfDotPoly8 3 * (dot3Poly8 1 * dot3Poly8 2) ^ 2
  | 1 => selfDotPoly8 1 * selfDotPoly8 3 * (dot3Poly8 0 * dot3Poly8 2) ^ 2
  | _ => selfDotPoly8 2 * selfDotPoly8 3 * (dot3Poly8 0 * dot3Poly8 1) ^ 2

private noncomputable def dNumPoly8 (m : Fin 3) : MvPolynomial (Fin 8) ℝ :=
  match m.val with
  | 0 => pairDotPoly8 1 2 * selfDotPoly8 3 * dot3Poly8 0 ^ 2 * dot3Poly8 1 * dot3Poly8 2
  | 1 => pairDotPoly8 2 0 * selfDotPoly8 3 * dot3Poly8 1 ^ 2 * dot3Poly8 2 * dot3Poly8 0
  | _ => pairDotPoly8 0 1 * selfDotPoly8 3 * dot3Poly8 2 ^ 2 * dot3Poly8 0 * dot3Poly8 1

private lemma bNumPoly8_zero :
    bNumPoly8 0 = selfDotPoly8 0 * selfDotPoly8 3 * (dot3Poly8 1 * dot3Poly8 2) ^ 2 := rfl

private lemma bNumPoly8_one :
    bNumPoly8 1 = selfDotPoly8 1 * selfDotPoly8 3 * (dot3Poly8 0 * dot3Poly8 2) ^ 2 := rfl

private lemma bNumPoly8_two :
    bNumPoly8 2 = selfDotPoly8 2 * selfDotPoly8 3 * (dot3Poly8 0 * dot3Poly8 1) ^ 2 := rfl

private lemma dNumPoly8_zero :
    dNumPoly8 0 =
      pairDotPoly8 1 2 * selfDotPoly8 3 * dot3Poly8 0 ^ 2 * dot3Poly8 1 * dot3Poly8 2 := rfl

private lemma dNumPoly8_one :
    dNumPoly8 1 =
      pairDotPoly8 2 0 * selfDotPoly8 3 * dot3Poly8 1 ^ 2 * dot3Poly8 2 * dot3Poly8 0 := rfl

private lemma dNumPoly8_two :
    dNumPoly8 2 =
      pairDotPoly8 0 1 * selfDotPoly8 3 * dot3Poly8 2 ^ 2 * dot3Poly8 0 * dot3Poly8 1 := rfl

private lemma aeval_dot3Poly8 (w : Fin 8 → ℝ) (i : Fin 4) :
    MvPolynomial.aeval w (dot3Poly8 i) = ⟪canvasFromEight w i, canvasFromEight w 3⟫ := by
  simp [dot3Poly8, canvasFromEight_inner]

private lemma aeval_selfDotPoly8 (w : Fin 8 → ℝ) (i : Fin 4) :
    MvPolynomial.aeval w (selfDotPoly8 i) = ⟪canvasFromEight w i, canvasFromEight w i⟫ := by
  simp only [selfDotPoly8, map_add, map_pow, map_one, MvPolynomial.aeval_X, canvasFromEight_inner]
  ring

private lemma aeval_pairDotPoly8 (w : Fin 8 → ℝ) (i j : Fin 4) :
    MvPolynomial.aeval w (pairDotPoly8 i j) = ⟪canvasFromEight w i, canvasFromEight w j⟫ := by
  simp [pairDotPoly8, canvasFromEight_inner]

private lemma canvasFromEight_dot3_ne_zero_iff (w : Fin 8 → ℝ) :
    MvPolynomial.aeval w commonDenPoly8 ≠ 0 ↔
      ∀ i : Fin 4, ⟪canvasFromEight w i, canvasFromEight w 3⟫ ≠ 0 := by
  rw [commonDenPoly8, map_pow, map_mul, map_mul, aeval_dot3Poly8, aeval_dot3Poly8,
    aeval_dot3Poly8, pow_ne_zero_iff two_ne_zero, mul_ne_zero_iff, mul_ne_zero_iff]
  have h3 : ⟪canvasFromEight w 3, canvasFromEight w 3⟫ ≠ 0 := by
    rw [canvasFromEight_inner]; simp only [← sq]; positivity
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ i ↦ ?_, fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma canvasFromEight_BD_eq {w : Fin 8 → ℝ}
    (hD : MvPolynomial.aeval w commonDenPoly8 ≠ 0) :
    (∀ m : Fin 3,
      MvPolynomial.aeval w (bNumPoly8 m) / MvPolynomial.aeval w commonDenPoly8 =
        canvasB (canvasFromEight w) m) ∧
    (∀ m : Fin 3,
      MvPolynomial.aeval w (dNumPoly8 m) / MvPolynomial.aeval w commonDenPoly8 =
        canvasD (canvasFromEight w) m) := by
  have hno := (canvasFromEight_dot3_ne_zero_iff w).mp hD
  have hD' : ((⟪canvasFromEight w 0, canvasFromEight w 3⟫ *
      ⟪canvasFromEight w 1, canvasFromEight w 3⟫ *
      ⟪canvasFromEight w 2, canvasFromEight w 3⟫) ^ 2) ≠ 0 := by
    simpa only [commonDenPoly8, map_pow, map_mul, aeval_dot3Poly8] using hD
  have hcs0 : (0 : Fin 3).castSucc = 0 := rfl
  have hcs1 : (1 : Fin 3).castSucc = 1 := rfl
  have hcs2 : (2 : Fin 3).castSucc = 2 := rfl
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · simp only [bNumPoly8_zero, commonDenPoly8, canvasB_def, lineRatioB_def, hcs0, map_mul,
        map_pow, aeval_selfDotPoly8, aeval_dot3Poly8]
      field_simp [hno 0, hno 1, hno 2, hD']
    · simp only [bNumPoly8_one, commonDenPoly8, canvasB_def, lineRatioB_def, hcs1, map_mul,
        map_pow, aeval_selfDotPoly8, aeval_dot3Poly8]
      field_simp [hno 0, hno 1, hno 2, hD']
    · simp only [bNumPoly8_two, commonDenPoly8, canvasB_def, lineRatioB_def, hcs2, map_mul,
        map_pow, aeval_selfDotPoly8, aeval_dot3Poly8]
      field_simp [hno 0, hno 1, hno 2, hD']
  · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · simp only [dNumPoly8_zero, commonDenPoly8, canvasD_def, lineRatioD_def, cyclicNext_zero,
        cyclicPrev_zero, hcs1, hcs2, map_mul, map_pow, aeval_pairDotPoly8, aeval_selfDotPoly8,
        aeval_dot3Poly8]
      field_simp [hno 0, hno 1, hno 2, hD']
    · simp only [dNumPoly8_one, commonDenPoly8, canvasD_def, lineRatioD_def, cyclicNext_one,
        cyclicPrev_one, hcs2, hcs0, map_mul, map_pow, aeval_pairDotPoly8, aeval_selfDotPoly8,
        aeval_dot3Poly8]
      field_simp [hno 0, hno 1, hno 2, hD']
    · simp only [dNumPoly8_two, commonDenPoly8, canvasD_def, lineRatioD_def, cyclicNext_two,
        cyclicPrev_two, hcs0, hcs1, map_mul, map_pow, aeval_pairDotPoly8, aeval_selfDotPoly8,
        aeval_dot3Poly8]
      field_simp [hno 0, hno 1, hno 2, hD']

private noncomputable def ptsAPoly {σ : Type*}
    (px py pz : Fin 4 → MvPolynomial σ ℝ) (m : Fin 3) : MvPolynomial σ ℝ :=
  let j := (cyclicNext m).castSucc
  let k := (cyclicPrev m).castSucc
  (px j - px k) ^ 2 + (py j - py k) ^ 2 + (pz j - pz k) ^ 2

private noncomputable def ptsCPoly {σ : Type*}
    (px py pz : Fin 4 → MvPolynomial σ ℝ) (m : Fin 3) : MvPolynomial σ ℝ :=
  (px m.castSucc - px 3) ^ 2 + (py m.castSucc - py 3) ^ 2 + (pz m.castSucc - pz 3) ^ 2

private lemma aeval_ptsAC {σ : Type*} (px py pz : Fin 4 → MvPolynomial σ ℝ) (w : σ → ℝ) :
    let P : Fin 4 → Euc3 := fun i ↦ WithLp.toLp 2
      ![MvPolynomial.aeval w (px i), MvPolynomial.aeval w (py i), MvPolynomial.aeval w (pz i)]
    (∀ m : Fin 3, MvPolynomial.aeval w (ptsAPoly px py pz m) = ptsA P m) ∧
    (∀ m : Fin 3, MvPolynomial.aeval w (ptsCPoly px py pz m) = ptsC P m) := by
  intro P
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [ptsA_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [P, ptsAPoly]
  · rw [ptsC_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [P, ptsCPoly]

/-- Decode a 20-dimensional configuration vector `w : Fin 20 → ℝ` into `(P, pOrig)` with `pOrig`
lying on the `z = 1` canvas (`IsOnCanvas`). -/
def configPoints3D (w : Fin 20 → ℝ) (i : Fin 4) : Euc3 :=
  WithLp.toLp 2 ![w ⟨3 * i.val, by omega⟩, w ⟨3 * i.val + 1, by omega⟩, w ⟨3 * i.val + 2, by omega⟩]

/-- Canvas points extracted from the last `8` coordinates of `w : Fin 20 → ℝ`. -/
noncomputable def configCanvas (w : Fin 20 → ℝ) (i : Fin 4) : Euc3 :=
  canvasFromEight (fun k : Fin 8 ↦ w ⟨k.val + 12, by omega⟩) i

/-- Every `configCanvas w i` lies on the `z = 1` canvas. -/
theorem configCanvas_isOnCanvas (w : Fin 20 → ℝ) (i : Fin 4) : IsOnCanvas (configCanvas w i) :=
  canvasFromEight_isOnCanvas _ i

/-- Example 5.3 encoded in `Fin 20 → ℝ`. -/
noncomputable def exConfig20 : Fin 20 → ℝ :=
  ![0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3,
    2, 1, 17 / 13, 9 / 13, 11 / 15, 4 / 5, 1 / 2, -11 / 16]

private lemma exConfig20_spec :
    configPoints3D exConfig20 = exampleP3D ∧ configCanvas exConfig20 = examplePCanvas := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · ext k
    rw [exampleP3D_def]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      norm_num [configPoints3D, exConfig20]
  · ext k
    rw [examplePCanvas_def]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      norm_num [configCanvas, canvasFromEight, exConfig20]

/-- Generic nonvanishing on the full 20-dimensional configuration space `(P, pOrig)` (`Fin 20 → ℝ`):
there is a nonempty Euclidean-open/dense and Zariski-open/dense locus (witnessed at `exConfig20`)
where every `⟪pOrig i, pOrig 3⟫ ≠ 0`, `canvasD pOrig m ≠ 0`, `evalLinearSlope i ≠ 0`,
`evalLinearConst i ≠ 0`, and `evalCoeff i 2 ≠ 0`. -/
theorem generic_nonvanishing_config_space :
    ∃ G : MvPolynomial (Fin 20) ℝ,
      let U : Set (Fin 20 → ℝ) := {w : Fin 20 → ℝ | MvPolynomial.aeval w G ≠ 0}
      exConfig20 ∈ U ∧ IsOpen U ∧ Dense U ∧
        @IsOpen (Fin 20 → ℝ) (affineZariskiTopology ℝ (Fin 20)) U ∧
        @Dense (Fin 20 → ℝ) (affineZariskiTopology ℝ (Fin 20)) U ∧
        ∀ w ∈ U,
          let P := configPoints3D w
          let p := configCanvas w
          (∀ i : Fin 4, IsOnCanvas (p i)) ∧
          (∀ i : Fin 4, ⟪p i, p 3⟫ ≠ 0) ∧
          (∀ m : Fin 3, canvasD p m ≠ 0) ∧
          (∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
          (∀ i : Fin 4, evalLinearConst i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
          (∀ i : Fin 4, evalCoeff i 2 (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) := by
  let px : Fin 4 → MvPolynomial (Fin 20) ℝ := fun i ↦ MvPolynomial.X ⟨3 * i.val, by omega⟩
  let py : Fin 4 → MvPolynomial (Fin 20) ℝ := fun i ↦ MvPolynomial.X ⟨3 * i.val + 1, by omega⟩
  let pz : Fin 4 → MvPolynomial (Fin 20) ℝ := fun i ↦ MvPolynomial.X ⟨3 * i.val + 2, by omega⟩
  let ι : Fin 8 → Fin 20 := fun k ↦ ⟨k.val + 12, by omega⟩
  let lift : MvPolynomial (Fin 8) ℝ →ₐ[ℝ] MvPolynomial (Fin 20) ℝ := MvPolynomial.rename ι
  let G := nonvanishBundle (ptsAPoly px py pz) (ptsCPoly px py pz)
    (fun m ↦ lift (bNumPoly8 m)) (fun m ↦ lift (dNumPoly8 m)) (lift commonDenPoly8)
  have hG_iff : ∀ w : Fin 20 → ℝ, MvPolynomial.aeval w G ≠ 0 ↔
      let P := configPoints3D w
      let p := configCanvas w
      (∀ i : Fin 4, ⟪p i, p 3⟫ ≠ 0) ∧ (∀ m : Fin 3, canvasD p m ≠ 0) ∧
        (∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
        (∀ i : Fin 4, evalLinearConst i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
        (∀ i : Fin 4, evalCoeff i 2 (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) := by
    intro w
    let w8 : Fin 8 → ℝ := fun k ↦ w (ι k)
    have hcomp : ∀ q : MvPolynomial (Fin 8) ℝ,
        MvPolynomial.aeval w (lift q) = MvPolynomial.aeval w8 q := fun q ↦ by
      dsimp only [lift, w8]; rw [MvPolynomial.aeval_rename]; rfl
    rw [aeval_nonvanishBundle_ne_zero]
    have hae := aeval_ptsAC px py pz w
    have hP_eq : (fun i ↦ WithLp.toLp 2 ![MvPolynomial.aeval w (px i),
        MvPolynomial.aeval w (py i), MvPolynomial.aeval w (pz i)]) = configPoints3D w :=
      funext fun i ↦ by
        ext k
        fin_cases k <;> simp [px, py, pz, configPoints3D]
    rw [hP_eq] at hae
    have ha_eq : (fun m ↦ MvPolynomial.aeval w (ptsAPoly px py pz m)) = ptsA (configPoints3D w) :=
      funext hae.1
    have hc_eq : (fun m ↦ MvPolynomial.aeval w (ptsCPoly px py pz m)) = ptsC (configPoints3D w) :=
      funext hae.2
    have hcfg_eq : configCanvas w = canvasFromEight w8 := rfl
    simp only [hcomp, ha_eq, hc_eq]
    rw [canvasFromEight_dot3_ne_zero_iff w8]
    exact and_congr_right fun hD ↦ by
      rcases canvasFromEight_BD_eq ((canvasFromEight_dot3_ne_zero_iff w8).mpr hD) with ⟨hb, hdeq⟩
      simp only [hdeq, funext hb, hcfg_eq]
  have hex_mem : MvPolynomial.aeval exConfig20 G ≠ 0 := by
    rw [hG_iff, exConfig20_spec.1, exConfig20_spec.2]
    obtain ⟨hd, hsl, hco, _, _, _⟩ := example_satisfiesVarietyConstraints
    exact ⟨examplePCanvas_inner_three_ne_zero, hd, hsl, hco, remark_coplanar_nonvanishing.2.2.2.1⟩
  have hG_ne : G ≠ 0 := fun h0 ↦ hex_mem (by rw [h0, map_zero])
  obtain ⟨hopen, hdense, _, hzar_open, hzar_dense⟩ := open_dense_aeval_ne_zero hG_ne
  refine ⟨G, hex_mem, hopen, hdense, hzar_open, hzar_dense, fun w hw ↦ ?_⟩
  exact ⟨configCanvas_isOnCanvas w, (hG_iff w).mp hw⟩

/-- Canvas points `(pOrig₀, ..., pOrig₃)` decoded from the first `8` coordinates of
`w : Fin 12 → ℝ`. -/
noncomputable def solvableCanvas (w : Fin 12 → ℝ) (i : Fin 4) : Euc3 :=
  canvasFromEight (fun k : Fin 8 ↦ w ⟨k.val, by omega⟩) i

/-- Original-canvas depth parameters `(z₀, ..., z₃)` decoded from the last `4` coordinates of
`w : Fin 12 → ℝ`. -/
def solvableDepths (w : Fin 12 → ℝ) (i : Fin 4) : ℝ :=
  w ⟨8 + i.val, by omega⟩

/-- Ray-realized 3D configuration `solvableDepths w i • solvableCanvas w i`. -/
noncomputable def solvableBase3D (w : Fin 12 → ℝ) (i : Fin 4) : Euc3 :=
  solvableDepths w i • solvableCanvas w i

/-- Every `solvableCanvas w i` lies on the `z = 1` canvas. -/
theorem solvableCanvas_isOnCanvas (w : Fin 12 → ℝ) (i : Fin 4) :
    IsOnCanvas (solvableCanvas w i) :=
  canvasFromEight_isOnCanvas _ i

/-- Example 5.3 front-of-camera `(examplePCanvas, exampleZOrig)` parameter vector in
`Fin 12 → ℝ`. -/
noncomputable def exSolvable12 : Fin 12 → ℝ :=
  ![2, 1, 17 / 13, 9 / 13, 11 / 15, 4 / 5, 1 / 2, -11 / 16, 1, 13 / 7, 15 / 7, 16 / 7]

private lemma exSolvable12_spec :
    solvableCanvas exSolvable12 = examplePCanvas ∧
      solvableDepths exSolvable12 = exampleZOrig := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · ext k
    rw [examplePCanvas_def]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      norm_num [solvableCanvas, canvasFromEight, exSolvable12]
  · rw [exampleZOrig_def]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      norm_num [solvableDepths, exSolvable12]

/-- Generic nonvanishing and full-pipeline firing on the 12-dimensional solvable front-of-camera
parameter space `(pOrig, zOrig)` (`Fin 12 → ℝ`, with `P = T⁻¹ (zOrig • pOrig)` for arbitrary
`T : Euc3 ≃ᵃⁱ[ℝ] Euc3`): there is a nonempty open dense subset `U` of the positive-depth orthant
`posOrth` (witnessed at `exSolvable12`, Euclidean-open and Euclidean-dense in `posOrth`, and
Zariski-dense in `Fin 12 → ℝ`) on which Lemma `\label{lma:linear}`, Corollary
`\label{cor:algorithm-works}` (`algorithm_recovers_depths`), and Proposition `\label{prp:var-eqs}`
(`prp_var_eqs_canvas`) all hold simultaneously. -/
theorem generic_nonvanishing_solvable_params :
    let posOrth : Set (Fin 12 → ℝ) := {w : Fin 12 → ℝ | ∀ i : Fin 4, 0 < solvableDepths w i}
    ∃ G : MvPolynomial (Fin 12) ℝ,
      let U : Set (Fin 12 → ℝ) := posOrth ∩ {w : Fin 12 → ℝ | MvPolynomial.aeval w G ≠ 0}
      exSolvable12 ∈ U ∧ IsOpen U ∧
        (∀ O : Set (Fin 12 → ℝ), IsOpen O → (O ∩ posOrth).Nonempty → (O ∩ U).Nonempty) ∧
        @Dense (Fin 12 → ℝ) (affineZariskiTopology ℝ (Fin 12)) U ∧
        ∀ w ∈ U, ∀ T : Euc3 ≃ᵃⁱ[ℝ] Euc3,
          let P := T.symm ∘ solvableBase3D w
          let p := solvableCanvas w
          (∀ i : Fin 4, IsOnCanvas (p i)) ∧
          (∀ i : Fin 4, ⟪p i, p 3⟫ ≠ 0) ∧
          (∀ i : Fin 4, T (P i) = solvableDepths w i • p i) ∧
          (∀ i : Fin 4, 0 < (T (P i)) 2) ∧
          (∀ m : Fin 3, canvasD p m ≠ 0) ∧
          (∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
          (∀ i : Fin 4, evalLinearConst i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
          (∀ i : Fin 4, evalCoeff i 2 (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
          ((candidateDepthTuplesFinset P p).card ≤ 16 ∧
            ∃ zbar ∈ candidateDepthTuplesFinset P p,
              incidenceError (ptsA P) (ptsC P) (canvasB p) (canvasD p) zbar = 0 ∧
              (∀ w' ∈ candidateDepthTuplesFinset P p, w' ≠ zbar →
                0 < incidenceError (ptsA P) (ptsC P) (canvasB p) (canvasD p) w') ∧
              (∀ i : Fin 4, originalCanvasDepth p zbar i = solvableDepths w i)) ∧
          SatisfiesVarietyConstraints (ptsA P) (ptsC P) (canvasB p) (canvasD p) := by
  intro posOrth
  let px : Fin 4 → MvPolynomial (Fin 12) ℝ := fun i ↦
    MvPolynomial.X ⟨8 + i.val, by omega⟩ * MvPolynomial.X ⟨2 * i.val, by omega⟩
  let py : Fin 4 → MvPolynomial (Fin 12) ℝ := fun i ↦
    MvPolynomial.X ⟨8 + i.val, by omega⟩ * MvPolynomial.X ⟨2 * i.val + 1, by omega⟩
  let pz : Fin 4 → MvPolynomial (Fin 12) ℝ := fun i ↦ MvPolynomial.X ⟨8 + i.val, by omega⟩
  let ι : Fin 8 → Fin 12 := fun k ↦ ⟨k.val, by omega⟩
  let lift : MvPolynomial (Fin 8) ℝ →ₐ[ℝ] MvPolynomial (Fin 12) ℝ := MvPolynomial.rename ι
  let G := nonvanishBundle (ptsAPoly px py pz) (ptsCPoly px py pz)
    (fun m ↦ lift (bNumPoly8 m)) (fun m ↦ lift (dNumPoly8 m)) (lift commonDenPoly8)
  have hG_iff : ∀ w : Fin 12 → ℝ, MvPolynomial.aeval w G ≠ 0 ↔
      let P := solvableBase3D w
      let p := solvableCanvas w
      (∀ i : Fin 4, ⟪p i, p 3⟫ ≠ 0) ∧ (∀ m : Fin 3, canvasD p m ≠ 0) ∧
        (∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
        (∀ i : Fin 4, evalLinearConst i (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) ∧
        (∀ i : Fin 4, evalCoeff i 2 (ptsA P) (ptsC P) (canvasB p) (canvasD p) ≠ 0) := by
    intro w
    let w8 : Fin 8 → ℝ := fun k ↦ w (ι k)
    have hcomp : ∀ q : MvPolynomial (Fin 8) ℝ,
        MvPolynomial.aeval w (lift q) = MvPolynomial.aeval w8 q := fun q ↦ by
      dsimp only [lift, w8]; rw [MvPolynomial.aeval_rename]; rfl
    rw [aeval_nonvanishBundle_ne_zero]
    have hae := aeval_ptsAC px py pz w
    have hP_eq : (fun i ↦ WithLp.toLp 2 ![MvPolynomial.aeval w (px i),
        MvPolynomial.aeval w (py i), MvPolynomial.aeval w (pz i)]) = solvableBase3D w :=
      funext fun i ↦ by
        ext k
        fin_cases k <;>
          simp [px, py, pz, solvableBase3D, solvableDepths, solvableCanvas, canvasFromEight]
    rw [hP_eq] at hae
    have ha_eq : (fun m ↦ MvPolynomial.aeval w (ptsAPoly px py pz m)) = ptsA (solvableBase3D w) :=
      funext hae.1
    have hc_eq : (fun m ↦ MvPolynomial.aeval w (ptsCPoly px py pz m)) = ptsC (solvableBase3D w) :=
      funext hae.2
    have hsolv_eq : solvableCanvas w = canvasFromEight w8 := rfl
    simp only [hcomp, ha_eq, hc_eq]
    rw [canvasFromEight_dot3_ne_zero_iff w8]
    exact and_congr_right fun hD ↦ by
      rcases canvasFromEight_BD_eq ((canvasFromEight_dot3_ne_zero_iff w8).mpr hD) with ⟨hb, hdeq⟩
      simp only [hdeq, funext hb, hsolv_eq]
  have hex_pos : exSolvable12 ∈ posOrth := fun i ↦ by
    rw [congrFun exSolvable12_spec.2 i]
    exact exampleZOrig_pos i
  have hex_G : MvPolynomial.aeval exSolvable12 G ≠ 0 := by
    rw [hG_iff]
    obtain ⟨Tex, hTex, _⟩ := example_exists_rigid_transform
    have hbase : solvableBase3D exSolvable12 = Tex ∘ exampleP3D := funext fun i ↦ by
      rw [solvableBase3D, exSolvable12_spec.1, exSolvable12_spec.2, Function.comp_apply, ← hTex i]
    have ha_ex : ptsA (solvableBase3D exSolvable12) = ptsA exampleP3D := funext fun m ↦ by
      rw [hbase, ptsA_map_affineIsometryEquiv]
    have hc_ex : ptsC (solvableBase3D exSolvable12) = ptsC exampleP3D := funext fun m ↦ by
      rw [hbase, ptsC_map_affineIsometryEquiv]
    dsimp only
    rw [exSolvable12_spec.1, ha_ex, hc_ex]
    obtain ⟨hd, hsl, hco, _, _, _⟩ := example_satisfiesVarietyConstraints
    exact ⟨examplePCanvas_inner_three_ne_zero, hd, hsl, hco, remark_coplanar_nonvanishing.2.2.2.1⟩
  have hG_ne : G ≠ 0 := fun h0 ↦ hex_G (by rw [h0, map_zero])
  obtain ⟨hU0_open, _, hU0_inter, _, _⟩ := open_dense_aeval_ne_zero hG_ne
  have hpos_open : IsOpen posOrth := by
    have hset : posOrth = ⋂ i : Fin 4, {w : Fin 12 → ℝ | 0 < solvableDepths w i} := by
      ext w; simp [posOrth]
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_apply (⟨8 + i.val, by omega⟩ : Fin 12))
  refine ⟨G, ⟨hex_pos, hex_G⟩, hpos_open.inter hU0_open, fun O hO hOpos ↦ ?_, ?_,
      fun w ⟨hwPos, hwG⟩ T ↦ ?_⟩
  · rw [← Set.inter_assoc]
    exact hU0_inter (O ∩ posOrth) (hO.inter hpos_open) hOpos
  · have hne_int :
        (interior (posOrth ∩ {w : Fin 12 → ℝ | MvPolynomial.aeval w G ≠ 0})).Nonempty := by
      rw [(hpos_open.inter hU0_open).interior_eq]
      exact ⟨exSolvable12, hex_pos, hex_G⟩
    exact MvPolynomial.dense_affineZariski_of_nonempty_interior hne_int
  · have hP_A : ptsA (T.symm ∘ solvableBase3D w) = ptsA (solvableBase3D w) :=
      funext fun m ↦ ptsA_map_affineIsometryEquiv T.symm _ m
    have hP_C : ptsC (T.symm ∘ solvableBase3D w) = ptsC (solvableBase3D w) :=
      funext fun m ↦ ptsC_map_affineIsometryEquiv T.symm _ m
    obtain ⟨hno, hd, hsl, hco, hc2⟩ := (hG_iff w).mp hwG
    have hp_on : ∀ i : Fin 4, IsOnCanvas (solvableCanvas w i) := solvableCanvas_isOnCanvas w
    have hT_eq : ∀ i : Fin 4, T ((T.symm ∘ solvableBase3D w) i) =
        solvableDepths w i • solvableCanvas w i := fun i ↦ T.apply_symm_apply _
    have hT_front : ∀ i : Fin 4, 0 < (T ((T.symm ∘ solvableBase3D w) i)) 2 := fun i ↦ by
      rw [hT_eq i]
      change 0 < solvableDepths w i * solvableCanvas w i 2
      rw [(hp_on i : solvableCanvas w i 2 = 1), mul_one]
      exact hwPos i
    dsimp only
    rw [hP_A, hP_C]
    have hTmem : ∀ i : Fin 4, ∃ lam : ℝ,
        T ((T.symm ∘ solvableBase3D w) i) = lam • solvableCanvas w i :=
      fun i ↦ ⟨solvableDepths w i, hT_eq i⟩
    have halg := algorithm_recovers_depths (T.symm ∘ solvableBase3D w) (solvableCanvas w)
      hp_on hno T hTmem hT_front (fun i ↦ by rw [hP_A, hP_C]; exact hsl i)
    rw [hP_A, hP_C] at halg
    obtain ⟨hcard, zbar, hzbar_mem, hz_err, hz_uniq, _, _, hlam⟩ := halg
    have hrec : ∀ i : Fin 4, originalCanvasDepth (solvableCanvas w) zbar i = solvableDepths w i :=
      fun i ↦ (hlam i (solvableDepths w i) (hT_eq i)).symm
    have hvar := (prp_var_eqs_canvas (T.symm ∘ solvableBase3D w) (solvableCanvas w)
      hp_on hno).1 ⟨T, solvableDepths w, fun i ↦ (hwPos i).ne', hT_eq⟩
    rw [hP_A, hP_C] at hvar
    exact ⟨hp_on, hno, hT_eq, hT_front, hd, hsl, hco, hc2,
      ⟨hcard, zbar, hzbar_mem, hz_err, hz_uniq, hrec⟩, hvar⟩

/-! ### 4. Source erratum witness on Example `\label{ex:example}` (`line 615`) -/

/-- Counterexample witnessing the proof discrepancy in Lemma `\label{lma:linear}`
(`four_point_correspondence.tex:615`): on the genuine solvable front-of-camera perspective
configuration `(exampleP3D, examplePCanvas)`, cancelling the `z₃⁴` leading terms of `Q₃` and
`τ₁₂(Q₃)` (where `τ₁₂ = Equiv.swap 1 2`) yields zero slope and zero constant term (`0`), whereas
`linearSwap 3 = Equiv.swap 0 1` yields nonzero `evalLinearSlope 3` and uniquely recovers
`z₃² = 9`. -/
theorem errata_tau12_Q3_vanishes_on_example :
    let a := ptsA exampleP3D
    let c := ptsC exampleP3D
    let b := canvasB examplePCanvas
    let d := canvasD examplePCanvas
    let τ12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    (evalCoeff 3 2 (a ∘ τ12) (c ∘ τ12) (b ∘ τ12) (d ∘ τ12) * evalCoeff 3 1 a c b d -
        evalCoeff 3 2 a c b d * evalCoeff 3 1 (a ∘ τ12) (c ∘ τ12) (b ∘ τ12) (d ∘ τ12) = 0 ∧
      evalCoeff 3 2 (a ∘ τ12) (c ∘ τ12) (b ∘ τ12) (d ∘ τ12) * evalCoeff 3 0 a c b d -
        evalCoeff 3 2 a c b d * evalCoeff 3 0 (a ∘ τ12) (c ∘ τ12) (b ∘ τ12) (d ∘ τ12) = 0) ∧
    (evalLinearSlope 3 a c b d ≠ 0 ∧
      ∀ x : ℝ, evalLinearSlope 3 a c b d * x + evalLinearConst 3 a c b d = 0 ↔ x = 9) := by
  intro a c b d τ12
  refine ⟨⟨?_, ?_⟩, example_satisfiesVarietyConstraints.2.1 3, fun x ↦ ?_⟩
  · rw [evalCoeff_three_swap_one_two 2 a c b d, evalCoeff_three_swap_one_two 1 a c b d]; ring
  · rw [evalCoeff_three_swap_one_two 2 a c b d, evalCoeff_three_swap_one_two 0 a c b d]; ring
  · rw [exampleLinear_iff 3 x, show exampleZ 3 ^ 2 = 9 by rw [exampleZ_def]; norm_num]

end Papers.arxiv_2501_13058
