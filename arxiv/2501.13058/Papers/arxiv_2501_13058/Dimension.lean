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

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.KrullDimension
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.Constructible
public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import Papers.arxiv_2501_13058.Coefficients
public import Papers.arxiv_2501_13058.Elimination
public import Papers.arxiv_2501_13058.Example
public import Papers.arxiv_2501_13058.Geometry
public import Papers.arxiv_2501_13058.Variety

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Algebraic Sets `W`, `V`, Finite Fibers, and Zariski Dimension (`\S\ref{s:solving}`)

This module formalizes the algebraic-geometry, constructibility, fiber-finiteness, and dimension
remarks in Section 5 (`\S\ref{s:solving}`, lines 820--842) of David Lehavi and Brian Osserman,
*A polynomial formula for the perspective four points problem* (`arXiv:2501.13058v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Algebraic sets `W` and `V`**: `wSet K` (`W ⊂ ℝ⁶ × ℝ⁶ × ℝ⁴`), `vSet K` (`V ⊂ ℝ⁶ × ℝ⁶`), both
  Euclidean (`wSetRealHomeomorph : W ≃ₜ ℝ¹⁰`) and Zariski (`wSetZariskiHomeomorph`) homeomorphisms
  identifying `W` with `𝔸¹⁰`, Zariski irreducibility of `W` and `V`, and Chevalley constructibility
  of `vSet ℂ`.
* **Finite fibers**: above any coordinate tuple with `∀ i, evalLinearSlope i a c b d ≠ 0`, the
  fiber of `W → V` has cardinality at most `16` (`fiber_vSet_finite_of_linearSlope_ne_zero`); on
  Example 5.3, the fiber consists of the two points `±exampleZ` (`example_fiber_vSet`).
* **Exact Zariski Krull dimension**: `dim W = dim V = 10` (`topologicalKrullDim_wSet_eq`,
  `topologicalKrullDim_vSet_eq`, `topologicalKrullDim_zariskiClosure_vSet_eq`) over any field `K`
  of characteristic `0`, proved via a nonvanishing `10 × 10` Jacobian minor at Example 5.3.

## Main declarations

* `Papers.arxiv_2501_13058.coordVarEquivFin`, `Papers.arxiv_2501_13058.fullVarEquivFin`,
  `Papers.arxiv_2501_13058.natCard_coordVar`, `Papers.arxiv_2501_13058.natCard_fullVar`
* `Papers.arxiv_2501_13058.wSet`, `Papers.arxiv_2501_13058.projToCoord`,
  `Papers.arxiv_2501_13058.vSet`, `Papers.arxiv_2501_13058.wSetZariskiHomeomorph`,
  `Papers.arxiv_2501_13058.wSetRealHomeomorph`
* `Papers.arxiv_2501_13058.isIrreducible_affineZariski_wSet`,
  `Papers.arxiv_2501_13058.isIrreducible_affineZariski_vSet`,
  `Papers.arxiv_2501_13058.isConstructible_affineZariski_vSet_complex`
* `Papers.arxiv_2501_13058.fiber_vSet_finite_of_linearSlope_ne_zero`,
  `Papers.arxiv_2501_13058.example_fiber_vSet`
* `Papers.arxiv_2501_13058.topologicalKrullDim_wSet_eq`,
  `Papers.arxiv_2501_13058.topologicalKrullDim_vSet_eq`,
  `Papers.arxiv_2501_13058.topologicalKrullDim_zariskiClosure_vSet_eq`
-/

public section

namespace Papers.arxiv_2501_13058

open scoped Matrix
open MvPolynomial AlgebraicGeometry

/-! ### 0. Finite index equivalences for `CoordVar` and `FullVar` -/

/-- Explicit equivalence `CoordVar ≃ Fin 12`. -/
def coordVarEquivFin : CoordVar ≃ Fin 12 where
  toFun
    | .a i => ⟨i.val, by omega⟩
    | .c i => ⟨i.val + 3, by omega⟩
    | .b i => ⟨i.val + 6, by omega⟩
    | .d i => ⟨i.val + 9, by omega⟩
  invFun k :=
    if h0 : k.val < 3 then .a ⟨k.val, h0⟩
    else if h1 : k.val < 6 then .c ⟨k.val - 3, by omega⟩
    else if h2 : k.val < 9 then .b ⟨k.val - 6, by omega⟩
    else .d ⟨k.val - 9, by omega⟩
  left_inv v := by
    cases v with
    | a i => fin_cases i <;> rfl
    | c i => fin_cases i <;> rfl
    | b i => fin_cases i <;> rfl
    | d i => fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Explicit equivalence `FullVar ≃ Fin 16`. -/
def fullVarEquivFin : FullVar ≃ Fin 16 where
  toFun
    | .coord v => ⟨(coordVarEquivFin v).val, by omega⟩
    | .z i => ⟨i.val + 12, by omega⟩
  invFun k :=
    if h : k.val < 12 then .coord (coordVarEquivFin.symm ⟨k.val, h⟩)
    else .z ⟨k.val - 12, by omega⟩
  left_inv v := by
    cases v with
    | coord w =>
        have hlt : (coordVarEquivFin w).val < 12 := (coordVarEquivFin w).isLt
        simp [hlt]
    | z i => fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

private instance instFintypeCoordVar : Fintype CoordVar :=
  Fintype.ofEquiv (Fin 12) coordVarEquivFin.symm

private instance instFintypeFullVar : Fintype FullVar :=
  Fintype.ofEquiv (Fin 16) fullVarEquivFin.symm

/-- `CoordVar` has cardinality `12`. -/
theorem natCard_coordVar : Nat.card CoordVar = 12 := by
  rw [Nat.card_congr coordVarEquivFin, Nat.card_fin]

/-- `FullVar` has cardinality `16`. -/
theorem natCard_fullVar : Nat.card FullVar = 16 := by
  rw [Nat.card_congr fullVarEquivFin, Nat.card_fin]

/-! ### 1. Algebraic sets `W`, `V`, isomorphism `W ≃ 𝔸¹⁰`, irreducibility, and Chevalley -/

/-- The zero locus `W ⊂ (FullVar → K)` of the six incidence polynomials `incidenceIdeal K`. -/
noncomputable def wSet (K : Type*) [Field K] : Set (FullVar → K) :=
  MvPolynomial.zeroLocus K (incidenceIdeal K)

/-- Definitional unfolding of `wSet`. -/
theorem wSet_def (K : Type*) [Field K] :
    wSet K = MvPolynomial.zeroLocus K (incidenceIdeal K) := by rfl

/-- Membership characterization of `wSet K` in terms of the six incidence equations. -/
theorem mem_wSet_iff {K : Type*} [Field K] (x : FullVar → K) :
    x ∈ wSet K ↔
      (∀ i : Fin 3,
        x (.coord (.a i)) =
          x (.coord (.b (cyclicNext i))) * x (.z (cyclicNext i).castSucc) ^ 2 +
            x (.coord (.b (cyclicPrev i))) * x (.z (cyclicPrev i).castSucc) ^ 2 -
            2 * x (.coord (.d i)) *
              x (.z (cyclicNext i).castSucc) * x (.z (cyclicPrev i).castSucc)) ∧
      (∀ i : Fin 3,
        x (.coord (.c i)) =
          x (.z 3) ^ 2 + x (.coord (.b i)) * x (.z i.castSucc) ^ 2 -
            2 * x (.z i.castSucc) * x (.z 3)) := by
  rw [wSet_def, incidenceIdeal_def, MvPolynomial.mem_zeroLocus_iff]
  have hgen0 : MvPolynomial.aeval x (incidenceGen K 0) =
      x (.coord (.b 1)) * x (.z 1) ^ 2 + x (.coord (.b 2)) * x (.z 2) ^ 2 -
        2 * x (.coord (.d 0)) * x (.z 1) * x (.z 2) - x (.coord (.a 0)) := by
    simp [incidenceGen_def]
  have hgen1 : MvPolynomial.aeval x (incidenceGen K 1) =
      x (.coord (.b 2)) * x (.z 2) ^ 2 + x (.coord (.b 0)) * x (.z 0) ^ 2 -
        2 * x (.coord (.d 1)) * x (.z 2) * x (.z 0) - x (.coord (.a 1)) := by
    simp [incidenceGen_def]
  have hgen2 : MvPolynomial.aeval x (incidenceGen K 2) =
      x (.coord (.b 0)) * x (.z 0) ^ 2 + x (.coord (.b 1)) * x (.z 1) ^ 2 -
        2 * x (.coord (.d 2)) * x (.z 0) * x (.z 1) - x (.coord (.a 2)) := by
    simp [incidenceGen_def]
  have hgen3 : MvPolynomial.aeval x (incidenceGen K 3) =
      x (.z 3) ^ 2 + x (.coord (.b 0)) * x (.z 0) ^ 2 -
        2 * x (.z 0) * x (.z 3) - x (.coord (.c 0)) := by
    simp [incidenceGen_def]
  have hgen4 : MvPolynomial.aeval x (incidenceGen K 4) =
      x (.z 3) ^ 2 + x (.coord (.b 1)) * x (.z 1) ^ 2 -
        2 * x (.z 1) * x (.z 3) - x (.coord (.c 1)) := by
    simp [incidenceGen_def]
  have hgen5 : MvPolynomial.aeval x (incidenceGen K 5) =
      x (.z 3) ^ 2 + x (.coord (.b 2)) * x (.z 2) ^ 2 -
        2 * x (.z 2) * x (.z 3) - x (.coord (.c 2)) := by
    simp [incidenceGen_def]
  have hcs0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have hcs1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have hcs2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  constructor
  · intro hx
    have hgen : ∀ k : Fin 6, MvPolynomial.aeval x (incidenceGen K k) = 0 := fun k ↦
      hx (incidenceGen K k) (Ideal.subset_span ⟨k, rfl⟩)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have h0 := hgen 0; rw [hgen0] at h0
        simp only [cyclicNext_zero, cyclicPrev_zero]; rw [hcs1, hcs2]; linear_combination -h0
      · have h1 := hgen 1; rw [hgen1] at h1
        simp only [cyclicNext_one, cyclicPrev_one]; rw [hcs2, hcs0]; linear_combination -h1
      · have h2 := hgen 2; rw [hgen2] at h2
        simp only [cyclicNext_two, cyclicPrev_two]; rw [hcs0, hcs1]; linear_combination -h2
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · have h3 := hgen 3; rw [hgen3] at h3; rw [hcs0]; linear_combination -h3
      · have h4 := hgen 4; rw [hgen4] at h4; rw [hcs1]; linear_combination -h4
      · have h5 := hgen 5; rw [hgen5] at h5; rw [hcs2]; linear_combination -h5
  · rintro ⟨ha, hc⟩ p hp
    induction hp using Submodule.span_induction with
    | mem _ hx' =>
        rcases hx' with ⟨k, rfl⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hgen0]; have h0 := ha 0
          simp only [cyclicNext_zero, cyclicPrev_zero] at h0; rw [hcs1, hcs2] at h0
          linear_combination -h0
        · rw [hgen1]; have h1 := ha 1
          simp only [cyclicNext_one, cyclicPrev_one] at h1; rw [hcs2, hcs0] at h1
          linear_combination -h1
        · rw [hgen2]; have h2 := ha 2
          simp only [cyclicNext_two, cyclicPrev_two] at h2; rw [hcs0, hcs1] at h2
          linear_combination -h2
        · rw [hgen3]; have h3 := hc 0; rw [hcs0] at h3; linear_combination -h3
        · rw [hgen4]; have h4 := hc 1; rw [hcs1] at h4; linear_combination -h4
        · rw [hgen5]; have h5 := hc 2; rw [hcs2] at h5; linear_combination -h5
    | zero => exact map_zero _
    | add _ _ _ _ hx' hy' => rw [map_add, hx', hy', add_zero]
    | smul _ _ _ hx' => rw [smul_eq_mul, map_mul, hx', mul_zero]

/-- `fullVal a c b d z ∈ wSet ℝ` if and only if `SatisfiesIncidence a c b d z`. -/
theorem mem_wSet_fullVal_iff (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) :
    fullVal a c b d z ∈ wSet ℝ ↔ SatisfiesIncidence a c b d z := by
  simp only [mem_wSet_iff, fullVal_coord, coordVal_a, coordVal_c, coordVal_b, coordVal_d,
    fullVal_z, satisfiesIncidence_def]

/-- `wSet K` is closed in the classical affine Zariski topology on `FullVar → K`. -/
theorem isClosed_affineZariski_wSet (K : Type*) [Field K] :
    @IsClosed (FullVar → K) (affineZariskiTopology K FullVar) (wSet K) :=
  isClosed_affineZariski_zeroLocus (incidenceIdeal K)

/-- Forgetful coordinate projection `FullVar → K` to `CoordVar → K` (forgetting `z`). -/
def projToCoord {K : Type*} (x : FullVar → K) : CoordVar → K :=
  fun v ↦ x (.coord v)

/-- Definitional unfolding of `projToCoord`. -/
theorem projToCoord_def {K : Type*} (x : FullVar → K) (v : CoordVar) :
    projToCoord x v = x (.coord v) := by rfl

/-- The image `V = projToCoord '' wSet K ⊂ CoordVar → K` obtained by forgetting `z`. -/
noncomputable def vSet (K : Type*) [Field K] : Set (CoordVar → K) :=
  projToCoord '' wSet K

/-- Definitional unfolding of `vSet`. -/
theorem vSet_def (K : Type*) [Field K] : vSet K = projToCoord '' wSet K := by rfl

/-- Over `ℝ`, `coordVal a c b d ∈ vSet ℝ` iff there exists `z : Fin 4 → ℝ` satisfying
`SatisfiesIncidence a c b d z`. -/
theorem mem_vSet_coordVal_iff (a c b d : Fin 3 → ℝ) :
    coordVal a c b d ∈ vSet ℝ ↔ ∃ z : Fin 4 → ℝ, SatisfiesIncidence a c b d z := by
  rw [vSet_def]
  constructor
  · rintro ⟨x, hx, hproj⟩
    refine ⟨fun i ↦ x (.z i), ?_⟩
    rw [satisfiesIncidence_def]
    have hmem := (mem_wSet_iff x).mp hx
    have hcoord : ∀ w : CoordVar, x (.coord w) = coordVal a c b d w := fun w ↦ congrFun hproj w
    simpa [hcoord] using hmem
  · rintro ⟨z, hz⟩
    refine ⟨fullVal a c b d z, (mem_wSet_fullVal_iff a c b d z).mpr hz, funext fun v ↦ rfl⟩

/-- Parameter coordinate embedding `Fin 10 → FullVar` for `(b₀..b₂, d₀..d₂, z₀..z₃)`. -/
def paramVar (k : Fin 10) : FullVar :=
  if h0 : k.val < 3 then .coord (.b ⟨k.val, h0⟩)
  else if h1 : k.val < 6 then .coord (.d ⟨k.val - 3, by omega⟩)
  else .z ⟨k.val - 6, by omega⟩

/-- Extract the 10 parameter coordinates `(b, d, z)` from `x : FullVar → K`. -/
def wProjParam {K : Type*} (x : FullVar → K) : Fin 10 → K :=
  x ∘ paramVar

/-- Definitional unfolding of `wProjParam`. -/
theorem wProjParam_def {K : Type*} (x : FullVar → K) : wProjParam x = x ∘ paramVar := by rfl

private lemma wProjParam_b {K : Type*} (x : FullVar → K) (m : Fin 3) :
    wProjParam x ⟨m.val, by omega⟩ = x (.coord (.b m)) := by
  fin_cases m <;> rfl

private lemma wProjParam_d {K : Type*} (x : FullVar → K) (m : Fin 3) :
    wProjParam x ⟨m.val + 3, by omega⟩ = x (.coord (.d m)) := by
  fin_cases m <;> rfl

private lemma wProjParam_z {K : Type*} (x : FullVar → K) (i : Fin 4) :
    wProjParam x ⟨i.val + 6, by omega⟩ = x (.z i) := by
  fin_cases i <;> rfl

private lemma wProjParam_z_castSucc {K : Type*} (x : FullVar → K) (i : Fin 3) :
    wProjParam x ⟨i.val + 6, by omega⟩ = x (.z i.castSucc) := by
  fin_cases i <;> rfl

/-- Graph polynomial map `FullVar → MvPolynomial (Fin 10) K` realizing `wSet K` as the graph of
`(b, d, z) ↦ (a(b, d, z), c(b, d, z))`. -/
noncomputable def wGraphPoly (K : Type*) [Field K] : FullVar → MvPolynomial (Fin 10) K
  | .coord (.b i) => X ⟨i.val, by omega⟩
  | .coord (.d i) => X ⟨i.val + 3, by omega⟩
  | .z i => X ⟨i.val + 6, by omega⟩
  | .coord (.a i) =>
      let bJ : MvPolynomial (Fin 10) K := X ⟨(cyclicNext i).val, by omega⟩
      let bK : MvPolynomial (Fin 10) K := X ⟨(cyclicPrev i).val, by omega⟩
      let zJ : MvPolynomial (Fin 10) K := X ⟨(cyclicNext i).val + 6, by omega⟩
      let zK : MvPolynomial (Fin 10) K := X ⟨(cyclicPrev i).val + 6, by omega⟩
      let dI : MvPolynomial (Fin 10) K := X ⟨i.val + 3, by omega⟩
      bJ * zJ ^ 2 + bK * zK ^ 2 - 2 * dI * zJ * zK
  | .coord (.c i) =>
      let bI : MvPolynomial (Fin 10) K := X ⟨i.val, by omega⟩
      let zI : MvPolynomial (Fin 10) K := X ⟨i.val + 6, by omega⟩
      let z3 : MvPolynomial (Fin 10) K := X 9
      z3 ^ 2 + bI * zI ^ 2 - 2 * zI * z3

/-- Polynomial graph map `(Fin 10 → K) → (FullVar → K)` whose image is `wSet K`. -/
noncomputable def wGraphMap (K : Type*) [Field K] (u : Fin 10 → K) : FullVar → K :=
  fun v ↦ MvPolynomial.aeval u (wGraphPoly K v)

/-- `wProjParam` is a left inverse to `wGraphMap K`. -/
theorem wProjParam_wGraphMap {K : Type*} [Field K] (u : Fin 10 → K) :
    wProjParam (wGraphMap K u) = u := by
  ext k
  fin_cases k <;> simp [wProjParam_def, paramVar, wGraphMap, wGraphPoly]

/-- `wGraphMap K` lands in `wSet K` and is a right inverse to `wProjParam` on `wSet K`. -/
theorem wGraphMap_mem_wSet {K : Type*} [Field K] (u : Fin 10 → K) :
    wGraphMap K u ∈ wSet K := by
  rw [mem_wSet_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [wGraphMap, wGraphPoly, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
      map_ofNat, Fin.val_castSucc]
  · simp only [wGraphMap, wGraphPoly, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
      map_ofNat, Fin.val_castSucc]
    rw [show (9 : Fin 10) = ⟨(3 : Fin 4).val + 6, by omega⟩ from rfl]

/-- On `wSet K`, `wGraphMap K (wProjParam x) = x`. -/
theorem wGraphMap_wProjParam {K : Type*} [Field K] {x : FullVar → K} (hx : x ∈ wSet K) :
    wGraphMap K (wProjParam x) = x := by
  obtain ⟨ha, hc⟩ := (mem_wSet_iff x).mp hx
  ext v
  cases v with
  | z i =>
      rw [wGraphMap, wGraphPoly, MvPolynomial.aeval_X, wProjParam_z]
  | coord w =>
      cases w with
      | b i => rw [wGraphMap, wGraphPoly, MvPolynomial.aeval_X, wProjParam_b]
      | d i => rw [wGraphMap, wGraphPoly, MvPolynomial.aeval_X, wProjParam_d]
      | a i =>
          rw [ha i, wGraphMap, wGraphPoly]
          simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, map_ofNat,
            wProjParam_b, wProjParam_d, wProjParam_z_castSucc]
      | c i =>
          rw [hc i, wGraphMap, wGraphPoly]
          simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, map_ofNat,
            wProjParam_b, wProjParam_z_castSucc]
          rw [show (9 : Fin 10) = ⟨(3 : Fin 4).val + 6, by omega⟩ from rfl, wProjParam_z]

/-- Exact characterization `Set.range (wGraphMap K) = wSet K`. -/
theorem range_wGraphMap_eq_wSet (K : Type*) [Field K] :
    Set.range (wGraphMap K) = wSet K := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨wProjParam x, wGraphMap_wProjParam hx⟩⟩
  rintro ⟨u, rfl⟩
  exact wGraphMap_mem_wSet u

/-- Zariski-topology homeomorphism between `wSet K` and affine 10-space `Fin 10 → K`. -/
noncomputable def wSetZariskiHomeomorph (K : Type*) [Field K] :
    @Homeomorph {x : FullVar → K // x ∈ wSet K} (Fin 10 → K)
      (@instTopologicalSpaceSubtype (FullVar → K) (· ∈ wSet K) (affineZariskiTopology K FullVar))
      (affineZariskiTopology K (Fin 10)) :=
  let _ : TopologicalSpace (FullVar → K) := affineZariskiTopology K FullVar
  let _ : TopologicalSpace (Fin 10 → K) := affineZariskiTopology K (Fin 10)
  { toFun := fun x ↦ wProjParam x.1
    invFun := fun u ↦ ⟨wGraphMap K u, wGraphMap_mem_wSet u⟩
    left_inv := fun x ↦ Subtype.ext (wGraphMap_wProjParam x.2)
    right_inv := wProjParam_wGraphMap
    continuous_toFun :=
      (continuous_precomp_affineZariski (K := K) paramVar).comp continuous_subtype_val
    continuous_invFun :=
      Continuous.subtype_mk (continuous_polynomialMap_affineZariski (wGraphPoly K)) _ }

/-- Euclidean homeomorphism between `wSet ℝ` and `ℝ¹⁰` (`Fin 10 → ℝ`), realizing `W` as the graph
of a polynomial map `ℝ¹⁰ → ℝ⁶`. -/
noncomputable def wSetRealHomeomorph :
    {x : FullVar → ℝ // x ∈ wSet ℝ} ≃ₜ (Fin 10 → ℝ) where
  toFun x := wProjParam x.1
  invFun u := ⟨wGraphMap ℝ u, wGraphMap_mem_wSet u⟩
  left_inv x := Subtype.ext (wGraphMap_wProjParam x.2)
  right_inv u := wProjParam_wGraphMap u
  continuous_toFun :=
    (continuous_pi fun k ↦ continuous_apply (paramVar k)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _
    have hcont : Continuous (fun u : Fin 10 → ℝ ↦ MvPolynomial.aeval u (wGraphPoly ℝ v)) := by
      simpa only [MvPolynomial.coe_aeval_eq_eval] using
        continuous_aeval (k := ℝ) (σ := Fin 10) (K := ℝ) (wGraphPoly ℝ v)
    exact hcont

/-- Over any infinite field `K`, `wSet K` is Zariski irreducible. -/
theorem isIrreducible_affineZariski_wSet (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (FullVar → K) (affineZariskiTopology K FullVar) (wSet K) := by
  rw [← range_wGraphMap_eq_wSet, ← Set.image_univ]
  exact isIrreducible_affineZariski_image_poly (wGraphPoly K) isIrreducible_affineZariski_univ

/-- Over any infinite field `K`, `wSet K` has topological Zariski Krull dimension `10`. -/
theorem topologicalKrullDim_wSet_eq (K : Type*) [Field K] [Infinite K] :
    @topologicalKrullDim {x : FullVar → K // x ∈ wSet K}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K FullVar)) =
      (10 : WithBot ℕ∞) := by
  let _ : TopologicalSpace (FullVar → K) := affineZariskiTopology K FullVar
  let _ : TopologicalSpace (Fin 10 → K) := affineZariskiTopology K (Fin 10)
  rw [(wSetZariskiHomeomorph K).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_affineZariski_eq, Nat.card_fin]
  rfl

/-- Polynomial map `CoordVar → MvPolynomial (Fin 10) K` parametrizing `vSet K`. -/
noncomputable def coordFromParamPoly (K : Type*) [Field K] :
    CoordVar → MvPolynomial (Fin 10) K :=
  fun v ↦ wGraphPoly K (.coord v)

/-- Definitional unfolding of `coordFromParamPoly`. -/
theorem coordFromParamPoly_def (K : Type*) [Field K] (v : CoordVar) :
    coordFromParamPoly K v = wGraphPoly K (.coord v) := by rfl

/-- Exact range characterization of `coordFromParamPoly K` as `vSet K`. -/
theorem range_coordFromParamPoly_eq_vSet (K : Type*) [Field K] :
    Set.range (fun u : Fin 10 → K ↦ fun j : CoordVar ↦
      MvPolynomial.aeval u (coordFromParamPoly K j)) = vSet K := by
  rw [vSet_def, ← range_wGraphMap_eq_wSet]
  ext y
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  rfl

/-- Over any infinite field `K`, `vSet K` is Zariski irreducible. -/
theorem isIrreducible_affineZariski_vSet (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (CoordVar → K) (affineZariskiTopology K CoordVar) (vSet K) := by
  rw [← range_coordFromParamPoly_eq_vSet, ← Set.image_univ]
  exact isIrreducible_affineZariski_image_poly (coordFromParamPoly K)
    isIrreducible_affineZariski_univ

/-- Over `ℂ`, `vSet ℂ` is Zariski constructible by Chevalley's theorem. -/
theorem isConstructible_affineZariski_vSet_complex :
    @Topology.IsConstructible (CoordVar → ℂ) (affineZariskiTopology ℂ CoordVar) (vSet ℂ) := by
  rw [vSet_def]
  exact isConstructible_affineZariski_image_precomp (K := ℂ) FullVar.coord
    (isConstructible_affineZariski_of_isClosed (isClosed_affineZariski_wSet ℂ))

/-- Upper dimension bound: over any infinite field `K`, `topologicalKrullDim (vSet K) ≤ 10`. -/
theorem topologicalKrullDim_vSet_le (K : Type*) [Field K] [Infinite K] :
    @topologicalKrullDim {y : CoordVar → K // y ∈ vSet K}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K CoordVar)) ≤
      (10 : WithBot ℕ∞) := by
  rw [← range_coordFromParamPoly_eq_vSet]
  simpa using topologicalKrullDim_range_poly_le (coordFromParamPoly K)

/-- Upper dimension bound for the Zariski closure of `vSet K`. -/
theorem topologicalKrullDim_zariskiClosure_vSet_le (K : Type*) [Field K] [Infinite K] :
    @topologicalKrullDim {y : CoordVar → K // y ∈ MvPolynomial.zariskiClosure K (vSet K)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K CoordVar)) ≤
      (10 : WithBot ℕ∞) := by
  rw [← range_coordFromParamPoly_eq_vSet]
  simpa using topologicalKrullDim_zariskiClosure_range_poly_le (coordFromParamPoly K)

/-! ### 2. Finite fibers and exact Krull dimension `dim V = 10` (`lines 837--842`) -/

/-- Whenever `∀ i, evalLinearSlope i a c b d ≠ 0`, the fiber of `wSet K → vSet K` above
`coordVal a c b d` has cardinality at most `16` (in particular, is finite). -/
theorem fiber_vSet_finite_of_linearSlope_ne_zero {K : Type*} [Field K]
    {a c b d : Fin 3 → K} (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0) :
    let F : Set (FullVar → K) := {x ∈ wSet K | projToCoord x = coordVal a c b d}
    F.Finite ∧ Nat.card F ≤ 16 := by
  classical
  intro F
  let quad (i : Fin 4) : Polynomial K :=
    Polynomial.C (evalLinearSlope i a c b d) * Polynomial.X ^ 2 +
      Polynomial.C (evalLinearConst i a c b d)
  have hquad_ne (i : Fin 4) : quad i ≠ 0 := by
    intro h0
    have hc2 : (quad i).coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff : (quad i).coeff 2 = evalLinearSlope i a c b d := by simp [quad]
    exact hsl i (hcoeff.symm.trans hc2)
  have hquad_deg (i : Fin 4) : (quad i).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C]))
      (by simp [Polynomial.natDegree_C]))
  let rootFin (i : Fin 4) : Finset K := (quad i).roots.toFinset
  have hroot_card (i : Fin 4) : (rootFin i).card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hquad_deg i))
  let S : Finset (Fin 4 → K) := Fintype.piFinset rootFin
  have hS_card : S.card ≤ 16 := by
    rw [Fintype.card_piFinset]
    exact (Finset.prod_le_prod fun i _ ↦ hroot_card i).trans (by norm_num)
  let g : F → S := fun ⟨x, hxW, hxP⟩ ↦ ⟨fun i ↦ x (.z i), by
    rw [Fintype.mem_piFinset]
    intro i
    dsimp only [rootFin]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hquad_ne i), Polynomial.IsRoot.def]
    have hlin_mem : linearElim K i ∈ incidenceIdeal K := linearElim_mem_ideal K i
    have hx_eval : MvPolynomial.eval x (linearElim K i) = 0 :=
      (MvPolynomial.mem_zeroLocus_iff.mp hxW) (linearElim K i) hlin_mem
    have hx_eq : x = fullVal a c b d (fun j ↦ x (.z j)) := by
      ext v
      cases v with
      | coord w => exact congrFun hxP w
      | z j => rfl
    have hev : MvPolynomial.eval x (linearElim K i) =
        evalLinearSlope i a c b d * x (.z i) ^ 2 + evalLinearConst i a c b d := by
      rw [hx_eq, linearElim_def, map_add, map_mul, map_pow, MvPolynomial.eval_X, fullVal_z,
        coordToFullAlgHom_def, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
      have hcomp : fullVal a c b d (fun j ↦ x (.z j)) ∘ FullVar.coord = coordVal a c b d := by
        funext w; rfl
      rw [hcomp, eval_linearElimSlope, eval_linearElimConst]
    rw [hev] at hx_eval
    simpa [quad] using hx_eval⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨x₁, _, hxP₁⟩ ⟨x₂, _, hxP₂⟩ heq
    apply Subtype.ext
    ext v
    cases v with
    | coord w => exact (congrFun hxP₁ w).trans (congrFun hxP₂ w).symm
    | z i => exact congrFun (congrArg Subtype.val heq) i
  have hg_fin : Finite F := Finite.of_injective g hg_inj
  refine ⟨Set.finite_coe_iff.mp hg_fin, ?_⟩
  have hnat := Nat.card_le_card_of_injective g hg_inj
  have hS_nat : Nat.card S ≤ 16 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hS_card
  exact hnat.trans hS_nat

/-- Explicit fiber of `wSet ℝ → vSet ℝ` over Example 5.3: it consists of the two signed tuples
`±exampleZ`, and hence has cardinality `2`. -/
theorem example_fiber_vSet :
    let a := ptsA exampleP3D
    let c := ptsC exampleP3D
    let b := canvasB examplePCanvas
    let d := canvasD examplePCanvas
    {x : FullVar → ℝ | x ∈ wSet ℝ ∧ projToCoord x = coordVal a c b d} =
      {fullVal a c b d exampleZ, fullVal a c b d (-exampleZ)} := by
  intro a c b d
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxW, hproj⟩
    let z : Fin 4 → ℝ := fun i ↦ x (.z i)
    have hx_eq : x = fullVal a c b d z := by
      ext v
      cases v with
      | coord w => exact congrFun hproj w
      | z i => rfl
    rw [hx_eq] at hxW
    have hinc : SatisfiesIncidence a c b d z := (mem_wSet_fullVal_iff a c b d z).mp hxW
    have ⟨_, hsl, _, _, _, _⟩ := example_satisfiesVarietyConstraints
    have hsq : ∀ i : Fin 4, z i ^ 2 = exampleZ i ^ 2 :=
      sq_eq_of_satisfiesIncidence hsl hinc exampleZ_satisfiesIncidence
    have hsign : z 3 = exampleZ 3 ∨ z 3 = -exampleZ 3 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hsq 3)
    have hz_mul_three : ∀ i : Fin 3, z i.castSucc * z 3 = exampleZ i.castSucc * exampleZ 3 := by
      intro i
      have hi := hinc.2 i
      have hi' := exampleZ_satisfiesIncidence.2 i
      change c i = z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3 at hi
      change c i = exampleZ 3 ^ 2 + b i * exampleZ i.castSucc ^ 2 -
        2 * exampleZ i.castSucc * exampleZ 3 at hi'
      rw [hsq i.castSucc, hsq 3] at hi
      linarith
    rcases hsign with hz3 | hz3
    · left
      rw [hx_eq]
      congr 1
      refine funext (Fin.lastCases hz3 fun i ↦ ?_)
      have hmul := hz_mul_three i
      rw [hz3] at hmul
      exact mul_right_cancel₀ (exampleZ_pos 3).ne' hmul
    · right
      rw [hx_eq]
      congr 1
      refine funext (Fin.lastCases hz3 fun i ↦ ?_)
      have hmul := hz_mul_three i
      rw [hz3] at hmul
      rw [Pi.neg_apply]
      exact mul_right_cancel₀ (neg_ne_zero.mpr (exampleZ_pos 3).ne')
        (by linear_combination hmul)
  · rintro (rfl | rfl)
    · exact ⟨(mem_wSet_fullVal_iff _ _ _ _ _).mpr exampleZ_satisfiesIncidence, rfl⟩
    · exact ⟨(mem_wSet_fullVal_iff _ _ _ _ _).mpr
        (satisfiesIncidence_neg exampleZ_satisfiesIncidence), rfl⟩

/-- Concrete parameter vector `(exB, exD, exampleZ)` cast into any field `K`. -/
def exParam (K : Type*) [Field K] : Fin 10 → K :=
  ![6, 99 / 25, 45 / 8, 9 / 2, 21 / 4, 24 / 5, 1, 5 / 3, 4 / 3, 3]

private def exJacobiRows : Fin 10 ↪ CoordVar where
  toFun k := match k.val with
    | 0 => .b 0 | 1 => .b 1 | 2 => .b 2
    | 3 => .d 0 | 4 => .d 1 | 5 => .d 2
    | 6 => .a 0 | 7 => .a 1 | 8 => .a 2 | _ => .c 0
  inj' i j h := by fin_cases i <;> fin_cases j <;> simp_all

private def splitTen : Fin 6 ⊕ Fin 4 ≃ Fin 10 where
  toFun
    | Sum.inl i => i.castAdd 4
    | Sum.inr j => ⟨j.val + 6, by omega⟩
  invFun k :=
    if h : k.val < 6 then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - 6, by omega⟩
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma exRow_inl (K : Type*) [Field K] (i : Fin 6) :
    coordFromParamPoly K (exJacobiRows (splitTen (Sum.inl i))) = X (splitTen (Sum.inl i)) := by
  fin_cases i <;> rfl

private lemma exRow_inr_poly (K : Type*) [Field K] (i : Fin 4) :
    coordFromParamPoly K (exJacobiRows (splitTen (Sum.inr i))) =
      match i with
      | 0 => X 1 * X 7 ^ 2 + X 2 * X 8 ^ 2 - C 2 * X 3 * X 7 * X 8
      | 1 => X 2 * X 8 ^ 2 + X 0 * X 6 ^ 2 - C 2 * X 4 * X 8 * X 6
      | 2 => X 0 * X 6 ^ 2 + X 1 * X 7 ^ 2 - C 2 * X 5 * X 6 * X 7
      | 3 => X 9 ^ 2 + X 0 * X 6 ^ 2 - C 2 * X 6 * X 9 := by
  fin_cases i <;> rfl

private lemma splitTen_inr_eq (j : Fin 4) :
    splitTen (Sum.inr j) =
      match j with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 9 := by
  fin_cases j <;> rfl

private lemma det_jacobi_exParam_ne_zero (K : Type*) [Field K] [CharZero K] :
    ((TauCeti.jacobiMatrixAt (coordFromParamPoly K) (exParam K)).submatrix
      exJacobiRows (Function.Embedding.refl (Fin 10))).det ≠ 0 := by
  let J := (TauCeti.jacobiMatrixAt (coordFromParamPoly K) (exParam K)).submatrix
    exJacobiRows (Function.Embedding.refl (Fin 10))
  have hJ_block : J.submatrix splitTen splitTen =
      Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) K) 0
        ((J.submatrix splitTen splitTen).toBlocks₂₁)
        ((J.submatrix splitTen splitTen).toBlocks₂₂) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, J, TauCeti.jacobiMatrixAt_apply,
        Function.Embedding.refl_apply, exRow_inl]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : splitTen (Sum.inl i) ≠ splitTen (Sum.inl j) :=
          splitTen.injective.ne (Sum.inl_injective.ne hij)
        simp [hij, MvPolynomial.pderiv_X_of_ne hne]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.submatrix_apply, J,
        TauCeti.jacobiMatrixAt_apply, Function.Embedding.refl_apply, exRow_inl]
      have hne : splitTen (Sum.inl i) ≠ splitTen (Sum.inr j) :=
        splitTen.injective.ne Sum.inl_ne_inr
      simp [MvPolynomial.pderiv_X_of_ne hne]
    · rfl
    · rfl
  have hJ4_det : ((J.submatrix splitTen splitTen).toBlocks₂₂).det = (-432 / 5 : K) := by
    let M4 : Matrix (Fin 4) (Fin 4) K := (J.submatrix splitTen splitTen).toBlocks₂₂
    let C4 : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of ![![0, 6 / 5, 0, 0], ![-2, 0, 9 / 2, 0], ![-4, 18 / 5, 0, 0], ![6, 0, 0, 4]]
    have hM4 : M4 = C4 := by
      ext i j
      simp only [M4, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, J,
        TauCeti.jacobiMatrixAt_apply, Function.Embedding.refl_apply]
      rw [exRow_inr_poly, splitTen_inr_eq]
      fin_cases i <;> fin_cases j <;> simp [C4, exParam] <;> norm_num
    change M4.det = (-432 / 5 : K)
    rw [hM4, show C4 = Matrix.of ![![0, 6 / 5, 0, 0], ![-2, 0, 9 / 2, 0],
      ![-4, 18 / 5, 0, 0], ![6, 0, 0, 4]] from rfl, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    norm_num
  rw [← Matrix.det_submatrix_equiv_self splitTen J, hJ_block, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, hJ4_det]
  norm_num

/-- Over any field `K` of characteristic `0` (such as `ℝ` or `ℂ`), `vSet K` has exact
topological Zariski Krull dimension `10`. -/
theorem topologicalKrullDim_vSet_eq (K : Type*) [Field K] [CharZero K] :
    @topologicalKrullDim {y : CoordVar → K // y ∈ vSet K}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K CoordVar)) =
      (10 : WithBot ℕ∞) := by
  refine le_antisymm (topologicalKrullDim_vSet_le K) ?_
  rw [← range_coordFromParamPoly_eq_vSet, ← Set.image_univ]
  exact le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero (coordFromParamPoly K)
    (@isOpen_univ _ (affineZariskiTopology K (Fin 10))) (Set.mem_univ (exParam K)) exJacobiRows
    (Function.Embedding.refl (Fin 10)) (det_jacobi_exParam_ne_zero K)

/-- Over any field `K` of characteristic `0`, the Zariski closure of `vSet K` has exact
topological Krull dimension `10` (codimension `2` in `CoordVar → K`). -/
theorem topologicalKrullDim_zariskiClosure_vSet_eq (K : Type*) [Field K] [CharZero K] :
    @topologicalKrullDim {y : CoordVar → K // y ∈ MvPolynomial.zariskiClosure K (vSet K)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K CoordVar)) =
      (10 : WithBot ℕ∞) := by
  refine le_antisymm (topologicalKrullDim_zariskiClosure_vSet_le K) ?_
  rw [← range_coordFromParamPoly_eq_vSet, ← Set.image_univ]
  exact le_topologicalKrullDim_zariskiClosure_image_poly_of_det_submatrix_ne_zero
    (coordFromParamPoly K) (@isOpen_univ _ (affineZariskiTopology K (Fin 10)))
    (Set.mem_univ (exParam K)) exJacobiRows (Function.Embedding.refl (Fin 10))
    (det_jacobi_exParam_ne_zero K)

end Papers.arxiv_2501_13058
