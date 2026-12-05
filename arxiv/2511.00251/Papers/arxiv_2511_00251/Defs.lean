module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Pascal Schröter, "Learning
   and Leveraging Anisotropy Parameters in ANOVA Approximation", arXiv:2511.00251,
   https://arxiv.org/abs/2511.00251, DOI: https://doi.org/10.1007/s00041-026-10256-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Definitions for Anisotropic ANOVA Approximation (`arXiv:2511.00251`)

This module defines the shared mathematical objects used across the formalization of Felix
Bartel and Pascal Schröter, *Learning and Leveraging Anisotropy Parameters in ANOVA
Approximation* (`arXiv:2511.00251`):

* The `d`-dimensional torus `Torus d = UnitAddTorus (Fin d)` equipped with its normalized Haar
  probability measure and Hilbert space `L2Torus d`.
* Coordinate supports `freqSupport`, `bandwidthSupport`, axis-parallel frequency boxes
  `boxFreqSet`, ANOVA frequency boxes `anovaBoxFreqSet`, unions `anovaFreqUnion`, and
  dimension-masked frequency sets `maskedFreqSet`.
* Orthogonal Fourier projections `fourierProj`, integral coordinate projections `integralProj`,
  recursive ANOVA terms `anovaTerm`, and least-squares trigonometric ANOVA estimators
  `lsqrAnovaApprox`.
* Leave-one-out cross-validation `cvScore` and fast cross-validation `fcvScore`.
* Anisotropic Sobolev spaces `InAnisotropicSobolevFourier` and weak partial derivative spaces
  `InAnisotropicSobolevWeak`.
* Weighted log-log linear least-squares smoothness estimators `weightedLogLogFit`, Algorithm
  `algoLearnSmoothness`, and the anisotropic bandwidth optimization problem (`optBandwidthA`,
  `optBandwidthB`, `optBandwidthLambdaEq`, `optBandwidthValue`).

## Main declarations

* `Papers.arxiv_2511_00251.Torus`, `Papers.arxiv_2511_00251.L2Torus`
* `Papers.arxiv_2511_00251.freqSupport`, `Papers.arxiv_2511_00251.boxFreqSet`,
  `Papers.arxiv_2511_00251.anovaBoxFreqSet`, `Papers.arxiv_2511_00251.anovaFreqUnion`,
  `Papers.arxiv_2511_00251.maskedFreqSet`
* `Papers.arxiv_2511_00251.fourierProj`, `Papers.arxiv_2511_00251.integralProj`,
  `Papers.arxiv_2511_00251.anovaTerm`, `Papers.arxiv_2511_00251.anovaTermL2`
* `Papers.arxiv_2511_00251.fourierDesignMatrix`, `Papers.arxiv_2511_00251.lsqrAnovaCoeffs`,
  `Papers.arxiv_2511_00251.lsqrAnovaApprox`, `Papers.arxiv_2511_00251.cvScore`,
  `Papers.arxiv_2511_00251.fcvScore`
* `Papers.arxiv_2511_00251.anisotropicWeight`,
  `Papers.arxiv_2511_00251.anisotropicSobolevNormSq`,
  `Papers.arxiv_2511_00251.InAnisotropicSobolevFourier`,
  `Papers.arxiv_2511_00251.HasWeakAxisDeriv`,
  `Papers.arxiv_2511_00251.InAnisotropicSobolevWeak`
* `Papers.arxiv_2511_00251.weightedLogLogFit`,
  `Papers.arxiv_2511_00251.algoLearnSmoothness`,
  `Papers.arxiv_2511_00251.optBandwidthValue`

## Source correspondence

* `main.tex`, Section 2:
  - Equation `\eqref{eq:anovafreqs1}`: `anovaBoxFreqSet`.
  - Equation `\eqref{eq:anovafreqs2}`: `anovaFreqUnion`.
  - Equation `\eqref{eq:lsqr}`: `fourierDesignMatrix`, `lsqrAnovaCoeffs`, `lsqrAnovaApprox`.
  - Equation `\eqref{eq:anisotropicnorm}`: `anisotropicWeight`, `anisotropicSobolevNormSq`,
    `InAnisotropicSobolevFourier`, `HasWeakAxisDeriv`, `InAnisotropicSobolevWeak`.
  - Definition (Section 2.3, lines 1553–1560): `cvScore`.
  - Equation `\eqref{eq:fcv}`: `fcvScore`.
* `main.tex`, Section 3:
  - Equation `\eqref{eq:Ip}`: `maskedFreqSet`.
  - Theorem `\label{learrates}`: `harmonicWeight`, `weightedLogLogFit`.
  - Algorithm `\label{algo:la}`: `algoLearnSmoothness`.
* `main.tex`, Section 4:
  - Equation `\eqref{eq:opti}` and Lemma `\label{optimalbandwidth}`: `optBandwidthA`,
    `optBandwidthB`, `optBandwidthLambdaEq`, `optBandwidthValue`, `optBandwidthObjective`,
    `optBandwidthConstraint`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Submodule
open scoped Matrix

namespace Papers.arxiv_2511_00251

/-! ### 1. Torus and `L²(𝕋ᵈ)` -/

/-- The `d`-dimensional torus `𝕋ᵈ = (ℝ / ℤ)ᵈ`. -/
abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

/-- Local normalized Haar measure on `UnitAddCircle`, matching `AddCircleMulti`. -/
local instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The Hilbert space `L²(𝕋ᵈ)` with respect to the normalized Haar product measure. -/
abbrev L2Torus (d : ℕ) := Lp ℂ 2 (volume : Measure (Torus d))

/-- Local normalized Haar product probability measure on `Torus d`. -/
local instance instIsProbabilityMeasureTorus (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (Torus d)) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  exact Measure.pi.instIsProbabilityMeasure _

/-! ### 2. Frequency Supports and Frequency Boxes -/

/-- Coordinate support `supp k = {j ∈ [d] : k j ≠ 0}` of a multi-index `k : Fin d → ℤ`. -/
def freqSupport {d : ℕ} (k : Fin d → ℤ) : Finset (Fin d) :=
  univ.filter fun j => k j ≠ 0

/-- Definitional unfolding of `freqSupport`. -/
lemma freqSupport_def {d : ℕ} (k : Fin d → ℤ) :
    freqSupport k = univ.filter fun j => k j ≠ 0 := by
  rw [freqSupport]

/-- Membership characterization for `freqSupport`. -/
@[simp]
lemma mem_freqSupport_iff {d : ℕ} {k : Fin d → ℤ} {j : Fin d} :
    j ∈ freqSupport k ↔ k j ≠ 0 := by
  simp [freqSupport_def]

/-- Coordinate support `{j ∈ [d] : m j ≠ 0}` of a bandwidth vector `m : Fin d → ℕ`. -/
def bandwidthSupport {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d) :=
  univ.filter fun j => m j ≠ 0

/-- Definitional unfolding of `bandwidthSupport`. -/
lemma bandwidthSupport_def {d : ℕ} (m : Fin d → ℕ) :
    bandwidthSupport m = univ.filter fun j => m j ≠ 0 := by
  rw [bandwidthSupport]

/-- Membership characterization for `bandwidthSupport`. -/
@[simp]
lemma mem_bandwidthSupport_iff {d : ℕ} {m : Fin d → ℕ} {j : Fin d} :
    j ∈ bandwidthSupport m ↔ m j ≠ 0 := by
  simp [bandwidthSupport_def]

/-- One-dimensional symmetric frequency interval `[-m/2, m/2) ∩ ℤ`. -/
def axisBoxInterval (m : ℕ) : Finset ℤ :=
  Ico (-((m / 2 : ℕ) : ℤ)) ((m / 2 : ℕ) : ℤ)

/-- Definitional unfolding of `axisBoxInterval`. -/
lemma axisBoxInterval_def (m : ℕ) :
    axisBoxInterval m = Ico (-((m / 2 : ℕ) : ℤ)) ((m / 2 : ℕ) : ℤ) := by
  rw [axisBoxInterval]

/-- Membership characterization for `axisBoxInterval`. -/
@[simp]
lemma mem_axisBoxInterval_iff {m : ℕ} {k : ℤ} :
    k ∈ axisBoxInterval m ↔ -((m / 2 : ℕ) : ℤ) ≤ k ∧ k < ((m / 2 : ℕ) : ℤ) := by
  simp [axisBoxInterval_def]

/-- Full frequency box `ℐ_m = ∏_{j=1}^d [-m_j/2, m_j/2) ∩ ℤ` (Lemma `boxprojection`). -/
def boxFreqSet {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => axisBoxInterval (m j)

/-- Definitional unfolding of `boxFreqSet`. -/
lemma boxFreqSet_def {d : ℕ} (m : Fin d → ℕ) :
    boxFreqSet m = Fintype.piFinset fun j => axisBoxInterval (m j) := by
  rw [boxFreqSet]

/-- Membership characterization for `boxFreqSet`. -/
@[simp]
lemma mem_boxFreqSet_iff {d : ℕ} {m : Fin d → ℕ} {k : Fin d → ℤ} :
    k ∈ boxFreqSet m ↔
      ∀ j : Fin d, -((m j / 2 : ℕ) : ℤ) ≤ k j ∧ k j < ((m j / 2 : ℕ) : ℤ) := by
  simp [boxFreqSet_def]

/-- One-dimensional ANOVA frequency slice: `{0}` if `m = 0`, else `([-m/2, m/2) ∩ ℤ) \ {0}`. -/
def anovaAxisInterval (m : ℕ) : Finset ℤ :=
  if m = 0 then {0} else (axisBoxInterval m).erase 0

/-- Definitional unfolding of `anovaAxisInterval`. -/
lemma anovaAxisInterval_def (m : ℕ) :
    anovaAxisInterval m = if m = 0 then {0} else (axisBoxInterval m).erase 0 := by
  rw [anovaAxisInterval]

/-- Membership characterization for `anovaAxisInterval`. -/
@[simp]
lemma mem_anovaAxisInterval_iff {m : ℕ} {k : ℤ} :
    k ∈ anovaAxisInterval m ↔
      (m = 0 ∧ k = 0) ∨
        (m ≠ 0 ∧ k ≠ 0 ∧ -((m / 2 : ℕ) : ℤ) ≤ k ∧ k < ((m / 2 : ℕ) : ℤ)) := by
  rw [anovaAxisInterval_def]
  split_ifs with hm
  · simp [hm]
  · simp [hm]

/-- ANOVA frequency box `Ĩ_m` from Equation `\eqref{eq:anovafreqs1}`. -/
def anovaBoxFreqSet {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j => anovaAxisInterval (m j)

/-- Definitional unfolding of `anovaBoxFreqSet`. -/
lemma anovaBoxFreqSet_def {d : ℕ} (m : Fin d → ℕ) :
    anovaBoxFreqSet m = Fintype.piFinset fun j => anovaAxisInterval (m j) := by
  rw [anovaBoxFreqSet]

/-- Membership characterization for `anovaBoxFreqSet`. -/
@[simp]
lemma mem_anovaBoxFreqSet_iff {d : ℕ} {m : Fin d → ℕ} {k : Fin d → ℤ} :
    k ∈ anovaBoxFreqSet m ↔ ∀ j : Fin d, k j ∈ anovaAxisInterval (m j) := by
  simp [anovaBoxFreqSet_def]

/-- Union of ANOVA frequency boxes `ℐ = ⋃_{𝔲 ∈ U} Ĩ_{m_𝔲}` from `\eqref{eq:anovafreqs2}`. -/
def anovaFreqUnion {d : ℕ} (U : Finset (Finset (Fin d)))
    (m : Finset (Fin d) → Fin d → ℕ) : Finset (Fin d → ℤ) :=
  U.biUnion fun u => anovaBoxFreqSet (m u)

/-- Definitional unfolding of `anovaFreqUnion`. -/
lemma anovaFreqUnion_def {d : ℕ} (U : Finset (Finset (Fin d)))
    (m : Finset (Fin d) → Fin d → ℕ) :
    anovaFreqUnion U m = U.biUnion fun u => anovaBoxFreqSet (m u) := by
  rw [anovaFreqUnion]

/-- Membership characterization for `anovaFreqUnion`. -/
@[simp]
lemma mem_anovaFreqUnion_iff {d : ℕ} {U : Finset (Finset (Fin d))}
    {m : Finset (Fin d) → Fin d → ℕ} {k : Fin d → ℤ} :
    k ∈ anovaFreqUnion U m ↔ ∃ u ∈ U, k ∈ anovaBoxFreqSet (m u) := by
  simp [anovaFreqUnion_def]

/-- Masked frequency index set `ℐ'(𝔳, j, m')` from Equation `\eqref{eq:Ip}`. -/
def maskedFreqSet {d : ℕ} (U : Finset (Finset (Fin d)))
    (m : Finset (Fin d) → Fin d → ℕ) (v : Finset (Fin d)) (j : Fin d) (m' : ℕ) :
    Finset (Fin d → ℤ) :=
  anovaFreqUnion U (fun u => if u = v then Function.update (m v) j m' else m u)

/-- Definitional unfolding of `maskedFreqSet`. -/
lemma maskedFreqSet_def {d : ℕ} (U : Finset (Finset (Fin d)))
    (m : Finset (Fin d) → Fin d → ℕ) (v : Finset (Fin d)) (j : Fin d) (m' : ℕ) :
    maskedFreqSet U m v j m' =
      anovaFreqUnion U (fun u => if u = v then Function.update (m v) j m' else m u) := by
  rw [maskedFreqSet]

/-! ### 3. Fourier Projections, Integral Projections, and ANOVA Decomposition -/

/-- Closed span in `L²(𝕋ᵈ)` of the Fourier modes indexed by `I : Set (Fin d → ℤ)`. -/
def fourierSubspace {d : ℕ} (I : Set (Fin d → ℤ)) : Submodule ℂ (L2Torus d) :=
  (Submodule.span ℂ
    ((fun k : Fin d → ℤ => UnitAddTorus.mFourierLp (d := Fin d) 2 k) '' I)).topologicalClosure

/-- Definitional unfolding of `fourierSubspace`. -/
lemma fourierSubspace_def {d : ℕ} (I : Set (Fin d → ℤ)) :
    fourierSubspace I =
      (Submodule.span ℂ
        ((fun k : Fin d → ℤ =>
          UnitAddTorus.mFourierLp (d := Fin d) 2 k) '' I)).topologicalClosure := by
  rw [fourierSubspace]

/-- `fourierSubspace I` is a closed subspace of `L2Torus d`. -/
lemma isClosed_fourierSubspace {d : ℕ} (I : Set (Fin d → ℤ)) :
    IsClosed (fourierSubspace I : Set (L2Torus d)) := by
  rw [fourierSubspace_def]
  exact Submodule.isClosed_topologicalClosure _

/-- `fourierSubspace I` admits an orthogonal projection in `L2Torus d`. -/
instance instHasOrthogonalProjectionFourierSubspace {d : ℕ} (I : Set (Fin d → ℤ)) :
    (fourierSubspace I).HasOrthogonalProjection := by
  have : CompleteSpace (fourierSubspace I) := (isClosed_fourierSubspace I).completeSpace_coe
  infer_instance

/-- Orthogonal projection `P_I : L²(𝕋ᵈ) →L[ℂ] L²(𝕋ᵈ)` onto the Fourier modes in `I`. -/
def fourierProj {d : ℕ} (I : Set (Fin d → ℤ)) : L2Torus d →L[ℂ] L2Torus d :=
  (fourierSubspace I).starProjection

/-- Definitional unfolding of `fourierProj`. -/
lemma fourierProj_def {d : ℕ} (I : Set (Fin d → ℤ)) :
    fourierProj I = (fourierSubspace I).starProjection := by
  rw [fourierProj]

/-- Trigonometric polynomial `∑_{k ∈ I} c_k exp(2πi ⟨k, x⟩)` on `Torus d`. -/
def trigPolyOfCoeffs {d : ℕ} (I : Finset (Fin d → ℤ)) (c : I → ℂ) (x : Torus d) : ℂ :=
  ∑ k : I, c k * UnitAddTorus.mFourier k.1 x

/-- Definitional unfolding of `trigPolyOfCoeffs`. -/
lemma trigPolyOfCoeffs_def {d : ℕ} (I : Finset (Fin d → ℤ)) (c : I → ℂ) (x : Torus d) :
    trigPolyOfCoeffs I c x = ∑ k : I, c k * UnitAddTorus.mFourier k.1 x := by
  rw [trigPolyOfCoeffs]

/-- `L²(𝕋ᵈ)` element corresponding to `trigPolyOfCoeffs I c`. -/
def trigPolyOfCoeffsL2 {d : ℕ} (I : Finset (Fin d → ℤ)) (c : I → ℂ) : L2Torus d :=
  ∑ k : I, c k • UnitAddTorus.mFourierLp (d := Fin d) 2 k.1

/-- Definitional unfolding of `trigPolyOfCoeffsL2`. -/
lemma trigPolyOfCoeffsL2_def {d : ℕ} (I : Finset (Fin d → ℤ)) (c : I → ℂ) :
    trigPolyOfCoeffsL2 I c = ∑ k : I, c k • UnitAddTorus.mFourierLp (d := Fin d) 2 k.1 := by
  rw [trigPolyOfCoeffsL2]

/-- Coordinate splice `(x_𝔲, y_{𝔲ᶜ})` on `Torus d`. -/
def mergeTorusCoords {d : ℕ} (u : Finset (Fin d)) (x y : Torus d) : Torus d :=
  fun j => if j ∈ u then x j else y j

/-- Definitional unfolding of `mergeTorusCoords`. -/
lemma mergeTorusCoords_def {d : ℕ} (u : Finset (Fin d)) (x y : Torus d) :
    mergeTorusCoords u x y = fun j => if j ∈ u then x j else y j := by
  unfold mergeTorusCoords; rfl

/-- Evaluation of `mergeTorusCoords` at a coordinate `j`. -/
@[simp]
lemma mergeTorusCoords_apply {d : ℕ} (u : Finset (Fin d)) (x y : Torus d) (j : Fin d) :
    mergeTorusCoords u x y j = if j ∈ u then x j else y j :=
  congrFun (mergeTorusCoords_def u x y) j

/-- Integral projection `P_𝔲 f(x) = ∫_{𝕋^{𝔲ᶜ}} f(x_𝔲, y_{𝔲ᶜ}) dy_{𝔲ᶜ}` (Section 2.1). -/
def integralProj {d : ℕ} (u : Finset (Fin d)) (f : Torus d → ℂ) (x : Torus d) : ℂ :=
  ∫ y : Torus d, f (mergeTorusCoords u x y)

/-- Definitional unfolding of `integralProj`. -/
lemma integralProj_def {d : ℕ} (u : Finset (Fin d)) (f : Torus d → ℂ) (x : Torus d) :
    integralProj u f x = ∫ y : Torus d, f (mergeTorusCoords u x y) := by
  rw [integralProj]

/-- Recursive ANOVA component `f_𝔲 = P_𝔲 f - ∑_{𝔳 ⊂neq 𝔲} f_𝔳` (Section 2.1). -/
def anovaTerm {d : ℕ} (u : Finset (Fin d)) (f : Torus d → ℂ) (x : Torus d) : ℂ :=
  integralProj u f x -
    ∑ v ∈ u.powerset.attach,
      if v.1.card < u.card then
        anovaTerm v.1 f x
      else
        0
termination_by u.card
decreasing_by assumption

/-- Unfolding equation for `anovaTerm` in terms of proper subsets `v ⊂neq u`. -/
theorem anovaTerm_eq_sub_ssubset {d : ℕ} (u : Finset (Fin d)) (f : Torus d → ℂ) (x : Torus d) :
    anovaTerm u f x = integralProj u f x - ∑ v ∈ u.powerset.erase u, anovaTerm v f x := by
  rw [anovaTerm]
  congr 1
  rw [Finset.sum_attach u.powerset (fun v => if v.card < u.card then anovaTerm v f x else 0)]
  refine (Finset.sum_subset (Finset.erase_subset u u.powerset) ?_).symm.trans ?_
  · intro v hv hnot
    have heq : v = u := by
      by_contra hne
      exact hnot (Finset.mem_erase.mpr ⟨hne, hv⟩)
    simp [heq]
  · refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hv
    have hlt : v.card < u.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
    simp [hlt]

/-- `L²(𝕋ᵈ)` ANOVA component `f_𝔲 = P_{{k : supp k = 𝔲}} f` (Section 2.1). -/
def anovaTermL2 {d : ℕ} (u : Finset (Fin d)) (f : L2Torus d) : L2Torus d :=
  fourierProj {k : Fin d → ℤ | freqSupport k = u} f

/-- Definitional unfolding of `anovaTermL2`. -/
lemma anovaTermL2_def {d : ℕ} (u : Finset (Fin d)) (f : L2Torus d) :
    anovaTermL2 u f = fourierProj {k : Fin d → ℤ | freqSupport k = u} f := by
  rw [anovaTermL2]

/-! ### 4. Least-Squares ANOVA Approximation and Cross-Validation -/

/-- Trigonometric design matrix `L_{i, k} = exp(2πi ⟨k, x^i⟩)` (Section 2.1). -/
def fourierDesignMatrix {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ)) :
    Matrix (Fin n) I ℂ :=
  Matrix.of fun i k => UnitAddTorus.mFourier k.1 (X i)

/-- Definitional unfolding of `fourierDesignMatrix`. -/
lemma fourierDesignMatrix_def {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ)) :
    fourierDesignMatrix X I = Matrix.of fun i k => UnitAddTorus.mFourier k.1 (X i) := by
  rw [fourierDesignMatrix]

/-- Entry evaluation of `fourierDesignMatrix`. -/
@[simp]
lemma fourierDesignMatrix_apply {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ))
    (i : Fin n) (k : I) :
    fourierDesignMatrix X I i k = UnitAddTorus.mFourier k.1 (X i) := by
  rw [fourierDesignMatrix_def, Matrix.of_apply]

/-- Least-squares coefficient vector `ĝ = (Lᴴ L)⁻¹ Lᴴ y` (Section 2.1). -/
def lsqrAnovaCoeffs {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix (Fin n) I ℂ) (y : Fin n → ℂ) : I → ℂ :=
  (Lᴴ * L)⁻¹ *ᵥ (Lᴴ *ᵥ y)

/-- Definitional unfolding of `lsqrAnovaCoeffs`. -/
lemma lsqrAnovaCoeffs_def {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix (Fin n) I ℂ) (y : Fin n → ℂ) :
    lsqrAnovaCoeffs L y = (Lᴴ * L)⁻¹ *ᵥ (Lᴴ *ᵥ y) := by
  rw [lsqrAnovaCoeffs]

/-- Least-squares ANOVA approximation `S_ℐ^X y` from Equation `\eqref{eq:lsqr}`. -/
def lsqrAnovaApprox {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ))
    (y : Fin n → ℂ) : Torus d → ℂ :=
  trigPolyOfCoeffs I (lsqrAnovaCoeffs (fourierDesignMatrix X I) y)

/-- Definitional unfolding of `lsqrAnovaApprox`. -/
lemma lsqrAnovaApprox_def {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ))
    (y : Fin n → ℂ) :
    lsqrAnovaApprox X I y = trigPolyOfCoeffs I (lsqrAnovaCoeffs (fourierDesignMatrix X I) y) := by
  rw [lsqrAnovaApprox]

/-- `L²(𝕋ᵈ)` element associated with `lsqrAnovaApprox X I y`. -/
def lsqrAnovaApproxL2 {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ))
    (y : Fin n → ℂ) : L2Torus d :=
  trigPolyOfCoeffsL2 I (lsqrAnovaCoeffs (fourierDesignMatrix X I) y)

/-- Definitional unfolding of `lsqrAnovaApproxL2`. -/
lemma lsqrAnovaApproxL2_def {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ))
    (y : Fin n → ℂ) :
    lsqrAnovaApproxL2 X I y =
      trigPolyOfCoeffsL2 I (lsqrAnovaCoeffs (fourierDesignMatrix X I) y) := by
  rw [lsqrAnovaApproxL2]

/-- Sample residual sum of squares `∑_{i=1}^n |(L c)_i - y_i|^2` in Equation `\eqref{eq:lsqr}`. -/
def lsqrResidualSq {n : ℕ} {I : Type*} [Fintype I]
    (L : Matrix (Fin n) I ℂ) (y : Fin n → ℂ) (c : I → ℂ) : ℝ :=
  ∑ i : Fin n, ‖(L *ᵥ c) i - y i‖ ^ 2

/-- Definitional unfolding of `lsqrResidualSq`. -/
lemma lsqrResidualSq_def {n : ℕ} {I : Type*} [Fintype I]
    (L : Matrix (Fin n) I ℂ) (y : Fin n → ℂ) (c : I → ℂ) :
    lsqrResidualSq L y c = ∑ i : Fin n, ‖(L *ᵥ c) i - y i‖ ^ 2 := by
  rw [lsqrResidualSq]

/-- Sample point family `X_{-i}` with the `i`-th point removed (Section 2.3). -/
def omitSamplePoints {d n : ℕ} (X : Fin (n + 1) → Torus d) (i : Fin (n + 1)) :
    Fin n → Torus d :=
  fun j => X (i.succAbove j)

/-- Sample value vector `y_{-i}` with the `i`-th entry removed (Section 2.3). -/
def omitSampleValues {n : ℕ} (y : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : Fin n → ℂ :=
  fun j => y (i.succAbove j)

/-- Leave-one-out cross-validation score `CV(S_ℐ^X y)` (Section 2.3, Definition). -/
def cvScore {d n : ℕ} (X : Fin (n + 1) → Torus d) (I : Finset (Fin d → ℤ))
    (y : Fin (n + 1) → ℂ) : ℝ :=
  ((n + 1 : ℝ))⁻¹ *
    ∑ i : Fin (n + 1),
      ‖lsqrAnovaApprox (omitSamplePoints X i) I (omitSampleValues y i) (X i) - y i‖ ^ 2

/-- Definitional unfolding of `cvScore`. -/
lemma cvScore_def {d n : ℕ} (X : Fin (n + 1) → Torus d) (I : Finset (Fin d → ℤ))
    (y : Fin (n + 1) → ℂ) :
    cvScore X I y =
      ((n + 1 : ℝ))⁻¹ *
        ∑ i : Fin (n + 1),
          ‖lsqrAnovaApprox (omitSamplePoints X i) I (omitSampleValues y i) (X i) - y i‖ ^ 2 := by
  rw [cvScore]

/-- Fast cross-validation score `FCV(S_ℐ^X y)` from Equation `\eqref{eq:fcv}`. -/
def fcvScore {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ)) (y : Fin n → ℂ) : ℝ :=
  (n : ℝ)⁻¹ *
    ∑ i : Fin n,
      ‖lsqrAnovaApprox X I y (X i) - y i‖ ^ 2 / (1 - (I.card : ℝ) / (n : ℝ)) ^ 2

/-- Definitional unfolding of `fcvScore`. -/
lemma fcvScore_def {d n : ℕ} (X : Fin n → Torus d) (I : Finset (Fin d → ℤ)) (y : Fin n → ℂ) :
    fcvScore X I y =
      (n : ℝ)⁻¹ *
        ∑ i : Fin n,
          ‖lsqrAnovaApprox X I y (X i) - y i‖ ^ 2 / (1 - (I.card : ℝ) / (n : ℝ)) ^ 2 := by
  rw [fcvScore]

/-! ### 5. Anisotropic Sobolev Spaces `H^{s_1, …, s_d}` -/

/-- Fourier weight `max {1, |k_1|^{2 s_1}, …, |k_d|^{2 s_d}}` in `\eqref{eq:anisotropicnorm}`. -/
def anisotropicWeight {d : ℕ} (s : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  if h : 0 < d then
    have : Nonempty (Fin d) := ⟨⟨0, h⟩⟩
    max 1 (univ.sup' univ_nonempty fun j => (|k j| : ℝ) ^ (2 * s j))
  else
    1

/-- Definitional unfolding of `anisotropicWeight`. -/
lemma anisotropicWeight_def {d : ℕ} (s : Fin d → ℝ) (k : Fin d → ℤ) :
    anisotropicWeight s k =
      if h : 0 < d then
        have : Nonempty (Fin d) := ⟨⟨0, h⟩⟩
        max 1 (univ.sup' univ_nonempty fun j => (|k j| : ℝ) ^ (2 * s j))
      else
        1 := by
  rw [anisotropicWeight]

/-- `1 ≤ anisotropicWeight s k` for all `s` and `k`. -/
lemma one_le_anisotropicWeight {d : ℕ} (s : Fin d → ℝ) (k : Fin d → ℤ) :
    1 ≤ anisotropicWeight s k := by
  rw [anisotropicWeight_def]
  split_ifs with h
  · exact le_max_left _ _
  · exact le_rfl

/-- `0 < anisotropicWeight s k` for all `s` and `k`. -/
lemma anisotropicWeight_pos {d : ℕ} (s : Fin d → ℝ) (k : Fin d → ℤ) :
    0 < anisotropicWeight s k :=
  lt_of_lt_of_le zero_lt_one (one_le_anisotropicWeight s k)

/-- Every directional power `|k j|^{2 s j}` is bounded above by `anisotropicWeight s k`. -/
lemma rpow_le_anisotropicWeight {d : ℕ} (s : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) :
    (|k j| : ℝ) ^ (2 * s j) ≤ anisotropicWeight s k := by
  rw [anisotropicWeight_def]
  split_ifs with hd
  · exact le_trans (Finset.le_sup' (fun i : Fin d => (|k i| : ℝ) ^ (2 * s i)) (mem_univ j))
      (le_max_right _ _)
  · exact absurd j.pos hd

/-- Squared anisotropic Sobolev norm `‖f‖_{H^{s_1, …, s_d}}^2` in `\eqref{eq:anisotropicnorm}`. -/
def anisotropicSobolevNormSq {d : ℕ} (s : Fin d → ℝ) (f : L2Torus d) : ℝ :=
  ∑' k : Fin d → ℤ, anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2

/-- Definitional unfolding of `anisotropicSobolevNormSq`. -/
lemma anisotropicSobolevNormSq_def {d : ℕ} (s : Fin d → ℝ) (f : L2Torus d) :
    anisotropicSobolevNormSq s f =
      ∑' k : Fin d → ℤ, anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
  rw [anisotropicSobolevNormSq]

/-- Membership in `H^{s_1, …, s_d}` via Fourier weight summability in
`\eqref{eq:anisotropicnorm}`. -/
def InAnisotropicSobolevFourier {d : ℕ} (s : Fin d → ℝ) (f : L2Torus d) : Prop :=
  Summable fun k : Fin d → ℤ => anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2

/-- Definitional unfolding of `InAnisotropicSobolevFourier`. -/
lemma inAnisotropicSobolevFourier_def {d : ℕ} (s : Fin d → ℝ) (f : L2Torus d) :
    InAnisotropicSobolevFourier s f ↔
      Summable fun k : Fin d → ℤ => anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
  Iff.rfl

/-- Weak partial derivative `∂^r f / ∂x_j^r = g` in `L²(𝕋ᵈ)` tested against trigonometric
polynomials. -/
def HasWeakAxisDeriv {d : ℕ} (j : Fin d) (r : ℕ) (f g : L2Torus d) : Prop :=
  ∀ (I : Finset (Fin d → ℤ)) (c : I → ℂ),
    ∫ x : Torus d, g x * trigPolyOfCoeffs I c x =
      (-1 : ℂ) ^ r *
        ∫ x : Torus d,
          f x *
            trigPolyOfCoeffs I (fun k => ((2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ r) * c k) x

/-- Definitional unfolding of `HasWeakAxisDeriv`. -/
lemma hasWeakAxisDeriv_def {d : ℕ} (j : Fin d) (r : ℕ) (f g : L2Torus d) :
    HasWeakAxisDeriv j r f g ↔
      ∀ (I : Finset (Fin d → ℤ)) (c : I → ℂ),
        ∫ x : Torus d, g x * trigPolyOfCoeffs I c x =
          (-1 : ℂ) ^ r *
            ∫ x : Torus d,
              f x *
                trigPolyOfCoeffs I
                  (fun k => ((2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ r) * c k) x :=
  Iff.rfl

/-- Anisotropic Sobolev space `H^{s_1, …, s_d}` defined via weak directional derivatives. -/
def InAnisotropicSobolevWeak {d : ℕ} (s : Fin d → ℕ) (f : L2Torus d) : Prop :=
  ∀ j : Fin d, ∃ g : L2Torus d, HasWeakAxisDeriv j (s j) f g

/-- Definitional unfolding of `InAnisotropicSobolevWeak`. -/
lemma inAnisotropicSobolevWeak_def {d : ℕ} (s : Fin d → ℕ) (f : L2Torus d) :
    InAnisotropicSobolevWeak s f ↔ ∀ j : Fin d, ∃ g : L2Torus d, HasWeakAxisDeriv j (s j) f g :=
  Iff.rfl

/-! ### 6. Weighted Log-Log Smoothness Estimation and Algorithm `learning smoothness parameters` -/

/-- Harmonic weight `ω_i = 1 / (H_n · i)` for `i ∈ {1, …, n}` (Theorem `learrates`). -/
def harmonicWeight (n i : ℕ) : ℝ :=
  1 / ((harmonic n : ℝ) * (i : ℝ))

/-- Definitional unfolding of `harmonicWeight`. -/
lemma harmonicWeight_def (n i : ℕ) :
    harmonicWeight n i = 1 / ((harmonic n : ℝ) * (i : ℝ)) := by
  rw [harmonicWeight]

/-- Weighted log-log linear least-squares fit `(D, t)` from Theorem `learrates`. -/
def weightedLogLogFit (n : ℕ) (y : ℕ → ℝ) : ℝ × ℝ :=
  let s1 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i
  let s2 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2
  let sy : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log (y i)
  let sxy : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i * Real.log (y i)
  let denom : ℝ := s2 - s1 ^ 2
  (Real.exp ((s2 * sy - sxy * s1) / denom), -((sxy - s1 * sy) / denom) / 2)

/-- Definitional unfolding of `weightedLogLogFit`. -/
lemma weightedLogLogFit_def (n : ℕ) (y : ℕ → ℝ) :
    weightedLogLogFit n y =
      let s1 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i
      let s2 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2
      let sy : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log (y i)
      let sxy : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i * Real.log (y i)
      let denom : ℝ := s2 - s1 ^ 2
      (Real.exp ((s2 * sy - sxy * s1) / denom), -((sxy - s1 * sy) / denom) / 2) := by
  rw [weightedLogLogFit]

/-- Largest truncation index `m̄_{𝔲, j}` exceeding the noise floor `c^2 |ℐ \ ℐ'(𝔲, j, m)|`
in Algorithm `\ref{algo:la}`. -/
def algoMaxBandwidth {d : ℕ} (U : Finset (Finset (Fin d))) (m : Finset (Fin d) → Fin d → ℕ)
    (g : L2Torus d) (c : ℝ) (u : Finset (Fin d)) (j : Fin d) : ℕ :=
  ((Icc 0 (m u j)).filter fun m' =>
    ∀ r ∈ Icc 0 m',
      let diff := anovaFreqUnion U m \ maskedFreqSet U m u j r
      c ^ 2 * (diff.card : ℝ) < ‖fourierProj (diff : Set (Fin d → ℤ)) g‖ ^ 2).sup id

/-- Algorithm `\ref{algo:la}` (`learning smoothness parameters`), returning
`(J_𝔲, D_{𝔲,j}, s_{𝔲,j})`. -/
def algoLearnSmoothness {d : ℕ} (U : Finset (Finset (Fin d))) (m : Finset (Fin d) → Fin d → ℕ)
    (g : L2Torus d) (c : ℝ) :
    (Finset (Fin d) → Finset (Fin d)) ×
      (Finset (Fin d) → Fin d → ℝ) ×
      (Finset (Fin d) → Fin d → ℝ) :=
  let J : Finset (Fin d) → Finset (Fin d) := fun u =>
    if u ∈ U then u.filter fun j => 3 ≤ algoMaxBandwidth U m g c u j else ∅
  let fit : Finset (Fin d) → Fin d → ℝ × ℝ := fun u j =>
    let mbar := algoMaxBandwidth U m g c u j
    weightedLogLogFit mbar fun r =>
      let diff := anovaFreqUnion U m \ maskedFreqSet U m u j r
      ‖fourierProj (diff : Set (Fin d → ℤ)) g‖ ^ 2
  (J, fun u j => (fit u j).1, fun u j => (fit u j).2)

/-! ### 7. Optimal Anisotropic Bandwidth Allocation (Section 4) -/

/-- Exponent aggregate `A_𝔲 = (1/2) ∑_{j ∈ J_𝔲} 1 / s_{𝔲, j}` in Lemma `optimalbandwidth`. -/
def optBandwidthA {d : ℕ} (J : Finset (Fin d)) (s : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ J, (s j)⁻¹

/-- Definitional unfolding of `optBandwidthA`. -/
lemma optBandwidthA_def {d : ℕ} (J : Finset (Fin d)) (s : Fin d → ℝ) :
    optBandwidthA J s = (1 / 2 : ℝ) * ∑ j ∈ J, (s j)⁻¹ := by
  rw [optBandwidthA]

/-- Scale aggregate `B_𝔲 = (∏_{j ∈ J_𝔲} C_{𝔲,j}^{1/(2 s_{𝔲,j})}) (∏_{j ∈ 𝔲 \ J_𝔲} (m_{𝔲,j} - 1))`
in Lemma `optimalbandwidth`. -/
def optBandwidthB {d : ℕ} (u J : Finset (Fin d)) (C s mFixed : Fin d → ℝ) : ℝ :=
  (∏ j ∈ J, (C j) ^ ((2 * s j)⁻¹)) * ∏ j ∈ u \ J, (mFixed j - 1)

/-- Definitional unfolding of `optBandwidthB`. -/
lemma optBandwidthB_def {d : ℕ} (u J : Finset (Fin d)) (C s mFixed : Fin d → ℝ) :
    optBandwidthB u J C s mFixed =
      (∏ j ∈ J, (C j) ^ ((2 * s j)⁻¹)) * ∏ j ∈ u \ J, (mFixed j - 1) := by
  rw [optBandwidthB]

/-- Monotone budget function in Equation `\eqref{eq:optimallambda}` of Lemma `optimalbandwidth`. -/
def optBandwidthLambdaEq {d : ℕ} (U : Finset (Finset (Fin d)))
    (J : Finset (Fin d) → Finset (Fin d)) (C s mFixed : Finset (Fin d) → Fin d → ℝ)
    (lam : ℝ) : ℝ :=
  ∑ u ∈ U,
    let Au := optBandwidthA (J u) (s u)
    let Bu := optBandwidthB u (J u) (C u) (s u) (mFixed u)
    Bu ^ ((1 + Au)⁻¹) * (lam * Au) ^ (-(Au / (1 + Au)))

/-- Definitional unfolding of `optBandwidthLambdaEq`. -/
lemma optBandwidthLambdaEq_def {d : ℕ} (U : Finset (Finset (Fin d)))
    (J : Finset (Fin d) → Finset (Fin d)) (C s mFixed : Finset (Fin d) → Fin d → ℝ)
    (lam : ℝ) :
    optBandwidthLambdaEq U J C s mFixed lam =
      ∑ u ∈ U,
        let Au := optBandwidthA (J u) (s u)
        let Bu := optBandwidthB u (J u) (C u) (s u) (mFixed u)
        Bu ^ ((1 + Au)⁻¹) * (lam * Au) ^ (-(Au / (1 + Au))) := by
  rw [optBandwidthLambdaEq]

/-- Optimal bandwidth formula `m_{𝔲, j}` in Lemma `optimalbandwidth`. -/
def optBandwidthValue {d : ℕ} (u J : Finset (Fin d)) (C s mFixed : Fin d → ℝ)
    (lam : ℝ) (j : Fin d) : ℝ :=
  if j ∈ J then
    let Au := optBandwidthA J s
    let Bu := optBandwidthB u J C s mFixed
    (C j / (lam * Bu * Au) ^ ((1 + Au)⁻¹)) ^ ((2 * s j)⁻¹) + 1
  else
    mFixed j

/-- Definitional unfolding of `optBandwidthValue`. -/
lemma optBandwidthValue_def {d : ℕ} (u J : Finset (Fin d)) (C s mFixed : Fin d → ℝ)
    (lam : ℝ) (j : Fin d) :
    optBandwidthValue u J C s mFixed lam j =
      if j ∈ J then
        let Au := optBandwidthA J s
        let Bu := optBandwidthB u J C s mFixed
        (C j / (lam * Bu * Au) ^ ((1 + Au)⁻¹)) ^ ((2 * s j)⁻¹) + 1
      else
        mFixed j := by
  rw [optBandwidthValue]

/-- Objective functional `∑_{𝔲 ∈ U} max_{j ∈ J_𝔲} C_{𝔲,j} (m_{𝔲,j} - 1)^{-2 s_{𝔲,j}}`
in Equation `\eqref{eq:opti}`. -/
def optBandwidthObjective {d : ℕ} (U : Finset (Finset (Fin d)))
    (J : Finset (Fin d) → Finset (Fin d)) (C s : Finset (Fin d) → Fin d → ℝ)
    (hJ : ∀ u ∈ U, (J u).Nonempty) (m : Finset (Fin d) → Fin d → ℝ) : ℝ :=
  ∑ u ∈ U.attach, (J u.1).sup' (hJ u.1 u.2) fun j => C u.1 j * (m u.1 j - 1) ^ (-2 * s u.1 j)

/-- Definitional unfolding of `optBandwidthObjective`. -/
lemma optBandwidthObjective_def {d : ℕ} (U : Finset (Finset (Fin d)))
    (J : Finset (Fin d) → Finset (Fin d)) (C s : Finset (Fin d) → Fin d → ℝ)
    (hJ : ∀ u ∈ U, (J u).Nonempty) (m : Finset (Fin d) → Fin d → ℝ) :
    optBandwidthObjective U J C s hJ m =
      ∑ u ∈ U.attach,
        (J u.1).sup' (hJ u.1 u.2) fun j => C u.1 j * (m u.1 j - 1) ^ (-2 * s u.1 j) := by
  rw [optBandwidthObjective]

/-- Frequency budget sum `∑_{𝔲 ∈ U} ∏_{j ∈ 𝔲} (m_{𝔲,j} - 1)` in Equation `\eqref{eq:opti}`. -/
def optBandwidthConstraint {d : ℕ} (U : Finset (Finset (Fin d)))
    (m : Finset (Fin d) → Fin d → ℝ) : ℝ :=
  ∑ u ∈ U, ∏ j ∈ u, (m u j - 1)

/-- Definitional unfolding of `optBandwidthConstraint`. -/
lemma optBandwidthConstraint_def {d : ℕ} (U : Finset (Finset (Fin d)))
    (m : Finset (Fin d) → Fin d → ℝ) :
    optBandwidthConstraint U m = ∑ u ∈ U, ∏ j ∈ u, (m u j - 1) := by
  rw [optBandwidthConstraint]

end Papers.arxiv_2511_00251
