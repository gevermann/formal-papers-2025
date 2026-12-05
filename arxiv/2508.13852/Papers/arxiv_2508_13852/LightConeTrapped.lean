module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.Parabolicity
public import PaperLib.Geometry.Riemannian.StochasticCompleteness
public import Papers.arxiv_2508_13852.ConformalCurvature
public import Papers.arxiv_2508_13852.ShapeOperatorsModel
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.EikonalDescent
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

/-!
# Trapped Submanifolds and Nonexistence Results in the Light Cone (`arXiv:2508.13852`, §4.2)

Penrose trapped, marginally trapped, and weakly trapped classifications, mean curvature vector
formulas, causal characterizations of `H`, differential
inequalities for `u = -⟨ψ, e₁⟩`, scalar curvature characterizations, and conformal nonexistence
theorems for parabolic,
complete, and stochastically complete submanifolds factoring through `Λ⁺` (Section 4.2 of
`arXiv:2508.13852v1`).

## Main declarations

- `IsFutureTrapped`, `IsPastTrapped`, `IsTrapped`, `IsFutureMarginallyTrapped`,
  `IsPastMarginallyTrapped`, `IsMarginallyTrapped`, `IsFutureWeaklyTrapped`,
  `IsPastWeaklyTrapped`, `IsWeaklyTrapped`.
- `eq_mcv`, `eq_mcv_sq`, and the causal characterization equivalences
  `isFutureTrapped_iff_timelike_future`, `isPastTrapped_iff_timelike_past`,
  `isTrapped_iff_timelike`, `isFutureMarginallyTrapped_iff_null_future`,
  `isPastMarginallyTrapped_iff_null_past`, `isMarginallyTrapped_iff_null`,
  `isFutureWeaklyTrapped_iff_causal_future`, `isPastWeaklyTrapped_iff_causal_past`,
  `isWeaklyTrapped_iff_causal`.
- `corollary_trapped`, `eq_scal_u`, `remark_scal_trapped`, `remark_scal_marginallyTrapped`,
  `remark_scal_weaklyTrapped`, `not_weaklyTrapped_of_nonneg_scalarCurvature_ne_zero`.
- `thm_4_9_parabolic_surface`, `thm_4_9_complete_surface`, `thm_4_10_parab`,
  `thm_4_11_stochastically_complete`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module
  RiemannianGeometry Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section PenroseDefinitions

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **future trapped** if both null expansions satisfy
`θ_ξ < 0` and `θ_η < 0` everywhere on `S`. -/
def IsFutureTrapped (ψ : S → ℝ × E) : Prop :=
  ∀ p : S,
    nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p < 0 ∧
      nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p < 0

/-- Unfolding lemma for `IsFutureTrapped`. -/
lemma isFutureTrapped_def (ψ : S → ℝ × E) :
    IsFutureTrapped I_S ψ =
      (∀ p : S,
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p < 0 ∧
          nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p < 0) := by
  rfl

/-- Characterization of `IsFutureTrapped`. -/
@[simp]
lemma isFutureTrapped_iff (ψ : S → ℝ × E) :
    IsFutureTrapped I_S ψ ↔
      ∀ p : S,
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p < 0 ∧
          nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p < 0 :=
  Iff.rfl

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **past trapped** if both null expansions satisfy
`0 < θ_ξ` and `0 < θ_η` everywhere on `S`. -/
def IsPastTrapped (ψ : S → ℝ × E) : Prop :=
  ∀ p : S,
    0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
      0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p

/-- Unfolding lemma for `IsPastTrapped`. -/
lemma isPastTrapped_def (ψ : S → ℝ × E) :
    IsPastTrapped I_S ψ =
      (∀ p : S,
        0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
          0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p) := by
  rfl

/-- Characterization of `IsPastTrapped`. -/
@[simp]
lemma isPastTrapped_iff (ψ : S → ℝ × E) :
    IsPastTrapped I_S ψ ↔
      ∀ p : S,
        0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
          0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p :=
  Iff.rfl

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **trapped** if it is future trapped or past trapped. -/
def IsTrapped (ψ : S → ℝ × E) : Prop :=
  IsFutureTrapped I_S ψ ∨ IsPastTrapped I_S ψ

/-- Unfolding lemma for `IsTrapped`. -/
lemma isTrapped_def (ψ : S → ℝ × E) :
    IsTrapped I_S ψ = (IsFutureTrapped I_S ψ ∨ IsPastTrapped I_S ψ) := by rfl

/-- Characterization of `IsTrapped`. -/
@[simp]
lemma isTrapped_iff (ψ : S → ℝ × E) :
    IsTrapped I_S ψ ↔ IsFutureTrapped I_S ψ ∨ IsPastTrapped I_S ψ :=
  Iff.rfl

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **future marginally trapped** if at every point one of
`θ_ξ, θ_η` vanishes and the other is strictly negative. -/
def IsFutureMarginallyTrapped (ψ : S → ℝ × E) : Prop :=
  ∀ p : S,
    (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p = 0 ∧
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p < 0) ∨
      (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p < 0 ∧
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p = 0)

/-- Unfolding lemma for `IsFutureMarginallyTrapped`. -/
lemma isFutureMarginallyTrapped_def (ψ : S → ℝ × E) :
    IsFutureMarginallyTrapped I_S ψ =
      (∀ p : S,
        (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p = 0 ∧
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p < 0) ∨
          (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p < 0 ∧
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p = 0)) := by
  rfl

/-- Characterization of `IsFutureMarginallyTrapped`. -/
@[simp]
lemma isFutureMarginallyTrapped_iff (ψ : S → ℝ × E) :
    IsFutureMarginallyTrapped I_S ψ ↔
      ∀ p : S,
        (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p = 0 ∧
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p < 0) ∨
          (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p < 0 ∧
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p = 0) :=
  Iff.rfl

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **past marginally trapped** if at every point one of
`θ_ξ, θ_η` vanishes and the other is strictly positive. -/
def IsPastMarginallyTrapped (ψ : S → ℝ × E) : Prop :=
  ∀ p : S,
    (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p = 0 ∧
        0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p) ∨
      (0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p = 0)

/-- Unfolding lemma for `IsPastMarginallyTrapped`. -/
lemma isPastMarginallyTrapped_def (ψ : S → ℝ × E) :
    IsPastMarginallyTrapped I_S ψ =
      (∀ p : S,
        (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p = 0 ∧
            0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p) ∨
          (0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p = 0)) := by
  rfl

/-- Characterization of `IsPastMarginallyTrapped`. -/
@[simp]
lemma isPastMarginallyTrapped_iff (ψ : S → ℝ × E) :
    IsPastMarginallyTrapped I_S ψ ↔
      ∀ p : S,
        (nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p = 0 ∧
            0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p) ∨
          (0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p = 0) :=
  Iff.rfl

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **marginally trapped** if it is future marginally
trapped or past marginally trapped. -/
def IsMarginallyTrapped (ψ : S → ℝ × E) : Prop :=
  IsFutureMarginallyTrapped I_S ψ ∨ IsPastMarginallyTrapped I_S ψ

/-- Unfolding lemma for `IsMarginallyTrapped`. -/
lemma isMarginallyTrapped_def (ψ : S → ℝ × E) :
    IsMarginallyTrapped I_S ψ =
      (IsFutureMarginallyTrapped I_S ψ ∨ IsPastMarginallyTrapped I_S ψ) := by rfl

/-- Characterization of `IsMarginallyTrapped`. -/
@[simp]
lemma isMarginallyTrapped_iff (ψ : S → ℝ × E) :
    IsMarginallyTrapped I_S ψ ↔
      IsFutureMarginallyTrapped I_S ψ ∨ IsPastMarginallyTrapped I_S ψ :=
  Iff.rfl

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **future weakly trapped** if `θ_ξ ≤ 0`, `θ_η ≤ 0`,
and `0 < θ_ξ² + θ_η²` everywhere on `S`. -/
def IsFutureWeaklyTrapped (ψ : S → ℝ × E) : Prop :=
  ∀ p : S,
    nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ≤ 0 ∧
      nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ≤ 0 ∧
      0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ^ 2 +
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ^ 2

/-- Unfolding lemma for `IsFutureWeaklyTrapped`. -/
lemma isFutureWeaklyTrapped_def (ψ : S → ℝ × E) :
    IsFutureWeaklyTrapped I_S ψ =
      (∀ p : S,
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ≤ 0 ∧
          nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ≤ 0 ∧
          0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ^ 2 +
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ^ 2) := by
  rfl

/-- Characterization of `IsFutureWeaklyTrapped`. -/
@[simp]
lemma isFutureWeaklyTrapped_iff (ψ : S → ℝ × E) :
    IsFutureWeaklyTrapped I_S ψ ↔
      ∀ p : S,
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ≤ 0 ∧
          nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ≤ 0 ∧
          0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ^ 2 +
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ^ 2 :=
  Iff.rfl

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **past weakly trapped** if `0 ≤ θ_ξ`, `0 ≤ θ_η`,
and `0 < θ_ξ² + θ_η²` everywhere on `S`. -/
def IsPastWeaklyTrapped (ψ : S → ℝ × E) : Prop :=
  ∀ p : S,
    0 ≤ nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
      0 ≤ nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ∧
      0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ^ 2 +
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ^ 2

/-- Unfolding lemma for `IsPastWeaklyTrapped`. -/
lemma isPastWeaklyTrapped_def (ψ : S → ℝ × E) :
    IsPastWeaklyTrapped I_S ψ =
      (∀ p : S,
        0 ≤ nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
          0 ≤ nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ∧
          0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ^ 2 +
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ^ 2) := by
  rfl

/-- Characterization of `IsPastWeaklyTrapped`. -/
@[simp]
lemma isPastWeaklyTrapped_iff (ψ : S → ℝ × E) :
    IsPastWeaklyTrapped I_S ψ ↔
      ∀ p : S,
        0 ≤ nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ∧
          0 ≤ nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ∧
          0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ^ 2 +
            nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ^ 2 :=
  Iff.rfl

/-- A submanifold `ψ : S → Λ⁺ ⊂ ℝ × E` is **weakly trapped** if it is future weakly trapped or
past weakly trapped. -/
def IsWeaklyTrapped (ψ : S → ℝ × E) : Prop :=
  IsFutureWeaklyTrapped I_S ψ ∨ IsPastWeaklyTrapped I_S ψ

/-- Unfolding lemma for `IsWeaklyTrapped`. -/
lemma isWeaklyTrapped_def (ψ : S → ℝ × E) :
    IsWeaklyTrapped I_S ψ = (IsFutureWeaklyTrapped I_S ψ ∨ IsPastWeaklyTrapped I_S ψ) := by rfl

/-- Characterization of `IsWeaklyTrapped`. -/
@[simp]
lemma isWeaklyTrapped_iff (ψ : S → ℝ × E) :
    IsWeaklyTrapped I_S ψ ↔ IsFutureWeaklyTrapped I_S ψ ∨ IsPastWeaklyTrapped I_S ψ :=
  Iff.rfl

end PenroseDefinitions

section MeanCurvatureAndCausal

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [I_S.Boundaryless] [T2Space S] in
private lemma tanProj_meanCurvatureVec {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ) (p : S) :
    tanProj I_S (minkowskiMetric E) ψ p (meanCurvatureVec I_S (minkowskiMetric E) ψ p) = 0 := by
  rw [meanCurvatureVec_def, map_smul, map_sum]
  simp only [tanProj_secondFundForm hψ, Finset.sum_const_zero, smul_zero]

private lemma meanCurvatureVec_eq_nullExpansion_frame
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (p : S) :
    meanCurvatureVec I_S (minkowskiMetric E) ψ p =
      -nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p •
          minkowskiNullEta I_S ψ p -
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p •
          minkowskiNullXi ψ p := by
  have hnf := coro_prop_null_frame I_S hψ hcone
  have hxi_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (minkowskiNullXi ψ q)) p :=
    (hnf.1 p).mdifferentiableAt (by simp)
  have heta_diff :
      MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (minkowskiNullEta I_S ψ q)) p :=
    (hnf.2.1 p).mdifferentiableAt (by simp)
  have hdec := normal_decomposition_nullFrame_minkowski hdim hψ (hnf.2.2.1 p)
    (hnf.2.2.2.1 p) (hnf.2.2.2.2.1 p) (hnf.2.2.2.2.2.1 p) (hnf.2.2.2.2.2.2.1 p)
    (tanProj_meanCurvatureVec hψ p)
  rw [apply_meanCurvatureVec_eq_nullExpansion hψ hxi_diff (Filter.Eventually.of_forall hnf.2.2.1),
    apply_meanCurvatureVec_eq_nullExpansion hψ heta_diff
      (Filter.Eventually.of_forall hnf.2.2.2.1)] at hdec
  rw [hdec, sub_eq_add_neg, neg_smul]
  simp only [sub_eq_add_neg, neg_smul]
  rw [add_comm]

private lemma minkowskiMetric_meanCurvatureVec_self_eq
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (p : S) :
    minkowskiMetric E (ψ p) (meanCurvatureVec I_S (minkowskiMetric E) ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E) ψ p) =
      -2 * nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p *
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p := by
  have hnf := coro_prop_null_frame I_S hψ hcone
  have hηξ : minkowskiMetric E (ψ p) (minkowskiNullEta I_S ψ p) (minkowskiNullXi ψ p) = -1 := by
    rw [(minkowskiMetric E).apply_comm]; exact hnf.2.2.2.2.2.2.1 p
  rw [meanCurvatureVec_eq_nullExpansion_frame hdim hψ hcone p]
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    hnf.2.2.2.2.1 p, hnf.2.2.2.2.2.1 p, hnf.2.2.2.2.2.2.1 p, hηξ]
  ring

/-- **Mean curvature vector formula (`\label{eq:mcv}`, L823–826)**:
`H = -θ_ξ η - θ_η ξ = -((2 u Δu - n (1 + ‖∇u‖²)) / (2 n u²)) ξ - η`. -/
theorem eq_mcv (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 0 < Module.finrank ℝ E_S) (p : S) :
    let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
    let xi := minkowskiNullXi ψ
    let eta := minkowskiNullEta I_S ψ
    let n : ℝ := (Module.finrank ℝ E_S : ℝ)
    let H := meanCurvatureVec I_S (minkowskiMetric E) ψ p
    H = -nullExpansion I_S (minkowskiMetric E) ψ xi p • eta p -
          nullExpansion I_S (minkowskiMetric E) ψ eta p • xi p ∧
      H = -((2 * u p * laplaceBeltrami I_S u p - n * (1 + ‖mgradient I_S u p‖ ^ 2)) /
          (2 * n * u p ^ 2)) • xi p - eta p := by
  intro u xi eta n H
  have hso := coro_prop_shapeoperators I_S hψ hcone hn
  refine ⟨meanCurvatureVec_eq_nullExpansion_frame hdim hψ hcone p, ?_⟩
  have hc : (-↑(Module.finrank ℝ E_S) * (1 + ‖mgradient I_S u p‖ ^ 2) +
        2 * u p * laplaceBeltrami I_S u p) / (2 * ↑(Module.finrank ℝ E_S) * u p ^ 2) =
      (2 * u p * laplaceBeltrami I_S u p -
        n * (1 + ‖mgradient I_S u p‖ ^ 2)) / (2 * n * u p ^ 2) := by
    dsimp only [u, n]; ring
  dsimp only [H, xi, eta]
  rw [meanCurvatureVec_eq_nullExpansion_frame hdim hψ hcone p, hso.2.2.1 p, hso.2.2.2 p, hc]
  simp only [sub_eq_add_neg, neg_smul, one_smul]
  rw [add_comm]

/-- **Squared norm of the mean curvature vector (`\label{eq:mcv^2}`, L828–831)**:
`⟨H, H⟩ = -2 θ_ξ θ_η = -(2 u Δu - n (1 + ‖∇u‖²)) / (n u²)`. -/
theorem eq_mcv_sq (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 0 < Module.finrank ℝ E_S) (p : S) :
    let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
    let xi := minkowskiNullXi ψ
    let eta := minkowskiNullEta I_S ψ
    let n : ℝ := (Module.finrank ℝ E_S : ℝ)
    let H := meanCurvatureVec I_S (minkowskiMetric E) ψ p
    minkowskiMetric E (ψ p) H H =
        -2 * nullExpansion I_S (minkowskiMetric E) ψ xi p *
          nullExpansion I_S (minkowskiMetric E) ψ eta p ∧
      minkowskiMetric E (ψ p) H H =
        -((2 * u p * laplaceBeltrami I_S u p - n * (1 + ‖mgradient I_S u p‖ ^ 2)) /
          (n * u p ^ 2)) := by
  intro u xi eta n H
  have hso := coro_prop_shapeoperators I_S hψ hcone hn
  refine ⟨minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p, ?_⟩
  rw [minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p, hso.2.2.1 p, hso.2.2.2 p]
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hu_pos : 0 < u p := by
    have h := ((mem_futureLightCone E).mp (hcone p)).2
    simpa [u, minkowskiBilinCLM_apply, minkowskiTimeVec_def] using h
  have hu_ne : u p ≠ 0 := hu_pos.ne'
  dsimp only [u, n] at *
  field_simp [hn_ne, hu_ne]
  ring

private lemma minkowskiMetric_meanCurvatureVec_timeVec
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (p : S) :
    let e₁ : TangentSpace 𝓘(ℝ, ℝ × E) (ψ p) :=
      (NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)
    minkowskiMetric E (ψ p) (meanCurvatureVec I_S (minkowskiMetric E) ψ p) e₁ =
      nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p *
          (-minkowskiMetric E (ψ p) (minkowskiNullEta I_S ψ p) e₁) +
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p *
          (-minkowskiMetric E (ψ p) (minkowskiNullXi ψ p) e₁) := by
  intro e₁
  rw [meanCurvatureVec_eq_nullExpansion_frame hdim hψ hcone p]
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
  ring

private lemma meanCurvatureVec_eq_zero_iff_nullExpansion
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (p : S) :
    meanCurvatureVec I_S (minkowskiMetric E) ψ p = 0 ↔
      nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p = 0 ∧
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p = 0 := by
  have hnf := coro_prop_null_frame I_S hψ hcone
  have hxi_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (minkowskiNullXi ψ q)) p :=
    (hnf.1 p).mdifferentiableAt (by simp)
  have heta_diff :
      MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (minkowskiNullEta I_S ψ q)) p :=
    (hnf.2.1 p).mdifferentiableAt (by simp)
  constructor
  · intro h0
    have hx := apply_meanCurvatureVec_eq_nullExpansion hψ hxi_diff
      (Filter.Eventually.of_forall hnf.2.2.1)
    have he := apply_meanCurvatureVec_eq_nullExpansion hψ heta_diff
      (Filter.Eventually.of_forall hnf.2.2.2.1)
    rw [h0, map_zero, zero_apply] at hx he
    exact ⟨hx.symm, he.symm⟩
  · rintro ⟨h1, h2⟩
    rw [meanCurvatureVec_eq_nullExpansion_frame hdim hψ hcone p, h1, h2, zero_smul, neg_zero,
      zero_smul, sub_zero]

private lemma meanCurvatureVec_ne_zero_iff_sum_sq_pos
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (p : S) :
    meanCurvatureVec I_S (minkowskiMetric E) ψ p ≠ 0 ↔
      0 < nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ^ 2 +
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ^ 2 := by
  rw [ne_eq, meanCurvatureVec_eq_zero_iff_nullExpansion hdim hψ hcone p]
  constructor
  · intro h
    by_contra! hle
    have h0 : nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p ^ 2 +
        nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p ^ 2 = 0 :=
      le_antisymm hle (by positivity)
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff] at h0
    exact h h0
  · rintro h ⟨h1, h2⟩
    rw [h1, h2] at h
    norm_num at h

private lemma nullExpansion_eq_zero_of_finrank_zero (hn : Module.finrank ℝ E_S = 0)
    (ψ : S → ℝ × E) (ζ : Π q : S, TangentSpace 𝓘(ℝ, ℝ × E) (ψ q)) (p : S) :
    nullExpansion I_S (minkowskiMetric E) ψ ζ p = 0 := by
  simp [nullExpansion_def, hn]

omit [I_S.Boundaryless] [T2Space S] [FiniteDimensional ℝ E] in
private lemma null_frame_time_pos
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (p : S) :
    0 < -minkowskiMetric E (ψ p) (minkowskiNullXi ψ p)
        ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) ∧
      0 < -minkowskiMetric E (ψ p) (minkowskiNullEta I_S ψ p)
        ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) :=
  let hnf := coro_prop_null_frame I_S hψ hcone
  ⟨neg_pos.mpr (hnf.2.2.2.2.2.2.2.1 p), neg_pos.mpr (hnf.2.2.2.2.2.2.2.2 p)⟩

private lemma trapped_pos_iff {x y c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (0 < x ∧ 0 < y) ↔ -2 * x * y < 0 ∧ 0 < x * c₁ + y * c₂ := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hsq, hpast⟩
    have hprod : 0 < x * y := by linarith
    rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso; nlinarith

private lemma marginally_pos_iff {x y c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ((x = 0 ∧ 0 < y) ∨ (0 < x ∧ y = 0)) ↔
      (-2 * x * y = 0 ∧ ¬(x = 0 ∧ y = 0)) ∧ 0 < x * c₁ + y * c₂ := by
  constructor
  · rintro (⟨rfl, h2⟩ | ⟨h1, rfl⟩)
    · refine ⟨⟨by ring, fun ⟨_, h2'⟩ ↦ h2.ne' h2'⟩, by simpa using mul_pos h2 hc₂⟩
    · refine ⟨⟨by ring, fun ⟨h1', _⟩ ↦ h1.ne' h1'⟩, by simpa using mul_pos h1 hc₁⟩
  · rintro ⟨⟨hsq, hne⟩, hpast⟩
    have hmul0 : x * y = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with rfl | rfl
    · refine Or.inl ⟨rfl, ?_⟩
      have h2ne : y ≠ 0 := fun hy ↦ hne ⟨rfl, hy⟩
      rcases lt_or_gt_of_ne h2ne with hlt | hgt
      · exfalso; simp only [zero_mul, zero_add] at hpast; nlinarith
      · exact hgt
    · refine Or.inr ⟨?_, rfl⟩
      have h1ne : x ≠ 0 := fun hx ↦ hne ⟨hx, rfl⟩
      rcases lt_or_gt_of_ne h1ne with hlt | hgt
      · exfalso; simp only [zero_mul, add_zero] at hpast; nlinarith
      · exact hgt

private lemma weakly_pos_iff {x y c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (0 ≤ x ∧ 0 ≤ y ∧ 0 < x ^ 2 + y ^ 2) ↔
      ((-2 * x * y ≤ 0 ∧ 0 < x ^ 2 + y ^ 2) ∧ 0 < x * c₁ + y * c₂) := by
  constructor
  · rintro ⟨h1, h2, hpos⟩
    refine ⟨⟨by nlinarith, hpos⟩, ?_⟩
    rcases lt_or_eq_of_le h1 with h1gt | rfl
    · nlinarith
    · have h2gt : 0 < y := by
        rcases lt_or_eq_of_le h2 with h2gt | rfl
        · exact h2gt
        · exfalso; norm_num at hpos
      nlinarith
  · rintro ⟨⟨hsq, hpos⟩, hpast⟩
    have hmul : 0 ≤ x * y := by linarith
    rcases mul_nonneg_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2, hpos⟩
    · exfalso; nlinarith

/-- **Causal characterization (future trapped, L836)**:
`ψ` is future trapped iff `H` is everywhere timelike and future-pointing. -/
theorem isFutureTrapped_iff_timelike_future
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsFutureTrapped I_S ψ ↔
      ∀ p : S,
        IsTimelikeVector (minkowskiMetric E) (ψ p)
            (meanCurvatureVec I_S (minkowskiMetric E) ψ p) ∧
          minkowskiMetric E (ψ p) (meanCurvatureVec I_S (minkowskiMetric E) ψ p)
            ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) < 0 := by
  refine forall_congr' fun p ↦ ?_
  obtain ⟨hc2, hc1⟩ := null_frame_time_pos hψ hcone p
  rw [isTimelikeVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
    minkowskiMetric_meanCurvatureVec_timeVec hdim hψ hcone p]
  simpa only [neg_lt_zero, neg_pos, mul_neg, neg_mul, ← neg_add, neg_neg, add_comm] using
    trapped_pos_iff (x := -nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p)
      (y := -nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p) hc1 hc2

/-- **Causal characterization (past trapped, L836)**:
`ψ` is past trapped iff `H` is everywhere timelike and past-pointing. -/
theorem isPastTrapped_iff_timelike_past
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsPastTrapped I_S ψ ↔
      ∀ p : S,
        IsTimelikeVector (minkowskiMetric E) (ψ p)
            (meanCurvatureVec I_S (minkowskiMetric E) ψ p) ∧
          0 < minkowskiMetric E (ψ p) (meanCurvatureVec I_S (minkowskiMetric E) ψ p)
            ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) := by
  refine forall_congr' fun p ↦ ?_
  obtain ⟨hc2, hc1⟩ := null_frame_time_pos hψ hcone p
  rw [isTimelikeVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
    minkowskiMetric_meanCurvatureVec_timeVec hdim hψ hcone p]
  exact trapped_pos_iff hc1 hc2

/-- **Causal characterization (trapped, L836)**:
`ψ` is trapped iff `H` is everywhere timelike. -/
theorem isTrapped_iff_timelike (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsTrapped I_S ψ ↔
      ∀ p : S, IsTimelikeVector (minkowskiMetric E) (ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E) ψ p) := by
  by_cases hn : Module.finrank ℝ E_S = 0
  · constructor
    · rintro (h | h) p
      · have := (h p).1
        rw [nullExpansion_eq_zero_of_finrank_zero hn] at this
        exact absurd this (lt_irrefl 0)
      · have := (h p).1
        rw [nullExpansion_eq_zero_of_finrank_zero hn] at this
        exact absurd this (lt_irrefl 0)
    · intro h
      left; intro p
      have hp := h p
      rw [isTimelikeVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
        nullExpansion_eq_zero_of_finrank_zero hn] at hp
      norm_num at hp
  · have hn_pos : 0 < Module.finrank ℝ E_S := Nat.pos_of_ne_zero hn
    have hso := coro_prop_shapeoperators I_S hψ hcone hn_pos
    rw [isTrapped_iff]
    constructor
    · rintro (hf | hp) p
      · exact ((isFutureTrapped_iff_timelike_future hdim hψ hcone).mp hf p).1
      · exact ((isPastTrapped_iff_timelike_past hdim hψ hcone).mp hp p).1
    · intro h
      right; intro p
      have hp := h p
      rw [isTimelikeVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
        hso.2.2.1 p] at hp
      exact ⟨by linarith [hso.2.2.1 p], by linarith⟩

/-- **Causal characterization (future marginally trapped, L837)**:
`ψ` is future marginally trapped iff `H` is everywhere null and future-pointing. -/
theorem isFutureMarginallyTrapped_iff_null_future
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsFutureMarginallyTrapped I_S ψ ↔
      ∀ p : S,
        IsLightlikeVector (minkowskiMetric E) (ψ p)
            (meanCurvatureVec I_S (minkowskiMetric E) ψ p) ∧
          minkowskiMetric E (ψ p) (meanCurvatureVec I_S (minkowskiMetric E) ψ p)
            ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) < 0 := by
  refine forall_congr' fun p ↦ ?_
  obtain ⟨hc2, hc1⟩ := null_frame_time_pos hψ hcone p
  rw [isLightlikeVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
    minkowskiMetric_meanCurvatureVec_timeVec hdim hψ hcone p, ne_eq,
    meanCurvatureVec_eq_zero_iff_nullExpansion hdim hψ hcone p]
  simpa only [neg_eq_zero, neg_pos, neg_lt_zero, mul_neg, neg_mul, neg_neg, ← neg_add,
    add_comm] using
    marginally_pos_iff (x := -nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p)
      (y := -nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p) hc1 hc2

/-- **Causal characterization (past marginally trapped, L837)**:
`ψ` is past marginally trapped iff `H` is everywhere null and past-pointing. -/
theorem isPastMarginallyTrapped_iff_null_past
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsPastMarginallyTrapped I_S ψ ↔
      ∀ p : S,
        IsLightlikeVector (minkowskiMetric E) (ψ p)
            (meanCurvatureVec I_S (minkowskiMetric E) ψ p) ∧
          0 < minkowskiMetric E (ψ p) (meanCurvatureVec I_S (minkowskiMetric E) ψ p)
            ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) := by
  refine forall_congr' fun p ↦ ?_
  obtain ⟨hc2, hc1⟩ := null_frame_time_pos hψ hcone p
  rw [isLightlikeVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
    minkowskiMetric_meanCurvatureVec_timeVec hdim hψ hcone p, ne_eq,
    meanCurvatureVec_eq_zero_iff_nullExpansion hdim hψ hcone p]
  exact marginally_pos_iff hc1 hc2

/-- **Causal characterization (marginally trapped, L837)**:
`ψ` is marginally trapped iff `H` is everywhere null. -/
theorem isMarginallyTrapped_iff_null (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsMarginallyTrapped I_S ψ ↔
      ∀ p : S, IsLightlikeVector (minkowskiMetric E) (ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E) ψ p) := by
  by_cases hn : Module.finrank ℝ E_S = 0
  · constructor
    · rintro (h | h) p
      · rcases h p with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;>
          rw [nullExpansion_eq_zero_of_finrank_zero hn] at hlt <;> exact absurd hlt (lt_irrefl 0)
      · rcases h p with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;>
          rw [nullExpansion_eq_zero_of_finrank_zero hn] at hlt <;> exact absurd hlt (lt_irrefl 0)
    · intro h
      left; intro p
      have hne := ((isLightlikeVector_iff _ _ _).mp (h p)).2
      exfalso
      exact hne ((meanCurvatureVec_eq_zero_iff_nullExpansion hdim hψ hcone p).mpr
        ⟨nullExpansion_eq_zero_of_finrank_zero hn _ _ _,
         nullExpansion_eq_zero_of_finrank_zero hn _ _ _⟩)
  · have hn_pos : 0 < Module.finrank ℝ E_S := Nat.pos_of_ne_zero hn
    have hso := coro_prop_shapeoperators I_S hψ hcone hn_pos
    rw [isMarginallyTrapped_iff]
    constructor
    · rintro (hf | hp) p
      · exact ((isFutureMarginallyTrapped_iff_null_future hdim hψ hcone).mp hf p).1
      · exact ((isPastMarginallyTrapped_iff_null_past hdim hψ hcone).mp hp p).1
    · intro h
      right; intro p
      have hp := h p
      rw [isLightlikeVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
        hso.2.2.1 p] at hp
      right
      exact ⟨by linarith [hso.2.2.1 p], by linarith [hp.1]⟩

/-- **Causal characterization (future weakly trapped, L838)**:
`ψ` is future weakly trapped iff `H` is everywhere causal and future-pointing. -/
theorem isFutureWeaklyTrapped_iff_causal_future
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsFutureWeaklyTrapped I_S ψ ↔
      ∀ p : S,
        IsCausalVector (minkowskiMetric E) (ψ p)
            (meanCurvatureVec I_S (minkowskiMetric E) ψ p) ∧
          minkowskiMetric E (ψ p) (meanCurvatureVec I_S (minkowskiMetric E) ψ p)
            ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) < 0 := by
  refine forall_congr' fun p ↦ ?_
  obtain ⟨hc2, hc1⟩ := null_frame_time_pos hψ hcone p
  rw [isCausalVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
    minkowskiMetric_meanCurvatureVec_timeVec hdim hψ hcone p,
    meanCurvatureVec_ne_zero_iff_sum_sq_pos hdim hψ hcone p]
  simpa only [neg_nonneg, neg_lt_zero, neg_pos, neg_sq, mul_neg, neg_mul, neg_neg, ← neg_add,
    add_comm] using
    weakly_pos_iff (x := -nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullXi ψ) p)
      (y := -nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p) hc1 hc2

/-- **Causal characterization (past weakly trapped, L838)**:
`ψ` is past weakly trapped iff `H` is everywhere causal and past-pointing. -/
theorem isPastWeaklyTrapped_iff_causal_past
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsPastWeaklyTrapped I_S ψ ↔
      ∀ p : S,
        IsCausalVector (minkowskiMetric E) (ψ p)
            (meanCurvatureVec I_S (minkowskiMetric E) ψ p) ∧
          0 < minkowskiMetric E (ψ p) (meanCurvatureVec I_S (minkowskiMetric E) ψ p)
            ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) := by
  refine forall_congr' fun p ↦ ?_
  obtain ⟨hc2, hc1⟩ := null_frame_time_pos hψ hcone p
  rw [isCausalVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
    minkowskiMetric_meanCurvatureVec_timeVec hdim hψ hcone p,
    meanCurvatureVec_ne_zero_iff_sum_sq_pos hdim hψ hcone p]
  exact weakly_pos_iff hc1 hc2

/-- **Causal characterization (weakly trapped, L838)**:
`ψ` is weakly trapped iff `H` is everywhere causal. -/
theorem isWeaklyTrapped_iff_causal (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) :
    IsWeaklyTrapped I_S ψ ↔
      ∀ p : S, IsCausalVector (minkowskiMetric E) (ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E) ψ p) := by
  by_cases hn : Module.finrank ℝ E_S = 0
  · constructor
    · rintro (h | h) p
      · have hpos := (h p).2.2
        rw [nullExpansion_eq_zero_of_finrank_zero hn, nullExpansion_eq_zero_of_finrank_zero hn]
          at hpos
        norm_num at hpos
      · have hpos := (h p).2.2
        rw [nullExpansion_eq_zero_of_finrank_zero hn, nullExpansion_eq_zero_of_finrank_zero hn]
          at hpos
        norm_num at hpos
    · intro h
      left; intro p
      have hne := ((isCausalVector_iff _ _ _).mp (h p)).2
      exfalso
      exact hne ((meanCurvatureVec_eq_zero_iff_nullExpansion hdim hψ hcone p).mpr
        ⟨nullExpansion_eq_zero_of_finrank_zero hn _ _ _,
         nullExpansion_eq_zero_of_finrank_zero hn _ _ _⟩)
  · have hn_pos : 0 < Module.finrank ℝ E_S := Nat.pos_of_ne_zero hn
    have hso := coro_prop_shapeoperators I_S hψ hcone hn_pos
    rw [isWeaklyTrapped_iff]
    constructor
    · rintro (hf | hp) p
      · exact ((isFutureWeaklyTrapped_iff_causal_future hdim hψ hcone).mp hf p).1
      · exact ((isPastWeaklyTrapped_iff_causal_past hdim hψ hcone).mp hp p).1
    · intro h
      right; intro p
      have hp := h p
      rw [isCausalVector_iff, minkowskiMetric_meanCurvatureVec_self_eq hdim hψ hcone p,
        hso.2.2.1 p] at hp
      refine ⟨by linarith [hso.2.2.1 p], by linarith [hp.1], ?_⟩
      rw [hso.2.2.1 p]; positivity

end MeanCurvatureAndCausal

section TrappedCorollariesAndScal

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma not_isFutureTrapped {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 0 < Module.finrank ℝ E_S) [Nonempty S] :
    ¬ IsFutureTrapped I_S ψ := by
  intro hf
  obtain ⟨p⟩ := ‹Nonempty S›
  have h1 := (coro_prop_shapeoperators I_S hψ hcone hn).2.2.1 p
  linarith [(hf p).1]

private lemma not_isFutureMarginallyTrapped {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 0 < Module.finrank ℝ E_S) [Nonempty S] :
    ¬ IsFutureMarginallyTrapped I_S ψ := by
  intro hf
  obtain ⟨p⟩ := ‹Nonempty S›
  have h1 := (coro_prop_shapeoperators I_S hψ hcone hn).2.2.1 p
  rcases hf p with ⟨h0, _⟩ | ⟨hlt, _⟩ <;> linarith

private lemma not_isFutureWeaklyTrapped {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 0 < Module.finrank ℝ E_S) [Nonempty S] :
    ¬ IsFutureWeaklyTrapped I_S ψ := by
  intro hf
  obtain ⟨p⟩ := ‹Nonempty S›
  have h1 := (coro_prop_shapeoperators I_S hψ hcone hn).2.2.1 p
  linarith [(hf p).1]

/-- **Corollary 4.something (`\label{corollary:trapped}`, L842–854)**:
For a spacelike submanifold `ψ : S → Λ⁺ ⊂ L^{n+2}` (`n > 0`) with `u = -⟨ψ, e₁⟩`:
`(a)` `ψ` is (necessarily past) trapped iff `2 u Δu - n (1 + ‖∇u‖²) > 0` everywhere;
`(b)` `ψ` is (necessarily past) marginally trapped iff `2 u Δu - n (1 + ‖∇u‖²) = 0` everywhere;
`(c)` `ψ` is (necessarily past) weakly trapped iff `2 u Δu - n (1 + ‖∇u‖²) ≥ 0` everywhere. -/
theorem corollary_trapped [Nonempty S] {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 0 < Module.finrank ℝ E_S) :
    let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
    let n : ℝ := (Module.finrank ℝ E_S : ℝ)
    ((IsTrapped I_S ψ ↔ IsPastTrapped I_S ψ) ∧
      (IsPastTrapped I_S ψ ↔ ∀ p, 0 < 2 * u p * laplaceBeltrami I_S u p -
        n * (1 + ‖mgradient I_S u p‖ ^ 2))) ∧
    ((IsMarginallyTrapped I_S ψ ↔ IsPastMarginallyTrapped I_S ψ) ∧
      (IsPastMarginallyTrapped I_S ψ ↔ ∀ p, 2 * u p * laplaceBeltrami I_S u p -
        n * (1 + ‖mgradient I_S u p‖ ^ 2) = 0)) ∧
    ((IsWeaklyTrapped I_S ψ ↔ IsPastWeaklyTrapped I_S ψ) ∧
      (IsPastWeaklyTrapped I_S ψ ↔ ∀ p, 0 ≤ 2 * u p * laplaceBeltrami I_S u p -
        n * (1 + ‖mgradient I_S u p‖ ^ 2))) := by
  intro u n
  have hso := coro_prop_shapeoperators I_S hψ hcone hn
  have hu_pos : ∀ p, 0 < u p := fun p ↦ by
    have h := ((mem_futureLightCone E).mp (hcone p)).2
    simpa [u, minkowskiBilinCLM_apply, minkowskiTimeVec_def] using h
  have hden : ∀ p, 0 < 2 * n * u p ^ 2 := fun p ↦
    mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hn)) (sq_pos_of_pos (hu_pos p))
  have heta : ∀ p, nullExpansion I_S (minkowskiMetric E) ψ (minkowskiNullEta I_S ψ) p =
      (2 * u p * laplaceBeltrami I_S u p - n * (1 + ‖mgradient I_S u p‖ ^ 2)) /
        (2 * n * u p ^ 2) := fun p ↦ by
    rw [hso.2.2.2 p]; dsimp only [u, n]; ring
  refine ⟨⟨⟨(or_iff_right (not_isFutureTrapped hψ hcone hn)).mp, Or.inr⟩, ?_⟩,
      ⟨⟨(or_iff_right (not_isFutureMarginallyTrapped hψ hcone hn)).mp, Or.inr⟩, ?_⟩,
      ⟨⟨(or_iff_right (not_isFutureWeaklyTrapped hψ hcone hn)).mp, Or.inr⟩, ?_⟩⟩
  · refine forall_congr' fun p ↦ ?_
    rw [heta p, hso.2.2.1 p, div_pos_iff_of_pos_right (hden p)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨one_pos, h⟩⟩
  · refine forall_congr' fun p ↦ ?_
    rw [heta p, hso.2.2.1 p, div_eq_zero_iff]
    refine ⟨?_, fun h ↦ Or.inr ⟨one_pos, Or.inl h⟩⟩
    rintro (⟨h1, _⟩ | ⟨_, h2 | hd⟩)
    · linarith
    · exact h2
    · exact absurd hd (hden p).ne'
  · refine forall_congr' fun p ↦ ?_
    rw [heta p, hso.2.2.1 p, div_nonneg_iff]
    constructor
    · rintro ⟨_, h2, _⟩
      rcases h2 with ⟨hnum, _⟩ | ⟨hnum, hd⟩
      · exact hnum
      · exact absurd hd (by linarith [hden p])
    · intro hnum
      refine ⟨zero_le_one, Or.inl ⟨hnum, (hden p).le⟩, by positivity⟩

/-- **Scalar curvature formula (`\label{remark_scal}`, L858–864)**:
`Scal_S = n (n - 1) ⟨H, H⟩ = -((n - 1) (2 u Δu - n (1 + ‖∇u‖²)) / u²)`. -/
theorem eq_scal_u (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 0 < Module.finrank ℝ E_S) (p : S) :
    let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
    let n : ℝ := (Module.finrank ℝ E_S : ℝ)
    let H := meanCurvatureVec I_S (minkowskiMetric E) ψ p
    (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p =
        n * (n - 1) * minkowskiMetric E (ψ p) H H ∧
      (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p =
        -((n - 1) * (2 * u p * laplaceBeltrami I_S u p -
            n * (1 + ‖mgradient I_S u p‖ ^ 2)) / u p ^ 2) := by
  intro u n H
  have hnf := coro_prop_null_frame I_S hψ hcone
  have hxi_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E) (ψ q) (minkowskiNullXi ψ q)) p :=
    (hnf.1 p).mdifferentiableAt (by simp)
  have hscal := scalarCurvature_eq_finrank_mul_meanCurvatureVec_minkowski hdim hψ hxi_diff
    (Filter.Eventually.of_forall hnf.2.2.1) (hnf.2.2.2.1 p) (hnf.2.2.2.2.1 p)
    (hnf.2.2.2.2.2.1 p) (hnf.2.2.2.2.2.2.1 p) (shapeOp_minkowskiNullXi I_S hψ p)
  refine ⟨hscal, ?_⟩
  rw [hscal, (eq_mcv_sq hdim hψ hcone hn p).2]
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hu_pos : 0 < u p := by
    have h := ((mem_futureLightCone E).mp (hcone p)).2
    simpa [u, minkowskiBilinCLM_apply, minkowskiTimeVec_def] using h
  have hu_ne : u p ≠ 0 := hu_pos.ne'
  dsimp only [u, n] at *
  field_simp [hn_ne, hu_ne]

/-- **Scalar curvature characterization of trapped submanifolds (`remark_scal` (a), L867)**:
for `2 ≤ n`, `ψ : S → Λ⁺` is (necessarily past) trapped iff `Scal_S < 0` everywhere. -/
theorem remark_scal_trapped (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 2 ≤ Module.finrank ℝ E_S) :
    (IsTrapped I_S ψ ↔ IsPastTrapped I_S ψ) ∧
      (IsPastTrapped I_S ψ ↔
        ∀ p : S, (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p < 0) := by
  rcases isEmpty_or_nonempty S with hE | hNE
  · simp
  · have hn_pos : 0 < Module.finrank ℝ E_S := by omega
    have h1 : IsTrapped I_S ψ ↔ IsPastTrapped I_S ψ :=
      (corollary_trapped hψ hcone hn_pos).1.1
    refine ⟨h1, ?_⟩
    rw [(corollary_trapped hψ hcone hn_pos).1.2]
    refine forall_congr' fun p ↦ ?_
    rw [(eq_scal_u hdim hψ hcone hn_pos p).2]
    have hn1 : (0 : ℝ) < (Module.finrank ℝ E_S : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Module.finrank ℝ E_S := by exact_mod_cast hn
      linarith
    have hu_pos : 0 < (-minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E)) ^ 2 := by
      have h := ((mem_futureLightCone E).mp (hcone p)).2
      have h' : 0 < -minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E) := by
        simpa [minkowskiBilinCLM_apply, minkowskiTimeVec_def] using h
      exact sq_pos_of_pos h'
    constructor
    · intro hnum
      exact neg_lt_zero.mpr (div_pos (mul_pos hn1 hnum) hu_pos)
    · intro hneg
      have hdiv : 0 < ((Module.finrank ℝ E_S : ℝ) - 1) *
          (2 * (-minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E)) *
              laplaceBeltrami I_S
                (fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)) p -
            (Module.finrank ℝ E_S : ℝ) *
              (1 + ‖mgradient I_S
                (fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)) p‖ ^ 2)) /
          (-minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E)) ^ 2 := by linarith
      have hmul := (div_pos_iff_of_pos_right hu_pos).mp hdiv
      exact (mul_pos_iff_of_pos_left hn1).mp hmul

/-- **Scalar curvature characterization of marginally trapped submanifolds (`remark_scal` (b),
L869)**: for `2 ≤ n`, `ψ : S → Λ⁺` is (necessarily past) marginally trapped iff `Scal_S = 0`
everywhere. -/
theorem remark_scal_marginallyTrapped (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 2 ≤ Module.finrank ℝ E_S) :
    (IsMarginallyTrapped I_S ψ ↔ IsPastMarginallyTrapped I_S ψ) ∧
      (IsPastMarginallyTrapped I_S ψ ↔
        ∀ p : S, (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p = 0) := by
  rcases isEmpty_or_nonempty S with hE | hNE
  · simp
  · have hn_pos : 0 < Module.finrank ℝ E_S := by omega
    have h1 : IsMarginallyTrapped I_S ψ ↔ IsPastMarginallyTrapped I_S ψ :=
      (corollary_trapped hψ hcone hn_pos).2.1.1
    refine ⟨h1, ?_⟩
    rw [(corollary_trapped hψ hcone hn_pos).2.1.2]
    refine forall_congr' fun p ↦ ?_
    rw [(eq_scal_u hdim hψ hcone hn_pos p).2]
    have hn1 : (Module.finrank ℝ E_S : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ Module.finrank ℝ E_S := by exact_mod_cast hn
      linarith
    have hu_ne : (-minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E)) ^ 2 ≠ 0 := by
      have h := ((mem_futureLightCone E).mp (hcone p)).2
      have h' : 0 < -minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E) := by
        simpa [minkowskiBilinCLM_apply, minkowskiTimeVec_def] using h
      exact pow_ne_zero 2 h'.ne'
    simp only [neg_eq_zero, div_eq_zero_iff, mul_eq_zero, hn1, hu_ne, false_or, or_false]

/-- **Scalar curvature characterization of weakly trapped submanifolds (`remark_scal` (c), L870)**:
for `2 ≤ n`, `ψ : S → Λ⁺` is (necessarily past) weakly trapped iff `Scal_S ≤ 0` everywhere. -/
theorem remark_scal_weaklyTrapped (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 2 ≤ Module.finrank ℝ E_S) :
    (IsWeaklyTrapped I_S ψ ↔ IsPastWeaklyTrapped I_S ψ) ∧
      (IsPastWeaklyTrapped I_S ψ ↔
        ∀ p : S, (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p ≤ 0) := by
  rcases isEmpty_or_nonempty S with hE | hNE
  · simp
  · have hn_pos : 0 < Module.finrank ℝ E_S := by omega
    have h1 : IsWeaklyTrapped I_S ψ ↔ IsPastWeaklyTrapped I_S ψ :=
      (corollary_trapped hψ hcone hn_pos).2.2.1
    refine ⟨h1, ?_⟩
    rw [(corollary_trapped hψ hcone hn_pos).2.2.2]
    refine forall_congr' fun p ↦ ?_
    rw [(eq_scal_u hdim hψ hcone hn_pos p).2]
    have hn1 : (0 : ℝ) < (Module.finrank ℝ E_S : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Module.finrank ℝ E_S := by exact_mod_cast hn
      linarith
    have hu_pos : 0 < (-minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E)) ^ 2 := by
      have h := ((mem_futureLightCone E).mp (hcone p)).2
      have h' : 0 < -minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E) := by
        simpa [minkowskiBilinCLM_apply, minkowskiTimeVec_def] using h
      exact sq_pos_of_pos h'
    constructor
    · intro hnum
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg hn1.le hnum) hu_pos.le)
    · intro hle
      have hdiv : 0 ≤ ((Module.finrank ℝ E_S : ℝ) - 1) *
          (2 * (-minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E)) *
              laplaceBeltrami I_S
                (fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)) p -
            (Module.finrank ℝ E_S : ℝ) *
              (1 + ‖mgradient I_S
                (fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)) p‖ ^ 2)) /
          (-minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E)) ^ 2 := by linarith
      have hmul := (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
      exact (mul_nonneg_iff_of_pos_left hn1).mp hmul

/-- **Non-scalar-flat `Scal ≥ 0` observation (L874)**:
no weakly trapped immersion `ψ : S → Λ⁺ ⊂ L^{n+2}` (`n ≥ 2`) exists when `Scal_S ≥ 0` everywhere
and `Scal_S` is not identically zero. -/
theorem not_weaklyTrapped_of_nonneg_scalarCurvature_ne_zero
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ q, ψ q ∈ futureLightCone E) (hn : 2 ≤ Module.finrank ℝ E_S)
    (hscal_nn : ∀ p : S, 0 ≤ (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p)
    (hscal_ne : ∃ p : S, (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p ≠ 0) :
    ¬ IsWeaklyTrapped I_S ψ := by
  intro hwt
  obtain ⟨p, hp⟩ := hscal_ne
  have hle := ((remark_scal_weaklyTrapped hdim hψ hcone hn).2.mp
    ((remark_scal_weaklyTrapped hdim hψ hcone hn).1.mp hwt)) p
  exact hp (le_antisymm hle (hscal_nn p))

end TrappedCorollariesAndScal

section WithMetricBridge

private lemma scalarCurvature_withMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [T2Space (WithMetric g)] (x : WithMetric g) :
    (CovariantDerivative.leviCivitaConnection I (WithMetric g)).scalarCurvature x =
      g.scalarCurvature x.ofWithMetric := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hiso : IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) := by
    refine ⟨WithMetric.contMDiff_ofWithMetric, ?_, ?_⟩
    · intro y
      rw [WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · intro y v w
      rw [WithMetric.inner_def]
      rfl
  rw [← hiso.scalarCurvature_map x]
  exact (g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x.ofWithMetric).symm

private lemma riemannianMetric_eq_of_inner_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (g₁ g₂ : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (h : ∀ x v w, g₁.inner x v w = g₂.inner x v w) :
    g₁ = g₂ := by
  cases g₁; cases g₂; congr 1; funext x; ext v w; exact h x v w

private lemma ofIsContMDiffRiemannianBundle_toRiemannianMetric_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    RiemannianBundle.g =
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).toRiemannianMetric :=
  riemannianMetric_eq_of_inner_eq _ _ fun x v w ↦ by
    exact (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
      (IB := I) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y) x v w).symm

/-- Conformally rescaled Riemannian metric `λ² g` on `(S, g)`. -/
def conformalSqMetric
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p) :
    ContMDiffRiemannianMetric I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I_S) (n := ∞) (F := E_S) (V := fun x : S ↦ TangentSpace I_S x)).rescale
    (fun p ↦ lmb p ^ 2) (hlmb.pow 2) (fun p ↦ sq_pos_of_pos (hlmb_pos p))

/-- Unfolding lemma for `conformalSqMetric`. -/
lemma conformalSqMetric_def
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p) :
    conformalSqMetric I_S hlmb hlmb_pos =
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I_S) (n := ∞) (F := E_S) (V := fun x : S ↦ TangentSpace I_S x)).rescale
        (fun p ↦ lmb p ^ 2) (hlmb.pow 2) (fun p ↦ sq_pos_of_pos (hlmb_pos p)) := by
  rfl

/-- Fiberwise inner product evaluation for `conformalSqMetric`. -/
@[simp]
lemma conformalSqMetric_inner
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p)
    (p : S) (v w : TangentSpace I_S p) :
    (conformalSqMetric I_S hlmb hlmb_pos).inner p v w = lmb p ^ 2 * inner ℝ v w := by
  rw [conformalSqMetric_def, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

private lemma conformal_scalarCurvature_eq_of_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    lmb x ^ 2 * (g.rescale (fun y ↦ lmb y ^ 2) (hlmb.pow 2)
        (fun y ↦ sq_pos_of_pos (hlmb_pos y))).scalarCurvature x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        2 * (n - 1) * (laplaceBeltrami I lmb x / lmb x) -
        (n - 1) * (n - 4) * (‖mgradient I lmb x‖ ^ 2 / lmb x ^ 2) := by
  have hsc := g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection hg x
  have h := lem_conformal_scalarCurvature g hlmb hlmb_pos x
  obtain ⟨_⟩ := inst
  subst hg
  dsimp only at h ⊢
  rwa [hsc] at h

private lemma conformal_scalarCurvature_of_bundle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    lmb x ^ 2 * (conformalSqMetric I hlmb hlmb_pos).scalarCurvature x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        2 * (n - 1) * (laplaceBeltrami I lmb x / lmb x) -
        (n - 1) * (n - 4) * (‖mgradient I lmb x‖ ^ 2 / lmb x ^ 2) :=
  conformal_scalarCurvature_eq_of_eq _
    ofIsContMDiffRiemannianBundle_toRiemannianMetric_eq hlmb hlmb_pos x

private lemma conformal_scalarCurvature_finrank_two_eq_of_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : RiemannianBundle.g = g.toRiemannianMetric)
    (hE : Module.finrank ℝ E = 2)
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x) (x : M) :
    lmb x ^ 2 * (g.rescale (fun y ↦ lmb y ^ 2) (hlmb.pow 2)
        (fun y ↦ sq_pos_of_pos (hlmb_pos y))).scalarCurvature x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        2 * laplaceBeltrami I (fun y ↦ Real.log (lmb y)) x := by
  have hsc := g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection hg x
  have h := (remark_conformal_scalarCurvature_finrank_two g hE hlmb hlmb_pos x).2
  obtain ⟨_⟩ := inst
  subst hg
  rwa [hsc] at h

private lemma conformal_scalarCurvature_finrank_two_of_bundle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hE : Module.finrank ℝ E = 2)
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x) (x : M) :
    lmb x ^ 2 * (conformalSqMetric I hlmb hlmb_pos).scalarCurvature x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        2 * laplaceBeltrami I (fun y ↦ Real.log (lmb y)) x :=
  conformal_scalarCurvature_finrank_two_eq_of_eq _
    ofIsContMDiffRiemannianBundle_toRiemannianMetric_eq hE hlmb hlmb_pos x

private lemma isSpacelikeIsometricImmersion_withMetric_rescale
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : S → ℝ × E} (hψ_sm : ContMDiff I_S 𝓘(ℝ, ℝ × E) ∞ ψ)
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p)
    (hconf : ∀ p (v w : TangentSpace I_S p),
      minkowskiMetric E (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
          (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p w) = lmb p ^ 2 * inner ℝ v w) :
    IsSpacelikeIsometricImmersion I_S (minkowskiMetric E)
      (ψ ∘ (WithMetric.ofWithMetric : WithMetric (conformalSqMetric I_S hlmb hlmb_pos) → S)) := by
  let g_tilde := conformalSqMetric I_S hlmb hlmb_pos
  rw [isSpacelikeIsometricImmersion_iff]
  refine ⟨hψ_sm.comp WithMetric.contMDiff_ofWithMetric, fun x v w ↦ ?_⟩
  rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  dsimp only [Function.comp_def]
  rw [hconf x.ofWithMetric, WithMetric.inner_def, conformalSqMetric_inner]

private lemma scalarCurvature_le_zero_of_weaklyTrapped_conformal
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
    [I_S.Boundaryless] [T2Space S]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim_ge : 2 ≤ Module.finrank ℝ E_S)
    (hcodim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E} (hψ_sm : ContMDiff I_S 𝓘(ℝ, ℝ × E) ∞ ψ)
    (hcone : ∀ p, ψ p ∈ futureLightCone E)
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p)
    (hconf : ∀ p (v w : TangentSpace I_S p),
      minkowskiMetric E (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
          (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p w) = lmb p ^ 2 * inner ℝ v w)
    (hwt : let g_tilde := conformalSqMetric I_S hlmb hlmb_pos
      let _ : T2Space (WithMetric g_tilde) := (WithMetric.homeomorph g_tilde).symm.t2Space
      IsWeaklyTrapped I_S (ψ ∘ (WithMetric.ofWithMetric : WithMetric g_tilde → S))) :
    ∀ p : S, (conformalSqMetric I_S hlmb hlmb_pos).scalarCurvature p ≤ 0 := fun p ↦ by
  let g_tilde := conformalSqMetric I_S hlmb hlmb_pos
  let _ : T2Space (WithMetric g_tilde) := (WithMetric.homeomorph g_tilde).symm.t2Space
  have hψ_iso := isSpacelikeIsometricImmersion_withMetric_rescale hψ_sm hlmb hlmb_pos hconf
  have hcone_w : ∀ x : WithMetric g_tilde, (ψ ∘ WithMetric.ofWithMetric) x ∈ futureLightCone E :=
    fun x ↦ hcone x.ofWithMetric
  have hle := ((remark_scal_weaklyTrapped hcodim hψ_iso hcone_w hdim_ge).2.mp
    ((remark_scal_weaklyTrapped hcodim hψ_iso hcone_w hdim_ge).1.mp hwt))
    (WithMetric.toWithMetric g_tilde p)
  rwa [scalarCurvature_withMetric g_tilde (WithMetric.toWithMetric g_tilde p)] at hle

end WithMetricBridge

section NonexistenceTheorems

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [I_S.Boundaryless] [T2Space S]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 4.9 (parabolic surface case, L875–898)**:
On a non-flat parabolic Riemannian surface `(S, g)` (`dim S = 2`) with nonnegative Gaussian
curvature, there exists no weakly trapped conformal immersion `ψ : S → Λ⁺ ⊂ L⁴` whose conformal
factor `λ` (`ψ^* g_amb = λ² g`) is bounded from above. -/
theorem thm_4_9_parabolic_surface (hdim : Module.finrank ℝ E_S = 2)
    (hcodim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    (hparab : IsParabolic I_S S)
    (hK_nonneg : ∀ (p : S) (e₁ e₂ : TangentSpace I_S p), Orthonormal ℝ ![e₁, e₂] →
      0 ≤ (CovariantDerivative.leviCivitaConnection I_S S).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I_S) p e₁ e₂)
    (hK_ne : ∃ (p : S) (e₁ e₂ : TangentSpace I_S p), Orthonormal ℝ ![e₁, e₂] ∧
      (CovariantDerivative.leviCivitaConnection I_S S).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I_S) p e₁ e₂ ≠ 0)
    {ψ : S → ℝ × E} (hψ_sm : ContMDiff I_S 𝓘(ℝ, ℝ × E) ∞ ψ)
    (hcone : ∀ p, ψ p ∈ futureLightCone E)
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p)
    (hlmb_bdd : BddAbove (Set.range lmb))
    (hconf : ∀ p (v w : TangentSpace I_S p),
      minkowskiMetric E (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
          (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p w) = lmb p ^ 2 * inner ℝ v w) :
    let g_tilde := conformalSqMetric I_S hlmb hlmb_pos
    let _ : T2Space (WithMetric g_tilde) := (WithMetric.homeomorph g_tilde).symm.t2Space
    ¬ IsWeaklyTrapped I_S (ψ ∘ (WithMetric.ofWithMetric : WithMetric g_tilde → S)) := by
  intro g_tilde _ hwt
  have hscal_tilde_le := scalarCurvature_le_zero_of_weaklyTrapped_conformal I_S
    (by omega) hcodim hψ_sm hcone hlmb hlmb_pos hconf hwt
  have hscal_nonneg : ∀ p : S,
      0 ≤ (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p := fun p ↦ by
    have hdimT : Module.finrank ℝ (TangentSpace I_S p) = 2 := by
      rw [finrank_tangentSpace]; exact hdim
    let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I_S p) :=
      (stdOrthonormalBasis ℝ (TangentSpace I_S p)).reindex (finCongr hdimT)
    have horth : Orthonormal ℝ ![b 0, b 1] := by
      have heq : ![b 0, b 1] = b := by ext i; fin_cases i <;> rfl
      rw [heq]; exact b.orthonormal
    have hK := hK_nonneg p (b 0) (b 1) horth
    rw [CovariantDerivative.sectionalCurvature_eq_half_scalarCurvature_of_finrank_two
      hdim p (b 0) (b 1) horth] at hK
    linarith
  obtain ⟨p₀, e₁, e₂, he_orth, hK_p0⟩ := hK_ne
  have hscal_p0_pos :
      0 < (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p₀ := by
    have hsec := CovariantDerivative.sectionalCurvature_eq_half_scalarCurvature_of_finrank_two
      hdim p₀ e₁ e₂ he_orth
    have hnn := hscal_nonneg p₀
    have hne : (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p₀ ≠ 0 := by
      intro hz; rw [hz, zero_div] at hsec; exact hK_p0 hsec
    exact lt_of_le_of_ne hnn hne.symm
  have hconf_eq : ∀ p : S, lmb p ^ 2 * g_tilde.scalarCurvature p =
      (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p -
        2 * laplaceBeltrami I_S (fun q ↦ Real.log (lmb q)) p := fun p ↦
    conformal_scalarCurvature_finrank_two_of_bundle hdim hlmb hlmb_pos p
  have hsub : ∀ p : S, 0 ≤ laplaceBeltrami I_S (fun q ↦ Real.log (lmb q)) p := fun p ↦ by
    have h1 := hconf_eq p
    have h2 : lmb p ^ 2 * g_tilde.scalarCurvature p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hscal_tilde_le p)
    linarith [hscal_nonneg p]
  have hlog_sm : ContMDiff I_S 𝓘(ℝ) 2 (fun q ↦ Real.log (lmb q)) := by
    intro q
    have hlog_at : ContDiffAt ℝ 2 Real.log (lmb q) :=
      Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds (hlmb_pos q).ne')
    exact hlog_at.contMDiffAt.comp q ((hlmb q).of_le (by simp))
  have hlog_bdd : BddAbove (Set.range (fun q ↦ Real.log (lmb q))) := by
    obtain ⟨C, hC⟩ := hlmb_bdd
    have hC_pos : 0 < C := lt_of_lt_of_le (hlmb_pos p₀) (hC ⟨p₀, rfl⟩)
    refine ⟨Real.log C, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact Real.log_le_log (hlmb_pos q) (hC ⟨q, rfl⟩)
  have hconst := hparab.eq_const_of_subharmonic hlog_sm hsub hlog_bdd
  have hfun_eq : (fun q ↦ Real.log (lmb q)) = fun _ ↦ Real.log (lmb p₀) :=
    funext fun q ↦ hconst q p₀
  have hΔ0 : laplaceBeltrami I_S (fun q ↦ Real.log (lmb q)) p₀ = 0 := by
    rw [hfun_eq, laplaceBeltrami_const]
  have h1 := hconf_eq p₀
  rw [hΔ0, mul_zero, sub_zero] at h1
  have h2 : lmb p₀ ^ 2 * g_tilde.scalarCurvature p₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hscal_tilde_le p₀)
  linarith

/-- **Theorem 4.10 (`\label{thm:parab}`, L903–940)**:
On a nonempty parabolic Riemannian manifold `(S, g)` of dimension `2 ≤ n ≤ 4` with nonnegative
scalar curvature, there exists no trapped conformal immersion `ψ : S → Λ⁺ ⊂ L^{n+2}` whose
conformal factor `λ` (`ψ^* g_amb = λ² g`) is bounded from above. -/
theorem thm_4_10_parab [Nonempty S] (hdim_ge : 2 ≤ Module.finrank ℝ E_S)
    (hdim_le : Module.finrank ℝ E_S ≤ 4)
    (hcodim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    (hparab : IsParabolic I_S S)
    (hscal_nn : ∀ p : S, 0 ≤ (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p)
    {ψ : S → ℝ × E} (hψ_sm : ContMDiff I_S 𝓘(ℝ, ℝ × E) ∞ ψ)
    (hcone : ∀ p, ψ p ∈ futureLightCone E)
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p)
    (hlmb_bdd : BddAbove (Set.range lmb))
    (hconf : ∀ p (v w : TangentSpace I_S p),
      minkowskiMetric E (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
          (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p w) = lmb p ^ 2 * inner ℝ v w) :
    let g_tilde := conformalSqMetric I_S hlmb hlmb_pos
    let _ : T2Space (WithMetric g_tilde) := (WithMetric.homeomorph g_tilde).symm.t2Space
    ¬ IsTrapped I_S (ψ ∘ (WithMetric.ofWithMetric : WithMetric g_tilde → S)) := by
  intro g_tilde _ htr
  let _ : T2Space (WithMetric g_tilde) := (WithMetric.homeomorph g_tilde).symm.t2Space
  have hψ_iso := isSpacelikeIsometricImmersion_withMetric_rescale hψ_sm hlmb hlmb_pos hconf
  have hcone_w : ∀ x : WithMetric g_tilde, (ψ ∘ WithMetric.ofWithMetric) x ∈ futureLightCone E :=
    fun x ↦ hcone x.ofWithMetric
  have hscal_tilde_lt : ∀ p : S, g_tilde.scalarCurvature p < 0 := fun p ↦ by
    have hlt := ((remark_scal_trapped hcodim hψ_iso hcone_w hdim_ge).2.mp
      ((remark_scal_trapped hcodim hψ_iso hcone_w hdim_ge).1.mp htr))
      (WithMetric.toWithMetric g_tilde p)
    rwa [scalarCurvature_withMetric g_tilde (WithMetric.toWithMetric g_tilde p)] at hlt
  let n : ℝ := (Module.finrank ℝ E_S : ℝ)
  have hn1 : 0 < n - 1 := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hdim_ge
    linarith
  have hn4 : n - 4 ≤ 0 := by
    have : n ≤ 4 := by dsimp only [n]; exact_mod_cast hdim_le
    linarith
  have hΔ_pos : ∀ p : S, 0 < laplaceBeltrami I_S lmb p := fun p ↦ by
    have hconf_eq := conformal_scalarCurvature_of_bundle hlmb hlmb_pos p
    dsimp only at hconf_eq
    have hlt : lmb p ^ 2 * g_tilde.scalarCurvature p < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos (hlmb_pos p)) (hscal_tilde_lt p)
    have hgrad_le : (n - 1) * (n - 4) * (‖mgradient I_S lmb p‖ ^ 2 / lmb p ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn1.le hn4) (by positivity)
    have hdiv_pos : 0 < 2 * (n - 1) * (laplaceBeltrami I_S lmb p / lmb p) := by
      linarith [hscal_nn p]
    have hq_pos : 0 < laplaceBeltrami I_S lmb p / lmb p :=
      (mul_pos_iff_of_pos_left (mul_pos two_pos hn1)).mp hdiv_pos
    exact (div_pos_iff_of_pos_right (hlmb_pos p)).mp hq_pos
  have hconst := hparab.eq_const_of_subharmonic (hlmb.of_le (by simp))
    (fun p ↦ (hΔ_pos p).le) hlmb_bdd
  obtain ⟨p₀⟩ := ‹Nonempty S›
  have hfun_eq : lmb = fun _ ↦ lmb p₀ := funext fun q ↦ hconst q p₀
  have hΔ0 : laplaceBeltrami I_S lmb p₀ = 0 := by rw [hfun_eq, laplaceBeltrami_const]
  linarith [hΔ_pos p₀]

/-- **Theorem 4.11 (stochastically complete, L949–982)**:
On a connected Hausdorff second-countable stochastically complete Riemannian manifold `(S, g)` of
dimension `2 ≤ n ≤ 4` with `inf_S Scal > 0`, there exists no weakly trapped conformal immersion
`ψ : S → Λ⁺ ⊂ L^{n+2}` whose conformal factor `λ` (`ψ^* g_amb = λ² g`) is bounded from above. -/
theorem thm_4_11_stochastically_complete
    [SecondCountableTopology S] [ConnectedSpace S] [MeasurableSpace S] [BorelSpace S]
    [IsContinuousRiemannianBundle E_S (fun q : S ↦ TangentSpace I_S q)]
    (hdim_ge : 2 ≤ Module.finrank ℝ E_S) (hdim_le : Module.finrank ℝ E_S ≤ 4)
    (hcodim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    (hSC : IsStochasticallyComplete I_S S)
    (hscal_pos : ∃ Sstar : ℝ, 0 < Sstar ∧
      ∀ p : S, Sstar ≤ (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p)
    {ψ : S → ℝ × E} (hψ_sm : ContMDiff I_S 𝓘(ℝ, ℝ × E) ∞ ψ)
    (hcone : ∀ p, ψ p ∈ futureLightCone E)
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p)
    (hlmb_bdd : BddAbove (Set.range lmb))
    (hconf : ∀ p (v w : TangentSpace I_S p),
      minkowskiMetric E (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
          (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p w) = lmb p ^ 2 * inner ℝ v w) :
    let g_tilde := conformalSqMetric I_S hlmb hlmb_pos
    let _ : T2Space (WithMetric g_tilde) := (WithMetric.homeomorph g_tilde).symm.t2Space
    ¬ IsWeaklyTrapped I_S (ψ ∘ (WithMetric.ofWithMetric : WithMetric g_tilde → S)) := by
  intro g_tilde _ hwt
  have hscal_tilde_le := scalarCurvature_le_zero_of_weaklyTrapped_conformal I_S
    hdim_ge hcodim hψ_sm hcone hlmb hlmb_pos hconf hwt
  obtain ⟨Sstar, hSstar_pos, hSstar⟩ := hscal_pos
  let n : ℝ := (Module.finrank ℝ E_S : ℝ)
  have hn1 : 0 < n - 1 := by
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hdim_ge
    linarith
  have hn4 : n - 4 ≤ 0 := by
    have : n ≤ 4 := by dsimp only [n]; exact_mod_cast hdim_le
    linarith
  have hsub : ∀ p : S, (Sstar / (2 * (n - 1))) * lmb p ≤ laplaceBeltrami I_S lmb p := fun p ↦ by
    have hconf_eq := conformal_scalarCurvature_of_bundle hlmb hlmb_pos p
    dsimp only at hconf_eq
    have hle : lmb p ^ 2 * g_tilde.scalarCurvature p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hscal_tilde_le p)
    have hgrad_le : (n - 1) * (n - 4) * (‖mgradient I_S lmb p‖ ^ 2 / lmb p ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn1.le hn4) (by positivity)
    have hdiv_ge : Sstar ≤ 2 * (n - 1) * (laplaceBeltrami I_S lmb p / lmb p) := by
      linarith [hSstar p]
    have hmul_ge : Sstar * lmb p ≤ 2 * (n - 1) * laplaceBeltrami I_S lmb p := by
      have h1 := mul_le_mul_of_nonneg_right hdiv_ge (hlmb_pos p).le
      have hl0 : lmb p ≠ 0 := (hlmb_pos p).ne'
      calc Sstar * lmb p ≤ 2 * (n - 1) * (laplaceBeltrami I_S lmb p / lmb p) * lmb p := h1
        _ = 2 * (n - 1) * laplaceBeltrami I_S lmb p := by field_simp [hl0]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos hn1)]
    linarith
  have hWOY := hasWeakOmoriYauMaxPrinciple_of_isStochasticallyComplete (by omega) hSC
  have hlam : 0 < Sstar / (2 * (n - 1)) := div_pos hSstar_pos (mul_pos two_pos hn1)
  obtain ⟨p₀⟩ := hWOY.nonempty
  have hzero := hWOY.eq_zero_of_nonneg_bddAbove_le_laplaceBeltrami hlam
    (hlmb.of_le (by simp)) (fun p ↦ (hlmb_pos p).le) hlmb_bdd hsub p₀
  exact (hlmb_pos p₀).ne' hzero

end NonexistenceTheorems

section CompleteSurface

/-- **Theorem 4.9 (complete surface case, L899–900)**:
On a complete preconnected non-flat Riemannian surface `(S, g)` (`dim S = 2`) with nonnegative
Gaussian curvature, there exists no weakly trapped conformal immersion `ψ : S → Λ⁺ ⊂ L⁴` whose
conformal factor `λ` (`ψ^* g_amb = λ² g`) is bounded from above. -/
theorem thm_4_9_complete_surface
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S) [I_S.Boundaryless]
    {S : Type*} [MetricSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
    [IsRiemannianManifold I_S S] [CompleteSpace S] [PreconnectedSpace S]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E_S = 2)
    (hcodim : Module.finrank ℝ E = Module.finrank ℝ E_S + 1)
    (hK_nonneg : ∀ (p : S) (e₁ e₂ : TangentSpace I_S p), Orthonormal ℝ ![e₁, e₂] →
      0 ≤ (CovariantDerivative.leviCivitaConnection I_S S).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I_S) p e₁ e₂)
    (hK_ne : ∃ (p : S) (e₁ e₂ : TangentSpace I_S p), Orthonormal ℝ ![e₁, e₂] ∧
      (CovariantDerivative.leviCivitaConnection I_S S).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I_S) p e₁ e₂ ≠ 0)
    {ψ : S → ℝ × E} (hψ_sm : ContMDiff I_S 𝓘(ℝ, ℝ × E) ∞ ψ)
    (hcone : ∀ p, ψ p ∈ futureLightCone E)
    {lmb : S → ℝ} (hlmb : ContMDiff I_S 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ p, 0 < lmb p)
    (hlmb_bdd : BddAbove (Set.range lmb))
    (hconf : ∀ p (v w : TangentSpace I_S p),
      minkowskiMetric E (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
          (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p w) = lmb p ^ 2 * inner ℝ v w) :
    let g_tilde := conformalSqMetric I_S hlmb hlmb_pos
    let _ : T2Space (WithMetric g_tilde) := (WithMetric.homeomorph g_tilde).symm.t2Space
    ¬ IsWeaklyTrapped I_S (ψ ∘ (WithMetric.ofWithMetric : WithMetric g_tilde → S)) :=
  thm_4_9_parabolic_surface I_S hdim hcodim
    (isParabolic_of_complete_surface_nonneg_sectionalCurvature hdim hK_nonneg)
    hK_nonneg hK_ne hψ_sm hcone hlmb hlmb_pos hlmb_bdd hconf

end CompleteSurface

end Papers.arxiv_2508_13852

end
