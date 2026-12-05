module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15425.ContinuousFrames

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Parseval Frame Discretization, Exact Weighted Subsampling, and Operator Tuning

Formalization of finite-dimensional Parseval `μ`-frame characterization via conic hulls of
rank-one outer products, discrete scalability, exact discretization of frame operators, exact
weighted frame subsampling preserving frame bounds, failure of unweighted frame subsampling in
`𝕜²`, positive-definite frame-operator tuning via measure change, and probability-measure /
convex-hull companions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.muFrameMatrix_finset_sum_dirac`, `isMuFrame_of_muFrameMatrix_posDef`.
* `Papers.arxiv_2511_15425.parseval_muFrame_tfae`: equivalence between the identity cone
  condition, Parseval `μ`-frame realization, and finite positive discrete Parseval realization.
* `Papers.arxiv_2511_15425.isDiscretelyScalable_iff_cone_of_nonempty`,
  `isDiscretelyScalable_iff_cone`, `IsMuFrame.isDiscretelyScalable_tfae`: characterization of
  discrete scalability.
* `Papers.arxiv_2511_15425.exists_discrete_muFrameMatrix_eq`,
  `exists_weighted_subframe_same_bounds`: exact finite discretization of the frame operator and
  exact weighted frame subsampling with identical frame bounds.
* `Papers.arxiv_2511_15425.unweightedSubsampleFamily`,
  `unweightedSubsampleFamily_isDiscreteParsevalSeq`,
  `unweightedSubsampleFamily_subsampled_bounds`: strict degradation of optimal frame bounds under
  unweighted subsampling in `𝕜²`.
* `Papers.arxiv_2511_15425.muFrame_with_operator_tfae`, `prob_parseval_muFrame_tfae`,
  `prob_muFrame_with_operator_tfae`: characterization of realizing any prescribed positive
  definite frame operator `F` under positive and probability measures.

## Source correspondence

* `arXiv:2511.15425v1`, Section 6 (`thm:discr_orth`, `eq:cone-condition`,
  `cor:discr_scalability`, `cor:discr_orth`, `cor:discr_subframe`, `ex:unweight_sub`):
  `parseval_muFrame_tfae`, `isDiscretelyScalable_iff_cone_of_nonempty`,
  `isDiscretelyScalable_iff_cone`, `IsMuFrame.isDiscretelyScalable_tfae`,
  `exists_discrete_muFrameMatrix_eq`, `exists_weighted_subframe_same_bounds`,
  `unweightedSubsampleFamily`, `unweightedSubsampleFamily_isDiscreteParsevalSeq`,
  `unweightedSubsampleFamily_subsampled_bounds`.
* `arXiv:2511.15425v1`, Section 6 (`thm:discr_orth_2`, `eq:cone-condition_2`,
  `rem:discr_orth_2`): `muFrame_with_operator_tfae`, `prob_parseval_muFrame_tfae`,
  `prob_muFrame_with_operator_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Function ComplexOrder Matrix MatrixOrder
  InnerProductSpace

/-! ### 1. Discrete Dirac Measures and Positive-Definite Rescaling Infrastructure -/

section Infrastructure

/-- For any finite weighted sum of Dirac measures with nonnegative weights `w`, the frame matrix
`muFrameMatrix` equals the weighted finite sum of rank-one outer products `φ(x_j) φ(x_j)^*`. -/
theorem muFrameMatrix_finset_sum_dirac {Ω 𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (φ : Ω → (Fin n → 𝕜)) (x : Fin N → Ω) (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) :
    muFrameMatrix (∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j)) φ =
      ∑ j : Fin N, w j • rankOneOuter (φ (x j)) := by
  ext k l
  rw [muFrameMatrix_apply]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ φ ω k * star (φ ω l))
        (ENNReal.ofReal (w j) • Measure.dirac (x j)) := fun j _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneOuter_apply, RCLike.real_smul_eq_coe_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac (fun ω ↦ φ ω k * star (φ ω l)) (x j),
    ENNReal.toReal_ofReal (hw j), RCLike.real_smul_eq_coe_mul]

private lemma memLp_finset_sum_dirac_euclid {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {N : ℕ} (w : Fin N → ℝ) (x : Fin N → Ω)
    {E : Type*} [NormedAddCommGroup E] (f : Ω → E) (p : ℝ≥0∞) :
    MemLp f p (∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j)) := by
  have hs : ∀ s : Finset (Fin N),
      MemLp f p (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (x j)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [memLp_measure_zero]
    | insert j s hjs ih =>
      rw [Finset.sum_insert hjs]
      exact MemLp.add_measure ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ih
  exact hs Finset.univ

private lemma isParsevalMuFrame_top_sum_dirac_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) (x : Fin N → Ω) (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (let _ : MeasurableSpace Ω := ⊤;
      IsParsevalMuFrame (𝕜 := 𝕜)
        (∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j)) φ) ↔
      ∑ j : Fin N, w j • rankOneOuter (fun k ↦ φ (x j) k) = 1 := by
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  rw [isParsevalMuFrame_iff_muFrameMatrix_eq_one φ measurable_from_top
    (memLp_finset_sum_dirac_euclid w x φ 2), muFrameMatrix_finset_sum_dirac _ x w hw]

/-- Any measurable `L²` family `φ : Ω → EuclideanSpace 𝕜 (Fin n)` whose frame matrix
`muFrameMatrix μ (fun ω k ↦ φ ω k)` is positive definite is automatically a `μ`-frame. -/
theorem isMuFrame_of_muFrameMatrix_posDef {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hmeas : Measurable φ) (hφ : MemLp φ 2 μ)
    (hpos : (muFrameMatrix μ (fun ω k ↦ φ ω k)).PosDef) :
    IsMuFrame (𝕜 := 𝕜) μ φ := by
  obtain ⟨A, B, hA, hAB, hbounds⟩ := posDef_frame_bounds hpos
  have hcomp : ∀ k : Fin n, MemLp (fun ω ↦ φ ω k) 2 μ := (memLp_piLp_iff).mp hφ
  refine (isMuFrame_iff μ φ).mpr
    ⟨A, B, (isMuFrameWithBounds_iff μ φ A B).mpr ⟨hmeas, hA, hAB, fun v ↦ ?_⟩⟩
  have hmem : MemLp (fun ω ↦ ⟪v, φ ω⟫_𝕜) 2 μ := hφ.const_inner (𝕜 := 𝕜) v
  have hdot := congrArg RCLike.re (dotProduct_muFrameMatrix_mulVec φ hcomp v)
  rw [RCLike.ofReal_re] at hdot
  exact ⟨(memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem,
    hdot ▸ (hbounds v).1, hdot ▸ (hbounds v).2⟩

private lemma filter_pos_weights {Ω E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ}
    (x₀ : Fin M → Ω) (w₀ : Fin M → ℝ) (hw₀ : ∀ i, 0 ≤ w₀ i) (g : Ω → E) :
    ∃ (N : ℕ) (_ : N ≤ M) (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ j, 0 < w j) ∧ ∑ j : Fin N, w j • g (x j) = ∑ i : Fin M, w₀ i • g (x₀ i) := by
  classical
  let s : Finset (Fin M) := Finset.univ.filter fun i ↦ 0 < w₀ i
  let e : Fin s.card ≃ {i // i ∈ s} := s.equivFin.symm
  refine ⟨s.card, (Finset.card_le_univ s).trans_eq (Fintype.card_fin M),
    fun j ↦ x₀ (e j).1, fun j ↦ w₀ (e j).1, fun j ↦ (Finset.mem_filter.mp (e j).2).2, ?_⟩
  calc ∑ j : Fin s.card, w₀ (e j).1 • g (x₀ (e j).1)
      = ∑ p : {i // i ∈ s}, w₀ p.1 • g (x₀ p.1) :=
        Equiv.sum_comp e fun p : {i // i ∈ s} ↦ w₀ p.1 • g (x₀ p.1)
    _ = ∑ i ∈ s, w₀ i • g (x₀ i) := Finset.sum_coe_sort s fun i ↦ w₀ i • g (x₀ i)
    _ = ∑ i : Fin M, w₀ i • g (x₀ i) := by
        refine Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_
        have hw0 : w₀ i = 0 :=
          le_antisymm (not_lt.mp fun hlt ↦ his (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
            (hw₀ i)
        rw [hw0, zero_smul]

private lemma mem_coneHull_image_of_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (s : Set E) {x : E} (hx : x ∈ coneHull s) :
    L x ∈ coneHull (L '' s) := by
  rw [mem_coneHull_iff] at hx ⊢
  exact (Submodule.span_le.mpr fun z hz ↦ Submodule.subset_span ⟨z, hz, rfl⟩ :
    PointedCone.hull ℝ s ≤ PointedCone.comap L (PointedCone.hull ℝ (L '' s))) hx

private noncomputable def conjPosDefEquiv {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜 where
  toFun X := posDefInvSqrt hF * X * posDefInvSqrt hF
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
  invFun Y := posDefSqrt hF * Y * posDefSqrt hF
  left_inv X := by
    calc posDefSqrt hF * (posDefInvSqrt hF * X * posDefInvSqrt hF) * posDefSqrt hF
        = (posDefSqrt hF * posDefInvSqrt hF) * X * (posDefInvSqrt hF * posDefSqrt hF) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [posDefSqrt_mul_posDefInvSqrt, posDefInvSqrt_mul_posDefSqrt,
          Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    calc posDefInvSqrt hF * (posDefSqrt hF * Y * posDefSqrt hF) * posDefInvSqrt hF
        = (posDefInvSqrt hF * posDefSqrt hF) * Y * (posDefSqrt hF * posDefInvSqrt hF) := by
          simp only [Matrix.mul_assoc]
      _ = Y := by rw [posDefInvSqrt_mul_posDefSqrt, posDefSqrt_mul_posDefInvSqrt,
          Matrix.one_mul, Matrix.mul_one]

private noncomputable def rescaleInvSqrt {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) (φ : Ω → EuclideanSpace 𝕜 (Fin n)) (ω : Ω) :
    EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 (posDefInvSqrt hF *ᵥ (φ ω).ofLp)

private lemma conjPosDefEquiv_rankOneOuter {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) (φ : Ω → EuclideanSpace 𝕜 (Fin n)) (ω : Ω) :
    conjPosDefEquiv hF (rankOneOuter (fun k ↦ φ ω k)) =
      rankOneOuter (fun k ↦ rescaleInvSqrt hF φ ω k) :=
  hermitian_mul_rankOneOuter_mul (isHermitian_posDefInvSqrt hF) (φ ω).ofLp

private lemma conjPosDefEquiv_image_range {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    conjPosDefEquiv hF '' (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) =
      Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ rescaleInvSqrt hF φ ω k) := by
  rw [← Set.range_comp]; ext A; simp [Function.comp_def, conjPosDefEquiv_rankOneOuter]

private lemma finrank_span_rescaleInvSqrt {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    Module.finrank 𝕜 (Submodule.span 𝕜
      (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ rescaleInvSqrt hF φ ω k))) =
    Module.finrank 𝕜 (Submodule.span 𝕜
      (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k))) := by
  have hmap : (Submodule.span 𝕜
      (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k))).map (conjPosDefEquiv hF).toLinearMap =
      Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ rescaleInvSqrt hF φ ω k)) := by
    rw [LinearMap.map_span]; simp only [LinearEquiv.coe_coe, conjPosDefEquiv_image_range]
  rw [← hmap, (conjPosDefEquiv hF).finrank_map_eq]

private lemma coneHull_rescaleInvSqrt_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    F ∈ coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) ↔
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ rescaleInvSqrt hF φ ω k)) := by
  let eR := (conjPosDefEquiv hF).restrictScalars ℝ
  have heF : eR F = 1 := posDefInvSqrt_mul_self_mul_posDefInvSqrt hF
  have himg : eR '' (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) =
      Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ rescaleInvSqrt hF φ ω k) :=
    conjPosDefEquiv_image_range hF φ
  constructor
  · intro hmem
    have h := mem_coneHull_image_of_linearMap eR.toLinearMap _ hmem
    simp only [LinearEquiv.coe_coe] at h
    rwa [heF, himg] at h
  · intro hmem
    have h := mem_coneHull_image_of_linearMap eR.symm.toLinearMap _ hmem
    have hsymm1 : eR.symm 1 = F := by rw [← heF, LinearEquiv.symm_apply_apply]
    have himg' : eR.symm '' (eR '' (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k))) =
        Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k) := by ext X; simp
    simp only [LinearEquiv.coe_coe] at h
    rwa [← himg, hsymm1, himg'] at h

private lemma convexHull_rescaleInvSqrt_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    F ∈ convexHull ℝ (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) ↔
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        convexHull ℝ (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ rescaleInvSqrt hF φ ω k)) := by
  let eR := (conjPosDefEquiv hF).restrictScalars ℝ
  have heF : eR F = 1 := posDefInvSqrt_mul_self_mul_posDefInvSqrt hF
  have himg : (eR : Matrix _ _ 𝕜 → Matrix _ _ 𝕜) ''
      (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) =
      Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ rescaleInvSqrt hF φ ω k) :=
    conjPosDefEquiv_image_range hF φ
  have hch := LinearMap.image_convexHull eR.toLinearMap
    (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k))
  simp only [LinearEquiv.coe_coe] at hch
  rw [himg] at hch
  rw [← heF, ← hch, eR.injective.mem_set_image]

private lemma measurable_rescaleInvSqrt_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace Ω] {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef)
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    Measurable (rescaleInvSqrt hF φ) ↔ Measurable φ := by
  let L₁ := (Matrix.toEuclideanLin (posDefInvSqrt hF)).toContinuousLinearMap
  let L₂ := (Matrix.toEuclideanLin (posDefSqrt hF)).toContinuousLinearMap
  have h1 : rescaleInvSqrt hF φ = fun ω ↦ L₁ (φ ω) := rfl
  have h2 : φ = fun ω ↦ L₂ (rescaleInvSqrt hF φ ω) := by
    ext ω k
    change (φ ω).ofLp k = (posDefSqrt hF *ᵥ (posDefInvSqrt hF *ᵥ (φ ω).ofLp)) k
    rw [Matrix.mulVec_mulVec, posDefSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
  exact ⟨fun hm ↦ h2 ▸ L₂.continuous.measurable.comp hm,
    fun hm ↦ h1 ▸ L₁.continuous.measurable.comp hm⟩

private lemma memLp_rescaleInvSqrt_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef)
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    MemLp (rescaleInvSqrt hF φ) 2 μ ↔ MemLp φ 2 μ := by
  let L₁ := (Matrix.toEuclideanLin (posDefInvSqrt hF)).toContinuousLinearMap
  let L₂ := (Matrix.toEuclideanLin (posDefSqrt hF)).toContinuousLinearMap
  have h1 : rescaleInvSqrt hF φ = L₁ ∘ φ := rfl
  have h2 : φ = L₂ ∘ rescaleInvSqrt hF φ := by
    ext ω k
    change (φ ω).ofLp k = (posDefSqrt hF *ᵥ (posDefInvSqrt hF *ᵥ (φ ω).ofLp)) k
    rw [Matrix.mulVec_mulVec, posDefSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
  exact ⟨fun hm ↦ h2 ▸ L₂.comp_memLp' hm, fun hm ↦ h1 ▸ L₁.comp_memLp' hm⟩

private lemma muFrameMatrix_rescaleInvSqrt {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef)
    {φ : Ω → EuclideanSpace 𝕜 (Fin n)} (hφ : MemLp φ 2 μ) :
    muFrameMatrix μ (fun ω k ↦ rescaleInvSqrt hF φ ω k) =
      conjPosDefEquiv hF (muFrameMatrix μ (fun ω k ↦ φ ω k)) := by
  have hcomp : ∀ k : Fin n, MemLp (fun ω ↦ φ ω k) 2 μ := (memLp_piLp_iff).mp hφ
  have hstar (l : Fin n) : MemLp (fun ω ↦ star (φ ω l)) 2 μ :=
    (hcomp l).of_le_mul (c := 1)
      (continuous_star.comp_aestronglyMeasurable (hcomp l).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by rw [norm_star, one_mul])
  have hint (r s : Fin n) : Integrable (fun ω ↦ φ ω r * star (φ ω s)) μ :=
    (hcomp r).integrable_mul (hstar s)
  let A := posDefInvSqrt hF
  have hAherm : A.IsHermitian := isHermitian_posDefInvSqrt hF
  ext p q
  rw [muFrameMatrix_apply]
  have hpt (ω : Ω) :
      rescaleInvSqrt hF φ ω p * star (rescaleInvSqrt hF φ ω q) =
        ∑ s : Fin n, ∑ r : Fin n, A p r * (φ ω r * star (φ ω s)) * A s q := by
    have hmat := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M p q)
      (hermitian_mul_rankOneOuter_mul hAherm (φ ω).ofLp)
    change (A *ᵥ (φ ω).ofLp) p * star ((A *ᵥ (φ ω).ofLp) q) = _
    simpa only [rankOneOuter_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      mul_assoc] using hmat.symm
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun s _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ ((hint r s).const_mul (A p r)).mul_const (A s q)]
  change (∑ s : Fin n, ∫ ω, ∑ r : Fin n, A p r * (φ ω r * star (φ ω s)) * A s q ∂μ) =
    (A * muFrameMatrix μ (fun ω k ↦ φ ω k) * A) p q
  simp only [Matrix.mul_apply, muFrameMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun r _ ↦ ((hint r s).const_mul (A p r)).mul_const (A s q)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

private lemma isMuFrame_and_matrix_eq_iff_parseval_rescale {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef)
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    (IsMuFrame (𝕜 := 𝕜) μ φ ∧ muFrameMatrix μ (fun ω k ↦ φ ω k) = F) ↔
      (MemLp (rescaleInvSqrt hF φ) 2 μ ∧ IsParsevalMuFrame (𝕜 := 𝕜) μ (rescaleInvSqrt hF φ)) := by
  constructor
  · rintro ⟨hfr, hmat⟩
    have hmem : MemLp φ 2 μ := hfr.memLp
    obtain ⟨_, _, hAB⟩ := (isMuFrame_iff μ φ).mp hfr
    have hmem' : MemLp (rescaleInvSqrt hF φ) 2 μ := (memLp_rescaleInvSqrt_iff hF φ).mpr hmem
    have hmeas' : Measurable (rescaleInvSqrt hF φ) :=
      (measurable_rescaleInvSqrt_iff hF φ).mpr hAB.measurable
    refine ⟨hmem', (isParsevalMuFrame_iff_muFrameMatrix_eq_one _ hmeas' hmem').mpr ?_⟩
    rw [muFrameMatrix_rescaleInvSqrt hF hmem, hmat]
    exact posDefInvSqrt_mul_self_mul_posDefInvSqrt hF
  · rintro ⟨hmem', hpars⟩
    have hmeas' : Measurable (rescaleInvSqrt hF φ) := ((isParsevalMuFrame_iff _ _).mp hpars).1
    have hmem : MemLp φ 2 μ := (memLp_rescaleInvSqrt_iff hF φ).mp hmem'
    have hmeas : Measurable φ := (measurable_rescaleInvSqrt_iff hF φ).mp hmeas'
    have hmat1 : muFrameMatrix μ (fun ω k ↦ rescaleInvSqrt hF φ ω k) = 1 :=
      (isParsevalMuFrame_iff_muFrameMatrix_eq_one _ hmeas' hmem').mp hpars
    rw [muFrameMatrix_rescaleInvSqrt hF hmem] at hmat1
    have hmatF : muFrameMatrix μ (fun ω k ↦ φ ω k) = F := by
      have hF1 : conjPosDefEquiv hF F = 1 := posDefInvSqrt_mul_self_mul_posDefInvSqrt hF
      exact (conjPosDefEquiv hF).injective (hmat1.trans hF1.symm)
    exact ⟨isMuFrame_of_muFrameMatrix_posDef hmeas hmem (hmatF ▸ hF), hmatF⟩

end Infrastructure

/-! ### 2. Parseval `μ`-Frame Discretization and Discrete Scalability -/

section ParsevalAndScalability

/-- **Parseval `μ`-frame discretization**: for any family `φ : Ω → EuclideanSpace 𝕜 (Fin n)`
with no assumptions on `Ω`, membership of `I_n` in the conic hull of `{φ_x φ_x^* : x ∈ Ω}` is
equivalent to existence of a positive measure `μ` making `φ ∈ L²(Ω, μ; 𝕜^n)` a Parseval `μ`-frame,
and to existence of a strictly positive discrete measure supported on at most
`dim_𝕜 span_𝕜 {φ_x φ_x^*}` points making `φ` a Parseval frame. -/
theorem parseval_muFrame_tfae {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    let D := Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
    List.TFAE [
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)),
      ∃ (m : MeasurableSpace Ω) (μ : @Measure Ω m),
        MemLp φ 2 μ ∧ IsParsevalMuFrame (𝕜 := 𝕜) μ φ,
      ∃ (N : ℕ) (_ : N ≤ D) (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 < w j) ∧
        (let _ : MeasurableSpace Ω := ⊤;
          IsParsevalMuFrame (𝕜 := 𝕜)
            (∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j)) φ)
    ] := by
  let D := Module.finrank 𝕜
    (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
  have htfae := orthonormal_discretization_tfae (fun k ω ↦ φ ω k)
  have hdim : Module.finrank 𝕜 (Submodule.span 𝕜
      {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ ω k * star (φ ω l)}) = D :=
    (finrank_span_rankOneOuter_eq_finrank_span_prod (fun k ω ↦ φ ω k)).symm
  tfae_have 1 → 3 := by
    intro h1
    obtain ⟨x₀, w₀, hw₀, horth⟩ := (htfae.out 1 3).mp h1
    have hsum0 : ∑ i, w₀ i • rankOneOuter (fun k ↦ φ (x₀ i) k) = 1 := by
      ext k l
      simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneOuter_apply,
        RCLike.real_smul_eq_coe_mul, Matrix.one_apply]
      exact horth k l
    obtain ⟨N, hN_le, x, w, hw_pos, hsum⟩ :=
      filter_pos_weights x₀ w₀ hw₀ (fun ω ↦ rankOneOuter (fun k ↦ φ ω k))
    refine ⟨N, hN_le.trans_eq hdim, x, w, hw_pos, ?_⟩
    exact (isParsevalMuFrame_top_sum_dirac_iff φ x w fun j ↦ (hw_pos j).le).mpr (hsum.trans hsum0)
  tfae_have 3 → 2 := by
    rintro ⟨N, -, x, w, -, hpars⟩
    let m : MeasurableSpace Ω := ⊤
    exact ⟨m, ∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j), hpars.memLp, hpars⟩
  tfae_have 2 → 1 := by
    rintro ⟨m, μ, -, hpars⟩
    let _ : MeasurableSpace Ω := m
    have horth := (orthonormal_iff_isParsevalMuFrame μ φ
      (((isParsevalMuFrame_iff μ φ).mp hpars).1)).mpr hpars
    have h21 := htfae.out 2 1
    exact h21.mp ⟨m, μ, horth.1, horth.2⟩
  tfae_finish

private lemma isDiscretelyScalable_imp_cone {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {φ : Ω → EuclideanSpace 𝕜 (Fin n)} (hscal : IsDiscretelyScalable (𝕜 := 𝕜) φ) :
    (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
      coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) := by
  obtain ⟨x, s, hs_nonneg, hseq⟩ := (isDiscretelyScalable_iff_nonneg φ).mp hscal
  let m : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let μj : ℕ → @Measure Ω ⊤ := fun j ↦ ENNReal.ofReal (s j ^ 2) • Measure.dirac (x j)
  let μ : @Measure Ω ⊤ := Measure.sum μj
  have hpars : IsParsevalMuFrame (𝕜 := 𝕜) μ φ := by
    refine (isParsevalMuFrame_iff μ φ).mpr ⟨measurable_from_top, fun f ↦ ?_⟩
    obtain ⟨hsum_f, htsum_f⟩ := (isDiscreteParsevalSeq_iff _).mp hseq f
    have hterm (j : ℕ) :
        (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μj j) = ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2 := by
      rw [integral_smul_measure, integral_dirac (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2) (x j),
        ENNReal.toReal_ofReal (sq_nonneg (s j)), inner_smul_right, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (hs_nonneg j), mul_pow, smul_eq_mul]
    have hnorm_term (j : ℕ) :
        (∫ ω, ‖‖⟪f, φ ω⟫_𝕜‖ ^ 2‖ ∂μj j) = ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2 := by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hterm j
    have hint : Integrable (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2) μ :=
      MeasureTheory.integrable_sum_measure
        (fun j ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
        (by simpa only [hnorm_term] using hsum_f)
    refine ⟨hint, ?_⟩
    rw [MeasureTheory.integral_sum_measure hint]
    simpa only [hterm] using htsum_f
  have h21 := (parseval_muFrame_tfae φ).out 2 1
  exact h21.mp ⟨m, μ, hpars.memLp, hpars⟩

private lemma cone_imp_isDiscretelyScalable_of_nonempty {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [Nonempty Ω] {φ : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hcone : (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
      coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k))) :
    IsDiscretelyScalable (𝕜 := 𝕜) φ := by
  have h13 := (parseval_muFrame_tfae φ).out 1 3
  obtain ⟨N, -, x, w, hw_pos, hpars⟩ := h13.mp hcone
  let ω₀ : Ω := Classical.arbitrary Ω
  let x' : ℕ → Ω := fun k ↦ if hk : k < N then x ⟨k, hk⟩ else ω₀
  let s' : ℕ → 𝕜 := fun k ↦ if hk : k < N then (Real.sqrt (w ⟨k, hk⟩) : 𝕜) else 0
  refine (isDiscretelyScalable_iff φ).mpr ⟨x', s', (isDiscreteParsevalSeq_iff _).mpr fun f ↦ ?_⟩
  let g : ℕ → ℝ := fun k ↦ ‖⟪f, s' k • φ (x' k)⟫_𝕜‖ ^ 2
  have hg_out : ∀ k ∉ Finset.range N, g k = 0 := fun k hk ↦ by
    have hlt : ¬ k < N := by simpa [Finset.mem_range] using hk
    simp [g, s', hlt]
  refine ⟨summable_of_ne_finset_zero hg_out, ?_⟩
  rw [tsum_eq_sum hg_out, ← Fin.sum_univ_eq_sum_range]
  have hfin (j : Fin N) : g j.1 = w j * ‖⟪f, φ (x j)⟫_𝕜‖ ^ 2 := by
    simp only [g, x', s', j.isLt, ↓reduceDIte, inner_smul_right, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw_pos j).le]
  simp_rw [hfin]
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2)
        (ENNReal.ofReal (w j) • Measure.dirac (x j)) := fun j _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint_eq : (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂
      (∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j))) =
      ∑ j : Fin N, w j * ‖⟪f, φ (x j)⟫_𝕜‖ ^ 2 := by
    rw [integral_finsetSum_measure hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, integral_dirac (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2) (x j),
      ENNReal.toReal_ofReal (hw_pos j).le, smul_eq_mul]
  exact hint_eq.symm.trans (hpars.integral_inner_sq_eq f)

/-- On any nonempty index set `Ω`, discrete scalability of `φ : Ω → EuclideanSpace 𝕜 (Fin n)` is
equivalent to the conic-hull condition `I_n ∈ cone {φ_x φ_x^* : x ∈ Ω}`. -/
theorem isDiscretelyScalable_iff_cone_of_nonempty {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [Nonempty Ω]
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    IsDiscretelyScalable (𝕜 := 𝕜) φ ↔
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) :=
  ⟨isDiscretelyScalable_imp_cone, cone_imp_isDiscretelyScalable_of_nonempty⟩

/-- For positive dimension `n` (`[NeZero n]`), discrete scalability of `φ : Ω → 𝕜^n` is
unconditionally equivalent to `I_n ∈ cone {φ_x φ_x^* : x ∈ Ω}`. -/
theorem isDiscretelyScalable_iff_cone {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    IsDiscretelyScalable (𝕜 := 𝕜) φ ↔
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) := by
  refine ⟨isDiscretelyScalable_imp_cone, fun hcone ↦ ?_⟩
  have : Nonempty Ω := by
    by_contra hempty
    have : IsEmpty Ω := not_nonempty_iff.mp hempty
    have hrng : (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) = ∅ :=
      Set.range_eq_empty _
    rw [hrng, mem_coneHull_iff] at hcone
    have h0 : (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ Submodule.span ℝ (∅ : Set _) :=
      PointedCone.hull_le_span ℝ _ hcone
    rw [Submodule.span_empty, Submodule.mem_bot] at h0
    have hn : 0 < n := NeZero.pos n
    simpa using congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M ⟨0, hn⟩ ⟨0, hn⟩) h0
  exact cone_imp_isDiscretelyScalable_of_nonempty hcone

/-- Any `μ`-frame for a nontrivial Hilbert space `H` must be indexed by a nonempty set `Ω`. -/
theorem IsMuFrame.nonempty {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace H] [Nontrivial H] [MeasurableSpace Ω]
    {μ : Measure Ω} {φ : Ω → H} (hφ : IsMuFrame (𝕜 := 𝕜) μ φ) : Nonempty Ω := by
  obtain ⟨A, B, hAB⟩ := (isMuFrame_iff μ φ).mp hφ
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
  have hpos : 0 < ∫ ω, ‖⟪f₀, φ ω⟫_𝕜‖ ^ 2 ∂μ :=
    lt_of_lt_of_le (mul_pos hAB.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hf₀))) (hAB.lower_le f₀)
  by_contra hempty
  have : IsEmpty Ω := not_nonempty_iff.mp hempty
  rw [Measure.eq_zero_of_isEmpty μ, integral_zero_measure] at hpos
  exact lt_irrefl 0 hpos

/-- Full equivalence of discrete scalability of a `μ`-frame `φ : Ω → 𝕜^n` (`n > 0`) with all
three assertions of `parseval_muFrame_tfae`. -/
theorem IsMuFrame.isDiscretelyScalable_tfae {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hφ : IsMuFrame (𝕜 := 𝕜) μ φ) :
    let D := Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
    List.TFAE [
      IsDiscretelyScalable (𝕜 := 𝕜) φ,
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)),
      ∃ (m : MeasurableSpace Ω) (ν : @Measure Ω m),
        MemLp φ 2 ν ∧ IsParsevalMuFrame (𝕜 := 𝕜) ν φ,
      ∃ (N : ℕ) (_ : N ≤ D) (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 < w j) ∧
        (let _ : MeasurableSpace Ω := ⊤;
          IsParsevalMuFrame (𝕜 := 𝕜)
            (∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j)) φ)
    ] := by
  have : Nontrivial (EuclideanSpace 𝕜 (Fin n)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, fun h ↦ ?_⟩
    simpa using congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v.ofLp ⟨0, NeZero.pos n⟩) h
  have : Nonempty Ω := hφ.nonempty
  have ht := parseval_muFrame_tfae φ
  have h12 := ht.out 1 2
  have h23 := ht.out 2 3
  tfae_have 1 ↔ 2 := isDiscretelyScalable_iff_cone_of_nonempty φ
  tfae_have 2 ↔ 3 := h12
  tfae_have 3 ↔ 4 := h23
  tfae_finish

end ParsevalAndScalability

/-! ### 3. Frame Operator Discretization, Weighted Subsampling, and Unweighted Counterexample -/

section SubsamplingAndCounterexample

/-- **Exact discretization of the frame operator**: for every `μ`-frame `φ : Ω → 𝕜^n`, there exist
`N ≤ dim_𝕜 span_𝕜 {φ_x φ_x^*}`, nodes `x : Fin N → Ω`, and strictly positive weights
`w : Fin N → ℝ` such that `S_φ(μ) = ∑ j, w j • φ(x_j) φ(x_j)^*`. -/
theorem exists_discrete_muFrameMatrix_eq {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hφ : IsMuFrame (𝕜 := 𝕜) μ φ) :
    ∃ (N : ℕ)
      (_ : N ≤ Module.finrank 𝕜
        (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k))))
      (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ j, 0 < w j) ∧
      muFrameMatrix μ (fun ω k ↦ φ ω k) =
        ∑ j : Fin N, w j • rankOneOuter (fun k ↦ φ (x j) k) := by
  let S := muFrameMatrix μ (fun ω k ↦ φ ω k)
  have hS : S.PosDef := posDef_muFrameMatrix_of_isMuFrame hφ
  let ψ := rescaleInvSqrt hS φ
  obtain ⟨hmem_ψ, hpars_ψ⟩ :=
    (isMuFrame_and_matrix_eq_iff_parseval_rescale hS φ).mp ⟨hφ, rfl⟩
  have h23 := (parseval_muFrame_tfae ψ).out 2 3
  obtain ⟨N, hN_le, x, w, hw_pos, hpars_hat⟩ :=
    h23.mp ⟨‹MeasurableSpace Ω›, μ, hmem_ψ, hpars_ψ⟩
  rw [finrank_span_rescaleInvSqrt hS φ] at hN_le
  have hsum_ψ : ∑ j : Fin N, w j • rankOneOuter (fun k ↦ ψ (x j) k) = 1 :=
    (isParsevalMuFrame_top_sum_dirac_iff ψ x w fun j ↦ (hw_pos j).le).mp hpars_hat
  refine ⟨N, hN_le, x, w, hw_pos, ?_⟩
  have hconj := congrArg ((conjPosDefEquiv hS).restrictScalars ℝ).symm hsum_ψ
  have hsymm1 : ((conjPosDefEquiv hS).restrictScalars ℝ).symm 1 = S := by
    change posDefSqrt hS * 1 * posDefSqrt hS = S
    exact posDefSqrt_mul_one_mul_posDefSqrt hS
  rw [map_sum, hsymm1] at hconj
  refine hconj.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [LinearEquiv.map_smul]
  congr 1
  change (conjPosDefEquiv hS).symm (rankOneOuter (fun k ↦ ψ (x j) k)) =
    rankOneOuter (fun k ↦ φ (x j) k)
  rw [← conjPosDefEquiv_rankOneOuter hS φ (x j), LinearEquiv.symm_apply_apply]

/-- **Exact weighted frame subsampling**: for every `μ`-frame `φ : Ω → 𝕜^n` with frame bounds
`A, B`, there exist `N ≤ dim_𝕜 span_𝕜 {φ_x φ_x^*}`, nodes `x : Fin N → Ω`, and positive scaling
weights `s : Fin N → ℝ` (`0 < s j`) such that the finite rescaled family `j ↦ s j • φ (x j)` has
the exact same frame bounds `A, B`. -/
theorem exists_weighted_subframe_same_bounds {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → EuclideanSpace 𝕜 (Fin n)} {A B : ℝ}
    (hφ : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) :
    ∃ (N : ℕ)
      (_ : N ≤ Module.finrank 𝕜
        (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k))))
      (x : Fin N → Ω) (s : Fin N → ℝ),
      (∀ j, 0 < s j) ∧
      IsMuFrameWithBounds (𝕜 := 𝕜) Measure.count (fun j : Fin N ↦ (s j : 𝕜) • φ (x j)) A B ∧
      ∀ f : EuclideanSpace 𝕜 (Fin n),
        A * ‖f‖ ^ 2 ≤ (∑ j : Fin N, ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2) ∧
        (∑ j : Fin N, ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  obtain ⟨N, hN_le, x, w, hw_pos, hS_eq⟩ := exists_discrete_muFrameMatrix_eq hφ.isMuFrame
  let s : Fin N → ℝ := fun j ↦ Real.sqrt (w j)
  have hs_pos : ∀ j, 0 < s j := fun j ↦ Real.sqrt_pos.mpr (hw_pos j)
  have hcomp : ∀ k : Fin n, MemLp (fun ω ↦ φ ω k) 2 μ := (memLp_piLp_iff).mp hφ.memLp
  have hsum_eq (f : EuclideanSpace 𝕜 (Fin n)) :
      (∑ j : Fin N, ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2) = ∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ := by
    have hdot := dotProduct_muFrameMatrix_mulVec φ hcomp f
    rw [hS_eq, Matrix.sum_mulVec, dotProduct_sum] at hdot
    have hterm (j : Fin N) :
        star f.ofLp ⬝ᵥ ((w j • rankOneOuter (fun k ↦ φ (x j) k)) *ᵥ f.ofLp) =
          ((‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul,
        dotProduct_rankOneOuter_mulVec_euclid (φ (x j)) f, inner_smul_right, norm_mul,
        RCLike.norm_ofReal, abs_of_nonneg (hs_pos j).le, mul_pow,
        Real.sq_sqrt (hw_pos j).le, RCLike.ofReal_mul, RCLike.ofReal_pow]
    simp_rw [hterm] at hdot
    rw [← map_sum (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal] at hdot
    exact RCLike.ofReal_injective hdot
  have hf_bounds (f : EuclideanSpace 𝕜 (Fin n)) :
      A * ‖f‖ ^ 2 ≤ (∑ j : Fin N, ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2) ∧
      (∑ j : Fin N, ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
    rw [hsum_eq f]; exact ⟨hφ.lower_le f, hφ.le_upper f⟩
  refine ⟨N, hN_le, x, s, hs_pos, ?_, hf_bounds⟩
  refine (isMuFrameWithBounds_iff Measure.count _ A B).mpr
    ⟨measurable_from_top, hφ.lower_pos, hφ.lower_le_upper, fun f ↦ ?_⟩
  have hint : Integrable (fun j : Fin N ↦ ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2) Measure.count :=
    Integrable.of_finite
  have hcnt : (∫ j : Fin N, ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2 ∂Measure.count) =
      ∑ j : Fin N, ‖⟪f, (s j : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2 := by
    rw [integral_countable hint, tsum_fintype]
    simp [Measure.real]
  rw [hcnt]; exact ⟨hint, (hf_bounds f).1, (hf_bounds f).2⟩

/-- Counterexample family in `EuclideanSpace 𝕜 (Fin 2)` for unweighted frame subsampling:
`0 ↦ e_0` and `j + 1 ↦ (lam j : 𝕜) • e_1`. -/
noncomputable def unweightedSubsampleFamily {𝕜 : Type*} [RCLike 𝕜] (lam : ℕ → ℝ) :
    ℕ → EuclideanSpace 𝕜 (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | j + 1 => (lam j : 𝕜) • EuclideanSpace.single 1 1

theorem unweightedSubsampleFamily_def {𝕜 : Type*} [RCLike 𝕜] (lam : ℕ → ℝ) (k : ℕ) :
    unweightedSubsampleFamily (𝕜 := 𝕜) lam k =
      match k with
      | 0 => EuclideanSpace.single 0 1
      | j + 1 => (lam j : 𝕜) • EuclideanSpace.single 1 1 := by
  cases k <;> rw [unweightedSubsampleFamily]

@[simp, grind =]
theorem unweightedSubsampleFamily_zero {𝕜 : Type*} [RCLike 𝕜] (lam : ℕ → ℝ) :
    unweightedSubsampleFamily (𝕜 := 𝕜) lam 0 = EuclideanSpace.single 0 1 := by
  rw [unweightedSubsampleFamily]

@[simp, grind =]
theorem unweightedSubsampleFamily_succ {𝕜 : Type*} [RCLike 𝕜] (lam : ℕ → ℝ) (j : ℕ) :
    unweightedSubsampleFamily (𝕜 := 𝕜) lam (j + 1) = (lam j : 𝕜) • EuclideanSpace.single 1 1 := by
  rw [unweightedSubsampleFamily]

private lemma norm_inner_unweightedSubsampleFamily_zero {𝕜 : Type*} [RCLike 𝕜] (lam : ℕ → ℝ)
    (f : EuclideanSpace 𝕜 (Fin 2)) :
    ‖⟪f, unweightedSubsampleFamily (𝕜 := 𝕜) lam 0⟫_𝕜‖ ^ 2 = ‖f.ofLp 0‖ ^ 2 := by
  rw [unweightedSubsampleFamily_zero, EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj]

private lemma norm_inner_unweightedSubsampleFamily_succ {𝕜 : Type*} [RCLike 𝕜] (lam : ℕ → ℝ)
    (j : ℕ) (f : EuclideanSpace 𝕜 (Fin 2)) :
    ‖⟪f, unweightedSubsampleFamily (𝕜 := 𝕜) lam (j + 1)⟫_𝕜‖ ^ 2 = lam j ^ 2 * ‖f.ofLp 1‖ ^ 2 := by
  rw [unweightedSubsampleFamily_succ, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
    norm_mul, RCLike.norm_ofReal, RCLike.norm_conj, mul_pow, sq_abs]

/-- Whenever `∑' j, (lam j)^2 = 1`, `unweightedSubsampleFamily lam` is a discrete Parseval frame
in `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem unweightedSubsampleFamily_isDiscreteParsevalSeq {𝕜 : Type*} [RCLike 𝕜] {lam : ℕ → ℝ}
    (hsum : HasSum (fun j ↦ lam j ^ 2) 1) :
    IsDiscreteParsevalSeq (𝕜 := 𝕜) (unweightedSubsampleFamily (𝕜 := 𝕜) lam) := by
  refine (isDiscreteParsevalSeq_iff _).mpr fun f ↦ ?_
  let g : ℕ → ℝ := fun k ↦ ‖⟪f, unweightedSubsampleFamily (𝕜 := 𝕜) lam k⟫_𝕜‖ ^ 2
  have hshift : HasSum (fun j ↦ g (j + 1)) (‖f.ofLp 1‖ ^ 2) := by
    simpa only [g, norm_inner_unweightedSubsampleFamily_succ, one_mul] using
      hsum.mul_right (‖f.ofLp 1‖ ^ 2)
  have hg_sum : HasSum g (‖f.ofLp 0‖ ^ 2 + ‖f.ofLp 1‖ ^ 2) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    rw [Finset.sum_range_one]
    dsimp only [g]
    rw [norm_inner_unweightedSubsampleFamily_zero, add_sub_cancel_left]
    exact hshift
  have hnorm_f : ‖f‖ ^ 2 = ‖f.ofLp 0‖ ^ 2 + ‖f.ofLp 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  exact ⟨hg_sum.summable, hg_sum.tsum_eq.trans hnorm_f.symm⟩

private def sumUnitEquivZeroUnionSucc (J : Set ℕ) :
    Unit ⊕ J ≃ ↥({0} ∪ Nat.succ '' J : Set ℕ) where
  toFun
    | Sum.inl () => ⟨0, Or.inl rfl⟩
    | Sum.inr j => ⟨j.1 + 1, Or.inr ⟨j.1, j.2, rfl⟩⟩
  invFun k :=
    match hk : k.1 with
    | 0 => Sum.inl ()
    | m + 1 => Sum.inr ⟨m, by
        rcases k.2 with h0 | ⟨j, hjJ, hjeq⟩
        · rw [hk] at h0; cases h0
        · rw [hk] at hjeq; exact Nat.succ.inj hjeq ▸ hjJ⟩
  left_inv x := by rcases x with ⟨⟩ | ⟨j, hj⟩ <;> rfl
  right_inv k := by
    rcases k with ⟨n, hn⟩
    cases n with
    | zero => rfl
    | succ m => rfl

/-- For any nonempty proper subset `J ⊂ ℕ`, unweighted subsampling of `unweightedSubsampleFamily`
on `J₀ = {0} ∪ (Nat.succ '' J)` yields optimal lower frame bound `A = ∑' j : J, (lam j)^2 < 1`
and optimal upper frame bound `B = 1`. -/
theorem unweightedSubsampleFamily_subsampled_bounds {𝕜 : Type*} [RCLike 𝕜] {lam : ℕ → ℝ}
    (hpos : ∀ j, 0 < lam j) (hsum : HasSum (fun j ↦ lam j ^ 2) 1)
    {J : Set ℕ} (hJ_ne : J.Nonempty) (hJ_proper : J ≠ Set.univ) :
    let J₀ : Set ℕ := {0} ∪ Nat.succ '' J
    let ψ : J₀ → EuclideanSpace 𝕜 (Fin 2) :=
      fun k ↦ unweightedSubsampleFamily (𝕜 := 𝕜) lam k.1
    let A : ℝ := ∑' j : J, lam j.1 ^ 2
    0 < A ∧ A < 1 ∧
      IsMuFrameWithBounds (𝕜 := 𝕜) Measure.count ψ A 1 ∧
      lowerFrameBound (𝕜 := 𝕜) Measure.count ψ = A ∧
      upperFrameBound (𝕜 := 𝕜) Measure.count ψ = 1 := by
  intro J₀ ψ A
  have hs_J : Summable (fun j : J ↦ lam j.1 ^ 2) := hsum.summable.subtype (· ∈ J)
  have hs_Jc : Summable (fun j : ↥Jᶜ ↦ lam j.1 ^ 2) := hsum.summable.subtype (· ∈ Jᶜ)
  obtain ⟨j₀, hj₀⟩ := hJ_ne
  have hA_pos : 0 < A :=
    hs_J.tsum_pos (fun _ ↦ sq_nonneg _) ⟨j₀, hj₀⟩ (sq_pos_of_pos (hpos j₀))
  obtain ⟨j₁, hj₁⟩ := Set.nonempty_compl.mpr hJ_proper
  have hAc_pos : 0 < ∑' j : ↥Jᶜ, lam j.1 ^ 2 :=
    hs_Jc.tsum_pos (fun _ ↦ sq_nonneg _) ⟨j₁, hj₁⟩ (sq_pos_of_pos (hpos j₁))
  have hadd_compl : A + ∑' j : ↥Jᶜ, lam j.1 ^ 2 = 1 :=
    (Summable.tsum_add_tsum_compl hs_J hs_Jc).trans hsum.tsum_eq
  have hA_lt : A < 1 := by linarith
  let e := sumUnitEquivZeroUnionSucc J
  have hint_eval (f : EuclideanSpace 𝕜 (Fin 2)) :
      Integrable (fun k : J₀ ↦ ‖⟪f, ψ k⟫_𝕜‖ ^ 2) Measure.count ∧
      (∫ k : J₀, ‖⟪f, ψ k⟫_𝕜‖ ^ 2 ∂Measure.count) = ‖f.ofLp 0‖ ^ 2 + A * ‖f.ofLp 1‖ ^ 2 := by
    let g : J₀ → ℝ := fun k ↦ ‖⟪f, ψ k⟫_𝕜‖ ^ 2
    have hge_inl : (g ∘ e) ∘ Sum.inl = fun _ : Unit ↦ ‖f.ofLp 0‖ ^ 2 :=
      funext fun ⟨⟩ ↦ norm_inner_unweightedSubsampleFamily_zero lam f
    have hge_inr : (g ∘ e) ∘ Sum.inr = fun j : J ↦ lam j.1 ^ 2 * ‖f.ofLp 1‖ ^ 2 :=
      funext fun j ↦ norm_inner_unweightedSubsampleFamily_succ lam j.1 f
    have hsum_inl : Summable ((g ∘ e) ∘ Sum.inl) := by
      rw [hge_inl]; exact (hasSum_fintype _).summable
    have hsum_inr : Summable ((g ∘ e) ∘ Sum.inr) := by rw [hge_inr]; exact hs_J.mul_right _
    have hsum_g : Summable g :=
      (Equiv.summable_iff e).mp (Summable.sum (g ∘ e) hsum_inl hsum_inr)
    have hint_g : Integrable g Measure.count := by
      rw [integrable_count_iff]
      simpa only [g, Real.norm_of_nonneg (sq_nonneg _)] using hsum_g
    refine ⟨hint_g, ?_⟩
    have hcnt := integral_countable hint_g
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul] at hcnt
    rw [hcnt, ← Equiv.tsum_eq e g]
    change (∑' c : Unit ⊕ J, (g ∘ e) c) = ‖f.ofLp 0‖ ^ 2 + A * ‖f.ofLp 1‖ ^ 2
    rw [Summable.tsum_sum hsum_inl hsum_inr]
    have h1 : (∑' u : Unit, (g ∘ e) (Sum.inl u)) = ‖f.ofLp 0‖ ^ 2 := by
      change (∑' u : Unit, ((g ∘ e) ∘ Sum.inl) u) = _; rw [hge_inl, tsum_fintype]; simp
    have h2 : (∑' j : J, (g ∘ e) (Sum.inr j)) = A * ‖f.ofLp 1‖ ^ 2 := by
      change (∑' j : J, ((g ∘ e) ∘ Sum.inr) j) = _; rw [hge_inr, tsum_mul_right]
    rw [h1, h2]
  have hbounds : IsMuFrameWithBounds (𝕜 := 𝕜) Measure.count ψ A 1 := by
    refine (isMuFrameWithBounds_iff Measure.count ψ A 1).mpr
      ⟨Measurable.of_discrete, hA_pos, hA_lt.le, fun f ↦ ?_⟩
    obtain ⟨hint_f, heq_f⟩ := hint_eval f
    have hnorm_f : ‖f‖ ^ 2 = ‖f.ofLp 0‖ ^ 2 + ‖f.ofLp 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [heq_f, hnorm_f]
    refine ⟨hint_f, ?_, ?_⟩
    · nlinarith [sq_nonneg ‖f.ofLp 0‖, hA_lt]
    · nlinarith [sq_nonneg ‖f.ofLp 1‖, hA_lt]
  have hmu : IsMuFrame (𝕜 := 𝕜) Measure.count ψ := hbounds.isMuFrame
  refine ⟨hA_pos, hA_lt, hbounds, le_antisymm ?_ (hmu.le_lowerFrameBound hbounds),
    le_antisymm (hmu.upperFrameBound_le hbounds) ?_⟩
  · let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
    have he₁_norm : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    have he₁_int : (∫ k : J₀, ‖⟪e₁, ψ k⟫_𝕜‖ ^ 2 ∂Measure.count) = A := by
      rw [(hint_eval e₁).2]; simp [e₁]
    have hopt := hmu.isMuFrameWithBounds_optimal.lower_le e₁
    rwa [he₁_norm, mul_one, he₁_int] at hopt
  · let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    have he₀_int : (∫ k : J₀, ‖⟪e₀, ψ k⟫_𝕜‖ ^ 2 ∂Measure.count) = 1 := by
      rw [(hint_eval e₀).2]; simp [e₀]
    have hopt := hmu.isMuFrameWithBounds_optimal.le_upper e₀
    rwa [he₀_norm, mul_one, he₀_int] at hopt

end SubsamplingAndCounterexample

/-! ### 4. Prescribed Positive Definite Frame Operators and Probability Companions -/

section OperatorTuningAndProb

/-- **Frame operator realization and tuning**: for an arbitrary family `φ : Ω → 𝕜^n` and any
positive definite Hermitian matrix `F ∈ 𝕜^{n × n}`, membership `F ∈ cone {φ_x φ_x^* : x ∈ Ω}` is
equivalent to existence of a positive measure `μ` on `Ω` making `φ` a `μ`-frame with frame matrix
`S_φ(μ) = F`, and to existence of a finite discrete measure supported on at most
`dim_𝕜 span_𝕜 {φ_x φ_x^*}` points with positive weights realizing `S_φ(μ̂) = F`. -/
theorem muFrame_with_operator_tfae {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) :
    let D := Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
    List.TFAE [
      F ∈ coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)),
      ∃ (m : MeasurableSpace Ω) (μ : @Measure Ω m),
        IsMuFrame (𝕜 := 𝕜) μ φ ∧ muFrameMatrix μ (fun ω k ↦ φ ω k) = F,
      ∃ (N : ℕ) (_ : N ≤ D) (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 < w j) ∧
        (let _ : MeasurableSpace Ω := ⊤;
          IsMuFrame (𝕜 := 𝕜)
            (∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j)) φ ∧
          muFrameMatrix (∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (x j))
            (fun ω k ↦ φ ω k) = F)
    ] := by
  let D := Module.finrank 𝕜
    (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
  let ψ := rescaleInvSqrt hF φ
  have ht := parseval_muFrame_tfae ψ
  have hdim : Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ ψ ω k))) = D :=
    finrank_span_rescaleInvSqrt hF φ
  tfae_have 1 ↔ 2 := by
    rw [coneHull_rescaleInvSqrt_iff hF φ]
    refine (ht.out 1 2).trans ⟨?_, ?_⟩
    · rintro ⟨m, μ, hmem, hpars⟩
      let _ : MeasurableSpace Ω := m
      exact ⟨m, μ, (isMuFrame_and_matrix_eq_iff_parseval_rescale hF φ).mpr ⟨hmem, hpars⟩⟩
    · rintro ⟨m, μ, hfr, hmat⟩
      let _ : MeasurableSpace Ω := m
      exact ⟨m, μ, (isMuFrame_and_matrix_eq_iff_parseval_rescale hF φ).mp ⟨hfr, hmat⟩⟩
  tfae_have 1 ↔ 3 := by
    rw [coneHull_rescaleInvSqrt_iff hF φ]
    refine (ht.out 1 3).trans ⟨?_, ?_⟩
    · rintro ⟨N, hN_le, x, w, hw_pos, hpars⟩
      refine ⟨N, hN_le.trans_eq hdim, x, w, hw_pos, ?_⟩
      let _ : MeasurableSpace Ω := ⊤
      exact (isMuFrame_and_matrix_eq_iff_parseval_rescale hF φ).mpr ⟨hpars.memLp, hpars⟩
    · rintro ⟨N, hN_le, x, w, hw_pos, hfr_mat⟩
      refine ⟨N, hN_le.trans_eq hdim.symm, x, w, hw_pos, ?_⟩
      let _ : MeasurableSpace Ω := ⊤
      exact ((isMuFrame_and_matrix_eq_iff_parseval_rescale hF φ).mp hfr_mat).2
  tfae_finish

/-- **Probability / convex-hull Parseval `μ`-frame discretization**: convex-hull companion of
`parseval_muFrame_tfae` realizing `μ` as a probability measure and discrete rules on `D + 1`
nodes with strictly positive weights summing to `1`. -/
theorem prob_parseval_muFrame_tfae {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) :
    let D := Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
    List.TFAE [
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        convexHull ℝ (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)),
      ∃ (m : MeasurableSpace Ω) (μ : @Measure Ω m),
        IsProbabilityMeasure μ ∧ MemLp φ 2 μ ∧ IsParsevalMuFrame (𝕜 := 𝕜) μ φ,
      ∃ (x : Fin (D + 1) → Ω) (w : Fin (D + 1) → ℝ),
        (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
        (let _ : MeasurableSpace Ω := ⊤;
          IsParsevalMuFrame (𝕜 := 𝕜)
            (∑ j : Fin (D + 1), ENNReal.ofReal (w j) • Measure.dirac (x j)) φ)
    ] := by
  let D := Module.finrank 𝕜
    (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
  have htfae := orthonormal_prob_discretization_tfae (fun k ω ↦ φ ω k)
  tfae_have 1 → 3 := by
    intro h1
    have hdim_R : Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k))) + 1 ≤ D + 1 := by
      rw [finrank_real_span_rankOneOuter_eq (fun ω k ↦ φ ω k)]
    obtain ⟨x, w, hw_pos, hw_sum, hmat⟩ :=
      exists_pos_convex_sum_eq_of_mem_convexHull
        (fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)) h1 hdim_R
    refine ⟨x, w, hw_pos, hw_sum, ?_⟩
    exact (isParsevalMuFrame_top_sum_dirac_iff φ x w fun j ↦ (hw_pos j).le).mpr hmat
  tfae_have 3 → 2 := by
    rintro ⟨x, w, hw_pos, hw_sum, hpars⟩
    let m : MeasurableSpace Ω := ⊤
    let μ : @Measure Ω m := ∑ j : Fin (D + 1), ENNReal.ofReal (w j) • Measure.dirac (x j)
    have hprob : IsProbabilityMeasure μ := ⟨by
      have huniv : μ Set.univ = ∑ j : Fin (D + 1), ENNReal.ofReal (w j) := by simp [μ]
      rw [huniv, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hw_pos j).le), hw_sum,
        ENNReal.ofReal_one]⟩
    exact ⟨m, μ, hprob, hpars.memLp, hpars⟩
  tfae_have 2 → 1 := by
    rintro ⟨m, μ, hprob, -, hpars⟩
    let _ : MeasurableSpace Ω := m
    have horth := (orthonormal_iff_isParsevalMuFrame μ φ
      (((isParsevalMuFrame_iff μ φ).mp hpars).1)).mpr hpars
    have h21 := htfae.out 2 1
    exact h21.mp ⟨m, μ, hprob, horth.1, horth.2⟩
  tfae_finish

/-- **Probability / convex-hull prescribed frame-operator discretization**: convex-hull companion
of `muFrame_with_operator_tfae` for a positive definite matrix `F`, realizing `μ` as a
probability measure and discrete rules on `D + 1` nodes with strictly positive weights summing
to `1`. -/
theorem prob_muFrame_with_operator_tfae {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) :
    let D := Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
    List.TFAE [
      F ∈ convexHull ℝ (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)),
      ∃ (m : MeasurableSpace Ω) (μ : @Measure Ω m),
        IsProbabilityMeasure μ ∧ IsMuFrame (𝕜 := 𝕜) μ φ ∧
          muFrameMatrix μ (fun ω k ↦ φ ω k) = F,
      ∃ (x : Fin (D + 1) → Ω) (w : Fin (D + 1) → ℝ),
        (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
        (let _ : MeasurableSpace Ω := ⊤;
          IsMuFrame (𝕜 := 𝕜)
            (∑ j : Fin (D + 1), ENNReal.ofReal (w j) • Measure.dirac (x j)) φ ∧
          muFrameMatrix (∑ j : Fin (D + 1), ENNReal.ofReal (w j) • Measure.dirac (x j))
            (fun ω k ↦ φ ω k) = F)
    ] := by
  let D := Module.finrank 𝕜
    (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ ω k)))
  let ψ := rescaleInvSqrt hF φ
  have ht := prob_parseval_muFrame_tfae ψ
  have hdim : Module.finrank 𝕜
      (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ ψ ω k))) = D :=
    finrank_span_rescaleInvSqrt hF φ
  tfae_have 1 ↔ 2 := by
    rw [convexHull_rescaleInvSqrt_iff hF φ]
    refine (ht.out 1 2).trans ⟨?_, ?_⟩
    · rintro ⟨m, μ, hprob, hmem, hpars⟩
      let _ : MeasurableSpace Ω := m
      exact ⟨m, μ, hprob,
        (isMuFrame_and_matrix_eq_iff_parseval_rescale hF φ).mpr ⟨hmem, hpars⟩⟩
    · rintro ⟨m, μ, hprob, hfr, hmat⟩
      let _ : MeasurableSpace Ω := m
      obtain ⟨hmem, hpars⟩ :=
        (isMuFrame_and_matrix_eq_iff_parseval_rescale hF φ).mp ⟨hfr, hmat⟩
      exact ⟨m, μ, hprob, hmem, hpars⟩
  tfae_have 1 ↔ 3 := by
    rw [convexHull_rescaleInvSqrt_iff hF φ]
    refine (ht.out 1 3).trans ⟨?_, ?_⟩
    · rintro ⟨x, w, hw_pos, hw_sum, hpars⟩
      let e : Fin (D + 1) ≃ Fin (Module.finrank 𝕜 (Submodule.span 𝕜
          (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ ψ ω k))) + 1) :=
        finCongr (congrArg (· + 1) hdim.symm)
      refine ⟨fun j ↦ x (e j), fun j ↦ w (e j), fun j ↦ hw_pos (e j),
        (Equiv.sum_comp e w).trans hw_sum, ?_⟩
      let _ : MeasurableSpace Ω := ⊤
      change IsMuFrame _ _ ∧ _
      have hsum_eq : (∑ j : Fin (D + 1), ENNReal.ofReal (w (e j)) • Measure.dirac (x (e j))) =
          ∑ j, ENNReal.ofReal (w j) • Measure.dirac (x j) :=
        Equiv.sum_comp e fun j ↦ ENNReal.ofReal (w j) • Measure.dirac (x j)
      rw [hsum_eq]
      exact (isMuFrame_and_matrix_eq_iff_parseval_rescale hF φ).mpr ⟨hpars.memLp, hpars⟩
    · rintro ⟨x, w, hw_pos, hw_sum, hfr_mat⟩
      let e : Fin (Module.finrank 𝕜 (Submodule.span 𝕜
          (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ ψ ω k))) + 1) ≃ Fin (D + 1) :=
        finCongr (congrArg (· + 1) hdim)
      refine ⟨fun j ↦ x (e j), fun j ↦ w (e j), fun j ↦ hw_pos (e j),
        (Equiv.sum_comp e w).trans hw_sum, ?_⟩
      let _ : MeasurableSpace Ω := ⊤
      change IsParsevalMuFrame _ _
      have hsum_eq : (∑ j, ENNReal.ofReal (w (e j)) • Measure.dirac (x (e j))) =
          ∑ j : Fin (D + 1), ENNReal.ofReal (w j) • Measure.dirac (x j) :=
        Equiv.sum_comp e fun j ↦ ENNReal.ofReal (w j) • Measure.dirac (x j)
      rw [hsum_eq]
      exact ((isMuFrame_and_matrix_eq_iff_parseval_rescale hF φ).mp hfr_mat).2
  tfae_finish

end OperatorTuningAndProb

end Papers.arxiv_2511_15425
