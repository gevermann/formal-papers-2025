module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modeling of
   stochastic processes in $L_p(T)$ using orthogonal polynomials", arXiv:2503.17532,
   https://arxiv.org/abs/2503.17532, DOI: https://doi.org/10.13189/ujam.2014.020304. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Orthonormal-Basis Process Expansions and Approximating Models

This module formalizes the $L^2$-orthonormal basis expansion characterization for centered
second-order stochastic processes, together with the finite-sum approximating model $X_N(t)$ and
coefficient approximation errors $\delta_k(t) = |a_k(t) - \hat{a}_k(t)|$.

## Main declarations

* `Papers.arxiv_2503_17532.corr` — correlation function $B(t, s) = \mathbb{E}[X(t) X(s)]$.
* `Papers.arxiv_2503_17532.basisCoeff` — Fourier coefficient
  $a_k(t) = \int_\Lambda f(t, \lambda) g_k(\lambda) \, d\mu(\lambda)$ relative to a Hilbert basis.
* `Papers.arxiv_2503_17532.IsCenteredOrthonormalRV` — centered $L^2(P)$-orthonormal sequence.
* `Papers.arxiv_2503_17532.HasBasisExpansion` — unconditional $L^2(P)$ series expansion
  $X(t) = \sum_{k} a_k(t) \xi_k$.
* `Papers.arxiv_2503_17532.corr_eq_integral_of_hasBasisExpansion` — backward direction of the
  representation theorem.
* `Papers.arxiv_2503_17532.exists_centeredOrthonormalRV_of_corr_eq_of_denseSpan` and
  `Papers.arxiv_2503_17532.exists_centeredOrthonormalRV_enlarged_of_corr_eq` — forward
  realization on the original space when the span of $\{f(t, \cdot)\}$ is dense, and
  unconditionally on the enlarged product space $\Omega \times \{-1, 1\}^{\mathbb{N}}$.
* `Papers.arxiv_2503_17532.exists_finiteProbSpace_no_infinite_orthonormal` — counterexample on a
  two-point probability space demonstrating why enlargement or dense span is necessary.
* `Papers.arxiv_2503_17532.processModel`, `Papers.arxiv_2503_17532.processModel₀`, and
  `Papers.arxiv_2503_17532.approxError` — finite-sum approximating models and coefficient errors.
* `Papers.arxiv_2503_17532.hermite_rademacher_processExpansion_witness` and
  `Papers.arxiv_2503_17532.hermite_nonDense_enlarged_witness` — infinite-dimensional non-vacuity
  witnesses.

## Source correspondence

From `main.tex` (`arXiv:2503.17532v1`):

* `\label{basis-dec-main}` (Theorem 1), `\label{basis}` (eq. 1), and `\label{basis-f}` (eq. 2):
  `basisCoeff`, `IsCenteredOrthonormalRV`, `HasBasisExpansion`,
  `corr_eq_integral_of_hasBasisExpansion`, `exists_centeredOrthonormalRV_of_corr_eq_of_denseSpan`,
  `corr_eq_integral_iff_of_denseSpan`, `exists_centeredOrthonormalRV_enlarged_of_corr_eq`, and
  `corr_eq_integral_iff_enlarged`.
* `\label{model-basis-ozn}` (Definition 1) and `\label{model-basis}` (eq. 3): `processModel`,
  `processModel₀`, and `approxError`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_17532

/-! ### Private `L²` and Hilbert-space helpers -/

private lemma inner_toLp_toLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x * v x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
  rw [hux, hvx, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_lp_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u v : Lp ℝ 2 ν) : inner ℝ u v = ∫ x, u x * v x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private noncomputable def oneLp {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] : Lp ℝ 2 ν :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν _) (1 : ℝ)

private lemma inner_oneLp_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] (u : Lp ℝ 2 ν) :
    inner ℝ (oneLp ν) u = ∫ x, u x ∂ν := by
  rw [oneLp, L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top ν _) u,
    setIntegral_univ]

private lemma inner_oneLp_toLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {u : α → ℝ} (hu : MemLp u 2 ν) :
    inner ℝ (oneLp ν) (hu.toLp u) = ∫ x, u x ∂ν := by
  rw [inner_oneLp_eq_integral]
  exact integral_congr_ae hu.coeFn_toLp

private lemma norm_sq_linearCombination_eq {E F T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : T → E} {u : T → F} (h_inner : ∀ t s, inner ℝ (u t) (u s) = inner ℝ (f t) (f s))
    (c : T →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ u c‖ = ‖Finsupp.linearCombination ℝ f c‖ := by
  have hsq : ‖Finsupp.linearCombination ℝ u c‖ ^ 2 = ‖Finsupp.linearCombination ℝ f c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      inner_smul_left, inner_smul_right, conj_trivial, h_inner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private noncomputable def isometryOfInnerOnSpan {E F T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : T → E) (u : T → F) (h_inner : ∀ t s, inner ℝ (u t) (u s) = inner ℝ (f t) (f s)) :
    Submodule.span ℝ (Set.range f) →ₗᵢ[ℝ] F := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range f)
  let chooseCoeff : S → (T →₀ ℝ) := fun x ↦
    Classical.choose (Finsupp.mem_span_range_iff_exists_finsupp.1 x.2)
  have hchooseCoeff (x : S) : Finsupp.linearCombination ℝ f (chooseCoeff x) = x :=
    Classical.choose_spec (Finsupp.mem_span_range_iff_exists_finsupp.1 x.2)
  have hwell {c₁ c₂ : T →₀ ℝ}
      (hc : Finsupp.linearCombination ℝ f c₁ = Finsupp.linearCombination ℝ f c₂) :
      Finsupp.linearCombination ℝ u c₁ = Finsupp.linearCombination ℝ u c₂ := by
    have hdiff : Finsupp.linearCombination ℝ f (c₁ - c₂) = 0 := by
      rw [map_sub, hc, sub_self]
    have hnorm : ‖Finsupp.linearCombination ℝ u (c₁ - c₂)‖ = 0 := by
      rw [norm_sq_linearCombination_eq h_inner, hdiff, norm_zero]
    rw [norm_eq_zero, map_sub, sub_eq_zero] at hnorm
    exact hnorm
  let φ₀Fun : S → F := fun x ↦ Finsupp.linearCombination ℝ u (chooseCoeff x)
  have hφ₀Fun_eq {x : S} {c : T →₀ ℝ} (hc : Finsupp.linearCombination ℝ f c = x) :
      φ₀Fun x = Finsupp.linearCombination ℝ u c :=
    hwell ((hchooseCoeff x).trans hc.symm)
  exact
    { toFun := φ₀Fun
      map_add' := fun x y ↦ by
        rw [hφ₀Fun_eq (c := chooseCoeff x + chooseCoeff y)
          (by rw [map_add, hchooseCoeff, hchooseCoeff]; rfl), map_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, hφ₀Fun_eq (c := r • chooseCoeff x)
          (by rw [map_smul, hchooseCoeff]; rfl), map_smul]
      norm_map' := fun x ↦ by
        change ‖Finsupp.linearCombination ℝ u (chooseCoeff x)‖ = ‖(x : E)‖
        rw [norm_sq_linearCombination_eq h_inner, hchooseCoeff] }

private lemma isometryOfInnerOnSpan_apply {E F T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : T → E) (u : T → F) (h_inner : ∀ t s, inner ℝ (u t) (u s) = inner ℝ (f t) (f s))
    (t : T) :
    isometryOfInnerOnSpan f u h_inner ⟨f t, Submodule.subset_span ⟨t, rfl⟩⟩ = u t := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range f)
  let x : S := ⟨f t, Submodule.subset_span ⟨t, rfl⟩⟩
  let c : T →₀ ℝ := Classical.choose (Finsupp.mem_span_range_iff_exists_finsupp.1 x.2)
  have hc : Finsupp.linearCombination ℝ f c = x :=
    Classical.choose_spec (Finsupp.mem_span_range_iff_exists_finsupp.1 x.2)
  have hdiff : Finsupp.linearCombination ℝ f (c - Finsupp.single t 1) = 0 := by
    rw [map_sub, hc, Finsupp.linearCombination_single, one_smul, sub_self]
  have hnorm : ‖Finsupp.linearCombination ℝ u (c - Finsupp.single t 1)‖ = 0 := by
    rw [norm_sq_linearCombination_eq h_inner, hdiff, norm_zero]
  rw [norm_eq_zero, map_sub, sub_eq_zero, Finsupp.linearCombination_single, one_smul] at hnorm
  exact hnorm

private noncomputable def spanToClosureIsometry {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Submodule ℝ E) :
    S →ₗᵢ[ℝ] S.topologicalClosure :=
  { toFun := fun x ↦ ⟨x.1, S.le_topologicalClosure x.2⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    norm_map' := fun _ ↦ rfl }

private lemma denseRange_spanToClosureIsometry {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Submodule ℝ E) :
    DenseRange (spanToClosureIsometry S).toContinuousLinearMap := by
  rw [denseRange_iff_closure_range]
  ext x
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hyS, hy_dist⟩ := Metric.mem_closure_iff.1 x.2 ε hε
  exact ⟨spanToClosureIsometry S ⟨y, hyS⟩, ⟨⟨y, hyS⟩, rfl⟩, hy_dist⟩

private noncomputable def isometryOfInnerOnClosure {E F T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (f : T → E) (u : T → F) (h_inner : ∀ t s, inner ℝ (u t) (u s) = inner ℝ (f t) (f s)) :
    (Submodule.span ℝ (Set.range f)).topologicalClosure →ₗᵢ[ℝ] F :=
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range f)
  let e : S →ₗᵢ[ℝ] S.topologicalClosure := spanToClosureIsometry S
  let φ₀ : S →ₗᵢ[ℝ] F := isometryOfInnerOnSpan f u h_inner
  let φ : S.topologicalClosure →L[ℝ] F :=
    ContinuousLinearMap.extend φ₀.toContinuousLinearMap e.toContinuousLinearMap
  have he_dense : DenseRange e.toContinuousLinearMap := denseRange_spanToClosureIsometry S
  have he_ui : IsUniformInducing e.toContinuousLinearMap := e.isometry.isUniformInducing
  have hnorm_φ (x : S.topologicalClosure) : ‖φ x‖ = ‖x‖ := by
    refine he_dense.induction_on x
      (isClosed_eq (continuous_norm.comp φ.continuous) continuous_norm) fun s ↦ ?_
    rw [ContinuousLinearMap.extend_eq _ he_dense he_ui]
    exact (φ₀.norm_map s).trans (e.norm_map s).symm
  { toLinearMap := φ.toLinearMap
    norm_map' := hnorm_φ }

private lemma isometryOfInnerOnClosure_apply {E F T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (f : T → E) (u : T → F) (h_inner : ∀ t s, inner ℝ (u t) (u s) = inner ℝ (f t) (f s))
    (t : T) :
    isometryOfInnerOnClosure f u h_inner
        ⟨f t, (Submodule.span ℝ (Set.range f)).le_topologicalClosure
          (Submodule.subset_span ⟨t, rfl⟩)⟩ =
      u t := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range f)
  let e : S →ₗᵢ[ℝ] S.topologicalClosure := spanToClosureIsometry S
  have he_dense : DenseRange e.toContinuousLinearMap := denseRange_spanToClosureIsometry S
  have he_ui : IsUniformInducing e.toContinuousLinearMap := e.isometry.isUniformInducing
  change ContinuousLinearMap.extend (isometryOfInnerOnSpan f u h_inner).toContinuousLinearMap
    e.toContinuousLinearMap (e.toContinuousLinearMap ⟨f t, Submodule.subset_span ⟨t, rfl⟩⟩) = u t
  rw [ContinuousLinearMap.extend_eq _ he_dense he_ui]
  exact isometryOfInnerOnSpan_apply f u h_inner t

private lemma coeFn_finsetSum_smul_toLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) {v : ι → α → ℝ} (hv : ∀ k, MemLp (v k) 2 ν) :
    (⇑(∑ k ∈ s, c k • (hv k).toLp (v k)) : α → ℝ) =ᵐ[ν]
      fun ω ↦ ∑ k ∈ s, c k * v k ω := by
  have hterm (k : ι) :
      (⇑(c k • (hv k).toLp (v k)) : α → ℝ) =ᵐ[ν] fun ω ↦ c k * v k ω := by
    filter_upwards [Lp.coeFn_smul (c k) ((hv k).toLp (v k)), (hv k).coeFn_toLp] with ω h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
  filter_upwards [Lp.coeFn_finsetSum s (fun k ↦ c k • (hv k).toLp (v k)),
    (ae_ball_iff s.countable_toSet).2 fun k _ ↦ hterm k] with ω hs ht
  rw [hs, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k hk ↦ ht k hk

private lemma separableSpace_Lp_of_hilbertBasis {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (g : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) :
    SeparableSpace (Lp ℝ 2 ν) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (p := 2) (by norm_num)
  exact g.repr.symm.surjective.denseRange.separableSpace g.repr.symm.continuous

private lemma countable_of_orthonormal_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] {w : Set E}
    (hw : Orthonormal ℝ ((↑) : w → E)) : Countable w := by
  have hdisc : DiscreteTopology w := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hball : Metric.ball x 1 = {x} := by
      ext y
      simp only [Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro hlt
        by_contra hne
        have hsq : dist y x ^ 2 = 2 := by
          rw [Subtype.dist_eq, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
            inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, hw.norm_eq_one y, hw.norm_eq_one x,
            hw.inner_eq_zero hne, hw.inner_eq_zero (Ne.symm hne)]
          norm_num
        nlinarith [dist_nonneg (x := y) (y := x)]
      · rintro rfl
        simp
    rw [← hball]
    exact Metric.isOpen_ball
  exact (separableSpace_iff_countable (α := w)).1 inferInstance

/-! ### Correlation, Basis Coefficients & Centered Orthonormal Families -/

section CoreDefinitions

variable {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- Correlation function $B(t, s) = \mathbb{E}[X(t) X(s)]$ of a real-valued stochastic process
$X : T \to \Omega \to \mathbb{R}$ with respect to a measure $P$. -/
def corr (X : T → Ω → ℝ) (P : Measure Ω) (t s : T) : ℝ :=
  ∫ ω, X t ω * X s ω ∂P

/-- Definitional unfolding of `corr`. -/
theorem corr_def (X : T → Ω → ℝ) (P : Measure Ω) (t s : T) :
    corr X P t s = ∫ ω, X t ω * X s ω ∂P :=
  rfl

/-- Symmetry of the correlation function: `corr X P t s = corr X P s t`. -/
theorem corr_comm (X : T → Ω → ℝ) (P : Measure Ω) (t s : T) :
    corr X P t s = corr X P s t := by
  simp only [corr_def, mul_comm]

/-- On square-integrable processes, `corr X P t s` equals the `L²(P)` inner product of `X t` and
`X s`. -/
theorem corr_eq_inner {X : T → Ω → ℝ} {P : Measure Ω} {t s : T}
    (ht : MemLp (X t) 2 P) (hs : MemLp (X s) 2 P) :
    corr X P t s = inner ℝ (ht.toLp (X t)) (hs.toLp (X s)) :=
  (inner_toLp_toLp ht hs).symm

/-- Nonnegativity of the diagonal correlation `corr X P t t`. -/
theorem corr_self_nonneg (X : T → Ω → ℝ) (P : Measure Ω) (t : T) :
    0 ≤ corr X P t t := by
  rw [corr_def]
  exact integral_nonneg fun ω ↦ mul_self_nonneg (X t ω)

/-- Fourier coefficient $a_k(t) = \int_\Lambda f(t, \lambda) g_k(\lambda) \, d\mu(\lambda)$ of
$f(t, \cdot) \in L^2(\Lambda, \mu)$ against an orthonormal basis vector $g_k$. -/
def basisCoeff {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : T → Lp ℝ 2 μ)
    (k : ℕ) (t : T) : ℝ :=
  ∫ a, f t a * g k a ∂μ

/-- Definitional unfolding of `basisCoeff`. -/
theorem basisCoeff_def {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : T → Lp ℝ 2 μ)
    (k : ℕ) (t : T) :
    basisCoeff g f k t = ∫ a, f t a * g k a ∂μ :=
  rfl

/-- `basisCoeff g f k t` equals the `L²(μ)` inner product `⟪g k, f t⟫`. -/
@[simp, grind =]
theorem basisCoeff_eq_inner {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : T → Lp ℝ 2 μ)
    (k : ℕ) (t : T) :
    basisCoeff g f k t = inner ℝ (g k) (f t) := by
  rw [basisCoeff_def, inner_lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards with a
  rw [mul_comm]

/-- `basisCoeff g f k t` equals the `k`-th coordinate of `f t` in the Hilbert basis `g`. -/
theorem basisCoeff_eq_repr {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : T → Lp ℝ 2 μ)
    (k : ℕ) (t : T) :
    basisCoeff g f k t = g.repr (f t) k := by
  rw [basisCoeff_eq_inner, g.repr_apply_apply]

/-- Zero process family has zero basis coefficients. -/
theorem basisCoeff_zero {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (k : ℕ) (t : T) :
    basisCoeff g (0 : T → Lp ℝ 2 μ) k t = 0 := by
  simp

/-- Linearity of `basisCoeff` under pointwise addition in `f`. -/
theorem basisCoeff_add {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (f₁ f₂ : T → Lp ℝ 2 μ) (k : ℕ) (t : T) :
    basisCoeff g (fun r ↦ f₁ r + f₂ r) k t = basisCoeff g f₁ k t + basisCoeff g f₂ k t := by
  simp [inner_add_right]

/-- Linearity of `basisCoeff` under scalar multiplication in `f`. -/
theorem basisCoeff_smul {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (c : ℝ) (f : T → Lp ℝ 2 μ) (k : ℕ) (t : T) :
    basisCoeff g (fun r ↦ c • f r) k t = c * basisCoeff g f k t := by
  simp [inner_smul_right]

/-- Parseval identity for `basisCoeff`: $\sum_{k=0}^\infty a_k(t) a_k(s) =
\int_\Lambda f(t, \lambda) f(s, \lambda) \, d\mu(\lambda)$. -/
theorem hasSum_basisCoeff_mul {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (f : T → Lp ℝ 2 μ) (t s : T) :
    HasSum (fun k ↦ basisCoeff g f k t * basisCoeff g f k s) (∫ a, f t a * f s a ∂μ) := by
  rw [← inner_lp_eq_integral (f t) (f s)]
  simpa only [basisCoeff_eq_inner, real_inner_comm (f t)] using
    g.hasSum_inner_mul_inner (f t) (f s)

/-- The squared Fourier coefficients `basisCoeff g f k t ^ 2` are summable in `k`. -/
theorem summable_basisCoeff_sq {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (f : T → Lp ℝ 2 μ) (t : T) :
    Summable fun k ↦ basisCoeff g f k t ^ 2 := by
  simpa only [pow_two] using (hasSum_basisCoeff_mul g f t t).summable

/-- Parseval norm-square identity for `basisCoeff`. -/
theorem tsum_basisCoeff_sq {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (f : T → Lp ℝ 2 μ) (t : T) :
    ∑' k, basisCoeff g f k t ^ 2 = ∫ a, f t a ^ 2 ∂μ := by
  simpa only [pow_two] using (hasSum_basisCoeff_mul g f t t).tsum_eq

/-- A sequence of real-valued random variables $\xi = (\xi_k)_{k \in \mathbb{N}}$ on $(\Omega, P)$
is centered and orthonormal in $L^2(P)$ if every $\xi_k \in L^2(P)$, $\mathbb{E}[\xi_k] = 0$,
and $\mathbb{E}[\xi_k \xi_l] = \delta_{k, l}$. -/
def IsCenteredOrthonormalRV (P : Measure Ω) (ξ : ℕ → Ω → ℝ) : Prop :=
  (∀ k, MemLp (ξ k) 2 P) ∧ (∀ k, ∫ ω, ξ k ω ∂P = 0) ∧
    ∀ k l, ∫ ω, ξ k ω * ξ l ω ∂P = if k = l then 1 else 0

/-- Definitional characterization of `IsCenteredOrthonormalRV`. -/
theorem isCenteredOrthonormalRV_def (P : Measure Ω) (ξ : ℕ → Ω → ℝ) :
    IsCenteredOrthonormalRV P ξ ↔
      (∀ k, MemLp (ξ k) 2 P) ∧ (∀ k, ∫ ω, ξ k ω ∂P = 0) ∧
        ∀ k l, ∫ ω, ξ k ω * ξ l ω ∂P = if k = l then 1 else 0 :=
  Iff.rfl

/-- Each variable in a centered orthonormal sequence belongs to `L²(P)`. -/
theorem IsCenteredOrthonormalRV.memLp {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ : IsCenteredOrthonormalRV P ξ) (k : ℕ) : MemLp (ξ k) 2 P :=
  hξ.1 k

/-- Each variable in a centered orthonormal sequence has expectation zero. -/
theorem IsCenteredOrthonormalRV.integral_eq_zero {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ : IsCenteredOrthonormalRV P ξ) (k : ℕ) : ∫ ω, ξ k ω ∂P = 0 :=
  hξ.2.1 k

/-- Pairwise product expectations of a centered orthonormal sequence satisfy Kronecker delta
orthogonality. -/
theorem IsCenteredOrthonormalRV.integral_mul {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ : IsCenteredOrthonormalRV P ξ) (k l : ℕ) :
    ∫ ω, ξ k ω * ξ l ω ∂P = if k = l then 1 else 0 :=
  hξ.2.2 k l

/-- Each variable in a centered orthonormal sequence has unit second moment. -/
theorem IsCenteredOrthonormalRV.integral_sq {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ : IsCenteredOrthonormalRV P ξ) (k : ℕ) : ∫ ω, ξ k ω ^ 2 ∂P = 1 := by
  simpa only [pow_two, ite_true] using hξ.integral_mul k k

/-- The `Lp ℝ 2 P` embeddings of a centered orthonormal sequence form an `Orthonormal` family. -/
theorem IsCenteredOrthonormalRV.orthonormal_toLp {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ : IsCenteredOrthonormalRV P ξ) :
    Orthonormal ℝ (fun k ↦ (hξ.memLp k).toLp (ξ k)) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [inner_toLp_toLp, hξ.integral_mul k l]

/-- A real-valued stochastic process $X : T \to \Omega \to \mathbb{R}$ admits an $L^2(P)$ basis
expansion $X(t) = \sum_{k=0}^\infty a_k(t) \xi_k$ if $X(t)$ and every $\xi_k$ lie in $L^2(P)$ and
the series converges unconditionally in $L^2(P)$ to $X(t)$ for every $t \in T$. -/
def HasBasisExpansion (P : Measure Ω) (X : T → Ω → ℝ) (a : ℕ → T → ℝ)
    (ξ : ℕ → Ω → ℝ) : Prop :=
  ∃ (hX : ∀ t, MemLp (X t) 2 P) (hξ : ∀ k, MemLp (ξ k) 2 P),
    ∀ t, HasSum (fun k ↦ a k t • (hξ k).toLp (ξ k)) ((hX t).toLp (X t))

/-- Definitional characterization of `HasBasisExpansion`. -/
theorem hasBasisExpansion_def (P : Measure Ω) (X : T → Ω → ℝ) (a : ℕ → T → ℝ)
    (ξ : ℕ → Ω → ℝ) :
    HasBasisExpansion P X a ξ ↔
      ∃ (hX : ∀ t, MemLp (X t) 2 P) (hξ : ∀ k, MemLp (ξ k) 2 P),
        ∀ t, HasSum (fun k ↦ a k t • (hξ k).toLp (ξ k)) ((hX t).toLp (X t)) :=
  Iff.rfl

/-- Characterization of `HasBasisExpansion` when `MemLp` proofs for `X` and `ξ` are already in
context. -/
theorem hasBasisExpansion_iff_of_memLp {P : Measure Ω} {X : T → Ω → ℝ} {a : ℕ → T → ℝ}
    {ξ : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P) (hξ : ∀ k, MemLp (ξ k) 2 P) :
    HasBasisExpansion P X a ξ ↔
      ∀ t, HasSum (fun k ↦ a k t • (hξ k).toLp (ξ k)) ((hX t).toLp (X t)) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hX, hξ, h⟩⟩

/-- Square-integrability of the process `X t` from `HasBasisExpansion`. -/
theorem HasBasisExpansion.memLp_process {P : Measure Ω} {X : T → Ω → ℝ} {a : ℕ → T → ℝ}
    {ξ : ℕ → Ω → ℝ} (hexp : HasBasisExpansion P X a ξ) (t : T) : MemLp (X t) 2 P :=
  hexp.choose t

/-- Square-integrability of the random variables `ξ k` from `HasBasisExpansion`. -/
theorem HasBasisExpansion.memLp_rv {P : Measure Ω} {X : T → Ω → ℝ} {a : ℕ → T → ℝ}
    {ξ : ℕ → Ω → ℝ} (hexp : HasBasisExpansion P X a ξ) (k : ℕ) : MemLp (ξ k) 2 P :=
  hexp.choose_spec.choose k

/-- Unconditional `L²(P)` series convergence `HasSum` extracted from `HasBasisExpansion`. -/
theorem HasBasisExpansion.hasSum {P : Measure Ω} {X : T → Ω → ℝ} {a : ℕ → T → ℝ}
    {ξ : ℕ → Ω → ℝ} (hexp : HasBasisExpansion P X a ξ)
    (hX : ∀ t, MemLp (X t) 2 P) (hξ : ∀ k, MemLp (ξ k) 2 P) (t : T) :
    HasSum (fun k ↦ a k t • (hξ k).toLp (ξ k)) ((hX t).toLp (X t)) :=
  hexp.choose_spec.choose_spec t

/-- Partial-sum convergence in `Lp ℝ 2 P` along `Finset.range` extracted from
`HasBasisExpansion`. -/
theorem HasBasisExpansion.tendsto_sum_range {P : Measure Ω} {X : T → Ω → ℝ} {a : ℕ → T → ℝ}
    {ξ : ℕ → Ω → ℝ} (hexp : HasBasisExpansion P X a ξ)
    (hX : ∀ t, MemLp (X t) 2 P) (hξ : ∀ k, MemLp (ξ k) 2 P) (t : T) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k t • (hξ k).toLp (ξ k)) atTop
      (𝓝 ((hX t).toLp (X t))) :=
  (hexp.hasSum hX hξ t).tendsto_sum_nat

/-- `eLpNorm` convergence of partial sums to `X t` extracted from `HasBasisExpansion`. -/
theorem HasBasisExpansion.tendsto_eLpNorm_sub_sum_range {P : Measure Ω} {X : T → Ω → ℝ}
    {a : ℕ → T → ℝ} {ξ : ℕ → Ω → ℝ} (hexp : HasBasisExpansion P X a ξ) (t : T) :
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ X t ω - ∑ k ∈ Finset.range N, a k t * ξ k ω) 2 P)
      atTop (𝓝 0) := by
  have hX := hexp.memLp_process
  have hξ := hexp.memLp_rv
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp (hexp.tendsto_sum_range hX hξ t)
  have hnorm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  rw [Function.comp_def, ENNReal.ofReal_zero] at hnorm
  refine hnorm.congr' (Eventually.of_forall fun N ↦ ?_)
  have hsub : (⇑((hX t).toLp (X t) - ∑ k ∈ Finset.range N, a k t • (hξ k).toLp (ξ k)) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ X t ω - ∑ k ∈ Finset.range N, a k t * ξ k ω := by
    have hsum : (⇑(∑ k ∈ Finset.range N, a k t • (hξ k).toLp (ξ k)) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.range N, a k t * ξ k ω :=
      coeFn_finsetSum_smul_toLp (Finset.range N) (fun k ↦ a k t) hξ
    filter_upwards [Lp.coeFn_sub ((hX t).toLp (X t)) _, (hX t).coeFn_toLp, hsum]
      with ω hsubω hXω hsumω
    rw [hsubω, Pi.sub_apply, hXω, hsumω]
  rw [← norm_sub_rev ((hX t).toLp (X t)), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae hsub

/-- A process with an `L²(P)` expansion in centered variables automatically has expectation zero. -/
theorem HasBasisExpansion.integral_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {a : ℕ → T → ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ : IsCenteredOrthonormalRV P ξ) (hexp : HasBasisExpansion P X a ξ) (t : T) :
    ∫ ω, X t ω ∂P = 0 := by
  have hX := hexp.memLp_process
  have hξm := hexp.memLp_rv
  have hsum := (hexp.hasSum hX hξm t).mapL (innerSL ℝ (oneLp P))
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (∫ ω, X t ω ∂P) := by
    simpa [inner_oneLp_toLp (hX t), inner_oneLp_toLp (hξm _), hξ.integral_eq_zero] using hsum
  exact hzero.unique hasSum_zero

end CoreDefinitions

/-! ### Representation Theorem: Backward and Dense-Span Forward Directions -/

section RepresentationMain

variable {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- Backward direction of the orthonormal-basis expansion theorem: if `X` admits an `L²(P)`
expansion $X(t) = \sum_{k=0}^\infty a_k(t) \xi_k$ with `a = basisCoeff g f` for a centered
orthonormal sequence `ξ`, then its correlation function satisfies
$B(t, s) = \int_\Lambda f(t, \lambda) f(s, \lambda) \, d\mu(\lambda)$. -/
theorem corr_eq_integral_of_hasBasisExpansion {P : Measure Ω} {μ : Measure Λ}
    (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : T → Lp ℝ 2 μ) {X : T → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ : IsCenteredOrthonormalRV P ξ) (hexp : HasBasisExpansion P X (basisCoeff g f) ξ) :
    ∀ t s, corr X P t s = ∫ a, f t a * f s a ∂μ := by
  intro t s
  have hX := hexp.memLp_process
  have hξm := hexp.memLp_rv
  let Xlp : T → Lp ℝ 2 P := fun r ↦ (hX r).toLp (X r)
  let ξlp : ℕ → Lp ℝ 2 P := fun k ↦ (hξm k).toLp (ξ k)
  have hinner_Xξ (k : ℕ) : inner ℝ (Xlp t) (ξlp k) = basisCoeff g f k t := by
    have hsum : HasSum (fun j ↦ basisCoeff g f j t * inner ℝ (ξlp j) (ξlp k))
        (inner ℝ (Xlp t) (ξlp k)) := by
      have hmap := (hexp.hasSum hX hξm t).mapL (innerSL ℝ (ξlp k))
      simpa only [innerSL_apply_apply, inner_smul_right, real_inner_comm (ξlp k),
        mul_comm] using hmap
    have hite : HasSum (fun j ↦ if j = k then basisCoeff g f k t else 0)
        (basisCoeff g f k t) := by
      simpa only [eq_comm] using hasSum_ite_eq k (basisCoeff g f k t)
    have heq_fn : (fun j ↦ basisCoeff g f j t * inner ℝ (ξlp j) (ξlp k)) =
        fun j ↦ if j = k then basisCoeff g f k t else 0 := by
      ext j
      rw [inner_toLp_toLp (hξm j) (hξm k), hξ.integral_mul j k]
      split_ifs with hjk
      · subst hjk; simp
      · simp
    rw [heq_fn] at hsum
    exact hsum.unique hite
  have hsum_corr : HasSum (fun k ↦ basisCoeff g f k t * basisCoeff g f k s)
      (corr X P t s) := by
    rw [corr_eq_inner (hX t) (hX s)]
    have hmap : HasSum (fun k ↦ basisCoeff g f k s * inner ℝ (Xlp t) (ξlp k))
        (inner ℝ (Xlp t) (Xlp s)) := by
      simpa only [innerSL_apply_apply, inner_smul_right] using
        (hexp.hasSum hX hξm s).mapL (innerSL ℝ (Xlp t))
    simpa only [hinner_Xξ, mul_comm] using hmap
  exact hsum_corr.unique (hasSum_basisCoeff_mul g f t s)

/-- Same-space forward direction of the orthonormal-basis expansion theorem under density: if
`X` is centered and square-integrable, $B(t, s) = \int_\Lambda f(t, \lambda) f(s, \lambda) \,
d\mu(\lambda)$, and the linear span of $\{f(t, \cdot)\}_{t \in T}$ has trivial orthogonal
complement in $L^2(\Lambda, \mu)$, then there exists a centered orthonormal sequence
$(\xi_k)_{k \in \mathbb{N}}$ on $(\Omega, P)$ such that $X$ has the `L²(P)` expansion
$X(t) = \sum_{k=0}^\infty a_k(t) \xi_k$. -/
theorem exists_centeredOrthonormalRV_of_corr_eq_of_denseSpan {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (f : T → Lp ℝ 2 μ) {X : T → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (h_dense : (Submodule.span ℝ (Set.range f))ᗮ = ⊥)
    (h_corr : ∀ t s, corr X P t s = ∫ a, f t a * f s a ∂μ) :
    ∃ ξ : ℕ → Ω → ℝ, IsCenteredOrthonormalRV P ξ ∧
      HasBasisExpansion P X (basisCoeff g f) ξ := by
  let Xlp : T → Lp ℝ 2 P := fun t ↦ (hX t).toLp (X t)
  have hinner : ∀ t s, inner ℝ (Xlp t) (Xlp s) = inner ℝ (f t) (f s) := fun t s ↦ by
    rw [← corr_eq_inner (hX t) (hX s), h_corr t s, inner_lp_eq_integral]
  let S : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range f)
  let H : Submodule ℝ (Lp ℝ 2 μ) := S.topologicalClosure
  have hH_top : H = ⊤ := by
    dsimp only [H]
    rw [← S.orthogonal_orthogonal_eq_closure, h_dense, Submodule.bot_orthogonal_eq_top]
  let φH : H →ₗᵢ[ℝ] Lp ℝ 2 P := isometryOfInnerOnClosure f Xlp hinner
  let toH : Lp ℝ 2 μ →ₗᵢ[ℝ] H :=
    { toFun := fun v ↦ ⟨v, hH_top ▸ Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  let Φ : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 P := φH.comp toH
  have hΦ_apply (t : T) : Φ (f t) = Xlp t :=
    isometryOfInnerOnClosure_apply f Xlp hinner t
  have hΦ_centered (v : Lp ℝ 2 μ) : inner ℝ (oneLp P) (Φ v) = 0 := by
    let ψ : Lp ℝ 2 μ →L[ℝ] ℝ := (innerSL ℝ (oneLp P)).comp Φ.toContinuousLinearMap
    have hψ_ker : S ≤ LinearMap.ker ψ.toLinearMap := by
      dsimp only [S]
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change inner ℝ (oneLp P) (Φ (f t)) = 0
      rw [hΦ_apply t, inner_oneLp_toLp (hX t), hX_mean t]
    have hclosure : H ≤ LinearMap.ker ψ.toLinearMap :=
      S.topologicalClosure_minimal hψ_ker ψ.isClosed_ker
    have hv_ker : v ∈ LinearMap.ker ψ.toLinearMap := hclosure (hH_top ▸ Submodule.mem_top)
    exact LinearMap.mem_ker.1 hv_ker
  let ξlp : ℕ → Lp ℝ 2 P := fun k ↦ Φ (g k)
  let ξ : ℕ → Ω → ℝ := fun k ↦ (ξlp k : Ω → ℝ)
  have hξ_mem (k : ℕ) : MemLp (ξ k) 2 P := Lp.memLp (ξlp k)
  have htoLp_ξ (k : ℕ) : (hξ_mem k).toLp (ξ k) = Φ (g k) := Lp.toLp_coeFn (ξlp k) (hξ_mem k)
  refine ⟨ξ, ?_, ?_⟩
  · refine ⟨hξ_mem, fun k ↦ ?_, fun k l ↦ ?_⟩
    · rw [← inner_oneLp_eq_integral (ξlp k)]
      exact hΦ_centered (g k)
    · rw [← inner_lp_eq_integral (ξlp k) (ξlp l)]
      change inner ℝ (Φ (g k)) (Φ (g l)) = if k = l then 1 else 0
      rw [Φ.inner_map_map, orthonormal_iff_ite.1 g.orthonormal k l]
  · rw [hasBasisExpansion_iff_of_memLp hX hξ_mem]
    intro t
    have hΦ_apply' : Φ (f t) = (hX t).toLp (X t) := hΦ_apply t
    have hsum := (g.hasSum_repr (f t)).mapL Φ.toContinuousLinearMap
    simpa only [map_smul, ContinuousLinearMap.coe_coe, LinearIsometry.coe_toContinuousLinearMap,
      hΦ_apply', ← basisCoeff_eq_repr g f, ← htoLp_ξ] using hsum

/-- Equivalence form of the orthonormal-basis expansion theorem under dense span of
$\{f(t, \cdot)\}_{t \in T}$. -/
theorem corr_eq_integral_iff_of_denseSpan {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : T → Lp ℝ 2 μ) {X : T → Ω → ℝ}
    (hX : ∀ t, MemLp (X t) 2 P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (h_dense : (Submodule.span ℝ (Set.range f))ᗮ = ⊥) :
    (∀ t s, corr X P t s = ∫ a, f t a * f s a ∂μ) ↔
      ∃ ξ : ℕ → Ω → ℝ, IsCenteredOrthonormalRV P ξ ∧
        HasBasisExpansion P X (basisCoeff g f) ξ :=
  ⟨exists_centeredOrthonormalRV_of_corr_eq_of_denseSpan g f hX hX_mean h_dense,
    fun ⟨_, hξ, hexp⟩ ↦ corr_eq_integral_of_hasBasisExpansion g f hξ hexp⟩

end RepresentationMain

/-! ### Unconditional Enlarged-Space Realization and Finite-Space Counterexample -/

section EnlargedRealization

/-- Countable product of the Rademacher law on $\mathbb{N} \to \mathbb{R}$, providing an auxiliary
sequence of i.i.d. centered unit-variance random variables. -/
noncomputable def radPiMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional unfolding of `radPiMeasure`. -/
theorem radPiMeasure_def :
    radPiMeasure = Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure :=
  rfl

/-- `radPiMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRadPiMeasure : IsProbabilityMeasure radPiMeasure := by
  rw [radPiMeasure_def]
  infer_instance

private lemma hasLaw_eval_radPiMeasure (k : ℕ) :
    HasLaw (fun u : ℕ → ℝ ↦ u k) TauCeti.Probability.rademacherMeasure radPiMeasure :=
  ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

private lemma memLp_eval_radPiMeasure (k : ℕ) :
    MemLp (fun u : ℕ → ℝ ↦ u k) 2 radPiMeasure := by
  have hid : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq (measurable_id.aestronglyMeasurable)).2
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  exact hid.comp_measurePreserving (measurePreserving_eval_infinitePi _ k)

/-- The coordinate projections on `(ℕ → ℝ, radPiMeasure)` form a centered orthonormal sequence in
`L²(radPiMeasure)`. -/
theorem isCenteredOrthonormalRV_radCoord :
    IsCenteredOrthonormalRV radPiMeasure (fun k (u : ℕ → ℝ) ↦ u k) := by
  refine ⟨memLp_eval_radPiMeasure, fun k ↦ ?_, fun k l ↦ ?_⟩
  · have hlaw := hasLaw_eval_radPiMeasure k
    rw [show (fun u : ℕ → ℝ ↦ u k) = id ∘ fun u : ℕ → ℝ ↦ u k from rfl,
      hlaw.integral_comp (f := id) measurable_id.aestronglyMeasurable]
    simpa only [id_eq] using TauCeti.Probability.integral_id_rademacherMeasure
  · by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl]
      have hlaw := hasLaw_eval_radPiMeasure k
      have hsq := (hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
        (TauCeti.Probability.integral_pow_rademacherMeasure 2)
      simp only [Function.comp_def, pow_two] at hsq
      simpa using hsq
    · rw [ite_eq_right hkl]
      have hindep : IndepFun (fun u : ℕ → ℝ ↦ u k) (fun u : ℕ → ℝ ↦ u l) radPiMeasure :=
        (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).indepFun hkl
      rw [hindep.integral_fun_mul_eq_mul_integral (measurable_pi_apply k).aestronglyMeasurable
        (measurable_pi_apply l).aestronglyMeasurable]
      have hk := (hasLaw_eval_radPiMeasure k).integral_eq
      rw [TauCeti.Probability.integral_id_rademacherMeasure] at hk
      rw [hk, zero_mul]

variable {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- Unconditional forward direction of the orthonormal-basis expansion theorem via product-space
enlargement: for any centered second-order process $X$ on $(\Omega, P)$ whose correlation matches
$\int_\Lambda f(t, \lambda) f(s, \lambda) \, d\mu(\lambda)$, there exists a centered orthonormal
sequence $\xi$ on $(\Omega \times \mathbb{R}^{\mathbb{N}}, P \otimes \mathrm{radPiMeasure})$
expanding the lifted process $X'(t)(\omega, u) = X(t)(\omega)$ in $L^2$. -/
theorem exists_centeredOrthonormalRV_enlarged_of_corr_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : T → Lp ℝ 2 μ) {X : T → Ω → ℝ}
    (hX : ∀ t, MemLp (X t) 2 P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (h_corr : ∀ t s, corr X P t s = ∫ a, f t a * f s a ∂μ) :
    ∃ ξ : ℕ → (Ω × (ℕ → ℝ)) → ℝ,
      IsCenteredOrthonormalRV (P.prod radPiMeasure) ξ ∧
        HasBasisExpansion (P.prod radPiMeasure) (fun t p ↦ X t p.1) (basisCoeff g f) ξ := by
  let P' : Measure (Ω × (ℕ → ℝ)) := P.prod radPiMeasure
  let X' : T → (Ω × (ℕ → ℝ)) → ℝ := fun t p ↦ X t p.1
  have hX' (t : T) : MemLp (X' t) 2 P' :=
    (hX t).comp_measurePreserving measurePreserving_fst
  let Xlp : T → Lp ℝ 2 P := fun t ↦ (hX t).toLp (X t)
  have hinner : ∀ t s, inner ℝ (Xlp t) (Xlp s) = inner ℝ (f t) (f s) := fun t s ↦ by
    rw [← corr_eq_inner (hX t) (hX s), h_corr t s, inner_lp_eq_integral]
  let S : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range f)
  let H : Submodule ℝ (Lp ℝ 2 μ) := S.topologicalClosure
  let Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P := isometryOfInnerOnClosure f Xlp hinner
  have hΦ_apply (t : T) :
      Φ ⟨f t, S.le_topologicalClosure (Submodule.subset_span ⟨t, rfl⟩)⟩ = Xlp t :=
    isometryOfInnerOnClosure_apply f Xlp hinner t
  have hΦ_centered (v : H) : inner ℝ (oneLp P) (Φ v) = 0 := by
    let ψ : H →L[ℝ] ℝ := (innerSL ℝ (oneLp P)).comp Φ.toContinuousLinearMap
    let e : S → H := fun x ↦ ⟨x.1, S.le_topologicalClosure x.2⟩
    have he_dense : DenseRange e := denseRange_spanToClosureIsometry S
    refine he_dense.induction_on v (isClosed_eq ψ.continuous continuous_const) fun ⟨x, hx⟩ ↦ ?_
    change ψ (e ⟨x, hx⟩) = 0
    induction hx using Submodule.span_induction with
    | mem _ hmem =>
        obtain ⟨t, rfl⟩ := hmem
        change inner ℝ (oneLp P) (Φ ⟨f t, _⟩) = 0
        rw [hΦ_apply t, inner_oneLp_toLp (hX t), hX_mean t]
    | zero =>
        change ψ 0 = 0
        exact map_zero ψ
    | add x y hx hy ihx ihy =>
        change ψ (e ⟨x, hx⟩ + e ⟨y, hy⟩) = 0
        rw [map_add, ihx, ihy, add_zero]
    | smul c x hx ihx =>
        change ψ (c • e ⟨x, hx⟩) = 0
        rw [map_smul, ihx, smul_zero]
  have : SeparableSpace (Lp ℝ 2 μ) := separableSpace_Lp_of_hilbertBasis g
  have : CompleteSpace H := S.isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace Hᗮ := Submodule.instOrthogonalCompleteSpace H
  obtain ⟨w, bw, hbw⟩ := exists_hilbertBasis ℝ Hᗮ
  have hw_ortho : Orthonormal ℝ ((↑) : w → Hᗮ) := hbw ▸ bw.orthonormal
  have : Countable w := countable_of_orthonormal_subtype hw_ortho
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat w
  let radLp : ℕ → Lp ℝ 2 radPiMeasure := fun j ↦
    (isCenteredOrthonormalRV_radCoord.memLp j).toLp (fun u : ℕ → ℝ ↦ u j)
  have hrad_ortho : Orthonormal ℝ (radLp ∘ enc) :=
    isCenteredOrthonormalRV_radCoord.orthonormal_toLp.comp enc henc
  let Ψ : Hᗮ →ₗᵢ[ℝ] Lp ℝ 2 radPiMeasure :=
    hrad_ortho.orthogonalFamily.linearIsometry.comp bw.repr.toLinearIsometry
  have hΨ_apply (i : w) : Ψ (bw i) = radLp (enc i) := by
    classical
    change hrad_ortho.orthogonalFamily.linearIsometry (bw.repr (bw i)) = radLp (enc i)
    rw [bw.repr_self, OrthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply, one_smul, Function.comp_apply]
  have hΨ_centered (v : Hᗮ) : inner ℝ (oneLp radPiMeasure) (Ψ v) = 0 := by
    let ψ : Hᗮ →L[ℝ] ℝ := (innerSL ℝ (oneLp radPiMeasure)).comp Ψ.toContinuousLinearMap
    have hψ_ker : Submodule.span ℝ (Set.range bw) ≤ LinearMap.ker ψ.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change inner ℝ (oneLp radPiMeasure) (Ψ (bw i)) = 0
      rw [hΨ_apply i, inner_oneLp_toLp (isCenteredOrthonormalRV_radCoord.memLp (enc i))]
      exact isCenteredOrthonormalRV_radCoord.integral_eq_zero (enc i)
    have htop : (⊤ : Submodule ℝ Hᗮ) ≤ LinearMap.ker ψ.toLinearMap :=
      bw.dense_span.ge.trans
        ((Submodule.span ℝ (Set.range bw)).topologicalClosure_minimal hψ_ker ψ.isClosed_ker)
    exact LinearMap.mem_ker.1 (htop Submodule.mem_top)
  let liftFst : Lp ℝ 2 P →ₗᵢ[ℝ] Lp ℝ 2 P' :=
    Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst
  let liftSnd : Lp ℝ 2 radPiMeasure →ₗᵢ[ℝ] Lp ℝ 2 P' :=
    Lp.compMeasurePreservingₗᵢ ℝ Prod.snd measurePreserving_snd
  have hlifts_ortho (a : Lp ℝ 2 P) (b : Lp ℝ 2 radPiMeasure)
      (hb : inner ℝ (oneLp radPiMeasure) b = 0) :
      inner ℝ (liftFst a) (liftSnd b) = 0 := by
    rw [inner_lp_eq_integral]
    have hae_a : (liftFst a : (Ω × (ℕ → ℝ)) → ℝ) =ᵐ[P'] fun p ↦ a p.1 :=
      Lp.coeFn_compMeasurePreserving a measurePreserving_fst
    have hae_b : (liftSnd b : (Ω × (ℕ → ℝ)) → ℝ) =ᵐ[P'] fun p ↦ b p.2 :=
      Lp.coeFn_compMeasurePreserving b measurePreserving_snd
    have hprod : (fun p : Ω × (ℕ → ℝ) ↦ liftFst a p * liftSnd b p) =ᵐ[P']
        fun p : Ω × (ℕ → ℝ) ↦ a p.1 * b p.2 := by
      filter_upwards [hae_a, hae_b] with p hp₁ hp₂
      rw [hp₁, hp₂]
    rw [integral_congr_ae hprod, integral_prod_mul, ← inner_oneLp_eq_integral b, hb, mul_zero]
  let ΘFun : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 P' :=
    (liftFst.toLinearMap ∘ₗ Φ.toLinearMap ∘ₗ H.orthogonalProjectionOnto.toLinearMap) +
      (liftSnd.toLinearMap ∘ₗ Ψ.toLinearMap ∘ₗ Hᗮ.orthogonalProjectionOnto.toLinearMap)
  have hΘ_inner (u v : Lp ℝ 2 μ) : inner ℝ (ΘFun u) (ΘFun v) = inner ℝ u v := by
    let u₁ := H.orthogonalProjectionOnto u
    let u₂ := Hᗮ.orthogonalProjectionOnto u
    let v₁ := H.orthogonalProjectionOnto v
    let v₂ := Hᗮ.orthogonalProjectionOnto v
    have hu : (u₁ : Lp ℝ 2 μ) + (u₂ : Lp ℝ 2 μ) = u := by
      rw [H.coe_orthogonalProjectionOnto_apply, Hᗮ.coe_orthogonalProjectionOnto_apply,
        H.starProjection_orthogonal_val, add_sub_cancel]
    have hv : (v₁ : Lp ℝ 2 μ) + (v₂ : Lp ℝ 2 μ) = v := by
      rw [H.coe_orthogonalProjectionOnto_apply, Hᗮ.coe_orthogonalProjectionOnto_apply,
        H.starProjection_orthogonal_val, add_sub_cancel]
    have huv₁₂ : inner ℝ (u₁ : Lp ℝ 2 μ) (v₂ : Lp ℝ 2 μ) = 0 :=
      Submodule.inner_right_of_mem_orthogonal u₁.2 v₂.2
    have huv₂₁ : inner ℝ (u₂ : Lp ℝ 2 μ) (v₁ : Lp ℝ 2 μ) = 0 :=
      Submodule.inner_left_of_mem_orthogonal v₁.2 u₂.2
    have hcross₁ : inner ℝ (liftFst (Φ u₁)) (liftSnd (Ψ v₂)) = 0 :=
      hlifts_ortho _ _ (hΨ_centered v₂)
    have hcross₂ : inner ℝ (liftSnd (Ψ u₂)) (liftFst (Φ v₁)) = 0 := by
      rw [real_inner_comm]
      exact hlifts_ortho _ _ (hΨ_centered u₂)
    calc inner ℝ (ΘFun u) (ΘFun v)
        = inner ℝ (liftFst (Φ u₁) + liftSnd (Ψ u₂)) (liftFst (Φ v₁) + liftSnd (Ψ v₂)) := rfl
      _ = inner ℝ (liftFst (Φ u₁)) (liftFst (Φ v₁)) + inner ℝ (liftFst (Φ u₁)) (liftSnd (Ψ v₂)) +
          (inner ℝ (liftSnd (Ψ u₂)) (liftFst (Φ v₁)) +
            inner ℝ (liftSnd (Ψ u₂)) (liftSnd (Ψ v₂))) := by
          simp only [inner_add_left, inner_add_right]
          ring
      _ = inner ℝ (Φ u₁) (Φ v₁) + inner ℝ (Ψ u₂) (Ψ v₂) := by
          rw [hcross₁, hcross₂, liftFst.inner_map_map, liftSnd.inner_map_map]
          ring
      _ = inner ℝ (u₁ : Lp ℝ 2 μ) (v₁ : Lp ℝ 2 μ) + inner ℝ (u₂ : Lp ℝ 2 μ) (v₂ : Lp ℝ 2 μ) := by
          rw [Φ.inner_map_map, Ψ.inner_map_map]
          rfl
      _ = inner ℝ ((u₁ : Lp ℝ 2 μ) + (u₂ : Lp ℝ 2 μ)) ((v₁ : Lp ℝ 2 μ) + (v₂ : Lp ℝ 2 μ)) := by
          simp only [inner_add_left, inner_add_right, huv₁₂, huv₂₁]
          ring
      _ = inner ℝ u v := by rw [hu, hv]
  let Θ : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 P' := ΘFun.isometryOfInner hΘ_inner
  have hΘ_apply (t : T) : Θ (f t) = (hX' t).toLp (X' t) := by
    have hmem : f t ∈ H := S.le_topologicalClosure (Submodule.subset_span ⟨t, rfl⟩)
    have h1 : H.orthogonalProjectionOnto (f t) = ⟨f t, hmem⟩ :=
      H.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f t, hmem⟩
    have h2 : Hᗮ.orthogonalProjectionOnto (f t) = 0 :=
      Hᗮ.orthogonalProjectionOnto_eq_zero_iff.2 (H.le_orthogonal_orthogonal hmem)
    change liftFst (Φ (H.orthogonalProjectionOnto (f t))) +
      liftSnd (Ψ (Hᗮ.orthogonalProjectionOnto (f t))) = (hX' t).toLp (X' t)
    rw [h1, h2, map_zero, map_zero, add_zero, hΦ_apply t]
    exact Lp.toLp_compMeasurePreserving (hX t) measurePreserving_fst
  let ξlp : ℕ → Lp ℝ 2 P' := fun k ↦ Θ (g k)
  let ξ : ℕ → (Ω × (ℕ → ℝ)) → ℝ := fun k ↦ (ξlp k : (Ω × (ℕ → ℝ)) → ℝ)
  have hξ_mem (k : ℕ) : MemLp (ξ k) 2 P' := Lp.memLp (ξlp k)
  have htoLp_ξ (k : ℕ) : (hξ_mem k).toLp (ξ k) = Θ (g k) := Lp.toLp_coeFn (ξlp k) (hξ_mem k)
  refine ⟨ξ, ?_, ?_⟩
  · refine ⟨hξ_mem, fun k ↦ ?_, fun k l ↦ ?_⟩
    · have h1 := inner_oneLp_eq_integral (Φ (H.orthogonalProjectionOnto (g k)))
      have h2 := inner_oneLp_eq_integral (Ψ (Hᗮ.orthogonalProjectionOnto (g k)))
      rw [hΦ_centered] at h1
      rw [hΨ_centered] at h2
      have hae_sum : ξ k =ᵐ[P'] fun p ↦
          (liftFst (Φ (H.orthogonalProjectionOnto (g k)))) p +
            (liftSnd (Ψ (Hᗮ.orthogonalProjectionOnto (g k)))) p :=
        Lp.coeFn_add _ _
      have hae_fst : (liftFst (Φ (H.orthogonalProjectionOnto (g k))) : (Ω × (ℕ → ℝ)) → ℝ) =ᵐ[P']
          fun p ↦ (Φ (H.orthogonalProjectionOnto (g k))) p.1 :=
        Lp.coeFn_compMeasurePreserving _ measurePreserving_fst
      have hae_snd : (liftSnd (Ψ (Hᗮ.orthogonalProjectionOnto (g k))) : (Ω × (ℕ → ℝ)) → ℝ) =ᵐ[P']
          fun p ↦ (Ψ (Hᗮ.orthogonalProjectionOnto (g k))) p.2 :=
        Lp.coeFn_compMeasurePreserving _ measurePreserving_snd
      have hae_tot : ξ k =ᵐ[P'] fun p : Ω × (ℕ → ℝ) ↦
          (Φ (H.orthogonalProjectionOnto (g k))) p.1 +
            (Ψ (Hᗮ.orthogonalProjectionOnto (g k))) p.2 := by
        filter_upwards [hae_sum, hae_fst, hae_snd] with p hp hp1 hp2
        rw [hp, hp1, hp2]
      have hint1 : Integrable (fun p : Ω × (ℕ → ℝ) ↦
          (Φ (H.orthogonalProjectionOnto (g k))) p.1) P' :=
        ((Lp.memLp _).comp_measurePreserving measurePreserving_fst).integrable one_le_two
      have hint2 : Integrable (fun p : Ω × (ℕ → ℝ) ↦
          (Ψ (Hᗮ.orthogonalProjectionOnto (g k))) p.2) P' :=
        ((Lp.memLp _).comp_measurePreserving measurePreserving_snd).integrable one_le_two
      rw [integral_congr_ae hae_tot, integral_add hint1 hint2,
        integral_fun_fst, integral_fun_snd, ← h1, ← h2, smul_zero, smul_zero, add_zero]
    · rw [← inner_lp_eq_integral (ξlp k) (ξlp l)]
      change inner ℝ (Θ (g k)) (Θ (g l)) = if k = l then 1 else 0
      rw [Θ.inner_map_map, orthonormal_iff_ite.1 g.orthonormal k l]
  · rw [hasBasisExpansion_iff_of_memLp hX' hξ_mem]
    intro t
    have hΘ_apply' : Θ (f t) = (hX' t).toLp (X' t) := hΘ_apply t
    have hsum := (g.hasSum_repr (f t)).mapL Θ.toContinuousLinearMap
    simpa only [map_smul, ContinuousLinearMap.coe_coe, LinearIsometry.coe_toContinuousLinearMap,
      hΘ_apply', ← basisCoeff_eq_repr g f, ← htoLp_ξ] using hsum

/-- Equivalence form of the orthonormal-basis expansion theorem on the enlarged product space
$(\Omega \times \mathbb{R}^{\mathbb{N}}, P \otimes \mathrm{radPiMeasure})$. -/
theorem corr_eq_integral_iff_enlarged {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Λ} (g : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : T → Lp ℝ 2 μ) {X : T → Ω → ℝ}
    (hX : ∀ t, MemLp (X t) 2 P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) :
    (∀ t s, corr X P t s = ∫ a, f t a * f s a ∂μ) ↔
      ∃ ξ : ℕ → (Ω × (ℕ → ℝ)) → ℝ,
        IsCenteredOrthonormalRV (P.prod radPiMeasure) ξ ∧
          HasBasisExpansion (P.prod radPiMeasure) (fun t p ↦ X t p.1) (basisCoeff g f) ξ := by
  constructor
  · exact exists_centeredOrthonormalRV_enlarged_of_corr_eq g f hX hX_mean
  · rintro ⟨ξ, hξ, hexp⟩ t s
    have hback := corr_eq_integral_of_hasBasisExpansion g f hξ hexp t s
    have hcorr_eq : corr (fun r (p : Ω × (ℕ → ℝ)) ↦ X r p.1) (P.prod radPiMeasure) t s =
        corr X P t s := by
      rw [corr_def, corr_def,
        integral_fun_fst (μ := P) (ν := radPiMeasure) (fun ω ↦ X t ω * X s ω),
        probReal_univ, one_smul]
    rwa [hcorr_eq] at hback

/-- Counterexample on a two-point probability space (`TauCeti.Probability.rademacherMeasure` on
`ℝ`): a centered second-order process `X () x := x` has correlation matching
`f () := TauCeti.hermiteFunctionLp ℝ 0` in $L^2(\mathbb{R})$, yet no infinite orthonormal sequence
exists on `(ℝ, rademacherMeasure)`, showing why either dense span or space enlargement is required
in the forward realization direction. -/
theorem exists_finiteProbSpace_no_infinite_orthonormal :
    let X : Unit → ℝ → ℝ := fun _ x ↦ x
    let f : Unit → Lp ℝ 2 (volume : Measure ℝ) := fun _ ↦ TauCeti.hermiteFunctionLp ℝ 0
    (∀ t, MemLp (X t) 2 TauCeti.Probability.rademacherMeasure) ∧
      (∀ t, ∫ x, X t x ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      (∀ t s, corr X TauCeti.Probability.rademacherMeasure t s = ∫ a, f t a * f s a ∂volume) ∧
      ¬ ∃ ξ : ℕ → ℝ → ℝ, IsCenteredOrthonormalRV TauCeti.Probability.rademacherMeasure ξ := by
  intro X f
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  · exact TauCeti.Probability.integral_id_rademacherMeasure
  · rw [corr_def]
    have h1 : ∫ x : ℝ, X () x * X () x ∂TauCeti.Probability.rademacherMeasure = 1 := by
      have hsq := TauCeti.Probability.integral_pow_rademacherMeasure 2
      simpa [X, pow_two] using hsq
    have h2 : ∫ a, f () a * f () a ∂volume = 1 := by
      rw [← inner_lp_eq_integral (f ()) (f ())]
      have horth := (TauCeti.hermiteHilbertBasis ℝ).orthonormal
      rw [orthonormal_iff_ite] at horth
      simpa only [f, TauCeti.coe_hermiteHilbertBasis, ite_true] using horth 0 0
    exact h1.trans h2.symm
  · rintro ⟨ξ, hξ⟩
    let evalPair : Lp ℝ 2 TauCeti.Probability.rademacherMeasure →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun u ↦ (u (-1), u 1)
        map_add' := fun u v ↦ by
          have hae := Lp.coeFn_add u v
          have hneg : ¬ TauCeti.Probability.rademacherMeasure {(-1 : ℝ)} = 0 := by
            rw [TauCeti.Probability.rademacherMeasure_singleton]
            norm_num
          have hpos : ¬ TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = 0 := by
            rw [TauCeti.Probability.rademacherMeasure_singleton]
            norm_num
          have h₁ : (u + v : Lp ℝ 2 TauCeti.Probability.rademacherMeasure) (-1) =
              u (-1) + v (-1) := by
            by_contra hne
            exact hneg (measure_mono_null (Set.singleton_subset_iff.2 hne) hae)
          have h₂ : (u + v : Lp ℝ 2 TauCeti.Probability.rademacherMeasure) 1 = u 1 + v 1 := by
            by_contra hne
            exact hpos (measure_mono_null (Set.singleton_subset_iff.2 hne) hae)
          exact Prod.ext h₁ h₂
        map_smul' := fun c u ↦ by
          have hae := Lp.coeFn_smul c u
          have hneg : ¬ TauCeti.Probability.rademacherMeasure {(-1 : ℝ)} = 0 := by
            rw [TauCeti.Probability.rademacherMeasure_singleton]
            norm_num
          have hpos : ¬ TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = 0 := by
            rw [TauCeti.Probability.rademacherMeasure_singleton]
            norm_num
          have h₁ : (c • u : Lp ℝ 2 TauCeti.Probability.rademacherMeasure) (-1) = c * u (-1) := by
            by_contra hne
            exact hneg (measure_mono_null (Set.singleton_subset_iff.2 hne) hae)
          have h₂ : (c • u : Lp ℝ 2 TauCeti.Probability.rademacherMeasure) 1 = c * u 1 := by
            by_contra hne
            exact hpos (measure_mono_null (Set.singleton_subset_iff.2 hne) hae)
          exact Prod.ext h₁ h₂ }
    have hevalPair_inj : Function.Injective evalPair := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hneg1 : u (-1) = 0 := congrArg Prod.fst hu
      have hpos1 : u 1 = 0 := congrArg Prod.snd hu
      have hae : (u : ℝ → ℝ) =ᵐ[TauCeti.Probability.rademacherMeasure] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {x : ℝ | u x ≠ 0} ⊆ ({(-1 : ℝ), 1} : Set ℝ)ᶜ := by
          intro x hx hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with rfl | rfl
          · exact hx hneg1
          · exact hx hpos1
        have hcompl : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ)ᶜ = 0 := by
          rw [TauCeti.Probability.rademacherMeasure_eq]
          simp
        exact measure_mono_null hsub hcompl
      have h0 : (⇑(0 : Lp ℝ 2 TauCeti.Probability.rademacherMeasure) : ℝ → ℝ)
          =ᵐ[TauCeti.Probability.rademacherMeasure] 0 :=
        Lp.coeFn_zero _ _ _
      exact Lp.ext (hae.trans h0.symm)
    have hli : LinearIndependent ℝ (fun i : Fin 3 ↦ (hξ.memLp i.1).toLp (ξ i.1)) :=
      (hξ.orthonormal_toLp.comp Fin.val Fin.val_injective).linearIndependent
    have hli2 : LinearIndependent ℝ (evalPair ∘ fun i : Fin 3 ↦ (hξ.memLp i.1).toLp (ξ i.1)) :=
      hli.map' evalPair (LinearMap.ker_eq_bot.2 hevalPair_inj)
    have hcard := hli2.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at hcard
    omega

end EnlargedRealization

/-! ### Approximating Models and Coefficient Errors -/

section ModelsAndError

variable {Ω T : Type*}

/-- One-based finite-sum approximating model $X_N(t, \omega) = \sum_{k=1}^N \hat{a}_k(t)
\xi_k(\omega)$ using approximated coefficients $\hat{a}_k(t)$. -/
def processModel (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω

/-- Definitional unfolding of `processModel`. -/
theorem processModel_def (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (ω : Ω) :
    processModel ξ aHat N t ω = ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω :=
  rfl

/-- At `N = 0`, the one-based model sum is empty and vanishes. -/
@[simp, grind =]
theorem processModel_zero (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ) (t : T) (ω : Ω) :
    processModel ξ aHat 0 t ω = 0 := by
  simp [processModel_def]

/-- Inductive step of `processModel` from `N` to `N + 1`. -/
theorem processModel_succ (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (ω : Ω) :
    processModel ξ aHat (N + 1) t ω =
      processModel ξ aHat N t ω + aHat (N + 1) t * ξ (N + 1) ω := by
  simp only [processModel_def]
  rw [show Finset.Icc 1 (N + 1) = Finset.Ioc 0 (N + 1) from rfl,
    show Finset.Icc 1 N = Finset.Ioc 0 N from rfl, Finset.sum_Ioc_succ_top (Nat.zero_le _)]

/-- Vanishing of `processModel` when the approximated coefficients vanish. -/
@[simp, grind =]
theorem processModel_zero_aHat (ξ : ℕ → Ω → ℝ) (N : ℕ) (t : T) (ω : Ω) :
    processModel ξ (0 : ℕ → T → ℝ) N t ω = 0 := by
  simp [processModel_def]

/-- Vanishing of `processModel` when the random-variable sequence vanishes. -/
@[simp, grind =]
theorem processModel_zero_ξ (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (ω : Ω) :
    processModel (0 : ℕ → Ω → ℝ) aHat N t ω = 0 := by
  simp [processModel_def]

/-- Additivity of `processModel` in the coefficient family `aHat`. -/
theorem processModel_add_aHat (ξ : ℕ → Ω → ℝ) (aHat₁ aHat₂ : ℕ → T → ℝ)
    (N : ℕ) (t : T) (ω : Ω) :
    processModel ξ (aHat₁ + aHat₂) N t ω =
      processModel ξ aHat₁ N t ω + processModel ξ aHat₂ N t ω := by
  simp [processModel_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `processModel` in the coefficient family `aHat`. -/
theorem processModel_smul_aHat (ξ : ℕ → Ω → ℝ) (c : ℝ) (aHat : ℕ → T → ℝ)
    (N : ℕ) (t : T) (ω : Ω) :
    processModel ξ (c • aHat) N t ω = c * processModel ξ aHat N t ω := by
  simp [processModel_def, mul_assoc, Finset.mul_sum]

/-- Measurability of `processModel ξ aHat N t` when each $\xi_k$ ($1 \le k \le N$) is measurable.
-/
@[fun_prop]
theorem measurable_processModel [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} (aHat : ℕ → T → ℝ)
    (N : ℕ) (t : T) (hξ : ∀ k ∈ Finset.Icc 1 N, Measurable (ξ k)) :
    Measurable (processModel ξ aHat N t) := by
  have heq : processModel ξ aHat N t = fun ω ↦ ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω :=
    funext (processModel_def ξ aHat N t)
  rw [heq]
  exact Finset.measurable_sum _ fun k hk ↦ measurable_const.mul (hξ k hk)

/-- Almost-everywhere strong measurability of `processModel ξ aHat N t`. -/
theorem aestronglyMeasurable_processModel [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (aHat : ℕ → T → ℝ) (N : ℕ) (t : T)
    (hξ : ∀ k ∈ Finset.Icc 1 N, AEStronglyMeasurable (ξ k) P) :
    AEStronglyMeasurable (processModel ξ aHat N t) P := by
  have heq : processModel ξ aHat N t = fun ω ↦ ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω :=
    funext (processModel_def ξ aHat N t)
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ (hξ k hk).const_mul (aHat k t)

/-- `MemLp` membership of `processModel ξ aHat N t` for any exponent `p : ℝ≥0∞`. -/
theorem memLp_processModel [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} {ξ : ℕ → Ω → ℝ}
    (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (hξ : ∀ k ∈ Finset.Icc 1 N, MemLp (ξ k) p P) :
    MemLp (processModel ξ aHat N t) p P := by
  have heq : processModel ξ aHat N t = fun ω ↦ ∑ k ∈ Finset.Icc 1 N, aHat k t * ξ k ω :=
    funext (processModel_def ξ aHat N t)
  rw [heq]
  exact memLp_finsetSum _ fun k hk ↦ (hξ k hk).const_mul (aHat k t)

/-- Identification of the `Lp ℝ 2 P` representative of `processModel ξ aHat N t` as a finite
linear combination of `(hξ k).toLp (ξ k)`. -/
theorem toLp_processModel [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (hξ : ∀ k, MemLp (ξ k) 2 P)
    (hm : MemLp (processModel ξ aHat N t) 2 P) :
    hm.toLp (processModel ξ aHat N t) =
      ∑ k ∈ Finset.Icc 1 N, aHat k t • (hξ k).toLp (ξ k) := by
  refine Lp.ext ?_
  have h1 : (hm.toLp (processModel ξ aHat N t) : Ω → ℝ) =ᵐ[P] processModel ξ aHat N t :=
    hm.coeFn_toLp
  have h2 : (⇑(∑ k ∈ Finset.Icc 1 N, aHat k t • (hξ k).toLp (ξ k)) : Ω → ℝ) =ᵐ[P]
      processModel ξ aHat N t :=
    (coeFn_finsetSum_smul_toLp (Finset.Icc 1 N) (fun k ↦ aHat k t) hξ).trans
      (Eventually.of_forall fun _ ↦ rfl)
  exact h1.trans h2.symm

/-- A one-based approximating model built from centered orthonormal variables has mean zero. -/
theorem integral_processModel_eq_zero [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : IsCenteredOrthonormalRV P ξ) (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) :
    ∫ ω, processModel ξ aHat N t ω ∂P = 0 := by
  simp only [processModel_def]
  rw [integral_finsetSum _ fun k _ ↦ ((hξ.memLp k).integrable one_le_two).const_mul (aHat k t)]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hξ.integral_eq_zero k, mul_zero]

/-- Zero-based finite-sum approximating model $X_N^{(0)}(t, \omega) = \sum_{k=0}^N \hat{a}_k(t)
\xi_k(\omega)$, used for zero-indexed orthogonal polynomial bases such as Hermite and Chebyshev
functions. -/
def processModel₀ (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω

/-- Definitional unfolding of `processModel₀`. -/
theorem processModel₀_def (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (ω : Ω) :
    processModel₀ ξ aHat N t ω = ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω :=
  rfl

/-- At `N = 0`, the zero-based model reduces to the `k = 0` term. -/
@[simp, grind =]
theorem processModel₀_zero (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ) (t : T) (ω : Ω) :
    processModel₀ ξ aHat 0 t ω = aHat 0 t * ξ 0 ω := by
  simp [processModel₀_def]

/-- Inductive step of `processModel₀` from `N` to `N + 1`. -/
theorem processModel₀_succ (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (ω : Ω) :
    processModel₀ ξ aHat (N + 1) t ω =
      processModel₀ ξ aHat N t ω + aHat (N + 1) t * ξ (N + 1) ω := by
  simp [processModel₀_def, Finset.sum_range_succ]

/-- Decomposition of `processModel₀` into its `k = 0` term and the one-based `processModel`. -/
theorem processModel₀_eq_add_processModel (ξ : ℕ → Ω → ℝ) (aHat : ℕ → T → ℝ)
    (N : ℕ) (t : T) (ω : Ω) :
    processModel₀ ξ aHat N t ω = aHat 0 t * ξ 0 ω + processModel ξ aHat N t ω := by
  induction N with
  | zero => simp
  | succ n ih => rw [processModel₀_succ, processModel_succ, ih]; ring

/-- Agreement between `processModel` and `processModel₀` when the zeroth coefficient vanishes. -/
theorem processModel_eq_processModel₀_of_zero (ξ : ℕ → Ω → ℝ) {aHat : ℕ → T → ℝ}
    {N : ℕ} {t : T} (ha0 : aHat 0 t = 0) (ω : Ω) :
    processModel ξ aHat N t ω = processModel₀ ξ aHat N t ω := by
  rw [processModel₀_eq_add_processModel, ha0, zero_mul, zero_add]

/-- Vanishing of `processModel₀` when the approximated coefficients vanish. -/
@[simp, grind =]
theorem processModel₀_zero_aHat (ξ : ℕ → Ω → ℝ) (N : ℕ) (t : T) (ω : Ω) :
    processModel₀ ξ (0 : ℕ → T → ℝ) N t ω = 0 := by
  simp [processModel₀_def]

/-- Vanishing of `processModel₀` when the random-variable sequence vanishes. -/
@[simp, grind =]
theorem processModel₀_zero_ξ (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (ω : Ω) :
    processModel₀ (0 : ℕ → Ω → ℝ) aHat N t ω = 0 := by
  simp [processModel₀_def]

/-- Additivity of `processModel₀` in the coefficient family `aHat`. -/
theorem processModel₀_add_aHat (ξ : ℕ → Ω → ℝ) (aHat₁ aHat₂ : ℕ → T → ℝ)
    (N : ℕ) (t : T) (ω : Ω) :
    processModel₀ ξ (aHat₁ + aHat₂) N t ω =
      processModel₀ ξ aHat₁ N t ω + processModel₀ ξ aHat₂ N t ω := by
  simp [processModel₀_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `processModel₀` in the coefficient family `aHat`. -/
theorem processModel₀_smul_aHat (ξ : ℕ → Ω → ℝ) (c : ℝ) (aHat : ℕ → T → ℝ)
    (N : ℕ) (t : T) (ω : Ω) :
    processModel₀ ξ (c • aHat) N t ω = c * processModel₀ ξ aHat N t ω := by
  simp [processModel₀_def, mul_assoc, Finset.mul_sum]

/-- Measurability of `processModel₀ ξ aHat N t` when each $\xi_k$ ($k \le N$) is measurable. -/
@[fun_prop]
theorem measurable_processModel₀ [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ} (aHat : ℕ → T → ℝ)
    (N : ℕ) (t : T) (hξ : ∀ k ∈ Finset.range (N + 1), Measurable (ξ k)) :
    Measurable (processModel₀ ξ aHat N t) := by
  have heq : processModel₀ ξ aHat N t = fun ω ↦ ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω :=
    funext (processModel₀_def ξ aHat N t)
  rw [heq]
  exact Finset.measurable_sum _ fun k hk ↦ measurable_const.mul (hξ k hk)

/-- Almost-everywhere strong measurability of `processModel₀ ξ aHat N t`. -/
theorem aestronglyMeasurable_processModel₀ [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (aHat : ℕ → T → ℝ) (N : ℕ) (t : T)
    (hξ : ∀ k ∈ Finset.range (N + 1), AEStronglyMeasurable (ξ k) P) :
    AEStronglyMeasurable (processModel₀ ξ aHat N t) P := by
  have heq : processModel₀ ξ aHat N t = fun ω ↦ ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω :=
    funext (processModel₀_def ξ aHat N t)
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ (hξ k hk).const_mul (aHat k t)

/-- `MemLp` membership of `processModel₀ ξ aHat N t` for any exponent `p : ℝ≥0∞`. -/
theorem memLp_processModel₀ [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} {ξ : ℕ → Ω → ℝ}
    (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (hξ : ∀ k ∈ Finset.range (N + 1), MemLp (ξ k) p P) :
    MemLp (processModel₀ ξ aHat N t) p P := by
  have heq : processModel₀ ξ aHat N t = fun ω ↦ ∑ k ∈ Finset.range (N + 1), aHat k t * ξ k ω :=
    funext (processModel₀_def ξ aHat N t)
  rw [heq]
  exact memLp_finsetSum _ fun k hk ↦ (hξ k hk).const_mul (aHat k t)

/-- Identification of the `Lp ℝ 2 P` representative of `processModel₀ ξ aHat N t` as a finite
linear combination of `(hξ k).toLp (ξ k)`. -/
theorem toLp_processModel₀ [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) (hξ : ∀ k, MemLp (ξ k) 2 P)
    (hm : MemLp (processModel₀ ξ aHat N t) 2 P) :
    hm.toLp (processModel₀ ξ aHat N t) =
      ∑ k ∈ Finset.range (N + 1), aHat k t • (hξ k).toLp (ξ k) := by
  refine Lp.ext ?_
  have h1 : (hm.toLp (processModel₀ ξ aHat N t) : Ω → ℝ) =ᵐ[P] processModel₀ ξ aHat N t :=
    hm.coeFn_toLp
  have h2 : (⇑(∑ k ∈ Finset.range (N + 1), aHat k t • (hξ k).toLp (ξ k)) : Ω → ℝ) =ᵐ[P]
      processModel₀ ξ aHat N t :=
    (coeFn_finsetSum_smul_toLp (Finset.range (N + 1)) (fun k ↦ aHat k t) hξ).trans
      (Eventually.of_forall fun _ ↦ rfl)
  exact h1.trans h2.symm

/-- A zero-based approximating model built from centered orthonormal variables has mean zero. -/
theorem integral_processModel₀_eq_zero [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : IsCenteredOrthonormalRV P ξ) (aHat : ℕ → T → ℝ) (N : ℕ) (t : T) :
    ∫ ω, processModel₀ ξ aHat N t ω ∂P = 0 := by
  simp only [processModel₀_def]
  rw [integral_finsetSum _ fun k _ ↦ ((hξ.memLp k).integrable one_le_two).const_mul (aHat k t)]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hξ.integral_eq_zero k, mul_zero]

/-- Coefficient approximation error $\delta_k(t) = |a_k(t) - \hat{a}_k(t)|$. -/
def approxError (a aHat : ℕ → T → ℝ) (k : ℕ) (t : T) : ℝ :=
  |a k t - aHat k t|

/-- Definitional unfolding of `approxError`. -/
theorem approxError_def (a aHat : ℕ → T → ℝ) (k : ℕ) (t : T) :
    approxError a aHat k t = |a k t - aHat k t| :=
  rfl

/-- Nonnegativity of `approxError`. -/
theorem approxError_nonneg (a aHat : ℕ → T → ℝ) (k : ℕ) (t : T) :
    0 ≤ approxError a aHat k t :=
  abs_nonneg _

/-- Symmetry of `approxError`. -/
theorem approxError_symm (a aHat : ℕ → T → ℝ) (k : ℕ) (t : T) :
    approxError a aHat k t = approxError aHat a k t :=
  abs_sub_comm _ _

/-- Zero error when `aHat = a`. -/
@[simp, grind =]
theorem approxError_self (a : ℕ → T → ℝ) (k : ℕ) (t : T) :
    approxError a a k t = 0 := by
  simp [approxError_def]

/-- Squared coefficient error identity. -/
theorem approxError_sq (a aHat : ℕ → T → ℝ) (k : ℕ) (t : T) :
    approxError a aHat k t ^ 2 = (a k t - aHat k t) ^ 2 :=
  sq_abs _

/-- Exact mean-square decomposition of the approximation error $X(t) - X_N^{(0)}(t)$ in $L^2(P)$
into the finite coefficient-error sum $\sum_{k=0}^N \delta_k(t)^2$ and the tail truncation sum
$\sum_{k=N+1}^\infty a_k(t)^2$. -/
theorem integral_sq_sub_processModel₀ [MeasurableSpace Ω] {P : Measure Ω}
    {X : T → Ω → ℝ} {a aHat : ℕ → T → ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ : IsCenteredOrthonormalRV P ξ) (hexp : HasBasisExpansion P X a ξ) (N : ℕ) (t : T) :
    ∫ ω, (X t ω - processModel₀ ξ aHat N t ω) ^ 2 ∂P =
      (∑ k ∈ Finset.range (N + 1), approxError a aHat k t ^ 2) +
        ∑' m : ℕ, a (m + (N + 1)) t ^ 2 := by
  have hX := hexp.memLp_process
  have hξm := hexp.memLp_rv
  let Xlp : Lp ℝ 2 P := (hX t).toLp (X t)
  let ξlp : ℕ → Lp ℝ 2 P := fun k ↦ (hξm k).toLp (ξ k)
  have hM : MemLp (processModel₀ ξ aHat N t) 2 P :=
    memLp_processModel₀ aHat N t fun k _ ↦ hξm k
  let Mlp : Lp ℝ 2 P := hM.toLp (processModel₀ ξ aHat N t)
  have hMlp : Mlp = ∑ k ∈ Finset.range (N + 1), aHat k t • ξlp k :=
    toLp_processModel₀ aHat N t hξm hM
  have h_eq : ∫ ω, (X t ω - processModel₀ ξ aHat N t ω) ^ 2 ∂P = ‖Xlp - Mlp‖ ^ 2 := by
    have hsub : MemLp (fun ω ↦ X t ω - processModel₀ ξ aHat N t ω) 2 P := (hX t).sub hM
    have htoLp : hsub.toLp (fun ω ↦ X t ω - processModel₀ ξ aHat N t ω) = Xlp - Mlp := by
      refine Lp.ext ?_
      filter_upwards [hsub.coeFn_toLp, Lp.coeFn_sub Xlp Mlp, (hX t).coeFn_toLp,
        hM.coeFn_toLp] with ω h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.sub_apply, h₃, h₄]
    rw [← real_inner_self_eq_norm_sq, ← htoLp, inner_toLp_toLp]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [pow_two]
  have horth_ξ : Orthonormal ℝ ξlp := hξ.orthonormal_toLp
  have hinner_Xξ (k : ℕ) : inner ℝ Xlp (ξlp k) = a k t := by
    have hsum := (hexp.hasSum hX hξm t).mapL (innerSL ℝ (ξlp k))
    have hsum' : HasSum (fun j ↦ a j t * inner ℝ (ξlp j) (ξlp k)) (inner ℝ Xlp (ξlp k)) := by
      simpa only [innerSL_apply_apply, inner_smul_right, real_inner_comm (ξlp k),
        mul_comm] using hsum
    have hite : HasSum (fun j ↦ if j = k then a k t else 0) (a k t) := by
      simpa only [eq_comm] using hasSum_ite_eq k (a k t)
    have heq_fn : (fun j ↦ a j t * inner ℝ (ξlp j) (ξlp k)) =
        fun j ↦ if j = k then a k t else 0 := by
      ext j
      rw [orthonormal_iff_ite.1 horth_ξ j k]
      split_ifs with hjk
      · subst hjk; simp
      · simp
    rw [heq_fn] at hsum'
    exact hsum'.unique hite
  let S₀ : Lp ℝ 2 P := ∑ k ∈ Finset.range (N + 1), a k t • ξlp k
  let D : Lp ℝ 2 P := ∑ k ∈ Finset.range (N + 1), (a k t - aHat k t) • ξlp k
  let R : Lp ℝ 2 P := Xlp - S₀
  have hsplit : Xlp - Mlp = D + R := by
    have hD : D = S₀ - Mlp := by
      rw [hMlp]
      simp only [D, S₀, sub_smul, Finset.sum_sub_distrib]
    rw [hD]
    dsimp only [R]
    abel
  have hDR_ortho : inner ℝ D R = 0 := by
    simp only [D, sum_inner, inner_smul_left, conj_trivial]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hRk : inner ℝ (ξlp k) R = 0 := by
      rw [real_inner_comm]
      simp only [R, inner_sub_left, S₀, sum_inner, inner_smul_left, conj_trivial]
      rw [hinner_Xξ k]
      have hite : (∑ j ∈ Finset.range (N + 1), a j t * inner ℝ (ξlp j) (ξlp k)) = a k t := by
        have h' : (∑ j ∈ Finset.range (N + 1), a j t * inner ℝ (ξlp j) (ξlp k)) =
            ∑ j ∈ Finset.range (N + 1), (if j = k then a k t else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [orthonormal_iff_ite.1 horth_ξ j k]
          split_ifs with hjk
          · subst hjk; simp
          · simp
        rw [h', Finset.sum_ite_eq', ite_eq_left hk]
      rw [hite, sub_self]
    rw [hRk, mul_zero]
  have hD_sq : ‖D‖ ^ 2 = ∑ k ∈ Finset.range (N + 1), approxError a aHat k t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [D, horth_ξ.inner_sum, conj_trivial, ← pow_two, approxError_sq]
  have hR_sum : HasSum (fun m : ℕ ↦ a (m + (N + 1)) t • ξlp (m + (N + 1))) R := by
    have hfull := hexp.hasSum hX hξm t
    have htail := (hasSum_nat_add_iff' (N + 1)).2 hfull
    simpa only [S₀, R] using htail
  have hR_sq : ‖R‖ ^ 2 = ∑' m : ℕ, a (m + (N + 1)) t ^ 2 := by
    have hmap := hR_sum.mapL (innerSL ℝ R)
    have hcoeff (m : ℕ) : inner ℝ R (ξlp (m + (N + 1))) = a (m + (N + 1)) t := by
      have hS₀m : inner ℝ S₀ (ξlp (m + (N + 1))) = 0 := by
        simp only [S₀, sum_inner, inner_smul_left, conj_trivial]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ m + (N + 1) := by
          rw [Finset.mem_range] at hj
          omega
        rw [orthonormal_iff_ite.1 horth_ξ j (m + (N + 1)), ite_eq_right hne, mul_zero]
      rw [show R = Xlp - S₀ from rfl, inner_sub_left, hinner_Xξ, hS₀m, sub_zero]
    rw [← real_inner_self_eq_norm_sq]
    have hseries : HasSum (fun m : ℕ ↦ a (m + (N + 1)) t ^ 2) (inner ℝ R R) := by
      simpa only [innerSL_apply_apply, inner_smul_right, hcoeff, pow_two] using hmap
    exact hseries.tsum_eq.symm
  rw [h_eq, hsplit, norm_add_sq_real, hDR_ortho, mul_zero, add_zero, hD_sq, hR_sq]

end ModelsAndError

/-! ### Non-Vacuity Witnesses in Infinite Dimension -/

section NonVacuity

/-- Concrete infinite-dimensional non-vacuity witness for the dense-span representation theorem
and approximating models: the i.i.d. Rademacher coordinate process on $\mathbb{R}^{\mathbb{N}}$
with respect to `TauCeti.hermiteHilbertBasis ℝ`. -/
theorem hermite_rademacher_processExpansion_witness :
    let X : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ω t
    let f : ℕ → Lp ℝ 2 (volume : Measure ℝ) := TauCeti.hermiteFunctionLp ℝ
    let g : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) := TauCeti.hermiteHilbertBasis ℝ
    (∀ t, MemLp (X t) 2 radPiMeasure) ∧
      (∀ t, ∫ ω, X t ω ∂radPiMeasure = 0) ∧
      (∀ t s, corr X radPiMeasure t s = ∫ a, f t a * f s a ∂volume) ∧
      (Submodule.span ℝ (Set.range f))ᗮ = ⊥ ∧
      IsCenteredOrthonormalRV radPiMeasure X ∧
      HasBasisExpansion radPiMeasure X (basisCoeff g f) X ∧
      (∀ N t ω, t ≤ N → processModel₀ X (basisCoeff g f) N t ω = X t ω) ∧
      (∀ k t, approxError (basisCoeff g f) (basisCoeff g f) k t = 0) := by
  intro X f g
  have hX : IsCenteredOrthonormalRV radPiMeasure X := isCenteredOrthonormalRV_radCoord
  have hcoeff (k t : ℕ) : basisCoeff g f k t = if k = t then 1 else 0 := by
    rw [basisCoeff_eq_inner]
    have horth := g.orthonormal
    rw [orthonormal_iff_ite] at horth
    simpa only [f, g, TauCeti.coe_hermiteHilbertBasis] using horth k t
  refine ⟨hX.memLp, hX.integral_eq_zero, fun t s ↦ ?_, ?_, hX, ?_, fun N t ω htN ↦ ?_, fun k t ↦ ?_⟩
  · rw [corr_def, hX.integral_mul t s, ← inner_lp_eq_integral (f t) (f s)]
    have horth := g.orthonormal
    rw [orthonormal_iff_ite] at horth
    simpa only [f, g, TauCeti.coe_hermiteHilbertBasis] using (horth t s).symm
  · rw [Submodule.eq_bot_iff]
    intro v hv
    apply g.repr.injective
    ext k
    simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
    rw [g.repr_apply_apply, TauCeti.coe_hermiteHilbertBasis]
    rw [Submodule.mem_orthogonal] at hv
    exact hv (f k) (Submodule.subset_span ⟨k, rfl⟩)
  · rw [hasBasisExpansion_iff_of_memLp hX.memLp hX.memLp]
    intro t
    have heq : (fun k ↦ basisCoeff g f k t • (hX.memLp k).toLp (X k)) =
        fun k ↦ if k = t then (hX.memLp t).toLp (X t) else 0 := by
      ext k
      rw [hcoeff k t]
      split_ifs with hkt
      · subst hkt; simp
      · simp
    rw [heq]
    simpa only [eq_comm] using hasSum_ite_eq t ((hX.memLp t).toLp (X t))
  · rw [processModel₀_def]
    have hsum : (∑ k ∈ Finset.range (N + 1), basisCoeff g f k t * X k ω) =
        ∑ k ∈ Finset.range (N + 1), if k = t then X t ω else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcoeff k t]
      split_ifs with hkt
      · subst hkt; simp
      · simp
    rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le htN))]
  · exact approxError_self _ k t

/-- Concrete infinite-dimensional witness in the non-dense case: restricting to even Hermite
functions leaves `(Submodule.span ℝ (Set.range f))ᗮ ≠ ⊥`, yet
`exists_centeredOrthonormalRV_enlarged_of_corr_eq` unconditionally produces a centered orthonormal
expansion on the enlarged product space. -/
theorem hermite_nonDense_enlarged_witness :
    let X : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ ω (2 * t)
    let f : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun t ↦ TauCeti.hermiteFunctionLp ℝ (2 * t)
    let g : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) := TauCeti.hermiteHilbertBasis ℝ
    (∀ t, MemLp (X t) 2 radPiMeasure) ∧
      (∀ t, ∫ ω, X t ω ∂radPiMeasure = 0) ∧
      (Submodule.span ℝ (Set.range f))ᗮ ≠ ⊥ ∧
      (∀ t s, corr X radPiMeasure t s = ∫ a, f t a * f s a ∂volume) ∧
      ∃ ξ : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ,
        IsCenteredOrthonormalRV (radPiMeasure.prod radPiMeasure) ξ ∧
          HasBasisExpansion (radPiMeasure.prod radPiMeasure)
            (fun t p ↦ X t p.1) (basisCoeff g f) ξ := by
  intro X f g
  have hX : ∀ t, MemLp (X t) 2 radPiMeasure := fun t ↦
    isCenteredOrthonormalRV_radCoord.memLp (2 * t)
  have hmean : ∀ t, ∫ ω, X t ω ∂radPiMeasure = 0 := fun t ↦
    isCenteredOrthonormalRV_radCoord.integral_eq_zero (2 * t)
  have h_nonDense : (Submodule.span ℝ (Set.range f))ᗮ ≠ ⊥ := by
    intro hbot
    have hker : Submodule.span ℝ (Set.range f) ≤
        LinearMap.ker (innerSL ℝ (TauCeti.hermiteFunctionLp ℝ 1)).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_comm]
      have horth := g.orthonormal
      rw [orthonormal_iff_ite] at horth
      have hne : 2 * t ≠ 1 := by omega
      have h0 : inner ℝ (g (2 * t)) (g 1) = 0 := by rw [horth (2 * t) 1, ite_eq_right hne]
      simpa only [f, g, TauCeti.coe_hermiteHilbertBasis] using h0
    have h1_mem : TauCeti.hermiteFunctionLp ℝ 1 ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      have hku := LinearMap.mem_ker.1 (hker hu)
      simpa only [LinearMap.coe_toAddHom, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply] using hku
    rw [hbot, Submodule.mem_bot] at h1_mem
    have hnorm := (TauCeti.hermiteHilbertBasis ℝ).orthonormal.norm_eq_one 1
    rw [TauCeti.coe_hermiteHilbertBasis, h1_mem, norm_zero] at hnorm
    norm_num at hnorm
  have hcorr : ∀ t s, corr X radPiMeasure t s = ∫ a, f t a * f s a ∂volume := by
    intro t s
    rw [corr_def, isCenteredOrthonormalRV_radCoord.integral_mul (2 * t) (2 * s),
      ← inner_lp_eq_integral (f t) (f s)]
    have horth := g.orthonormal
    rw [orthonormal_iff_ite] at horth
    have h_eq := horth (2 * t) (2 * s)
    simp only [g, TauCeti.coe_hermiteHilbertBasis] at h_eq
    change (if 2 * t = 2 * s then (1 : ℝ) else 0) = inner ℝ (f t) (f s)
    exact h_eq.symm
  refine ⟨hX, hmean, h_nonDense, hcorr, ?_⟩
  exact exists_centeredOrthonormalRV_enlarged_of_corr_eq g f hX hmean hcorr

end NonVacuity

end Papers.arxiv_2503_17532

end
