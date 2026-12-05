module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Caponera, Vinicius Ferreira, Emilio
   Porcu, "Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures",
   arXiv:2511.23008, https://arxiv.org/abs/2511.23008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.FeldmanHajek
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2511_23008.SphericalCovariance
public import Papers.arxiv_2511_23008.SphericalField
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.MvPolynomial.CircleZonal
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Functional Feldman–Hájek Equivalence Criterion on Hyperspheres

Formalizes the characterization of the domain $D(\mathcal{B}^{-1/2})$ and the functional
Feldman–Hájek equivalence criterion for centered isotropic Gaussian measures on
$L^2(\mathbb{S}^d; \mathcal{H})$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23008».postcompLp_cfc_sqrt_unique`,
  `Papers.«arxiv-2511.23008».cfc_sqrt_schoenbergCovOp_eq_of_postcompLp_sphereProj`,
  `Papers.«arxiv-2511.23008».hasSum_cfc_sqrt_schoenbergCovOp_inv`,
  `Papers.«arxiv-2511.23008».mem_range_cfc_sqrt_schoenbergCovOp_iff`: range of $\mathcal{B}^{1/2}$
  and inverse spectral series $\mathcal{B}^{-1/2} u = \sum_{l=0}^\infty b_l^{-1/2} P_l u$.
* `Papers.«arxiv-2511.23008».measureEquiv_iff_summable_hilbertSchmidtNorm_sq` and
  `Papers.«arxiv-2511.23008».measureEquiv_map_fieldPathLp_iff_summable_hilbertSchmidtNorm_sq`:
  functional Feldman–Hájek equivalence criterion on $L^2(\mathbb{S}^d; \mathcal{H})$.
* `Papers.«arxiv-2511.23008».exists_infiniteDim_nonCompact_diagonal_mutuallySingular`:
  infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witness showing bounded self-adjoint
  factorization without Hilbert–Schmidt perturbation yields mutually singular Gaussian measures.

## Source correspondence

`Caponera_arXiv.tex` (`arXiv:2511.23008`), Section 3.1:

* `\label{B_inverse}`, `\label{B_inverse_schoenberg}`:
  `mem_range_cfc_sqrt_schoenbergCovOp_iff`, `hasSum_cfc_sqrt_schoenbergCovOp_inv`,
  `cfc_sqrt_schoenbergCovOp_eq_of_postcompLp_sphereProj`.
* `\label{equiv_condition}`:
  `measureEquiv_iff_summable_hilbertSchmidtNorm_sq`,
  `measureEquiv_map_fieldPathLp_iff_summable_hilbertSchmidtNorm_sq`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Metric Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology lp ProbabilityTheory

namespace Papers.arxiv_2511_23008

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

/-! ### Section 1: Orthonormal spherical-tensor basis and operator helpers -/

section BasisAndInjectivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma countable_of_hilbertBasis_sphere [TopologicalSpace.SeparableSpace H]
    {ι : Type*} (e : HilbertBasis ι ℝ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (e i) (2⁻¹ : ℝ)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨e i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij; refine Metric.ball_disjoint_ball ?_
  have hsq : dist (e i) (e j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := e i) (y := e j)]

private def sphericalTensorBasis [TopologicalSpace.SeparableSpace H] (d : ℕ)
    {ι : Type*} (e : HilbertBasis ι ℝ H) :
    HilbertBasis ((Σ l : ℕ, Fin (sphericalHarmonicDim d l)) × ι) ℝ (Lp H 2 (σₛ d)) := by
  classical
  exact HilbertBasis.mkOfOrthogonalEqBot
    (v := fun p ↦ pureTensorLp d (sphericalHarmonicBasisFun d p.1.1 p.1.2) (e p.2))
    (by
      rw [orthonormal_iff_ite]; intro p q
      rw [inner_pureTensorLp_pureTensorLp, integral_sphericalHarmonicBasisFun_mul]
      by_cases hpq : p = q
      · subst hpq; simp [e.orthonormal.1 p.2]
      · rw [ite_eq_right hpq]
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
          rw [e.orthonormal.2 h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul])
    (by
      rw [Submodule.eq_bot_iff]; intro f hf
      have horth := (Submodule.mem_orthogonal _ f).mp hf
      have hproj0 (l : ℕ) : sphereProj d l f = 0 := by
        rw [sphereProj_def, sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [modeProj_def, comp_apply]
        have hev0 : harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f = 0 := by
          refine e.repr.injective (lp.ext (funext fun k ↦ ?_))
          rw [e.repr_apply_apply, map_zero, ← inner_pureTensorLp_eq]
          exact horth _ (Submodule.subset_span ⟨(⟨l, m⟩, k), rfl⟩)
        change pureTensorLp d (sphericalHarmonicBasisFun d l m)
          (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) f) = 0
        rw [hev0, map_zero]
      have hsum := hasSum_sphereProj d f; simp_rw [hproj0] at hsum; exact hsum.unique hasSum_zero)

private lemma sphericalTensorBasis_apply [TopologicalSpace.SeparableSpace H] (d : ℕ)
    {ι : Type*} (e : HilbertBasis ι ℝ H)
    (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) (k : ι) :
    sphericalTensorBasis d e ((⟨l, m⟩ : Σ l' : ℕ, Fin (sphericalHarmonicDim d l')), k) =
      pureTensorLp d (sphericalHarmonicBasisFun d l m) (e k) := by
  dsimp only [sphericalTensorBasis]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _)
    ((⟨l, m⟩ : Σ l' : ℕ, Fin (sphericalHarmonicDim d l')), k)

/-- $L^2(\mathbb{S}^d; \mathcal{H})$ is separable when $\mathcal{H}$ is separable. -/
theorem separableSpace_lp_sphere [TopologicalSpace.SeparableSpace H] (d : ℕ) :
    TopologicalSpace.SeparableSpace (Lp H 2 (σₛ d)) := by
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  have : Countable ι := countable_of_hilbertBasis_sphere e
  have : TopologicalSpace.SeparableSpace
      (lp (fun _ : (Σ l : ℕ, Fin (sphericalHarmonicDim d l)) × ι ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  exact (sphericalTensorBasis d e).repr.symm.toHomeomorph.isQuotientMap.separableSpace

/-- $L^2(\mathbb{S}^d; \mathcal{H})$ is second-countable when $\mathcal{H}$ is separable. -/
theorem secondCountableTopology_lp_sphere [TopologicalSpace.SeparableSpace H] (d : ℕ) :
    SecondCountableTopology (Lp H 2 (σₛ d)) :=
  have : TopologicalSpace.SeparableSpace (Lp H 2 (σₛ d)) := separableSpace_lp_sphere d
  UniformSpace.secondCountable_of_separable (Lp H 2 (σₛ d))

omit [CompleteSpace H] in
private lemma postcompLp_pureTensorLp_eq (d : ℕ) (Y : C(𝕊 d, ℝ)) (T : H →L[ℝ] H) (x : H) :
    postcompLp d T (pureTensorLp d Y x) = pureTensorLp d Y (T x) := by
  ext1; filter_upwards [ae_postcompLp_apply d T (pureTensorLp d Y x),
    ae_pureTensorLp_apply d Y x, ae_pureTensorLp_apply d Y (T x)] with u hu1 hu2 hu3
  rw [hu1, hu2, hu3, map_smul]

omit [CompleteSpace H] in
private lemma pureTensorLp_add_eq (d : ℕ) (Y : C(𝕊 d, ℝ)) (x y : H) :
    pureTensorLp d Y (x + y) = pureTensorLp d Y x + pureTensorLp d Y y := by
  ext1; filter_upwards [Lp.coeFn_add (pureTensorLp d Y x) (pureTensorLp d Y y),
    ae_pureTensorLp_apply d Y (x + y), ae_pureTensorLp_apply d Y x,
    ae_pureTensorLp_apply d Y y] with u hadd h1 h2 h3
  rw [hadd, Pi.add_apply, h1, h2, h3, smul_add]

omit [CompleteSpace H] in
private lemma postcompLp_one_add_apply (d : ℕ) (T : H →L[ℝ] H) (g : Lp H 2 (σₛ d)) :
    postcompLp d (1 + T) g = g + postcompLp d T g := by
  ext1; filter_upwards [ae_postcompLp_apply d (1 + T) g, ae_postcompLp_apply d T g,
    Lp.coeFn_add g (postcompLp d T g)] with u hu1 hu2 hu3
  rw [hu3, Pi.add_apply, hu1, hu2, add_apply, one_apply_eq_self]

/-- Action of a spectral Schoenberg operator `schoenbergCovOp d c` on a pure tensor
`pureTensorLp d Y_{l,m} x`. -/
theorem schoenbergCovOp_pureTensorLp_eq (d l : ℕ) (m : Fin (sphericalHarmonicDim d l))
    {c : ℕ → (H →L[ℝ] H)}
    (hs : Summable (fun l' : ℕ ↦ postcompLp d (c l') ∘L sphereProj d l')) (x : H) :
    schoenbergCovOp d c (pureTensorLp d (sphericalHarmonicBasisFun d l m) x) =
      pureTensorLp d (sphericalHarmonicBasisFun d l m) (c l x) := by
  rw [schoenbergCovOp_apply d hs, tsum_eq_single l]
  · simp only [sphereProj_pureTensorLp, ↓reduceIte]; exact postcompLp_pureTensorLp_eq d _ (c l) x
  · intro l' hl'
    rw [sphereProj_pureTensorLp, ite_eq_right_iff.mpr fun h ↦ (hl' h).elim, map_zero]

private lemma summable_schoenbergCovOp_sqrt_term [TopologicalSpace.SeparableSpace H]
    {d : ℕ} (hd : 1 ≤ d) {b : ℕ → (H →L[ℝ] H)} (hb : IsSchoenbergOperatorSeq d b) :
    Summable (fun l : ℕ ↦ postcompLp d (CFC.sqrt (b l)) ∘L sphereProj d l) := by
  have hsqrt_norm_sq (l : ℕ) : ‖CFC.sqrt (b l)‖ ^ 2 = ‖b l‖ := by
    have hcs := CStarRing.norm_star_mul_self (x := CFC.sqrt (b l))
    rw [(CFC.sqrt_nonneg (b l)).star_eq, CFC.sqrt_mul_sqrt_self (b l)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (hb.isPositive l))] at hcs
    linarith [sq ‖CFC.sqrt (b l)‖]
  have hb_norm_tendsto : Tendsto (fun l : ℕ ↦ ‖b l‖) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hb.summable_dim_mul_trace.tendsto_atTop_zero (fun _ ↦ norm_nonneg _)
      fun l ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hdim : (1 : ℝ) ≤ (sphericalHarmonicDim d l : ℝ) := by
      exact_mod_cast one_le_sphericalHarmonicDim hd l
    exact (norm_le_operatorTrace_of_isPositive (hb.isPositive l) (hb.mem_traceClass l)).trans
      (le_mul_of_one_le_left (operatorTrace_nonneg_of_isPositive (hb.isPositive l)) hdim)
  have hsqrt_tendsto : Tendsto (fun l : ℕ ↦ ‖CFC.sqrt (b l)‖) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hb_norm_tendsto
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun l ↦ ?_; dsimp only [Function.comp_apply]
    rw [← hsqrt_norm_sq l, Real.sqrt_sq (norm_nonneg _)]
  exact summable_postcompLp_comp_sphereProj_of_tendsto_norm_zero d hsqrt_tendsto

/-- Injectivity of `CFC.sqrt B` for an injective positive operator `B`. -/
theorem ker_cfc_sqrt_eq_bot_of_isPositive {B : H →L[ℝ] H} (hB_pos : B.IsPositive)
    (hB_ker : LinearMap.ker B.toLinearMap = ⊥) :
    LinearMap.ker (CFC.sqrt B).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  refine (Submodule.eq_bot_iff _).mp hB_ker x (LinearMap.mem_ker.mpr ?_)
  change B x = 0
  have hsq : CFC.sqrt B ∘L CFC.sqrt B = B :=
    CFC.sqrt_mul_sqrt_self B (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB_pos)
  rw [← hsq, comp_apply, hx, map_zero]

private lemma denseRange_of_isPositive_ker_eq_bot {B : H →L[ℝ] H} (hB_pos : B.IsPositive)
    (hB_ker : LinearMap.ker B.toLinearMap = ⊥) : DenseRange B := by
  rw [denseRange_iff_closure_range]
  have hBs (u v : H) : ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := hB_pos.isSymmetric u v
  have hcl : Submodule.topologicalClosure (LinearMap.range B.toLinearMap) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro z hz
    have hBz : B z = 0 := ext_inner_left ℝ fun w ↦ by
      rw [inner_zero_right, ← hBs w z]
      exact (Submodule.mem_orthogonal _ z).mp hz (B w)
        (Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr ⟨w, rfl⟩))
    exact (Submodule.eq_bot_iff _).mp hB_ker z (LinearMap.mem_ker.mpr hBz)
  ext z; simp only [Set.mem_univ, iff_true]
  have hz : z ∈ (⊤ : Submodule ℝ H) := Submodule.mem_top; rwa [← hcl] at hz

private lemma denseRange_cfc_sqrt_of_isPositive_ker_eq_bot {B : H →L[ℝ] H}
    (hB_pos : B.IsPositive) (hB_ker : LinearMap.ker B.toLinearMap = ⊥) :
    DenseRange (CFC.sqrt B : H →L[ℝ] H) :=
  denseRange_of_isPositive_ker_eq_bot (H := H) (B := (CFC.sqrt B : H →L[ℝ] H))
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CFC.sqrt_nonneg B : (0 : H →L[ℝ] H) ≤ CFC.sqrt B))
    (ker_cfc_sqrt_eq_bot_of_isPositive hB_pos hB_ker)

omit [CompleteSpace H] in
private lemma postcompLp_injective_of_ker_eq_bot (d : ℕ) {T : H →L[ℝ] H}
    (hker : LinearMap.ker T.toLinearMap = ⊥) :
    Function.Injective (postcompLp d T : Lp H 2 (σₛ d) → Lp H 2 (σₛ d)) := by
  intro f g hfg
  have hsub : postcompLp d T (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  refine sub_eq_zero.mp (Lp.ext_iff.mpr ?_)
  filter_upwards [ae_postcompLp_apply d T (f - g), Lp.coeFn_zero H 2 (σₛ d)] with u hu1 hu2
  rw [hu2, Pi.zero_apply]
  have hTu : T ((f - g) u) = 0 := by rw [← hu1, hsub, hu2, Pi.zero_apply]
  exact (Submodule.eq_bot_iff _).mp hker _ (LinearMap.mem_ker.mpr hTu)

private lemma summable_of_pairwise_inner_eq_zero_lp (d : ℕ) {g : ℕ → Lp H 2 (σₛ d)}
    (horth : Pairwise fun l l' : ℕ ↦ ⟪g l, g l'⟫ = 0)
    (hsum_sq : Summable fun l : ℕ ↦ ‖g l‖ ^ 2) :
    Summable g := by
  refine summable_iff_cauchySeq_finset.mpr
    (cauchySeq_finset_iff_vanishing_norm.mpr fun ε hε ↦ ?_)
  have hcs := cauchySeq_finset_iff_vanishing_norm.mp (summable_iff_cauchySeq_finset.mp hsum_sq)
  obtain ⟨s₀, hs₀⟩ := hcs (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hnorm_sq : ‖∑ l ∈ t, g l‖ ^ 2 = ∑ l ∈ t, ‖g l‖ ^ 2 :=
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
      (fun _ _ _ _ hne ↦ horth hne)
  have hle : ∑ l ∈ t, ‖g l‖ ^ 2 < ε ^ 2 := by
    have h1 := hs₀ t ht
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  nlinarith [norm_nonneg (∑ l ∈ t, g l)]

/-- Uniformly bounded real families lie in `ℓ^∞`. -/
theorem memℓp_infty_of_abs_bound {ι : Type*} (f : ι → ℝ) (C : ℝ) (h : ∀ i, |f i| ≤ C) :
    Memℓp f ∞ :=
  ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using h i⟩

private lemma cfc_sqrt_hilbertBasisDiagCLM {ι : Type*} (e : HilbertBasis ι ℝ H) {lam : ι → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (hbdd : Memℓp lam ∞) (hsqrt_bdd : Memℓp (fun k ↦ √(lam k)) ∞) :
    CFC.sqrt (hilbertBasisDiagCLM e lam) = hilbertBasisDiagCLM e (fun k ↦ √(lam k)) := by
  refine CFC.sqrt_unique (a := hilbertBasisDiagCLM e lam)
    (b := hilbertBasisDiagCLM e (fun k ↦ √(lam k)))
    (ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span)
      (by
        rintro _ ⟨k, rfl⟩
        rw [ContinuousLinearMap.mul_def, comp_apply, hilbertBasisDiagCLM_apply_basis e hsqrt_bdd k,
          map_smul, hilbertBasisDiagCLM_apply_basis e hsqrt_bdd k, smul_smul,
          Real.mul_self_sqrt (hlam k), ← hilbertBasisDiagCLM_apply_basis e hbdd k]))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_hilbertBasisDiagCLM e fun k ↦ Real.sqrt_nonneg _))

/-- Diagonal operator factorization `T₁ = T₂^{1/2} (1 + D) T₂^{1/2}` in a common `HilbertBasis`. -/
theorem hilbertBasisDiagCLM_factorization {ι : Type*} (e : HilbertBasis ι ℝ H)
    {lam₁ lam₂ δ : ι → ℝ} (hlam₂ : ∀ k, 0 ≤ lam₂ k)
    (hbdd₁ : Memℓp lam₁ ∞) (hbdd₂ : Memℓp lam₂ ∞) (hbdd_δ : Memℓp δ ∞)
    (hsqrt_bdd : Memℓp (fun k ↦ √(lam₂ k)) ∞)
    (hrel : ∀ k, lam₁ k = (1 + δ k) * lam₂ k) :
    hilbertBasisDiagCLM e lam₁ =
      CFC.sqrt (hilbertBasisDiagCLM e lam₂) ∘L (1 + hilbertBasisDiagCLM e δ) ∘L
        CFC.sqrt (hilbertBasisDiagCLM e lam₂) := by
  rw [cfc_sqrt_hilbertBasisDiagCLM e hlam₂ hbdd₂ hsqrt_bdd]
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span) ?_
  rintro _ ⟨k, rfl⟩
  rw [comp_apply, comp_apply, add_apply, one_apply_eq_self,
    hilbertBasisDiagCLM_apply_basis e hsqrt_bdd k, map_add, map_smul, map_smul,
    hilbertBasisDiagCLM_apply_basis e hbdd_δ k, map_smul, map_smul,
    hilbertBasisDiagCLM_apply_basis e hsqrt_bdd k,
    hilbertBasisDiagCLM_apply_basis e hbdd₁ k, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  calc lam₁ k
    _ = (1 + δ k) * lam₂ k := hrel k
    _ = (1 + δ k) * (√(lam₂ k) * √(lam₂ k)) := by rw [Real.mul_self_sqrt (hlam₂ k)]
    _ = √(lam₂ k) * √(lam₂ k) + √(lam₂ k) * δ k * √(lam₂ k) := by ring

/-- Upper bound `h(l) ≤ 2` on the circle `𝕊¹` (`d = 1`). -/
theorem sphericalHarmonicDim_one_le (l : ℕ) :
    (sphericalHarmonicDim 1 l : ℝ) ≤ 2 := by
  rw [sphericalHarmonicDim_def,
    MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
    MvPolynomial.finrank_harmonicSubmodule_fin_two]
  split_ifs <;> norm_num

end BasisAndInjectivity

/-! ### Section 2: Proposition 3.1 — Range of $\mathcal{B}^{1/2}$ and inverse -/

section Proposition31

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace H] in
/-- Uniqueness of the degree-$l$ preimage under $b_l^{1/2}$ when $b_l$ is positive and
injective. -/
theorem postcompLp_cfc_sqrt_unique {d : ℕ} (hd : 1 ≤ d) {b : ℕ → (H →L[ℝ] H)}
    (hb : IsStrictlyPositiveSchoenbergOperatorSeq d b) (l : ℕ)
    {g₁ g₂ : Lp H 2 (σₛ d)}
    (h₁ : postcompLp d (CFC.sqrt (b l)) g₁ = postcompLp d (CFC.sqrt (b l)) g₂) :
    g₁ = g₂ := by
  have _ := hd
  exact postcompLp_injective_of_ker_eq_bot d
    (ker_cfc_sqrt_eq_bot_of_isPositive (hb.isPositive l) (hb.ker_eq_bot l)) h₁

/-- Spectral inverse relation: if $f \in L^2(\mathbb{S}^d; \mathcal{H})$ satisfies
$b_l^{1/2} P_l f = P_l u$ for all $l \ge 0$, then $\mathcal{B}^{1/2} f = u$ and
$f = \sum_{l=0}^\infty P_l f$. -/
theorem cfc_sqrt_schoenbergCovOp_eq_of_postcompLp_sphereProj {d : ℕ} (hd : 1 ≤ d)
    {b : ℕ → (H →L[ℝ] H)} (hb : IsStrictlyPositiveSchoenbergOperatorSeq d b)
    (f u : Lp H 2 (σₛ d))
    (hcomp : ∀ l : ℕ, postcompLp d (CFC.sqrt (b l)) (sphereProj d l f) = sphereProj d l u) :
    CFC.sqrt (schoenbergCovOp d b) f = u ∧ HasSum (fun l : ℕ ↦ sphereProj d l f) f := by
  have hsumm_sqrt := summable_schoenbergCovOp_sqrt_term hd hb.toIsSchoenbergOperatorSeq
  refine ⟨?_, hasSum_sphereProj d f⟩
  rw [cfc_sqrt_schoenbergCovOp hd hb.toIsSchoenbergOperatorSeq,
    schoenbergCovOp_apply d hsumm_sqrt f]
  simp_rw [hcomp]
  exact (hasSum_sphereProj d u).tsum_eq

/-- Unconditional series representation $\mathcal{B}^{-1/2} u = \sum_{l=0}^\infty b_l^{-1/2} P_l u$:
given $g_l \in L^2(\mathbb{S}^d; \mathcal{H})$ with $b_l^{1/2} g_l = P_l u$ and
$\sum_{l=0}^\infty \|g_l\|_{L^2(\mathbb{S}^d; \mathcal{H})}^2 < \infty$, the series
$f := \sum_{l=0}^\infty g_l$ converges unconditionally in $L^2(\mathbb{S}^d; \mathcal{H})$ and
satisfies $\mathcal{B}^{1/2} f = u$ and $P_l f = g_l$. -/
theorem hasSum_cfc_sqrt_schoenbergCovOp_inv {d : ℕ} (hd : 1 ≤ d)
    {b : ℕ → (H →L[ℝ] H)} (hb : IsStrictlyPositiveSchoenbergOperatorSeq d b)
    (u : Lp H 2 (σₛ d)) (g : ℕ → Lp H 2 (σₛ d))
    (hg : ∀ l : ℕ, postcompLp d (CFC.sqrt (b l)) (g l) = sphereProj d l u)
    (hsum : Summable fun l : ℕ ↦ ‖g l‖ ^ 2) :
    Summable g ∧ CFC.sqrt (schoenbergCovOp d b) (∑' l : ℕ, g l) = u ∧
      ∀ l : ℕ, sphereProj d l (∑' k : ℕ, g k) = g l := by
  have hinj (l : ℕ) :
      Function.Injective (postcompLp d (CFC.sqrt (b l)) : Lp H 2 (σₛ d) → Lp H 2 (σₛ d)) :=
    postcompLp_injective_of_ker_eq_bot d
      (ker_cfc_sqrt_eq_bot_of_isPositive (hb.isPositive l) (hb.ker_eq_bot l))
  have hproj_ne {l l' : ℕ} (hne : l' ≠ l) : sphereProj d l' (g l) = 0 := by
    refine hinj l ?_
    have hcomm : postcompLp d (CFC.sqrt (b l)) (sphereProj d l' (g l)) =
        sphereProj d l' (postcompLp d (CFC.sqrt (b l)) (g l)) :=
      congrArg (fun A ↦ A (g l)) (postcompLp_comp_sphereProj d l' (CFC.sqrt (b l)))
    rw [hcomm, hg l, ← comp_apply, sphereProj_comp_of_ne d hne.symm, zero_apply, map_zero]
  have hproj_self (l : ℕ) : sphereProj d l (g l) = g l :=
    ((hasSum_sphereProj d (g l)).unique (hasSum_single l fun l' hl' ↦ hproj_ne hl')).symm
  have horth : Pairwise fun l l' : ℕ ↦ ⟪g l, g l'⟫ = 0 := by
    intro l l' hne; rw [← hproj_self l, ← hproj_self l']
    exact inner_sphereProj_eq_zero_of_ne d hne (g l) (g l')
  have hsumm_g : Summable g := summable_of_pairwise_inner_eq_zero_lp d horth hsum
  have hproj_tsum (l : ℕ) : sphereProj d l (∑' k : ℕ, g k) = g l := by
    rw [(sphereProj d l).map_tsum hsumm_g, tsum_eq_single l]
    · exact hproj_self l
    · intro k hkl; exact hproj_ne hkl.symm
  refine ⟨hsumm_g, ?_, hproj_tsum⟩
  exact (cfc_sqrt_schoenbergCovOp_eq_of_postcompLp_sphereProj hd hb (∑' k : ℕ, g k) u fun l ↦ by
    rw [hproj_tsum l, hg l]).1

/-- Spectral range characterization of $\mathcal{B}^{1/2}$ (domain $D(\mathcal{B}^{-1/2})$) on
$L^2(\mathbb{S}^d; \mathcal{H})$ via levelwise preimages under $b_l^{1/2}$ on each harmonic
projection $P_l u$. -/
theorem mem_range_cfc_sqrt_schoenbergCovOp_iff {d : ℕ} (hd : 1 ≤ d)
    {b : ℕ → (H →L[ℝ] H)} (hb : IsStrictlyPositiveSchoenbergOperatorSeq d b)
    (u : Lp H 2 (σₛ d)) :
    u ∈ Set.range (⇑(CFC.sqrt (schoenbergCovOp d b))) ↔
      ∃ g : ℕ → Lp H 2 (σₛ d),
        (∀ l : ℕ, postcompLp d (CFC.sqrt (b l)) (g l) = sphereProj d l u) ∧
          Summable (fun l : ℕ ↦ ‖g l‖ ^ 2) := by
  have hsumm_sqrt := summable_schoenbergCovOp_sqrt_term hd hb.toIsSchoenbergOperatorSeq
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun l ↦ sphereProj d l f, fun l ↦ ?_, (hasSum_norm_sphereProj_sq d f).summable⟩
    have h1 := congrArg (fun A ↦ A f) (sphereProj_comp_schoenbergCovOp (H := H) d l hsumm_sqrt)
    rw [comp_apply, comp_apply,
      ← cfc_sqrt_schoenbergCovOp (H := H) hd hb.toIsSchoenbergOperatorSeq] at h1
    exact h1.symm
  · rintro ⟨g, hg, hsum⟩
    exact ⟨∑' l : ℕ, g l, (hasSum_cfc_sqrt_schoenbergCovOp_inv hd hb u g hg hsum).2.1⟩

end Proposition31

/-! ### Section 3: Theorem 3.1 — Functional Feldman–Hájek equivalence criterion -/

section Theorem31

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace H] in
private lemma tendsto_norm_zero_of_summable_dim_mul_hs_sq {d : ℕ} (hd : 1 ≤ d)
    {d_seq : ℕ → (H →L[ℝ] H)} (hd_hs : ∀ l : ℕ, (d_seq l).IsHilbertSchmidt)
    (hsum : Summable fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2) :
    Tendsto (fun l : ℕ ↦ ‖d_seq l‖) atTop (𝓝 0) := by
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  have hsq_le (l : ℕ) :
      ‖d_seq l‖ ^ 2 ≤ (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2 := by
    have hdim : (1 : ℝ) ≤ (sphericalHarmonicDim d l : ℝ) := by
      exact_mod_cast one_le_sphericalHarmonicDim hd l
    have h1 : ‖d_seq l‖ ≤ (d_seq l).hilbertSchmidtNorm :=
      (d_seq l).norm_le_hilbertSchmidtNorm e ((hd_hs l).hilbertSchmidtEnergy_ne_top e)
    calc ‖d_seq l‖ ^ 2
      _ ≤ (d_seq l).hilbertSchmidtNorm ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (d_seq l).hilbertSchmidtNorm_nonneg |>.mpr h1
      _ ≤ (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) hdim
  have h1 := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum.tendsto_atTop_zero
      (fun _ ↦ sq_nonneg _) hsq_le)
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun l ↦ ?_; dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _)]

private lemma isHilbertSchmidt_schoenbergCovOp_of_summable {d : ℕ} (hd : 1 ≤ d)
    {d_seq : ℕ → (H →L[ℝ] H)} (hd_hs : ∀ l : ℕ, (d_seq l).IsHilbertSchmidt)
    (hsum : Summable fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2) :
    (schoenbergCovOp d d_seq).IsHilbertSchmidt := by
  have hsumm_op := summable_postcompLp_comp_sphereProj_of_tendsto_norm_zero d
    (tendsto_norm_zero_of_summable_dim_mul_hs_sq hd hd_hs hsum)
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  let Ψ := sphericalTensorBasis d e
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ Ψ,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  have hnorm_p (p : (Σ l : ℕ, Fin (sphericalHarmonicDim d l)) × ι) :
      ‖schoenbergCovOp d d_seq (Ψ p)‖ ^ 2 = ‖d_seq p.1.1 (e p.2)‖ ^ 2 := by
    rcases p with ⟨⟨l, m⟩, k⟩
    rw [sphericalTensorBasis_apply, schoenbergCovOp_pureTensorLp_eq d l m hsumm_op,
      ← real_inner_self_eq_norm_sq, inner_pureTensorLp_pureTensorLp,
      integral_sphericalHarmonicBasisFun_mul]
    simp
  simp_rw [hnorm_p]
  refine summable_prod_of_nonneg (fun _ ↦ sq_nonneg _) |>.mpr ⟨fun lm ↦ ?_, ?_⟩
  · exact (hd_hs lm.1).summable_norm_sq_apply e
  · simp_rw [(hd_hs _).tsum_norm_sq_apply e]
    refine summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _) |>.mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simpa using hsum

private lemma ker_one_add_schoenbergCovOp_eq_bot (d : ℕ) {d_seq : ℕ → (H →L[ℝ] H)}
    (hsumm_op : Summable (fun l : ℕ ↦ postcompLp d (d_seq l) ∘L sphereProj d l))
    (hker : ∀ l : ℕ, LinearMap.ker (1 + d_seq l : H →L[ℝ] H).toLinearMap = ⊥) :
    LinearMap.ker (1 + schoenbergCovOp d d_seq :
      Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)).toLinearMap = ⊥ := by
  have hcomm_all (l : ℕ) (f : Lp H 2 (σₛ d)) :
      sphereProj d l (schoenbergCovOp d d_seq f) = postcompLp d (d_seq l) (sphereProj d l f) :=
    (congrArg (fun A ↦ A f) (sphereProj_comp_schoenbergCovOp (H := H) d l hsumm_op)).trans
      (comp_apply _ _ f)
  rw [Submodule.eq_bot_iff]; intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, add_apply, one_apply_eq_self] at hf
  have hproj0 (l : ℕ) : sphereProj d l f = 0 := by
    have h1 := congrArg (sphereProj d l) hf
    rw [map_add, hcomm_all l f, map_zero] at h1
    have h2 : postcompLp d (1 + d_seq l) (sphereProj d l f) = 0 :=
      (postcompLp_one_add_apply d (d_seq l) (sphereProj d l f)).trans h1
    exact postcompLp_injective_of_ker_eq_bot d (hker l) (h2.trans (map_zero _).symm)
  have hsum := hasSum_sphereProj d f; simp_rw [hproj0] at hsum; exact hsum.unique hasSum_zero

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private lemma clm_comp_apply₂ {E F G K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (A : G →L[ℝ] K) (B : F →L[ℝ] G) (C : E →L[ℝ] F) (x : E) :
    (A ∘L B ∘L C) x = A (B (C x)) := by
  rw [comp_apply, comp_apply]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private lemma schoenbergCovOp_factorization_basis_step {d : ℕ}
    (B₁ S₂ D_op : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)) (b₁_l s₂_l d_l : H →L[ℝ] H)
    (Y : C(𝕊 d, ℝ)) (v : H)
    (hb₁ : B₁ (pureTensorLp d Y v) = pureTensorLp d Y (b₁_l v))
    (hfac : b₁_l = s₂_l ∘L (1 + d_l) ∘L s₂_l)
    (hS₂_pt : ∀ w : H, S₂ (pureTensorLp d Y w) = pureTensorLp d Y (s₂_l w))
    (hD_pt : D_op (pureTensorLp d Y (s₂_l v)) = pureTensorLp d Y (d_l (s₂_l v))) :
    B₁ (pureTensorLp d Y v) = (S₂ ∘L (1 + D_op) ∘L S₂) (pureTensorLp d Y v) := by
  have hb_step : b₁_l v = s₂_l (s₂_l v + d_l (s₂_l v)) := by
    have h1 := (congrArg (fun T ↦ T v) hfac).trans (clm_comp_apply₂ s₂_l (1 + d_l) s₂_l v)
    rw [add_apply, one_apply_eq_self] at h1
    exact h1
  have hRHS : (S₂ ∘L (1 + D_op) ∘L S₂) (pureTensorLp d Y v) =
      S₂ (pureTensorLp d Y (s₂_l v) + D_op (pureTensorLp d Y (s₂_l v))) := by
    rw [clm_comp_apply₂ S₂ (1 + D_op) S₂, hS₂_pt v, add_apply, one_apply_eq_self]
  have step1 : B₁ (pureTensorLp d Y v) = pureTensorLp d Y (s₂_l (s₂_l v + d_l (s₂_l v))) :=
    hb₁.trans (congrArg (pureTensorLp d Y) hb_step)
  have step2 : pureTensorLp d Y (s₂_l (s₂_l v + d_l (s₂_l v))) =
      S₂ (pureTensorLp d Y (s₂_l v + d_l (s₂_l v))) := (hS₂_pt _).symm
  have step3 : S₂ (pureTensorLp d Y (s₂_l v + d_l (s₂_l v))) =
      S₂ (pureTensorLp d Y (s₂_l v) + D_op (pureTensorLp d Y (s₂_l v))) :=
    congrArg S₂ ((pureTensorLp_add_eq d Y (s₂_l v) (d_l (s₂_l v))).trans
      (congrArg (pureTensorLp d Y (s₂_l v) + ·) hD_pt.symm))
  exact step1.trans (step2.trans (step3.trans hRHS.symm))

private lemma schoenbergCovOp_factorization_of_levelwise {d : ℕ} (hd : 1 ≤ d)
    {b₁ b₂ d_seq : ℕ → (H →L[ℝ] H)}
    (hb₁ : IsSchoenbergOperatorSeq d b₁) (hb₂ : IsSchoenbergOperatorSeq d b₂)
    (hsumm_d : Summable (fun l : ℕ ↦ postcompLp d (d_seq l) ∘L sphereProj d l))
    (hfac : ∀ l : ℕ, b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_seq l) ∘L CFC.sqrt (b₂ l)) :
    schoenbergCovOp d b₁ =
      CFC.sqrt (schoenbergCovOp d b₂) ∘L (1 + schoenbergCovOp d d_seq) ∘L
        CFC.sqrt (schoenbergCovOp d b₂) := by
  have hsumm_b₁ := summable_schoenbergCovOp_term hd hb₁
  have hsumm_s₂ := summable_schoenbergCovOp_sqrt_term hd hb₂
  rw [cfc_sqrt_schoenbergCovOp (H := H) hd hb₂]
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (sphericalTensorBasis d e).dense_span)
    fun y hy ↦ ?_
  rcases hy with ⟨⟨⟨l, m⟩, k⟩, rfl⟩
  rw [sphericalTensorBasis_apply]
  exact schoenbergCovOp_factorization_basis_step
    (schoenbergCovOp d b₁) (schoenbergCovOp d fun k' ↦ CFC.sqrt (b₂ k')) (schoenbergCovOp d d_seq)
    (b₁ l) (CFC.sqrt (b₂ l)) (d_seq l) (sphericalHarmonicBasisFun d l m) (e k)
    (schoenbergCovOp_pureTensorLp_eq d l m hsumm_b₁ (e k))
    (hfac l)
    (fun w ↦ schoenbergCovOp_pureTensorLp_eq d l m hsumm_s₂ w)
    (schoenbergCovOp_pureTensorLp_eq d l m hsumm_d _)

omit [TopologicalSpace.SeparableSpace H] in
private lemma ker_eq_bot_of_isPositive_comp_selfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E}
    (hT_pos : T.IsPositive) (hT_ker : LinearMap.ker T.toLinearMap = ⊥)
    (ι : H →L[ℝ] E) (hι_inj : Function.Injective ι) :
    LinearMap.ker (ι.adjoint ∘L T ∘L ι).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have hinner0 : ⟪T (ι x), ι x⟫_ℝ = 0 := by
    simpa [comp_apply, adjoint_inner_left] using congrArg (fun v ↦ ⟪v, x⟫_ℝ) hx
  have hTx0 : T (ι x) = 0 := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_zero_left]
    have hquad (t : ℝ) : 0 ≤ ⟪T y, y⟫_ℝ * (t * t) + (2 * ⟪T (ι x), y⟫_ℝ) * t + 0 := by
      have hp := hT_pos.inner_nonneg_left (ι x + t • y)
      have hsym : ⟪T y, ι x⟫_ℝ = ⟪T (ι x), y⟫_ℝ :=
        (hT_pos.isSymmetric y (ι x)).trans (real_inner_comm _ _)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hinner0, hsym] at hp
      linarith
    have hdisc := discrim_le_zero hquad; rw [discrim] at hdisc
    nlinarith [sq_nonneg ⟪T (ι x), y⟫_ℝ]
  exact hι_inj (((Submodule.eq_bot_iff _).mp hT_ker (ι x) (LinearMap.mem_ker.mpr hTx0)).trans
    (map_zero ι).symm)

private lemma one_add_isPositive_of_operator_factorization {d : ℕ} (hd : 1 ≤ d)
    {b₁ b₂ : ℕ → (H →L[ℝ] H)}
    (hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d b₁)
    (hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d b₂)
    {D : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)} (hD_sa : IsSelfAdjoint D)
    (hcov_eq : schoenbergCovOp d b₁ =
      CFC.sqrt (schoenbergCovOp d b₂) ∘L (1 + D) ∘L CFC.sqrt (schoenbergCovOp d b₂)) :
    (1 + D : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  have hID_symm : (1 + D : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)).toLinearMap.IsSymmetric :=
    fun u v ↦ by
      have hD_symm : ⟪D u, v⟫_ℝ = ⟪u, D v⟫_ℝ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD_sa) u v
      change ⟪(1 + D) u, v⟫_ℝ = ⟪u, (1 + D) v⟫_ℝ
      rw [add_apply, add_apply, one_apply_eq_self, one_apply_eq_self,
        inner_add_left, inner_add_right, hD_symm]
  refine ⟨hID_symm, fun f ↦ ?_⟩
  have hB₂_pos := isPositive_schoenbergCovOp d hb₂.isPositive
    (summable_schoenbergCovOp_term hd hb₂.toIsSchoenbergOperatorSeq)
  have hB₂_ker := (ker_schoenbergCovOp_eq_bot_iff hd hb₂.toIsSchoenbergOperatorSeq).mpr
    hb₂.ker_eq_bot
  have hB₁_pos := isPositive_schoenbergCovOp d hb₁.isPositive
    (summable_schoenbergCovOp_term hd hb₁.toIsSchoenbergOperatorSeq)
  let S₂ : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d) := CFC.sqrt (schoenbergCovOp d b₂)
  have hS₂_pos : S₂.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CFC.sqrt_nonneg (schoenbergCovOp d b₂) : (0 : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)) ≤ _)
  have hdense : DenseRange S₂ := denseRange_cfc_sqrt_of_isPositive_ker_eq_bot hB₂_pos hB₂_ker
  refine hdense.induction_on f
    (isClosed_le continuous_const ((1 + D).continuous.inner continuous_id)) fun g ↦ ?_
  have hCg : schoenbergCovOp d b₁ g = S₂ ((1 + D) (S₂ g)) :=
    (congrArg (fun T ↦ T g) hcov_eq).trans (clm_comp_apply₂ S₂ (1 + D) S₂ g)
  calc 0 ≤ ⟪schoenbergCovOp d b₁ g, g⟫ := hB₁_pos.inner_nonneg_left g
    _ = ⟪S₂ ((1 + D) (S₂ g)), g⟫ := by rw [hCg]
    _ = ⟪(1 + D) (S₂ g), S₂ g⟫ := hS₂_pos.isSymmetric _ g

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private lemma levelwise_factorization_calc {d : ℕ}
    (B₁ S₂ D : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)) (b₁_l s₂_l d_lm : H →L[ℝ] H)
    (Y : C(𝕊 d, ℝ)) (x y : H)
    (hs₂_symm : ∀ u v : H, ⟪s₂_l u, v⟫_ℝ = ⟪u, s₂_l v⟫_ℝ)
    (hS₂_symm : ∀ u v : Lp H 2 (σₛ d), ⟪S₂ u, v⟫_ℝ = ⟪u, S₂ v⟫_ℝ)
    (hcov_pt : B₁ (pureTensorLp d Y x) = S₂ ((1 + D) (S₂ (pureTensorLp d Y x))))
    (hS₂_x : S₂ (pureTensorLp d Y x) = pureTensorLp d Y (s₂_l x))
    (hS₂_y : S₂ (pureTensorLp d Y y) = pureTensorLp d Y (s₂_l y))
    (h1 : ⟪b₁_l x, y⟫_ℝ = ⟪B₁ (pureTensorLp d Y x), pureTensorLp d Y y⟫_ℝ)
    (h_mid : ⟪(1 + D) (pureTensorLp d Y (s₂_l x)), pureTensorLp d Y (s₂_l y)⟫_ℝ =
      ⟪s₂_l x, s₂_l y⟫_ℝ + ⟪d_lm (s₂_l x), s₂_l y⟫_ℝ) :
    ⟪b₁_l x, y⟫_ℝ = ⟪(s₂_l ∘L (1 + d_lm) ∘L s₂_l) x, y⟫_ℝ := by
  have step1 : ⟪B₁ (pureTensorLp d Y x), pureTensorLp d Y y⟫_ℝ =
      ⟪S₂ ((1 + D) (S₂ (pureTensorLp d Y x))), pureTensorLp d Y y⟫_ℝ :=
    congrArg (fun z ↦ ⟪z, pureTensorLp d Y y⟫_ℝ) hcov_pt
  have step2 := hS₂_symm ((1 + D) (S₂ (pureTensorLp d Y x))) (pureTensorLp d Y y)
  have step3 : ⟪(1 + D) (S₂ (pureTensorLp d Y x)), S₂ (pureTensorLp d Y y)⟫_ℝ =
      ⟪(1 + D) (pureTensorLp d Y (s₂_l x)), pureTensorLp d Y (s₂_l y)⟫_ℝ :=
    congrArg₂ (fun u v ↦ ⟪(1 + D) u, v⟫_ℝ) hS₂_x hS₂_y
  have step4 : ⟪s₂_l x, s₂_l y⟫_ℝ + ⟪d_lm (s₂_l x), s₂_l y⟫_ℝ =
      ⟪s₂_l (s₂_l x), y⟫_ℝ + ⟪s₂_l (d_lm (s₂_l x)), y⟫_ℝ :=
    congrArg₂ (· + ·) (hs₂_symm (s₂_l x) y).symm (hs₂_symm (d_lm (s₂_l x)) y).symm
  have hcomp : (s₂_l ∘L (1 + d_lm) ∘L s₂_l) x = s₂_l (s₂_l x) + s₂_l (d_lm (s₂_l x)) := by
    rw [clm_comp_apply₂, add_apply, one_apply_eq_self, map_add]
  have step5 : ⟪s₂_l (s₂_l x), y⟫_ℝ + ⟪s₂_l (d_lm (s₂_l x)), y⟫_ℝ =
      ⟪(s₂_l ∘L (1 + d_lm) ∘L s₂_l) x, y⟫_ℝ := by
    rw [hcomp, inner_add_left]
  exact h1.trans (step1.trans (step2.trans (step3.trans (h_mid.trans (step4.trans step5)))))

private lemma levelwise_factorization_mode {d : ℕ} (hd : 1 ≤ d)
    {b₁ b₂ : ℕ → (H →L[ℝ] H)}
    (hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d b₁)
    (hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d b₂)
    {D : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)}
    (hcov_eq : schoenbergCovOp d b₁ =
      CFC.sqrt (schoenbergCovOp d b₂) ∘L (1 + D) ∘L CFC.sqrt (schoenbergCovOp d b₂))
    (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
    b₁ l = CFC.sqrt (b₂ l) ∘L (1 + harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) ∘L
      D ∘L pureTensorLp d (sphericalHarmonicBasisFun d l m)) ∘L CFC.sqrt (b₂ l) := by
  let Y := sphericalHarmonicBasisFun d l m
  let d_lm : H →L[ℝ] H := harmonicEvalFunctional d Y ∘L D ∘L pureTensorLp d Y
  have hsumm_b₁ := summable_schoenbergCovOp_term hd hb₁.toIsSchoenbergOperatorSeq
  have hsumm_s₂ := summable_schoenbergCovOp_sqrt_term hd hb₂.toIsSchoenbergOperatorSeq
  have hs₂_symm (u v : H) : ⟪CFC.sqrt (b₂ l) u, v⟫_ℝ = ⟪u, CFC.sqrt (b₂ l) v⟫_ℝ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (CFC.sqrt_nonneg (b₂ l) : (0 : H →L[ℝ] H) ≤ _)).isSelfAdjoint) u v
  let S₂ := schoenbergCovOp d (fun k ↦ CFC.sqrt (b₂ k))
  have hS₂_symm (u v : Lp H 2 (σₛ d)) : ⟪S₂ u, v⟫_ℝ = ⟪u, S₂ v⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_schoenbergCovOp d
        (fun k ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (CFC.sqrt_nonneg (b₂ k) : (0 : H →L[ℝ] H) ≤ _)).isSelfAdjoint) hsumm_s₂) u v
  have hcov_eq' : schoenbergCovOp d b₁ = S₂ ∘L (1 + D) ∘L S₂ := by
    dsimp only [S₂]
    rwa [← cfc_sqrt_schoenbergCovOp (H := H) hd hb₂.toIsSchoenbergOperatorSeq]
  have hS₂_pt (v : H) : S₂ (pureTensorLp d Y v) = pureTensorLp d Y (CFC.sqrt (b₂ l) v) :=
    schoenbergCovOp_pureTensorLp_eq d l m hsumm_s₂ v
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  have hdiag : (∫ z : 𝕊 d, Y z * Y z ∂σₛ d) = 1 :=
    (integral_sphericalHarmonicBasisFun_mul d l l m m).trans
      (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  have h1 : ⟪b₁ l x, y⟫_ℝ =
      ⟪schoenbergCovOp d b₁ (pureTensorLp d Y x), pureTensorLp d Y y⟫_ℝ := by
    rw [schoenbergCovOp_pureTensorLp_eq d l m hsumm_b₁ x, inner_pureTensorLp_pureTensorLp,
      hdiag, one_mul]
  have hD_pt : ⟪D (pureTensorLp d Y (CFC.sqrt (b₂ l) x)),
        pureTensorLp d Y (CFC.sqrt (b₂ l) y)⟫_ℝ =
      ⟪d_lm (CFC.sqrt (b₂ l) x), CFC.sqrt (b₂ l) y⟫_ℝ := by
    have hcomm₁ : ⟪D (pureTensorLp d Y (CFC.sqrt (b₂ l) x)),
          pureTensorLp d Y (CFC.sqrt (b₂ l) y)⟫_ℝ =
        ⟪pureTensorLp d Y (CFC.sqrt (b₂ l) y),
          D (pureTensorLp d Y (CFC.sqrt (b₂ l) x))⟫_ℝ := real_inner_comm _ _
    have hcomm₂ : ⟪CFC.sqrt (b₂ l) y, d_lm (CFC.sqrt (b₂ l) x)⟫_ℝ =
        ⟪d_lm (CFC.sqrt (b₂ l) x), CFC.sqrt (b₂ l) y⟫_ℝ := real_inner_comm _ _
    have hcomp_d : d_lm (CFC.sqrt (b₂ l) x) =
        harmonicEvalFunctional d Y (D (pureTensorLp d Y (CFC.sqrt (b₂ l) x))) :=
      clm_comp_apply₂ (harmonicEvalFunctional d Y) D (pureTensorLp d Y) (CFC.sqrt (b₂ l) x)
    rw [hcomm₁, inner_pureTensorLp_eq d Y (CFC.sqrt (b₂ l) y), ← hcomp_d]
    exact hcomm₂
  have h_mid : ⟪(1 + D) (pureTensorLp d Y (CFC.sqrt (b₂ l) x)),
        pureTensorLp d Y (CFC.sqrt (b₂ l) y)⟫_ℝ =
      ⟪CFC.sqrt (b₂ l) x, CFC.sqrt (b₂ l) y⟫_ℝ +
        ⟪d_lm (CFC.sqrt (b₂ l) x), CFC.sqrt (b₂ l) y⟫_ℝ := by
    rw [add_apply, one_apply_eq_self, inner_add_left, inner_pureTensorLp_pureTensorLp,
      hdiag, one_mul, hD_pt]
  have hcov_pt : schoenbergCovOp d b₁ (pureTensorLp d Y x) =
      S₂ ((1 + D) (S₂ (pureTensorLp d Y x))) :=
    (congrArg (fun T ↦ T (pureTensorLp d Y x)) hcov_eq').trans
      (clm_comp_apply₂ S₂ (1 + D) S₂ (pureTensorLp d Y x))
  exact levelwise_factorization_calc (schoenbergCovOp d b₁) S₂ D (b₁ l) (CFC.sqrt (b₂ l)) d_lm
    Y x y hs₂_symm hS₂_symm hcov_pt (hS₂_pt x) (hS₂_pt y) h1 h_mid

private lemma exists_levelwise_factorization_of_operator_factorization {d : ℕ} (hd : 1 ≤ d)
    {b₁ b₂ : ℕ → (H →L[ℝ] H)}
    (hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d b₁)
    (hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d b₂)
    {D : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)}
    (hD_sa : IsSelfAdjoint D) (hD_hs : D.IsHilbertSchmidt)
    (hID_ker : LinearMap.ker (1 + D : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)).toLinearMap = ⊥)
    (hcov_eq : schoenbergCovOp d b₁ =
      CFC.sqrt (schoenbergCovOp d b₂) ∘L (1 + D) ∘L CFC.sqrt (schoenbergCovOp d b₂)) :
    ∃ d_seq : ℕ → (H →L[ℝ] H),
      (∀ l : ℕ, IsSelfAdjoint (d_seq l) ∧ (d_seq l).IsHilbertSchmidt ∧
        LinearMap.ker (1 + d_seq l : H →L[ℝ] H).toLinearMap = ⊥ ∧
        b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_seq l) ∘L CFC.sqrt (b₂ l)) ∧
      ∀ (l : ℕ) (m : Fin (sphericalHarmonicDim d l)),
        d_seq l = harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) ∘L D ∘L
          pureTensorLp d (sphericalHarmonicBasisFun d l m) := by
  let m₀ (l : ℕ) : Fin (sphericalHarmonicDim d l) := ⟨0, one_le_sphericalHarmonicDim hd l⟩
  generalize hd_lm_def : (fun (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) ↦
    harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) ∘L D ∘L
      pureTensorLp d (sphericalHarmonicBasisFun d l m)) = d_lm
  have hd_lm_apply (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) (x : H) :
      d_lm l m x = harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m)
        (D (pureTensorLp d (sphericalHarmonicBasisFun d l m) x)) := by
    rw [← hd_lm_def]; rfl
  let d_seq : ℕ → (H →L[ℝ] H) := fun l ↦ d_lm l (m₀ l)
  have hd_lm_sa (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) : IsSelfAdjoint (d_lm l m) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    change ⟪d_lm l m x, y⟫_ℝ = ⟪x, d_lm l m y⟫_ℝ
    rw [hd_lm_apply, hd_lm_apply, real_inner_comm y, ← inner_pureTensorLp_eq,
      real_inner_comm (D _) (pureTensorLp d _ y), ← inner_pureTensorLp_eq]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD_sa) _ _
  have hd_lm_fac (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
      b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_lm l m) ∘L CFC.sqrt (b₂ l) := by
    rw [← hd_lm_def]
    exact levelwise_factorization_mode hd hb₁ hb₂ hcov_eq l m
  have hd_lm_eq (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) : d_lm l m = d_seq l := by
    have hb₂_pos := hb₂.toIsSchoenbergOperatorSeq.isPositive l
    have hb₂_ker := hb₂.ker_eq_bot l
    have hS₂_inj : Function.Injective (⇑(CFC.sqrt (b₂ l))) :=
      LinearMap.ker_eq_bot.mp (ker_cfc_sqrt_eq_bot_of_isPositive hb₂_pos hb₂_ker)
    refine ContinuousLinearMap.ext fun y ↦ ?_
    refine (denseRange_cfc_sqrt_of_isPositive_ker_eq_bot hb₂_pos hb₂_ker).induction_on y
      (isClosed_eq (d_lm l m).continuous (d_seq l).continuous) fun x ↦ ?_
    have heq := congrArg (fun A ↦ A x) ((hd_lm_fac l m).symm.trans (hd_lm_fac l (m₀ l)))
    rw [comp_apply, comp_apply, comp_apply, comp_apply] at heq
    have h1 := hS₂_inj heq
    rw [add_apply, one_apply_eq_self, add_apply, one_apply_eq_self] at h1
    exact add_left_cancel h1
  have hID_pos := one_add_isPositive_of_operator_factorization hd hb₁ hb₂ hD_sa hcov_eq
  refine ⟨d_seq, fun l ↦ ?_, fun l m ↦ (hd_lm_eq l m).symm.trans (by rw [← hd_lm_def])⟩
  have hd_seq_hs : (d_seq l).IsHilbertSchmidt := by
    dsimp [d_seq]; rw [← hd_lm_def]; exact (hD_hs.comp_right _).comp_left _
  refine ⟨hd_lm_sa l (m₀ l), hd_seq_hs, ?_, hd_lm_fac l (m₀ l)⟩
  have hadj : (pureTensorLp d (sphericalHarmonicBasisFun d l (m₀ l)) :
      H →L[ℝ] Lp H 2 (σₛ d)).adjoint =
      harmonicEvalFunctional d (sphericalHarmonicBasisFun d l (m₀ l)) := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℝ fun x ↦ ?_
    rw [adjoint_inner_right, inner_pureTensorLp_eq]
  have h1d : (1 + d_seq l : H →L[ℝ] H) =
      (pureTensorLp d (sphericalHarmonicBasisFun d l (m₀ l))).adjoint ∘L (1 + D) ∘L
        pureTensorLp d (sphericalHarmonicBasisFun d l (m₀ l)) := by
    rw [hadj]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hbasis : harmonicEvalFunctional d (sphericalHarmonicBasisFun d l (m₀ l))
        (pureTensorLp d (sphericalHarmonicBasisFun d l (m₀ l)) x) = x :=
      (harmonicEvalFunctional_pureTensorLp_basis d l l (m₀ l) (m₀ l) x).trans
        (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    change x + d_seq l x = harmonicEvalFunctional d (sphericalHarmonicBasisFun d l (m₀ l))
      ((1 + D) (pureTensorLp d (sphericalHarmonicBasisFun d l (m₀ l)) x))
    rw [add_apply, one_apply_eq_self, map_add, hbasis, hd_lm_apply]
  rw [h1d]
  refine ker_eq_bot_of_isPositive_comp_selfAdjoint hID_pos hID_ker _ fun x y hxy ↦ ?_
  have h0 := congrArg (harmonicEvalFunctional d (sphericalHarmonicBasisFun d l (m₀ l))) hxy
  rw [harmonicEvalFunctional_pureTensorLp_basis, harmonicEvalFunctional_pureTensorLp_basis] at h0
  simpa only [↓reduceIte] using h0

private lemma summable_dim_mul_hs_sq_of_levelwise_projection (d : ℕ)
    {D : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d)} (hD_hs : D.IsHilbertSchmidt)
    {d_seq : ℕ → (H →L[ℝ] H)}
    (hd_eq : ∀ (l : ℕ) (m : Fin (sphericalHarmonicDim d l)),
      d_seq l = harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m) ∘L D ∘L
        pureTensorLp d (sphericalHarmonicBasisFun d l m)) :
    Summable (fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2) := by
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H
  let Ψ := sphericalTensorBasis d e
  have hY_norm (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) :
      ‖ContinuousMap.toLp 2 (σₛ d) ℝ (sphericalHarmonicBasisFun d l m)‖ = 1 := by
    rw [toLp_sphericalHarmonicBasisFun]
    exact (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1))).orthonormal.1 ⟨l, m⟩
  have hsum_Ψ : Summable (fun p : (Σ l : ℕ, Fin (sphericalHarmonicDim d l)) × ι ↦
      ‖D (Ψ p)‖ ^ 2) := hD_hs.summable_norm_sq_apply Ψ
  have hterm_le (l : ℕ) (m : Fin (sphericalHarmonicDim d l)) (k : ι) :
      ‖d_seq l (e k)‖ ^ 2 ≤ ‖D (Ψ (⟨l, m⟩, k))‖ ^ 2 := by
    rw [hd_eq l m]; dsimp only [comp_apply]; rw [← sphericalTensorBasis_apply]
    have hnorm_ev : ‖harmonicEvalFunctional d (sphericalHarmonicBasisFun d l m)
        (D (Ψ (⟨l, m⟩, k)))‖ ≤ ‖D (Ψ (⟨l, m⟩, k))‖ := by
      rw [harmonicEvalFunctional_apply]
      exact (norm_integral_continuousMap_smul_lp_le d
        (sphericalHarmonicBasisFun d l m) _).trans_eq (by rw [hY_norm l m, one_mul])
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hnorm_ev
  have hdom : Summable (fun l : ℕ ↦
      ∑ m : Fin (sphericalHarmonicDim d l), ∑' k : ι, ‖D (Ψ (⟨l, m⟩, k))‖ ^ 2) := by
    have h1 : Summable (fun lm : Σ l : ℕ, Fin (sphericalHarmonicDim d l) ↦
        ∑' k : ι, ‖D (Ψ (lm, k))‖ ^ 2) :=
      (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _) |>.mp hsum_Ψ).2
    have h2 := (summable_sigma_of_nonneg (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) |>.mp h1).2
    exact h2.congr fun l ↦ by rw [tsum_fintype]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hdom
  have hinner_le (m : Fin (sphericalHarmonicDim d l)) :
      (d_seq l).hilbertSchmidtNorm ^ 2 ≤ ∑' k : ι, ‖D (Ψ (⟨l, m⟩, k))‖ ^ 2 := by
    have hd_hs_l : (d_seq l).IsHilbertSchmidt := by
      rw [hd_eq l m]; exact (hD_hs.comp_right _).comp_left _
    rw [← hd_hs_l.tsum_norm_sq_apply e]
    exact Summable.tsum_le_tsum (fun k ↦ hterm_le l m k)
      (hd_hs_l.summable_norm_sq_apply e)
      ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _) |>.mp hsum_Ψ).1 ⟨l, m⟩)
  calc (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2
    _ = ∑ _m : Fin (sphericalHarmonicDim d l), (d_seq l).hilbertSchmidtNorm ^ 2 := by simp
    _ ≤ ∑ m : Fin (sphericalHarmonicDim d l), ∑' k : ι, ‖D (Ψ (⟨l, m⟩, k))‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ hinner_le m

private lemma measureEquiv_of_summable_hilbertSchmidtNorm_sq {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Lp H 2 (σₛ d))] [BorelSpace (Lp H 2 (σₛ d))]
    {b₁ b₂ d_seq : ℕ → (H →L[ℝ] H)}
    (hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d b₁)
    (hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d b₂)
    {P₁ P₂ : Measure (Lp H 2 (σₛ d))} [IsGaussian P₁] [IsGaussian P₂]
    (hmean₁ : P₁[id] = 0) (hmean₂ : P₂[id] = 0)
    (hcov₁ : centeredCovarianceOperator P₁ = schoenbergCovOp d b₁)
    (hcov₂ : centeredCovarianceOperator P₂ = schoenbergCovOp d b₂)
    (hd_prop : ∀ l : ℕ, IsSelfAdjoint (d_seq l) ∧ (d_seq l).IsHilbertSchmidt ∧
      LinearMap.ker (1 + d_seq l : H →L[ℝ] H).toLinearMap = ⊥ ∧
      b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_seq l) ∘L CFC.sqrt (b₂ l))
    (hsum : Summable (fun l : ℕ ↦
      (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2)) :
    MeasureEquiv P₁ P₂ := by
  have : SecondCountableTopology (Lp H 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  have hker₁ : LinearMap.ker (centeredCovarianceOperator P₁).toLinearMap = ⊥ := by
    rw [hcov₁]
    exact (ker_schoenbergCovOp_eq_bot_iff hd hb₁.toIsSchoenbergOperatorSeq).mpr hb₁.ker_eq_bot
  have hker₂ : LinearMap.ker (centeredCovarianceOperator P₂).toLinearMap = ⊥ := by
    rw [hcov₂]
    exact (ker_schoenbergCovOp_eq_bot_iff hd hb₂.toIsSchoenbergOperatorSeq).mpr hb₂.ker_eq_bot
  have hsumm_op := summable_postcompLp_comp_sphereProj_of_tendsto_norm_zero d
    (tendsto_norm_zero_of_summable_dim_mul_hs_sq hd (fun l ↦ (hd_prop l).2.1) hsum)
  have hcov_eq : centeredCovarianceOperator P₁ =
      CFC.sqrt (centeredCovarianceOperator P₂) ∘L (1 + schoenbergCovOp d d_seq) ∘L
        CFC.sqrt (centeredCovarianceOperator P₂) := by
    calc centeredCovarianceOperator P₁
      _ = schoenbergCovOp d b₁ := hcov₁
      _ = CFC.sqrt (schoenbergCovOp d b₂) ∘L (1 + schoenbergCovOp d d_seq) ∘L
            CFC.sqrt (schoenbergCovOp d b₂) :=
          schoenbergCovOp_factorization_of_levelwise (H := H) hd hb₁.toIsSchoenbergOperatorSeq
            hb₂.toIsSchoenbergOperatorSeq hsumm_op (fun l ↦ (hd_prop l).2.2.2)
      _ = CFC.sqrt (centeredCovarianceOperator P₂) ∘L (1 + schoenbergCovOp d d_seq) ∘L
            CFC.sqrt (centeredCovarianceOperator P₂) :=
          congrArg (fun T : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d) ↦
            CFC.sqrt T ∘L (1 + schoenbergCovOp d d_seq) ∘L CFC.sqrt T) hcov₂.symm
  exact (ProbabilityTheory.isGaussian_measureEquiv_iff_hilbertSchmidt hmean₁ hmean₂ hker₁ hker₂).mpr
    ⟨schoenbergCovOp d d_seq,
      isSelfAdjoint_schoenbergCovOp d (fun l ↦ (hd_prop l).1) hsumm_op,
      isHilbertSchmidt_schoenbergCovOp_of_summable hd (fun l ↦ (hd_prop l).2.1) hsum,
      ker_one_add_schoenbergCovOp_eq_bot d hsumm_op (fun l ↦ (hd_prop l).2.2.1), hcov_eq⟩

/-- Functional Feldman–Hájek equivalence criterion on $L^2(\mathbb{S}^d; \mathcal{H})$:
centered Gaussian Borel probability measures $\mathbf{P}_1, \mathbf{P}_2$ with strictly
positive Schoenberg covariance sequences $b^{(1)}, b^{(2)}$ are equivalent iff
$b_l^{(1)} = (b_l^{(2)})^{1/2} (1 + d_l) (b_l^{(2)})^{1/2}$ for self-adjoint Hilbert–Schmidt
operators $d_l$ with $\ker(1 + d_l) = \{0\}$ and
$\sum_{l=0}^\infty h(l)\,\|d_l\|_{\mathcal{L}_2(\mathcal{H})}^2 < \infty$. -/
theorem measureEquiv_iff_summable_hilbertSchmidtNorm_sq {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Lp H 2 (σₛ d))] [BorelSpace (Lp H 2 (σₛ d))]
    {b₁ b₂ : ℕ → (H →L[ℝ] H)}
    (hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d b₁)
    (hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d b₂)
    {P₁ P₂ : Measure (Lp H 2 (σₛ d))} [IsGaussian P₁] [IsGaussian P₂]
    (hmean₁ : P₁[id] = 0) (hmean₂ : P₂[id] = 0)
    (hcov₁ : centeredCovarianceOperator P₁ = schoenbergCovOp d b₁)
    (hcov₂ : centeredCovarianceOperator P₂ = schoenbergCovOp d b₂) :
    MeasureEquiv P₁ P₂ ↔
      ∃ d_seq : ℕ → (H →L[ℝ] H),
        (∀ l : ℕ, IsSelfAdjoint (d_seq l) ∧ (d_seq l).IsHilbertSchmidt ∧
          LinearMap.ker (1 + d_seq l : H →L[ℝ] H).toLinearMap = ⊥ ∧
          b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_seq l) ∘L CFC.sqrt (b₂ l)) ∧
        Summable (fun l : ℕ ↦
          (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2) := by
  have : SecondCountableTopology (Lp H 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  have hker₁ : LinearMap.ker (centeredCovarianceOperator P₁).toLinearMap = ⊥ := by
    rw [hcov₁]
    exact (ker_schoenbergCovOp_eq_bot_iff hd hb₁.toIsSchoenbergOperatorSeq).mpr hb₁.ker_eq_bot
  have hker₂ : LinearMap.ker (centeredCovarianceOperator P₂).toLinearMap = ⊥ := by
    rw [hcov₂]
    exact (ker_schoenbergCovOp_eq_bot_iff hd hb₂.toIsSchoenbergOperatorSeq).mpr hb₂.ker_eq_bot
  refine ⟨fun heq ↦ ?_, fun ⟨d_seq, hd_prop, hsum⟩ ↦
    measureEquiv_of_summable_hilbertSchmidtNorm_sq
      hd hb₁ hb₂ hmean₁ hmean₂ hcov₁ hcov₂ hd_prop hsum⟩
  obtain ⟨D, hD_sa, hD_hs, hID_ker, hcov_eq⟩ :=
    (ProbabilityTheory.isGaussian_measureEquiv_iff_hilbertSchmidt hmean₁ hmean₂ hker₁ hker₂).mp heq
  have hcov_eq' : schoenbergCovOp d b₁ =
      CFC.sqrt (schoenbergCovOp d b₂) ∘L (1 + D) ∘L CFC.sqrt (schoenbergCovOp d b₂) := by
    calc schoenbergCovOp d b₁
      _ = centeredCovarianceOperator P₁ := hcov₁.symm
      _ = CFC.sqrt (centeredCovarianceOperator P₂) ∘L (1 + D) ∘L
            CFC.sqrt (centeredCovarianceOperator P₂) := hcov_eq
      _ = CFC.sqrt (schoenbergCovOp d b₂) ∘L (1 + D) ∘L
            CFC.sqrt (schoenbergCovOp d b₂) :=
          congrArg (fun T : Lp H 2 (σₛ d) →L[ℝ] Lp H 2 (σₛ d) ↦
            CFC.sqrt T ∘L (1 + D) ∘L CFC.sqrt T) hcov₂
  obtain ⟨d_seq, hd_prop, hd_eq⟩ := exists_levelwise_factorization_of_operator_factorization
    hd hb₁ hb₂ hD_sa hD_hs hID_ker hcov_eq'
  exact ⟨d_seq, hd_prop, summable_dim_mul_hs_sq_of_levelwise_projection d hD_hs hd_eq⟩

omit [TopologicalSpace.SeparableSpace H] in
/-- Path-law equivalence criterion for centered isotropic Gaussian random fields $Z^{(1)}, Z^{(2)}$
on $\mathbb{S}^d$ with strictly positive Schoenberg operator sequences. -/
theorem measureEquiv_map_fieldPathLp_iff_summable_hilbertSchmidtNorm_sq
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Lp H 2 (σₛ d))] [BorelSpace (Lp H 2 (σₛ d))]
    {Z₁ : Ω₁ → 𝕊 d → H} {Z₂ : Ω₂ → 𝕊 d → H}
    (hZ₁ : IsIsotropicSphericalField P₁ d Z₁) (hZ₂ : IsIsotropicSphericalField P₂ d Z₂)
    [IsGaussian (P₁.map (fieldPathLp d Z₁))] [IsGaussian (P₂.map (fieldPathLp d Z₂))]
    (hker₁ : ∀ l : ℕ, LinearMap.ker (isotropicSchoenbergOp P₁ hd Z₁ l).toLinearMap = ⊥)
    (hker₂ : ∀ l : ℕ, LinearMap.ker (isotropicSchoenbergOp P₂ hd Z₂ l).toLinearMap = ⊥) :
    MeasureEquiv (P₁.map (fieldPathLp d Z₁)) (P₂.map (fieldPathLp d Z₂)) ↔
      ∃ d_seq : ℕ → (H →L[ℝ] H),
        (∀ l : ℕ, IsSelfAdjoint (d_seq l) ∧ (d_seq l).IsHilbertSchmidt ∧
          LinearMap.ker (1 + d_seq l : H →L[ℝ] H).toLinearMap = ⊥ ∧
          isotropicSchoenbergOp P₁ hd Z₁ l =
            CFC.sqrt (isotropicSchoenbergOp P₂ hd Z₂ l) ∘L (1 + d_seq l) ∘L
              CFC.sqrt (isotropicSchoenbergOp P₂ hd Z₂ l)) ∧
        Summable (fun l : ℕ ↦
          (sphericalHarmonicDim d l : ℝ) * (d_seq l).hilbertSchmidtNorm ^ 2) := by
  have : SecondCountableTopology (Lp H 2 (σₛ d)) := secondCountableTopology_lp_sphere d
  have hb₁ : IsStrictlyPositiveSchoenbergOperatorSeq d (isotropicSchoenbergOp P₁ hd Z₁) :=
    ⟨isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ₁, hker₁⟩
  have hb₂ : IsStrictlyPositiveSchoenbergOperatorSeq d (isotropicSchoenbergOp P₂ hd Z₂) :=
    ⟨isSchoenbergOperatorSeq_isotropicSchoenbergOp hd hZ₂, hker₂⟩
  have hmean₁ : (P₁.map (fieldPathLp d Z₁))[id] = 0 := by
    rw [integral_map (memLp_fieldPathLp hZ₁).aestronglyMeasurable.aemeasurable
      aestronglyMeasurable_id]
    exact integral_fieldPathLp_eq_zero hZ₁
  have hmean₂ : (P₂.map (fieldPathLp d Z₂))[id] = 0 := by
    rw [integral_map (memLp_fieldPathLp hZ₂).aestronglyMeasurable.aemeasurable
      aestronglyMeasurable_id]
    exact integral_fieldPathLp_eq_zero hZ₂
  have hcov₁ := centeredCovarianceOperator_map_fieldPathLp_eq_schoenbergCovOp (d := d) hd hZ₁
  have hcov₂ := centeredCovarianceOperator_map_fieldPathLp_eq_schoenbergCovOp (d := d) hd hZ₂
  exact measureEquiv_iff_summable_hilbertSchmidtNorm_sq hd hb₁ hb₂ hmean₁ hmean₂ hcov₁ hcov₂

/-- Infinite-dimensional sharpness witness on $\mathcal{H} = \ell^2(\mathbb{N}, \mathbb{R})$ and
$\mathbb{S}^1$: setting $b_l^{(2)} e_k = 2^{-(l+k+2)} e_k$ and $b_l^{(1)} e_k = 2^{-(l+2k+2)} e_k$
yields $b_l^{(1)} = (b_l^{(2)})^{1/2} (1 + d_{\mathrm{op}}) (b_l^{(2)})^{1/2}$ with bounded
self-adjoint $d_{\mathrm{op}} e_k = (2^{-k} - 1) e_k$ and $\ker(1 + d_{\mathrm{op}}) = \{0\}$,
yet $d_{\mathrm{op}}$ is not Hilbert–Schmidt and the resulting centered Gaussian measures on
$L^2(\mathbb{S}^1; \ell^2(\mathbb{N}, \mathbb{R}))$ are mutually singular. -/
theorem exists_infiniteDim_nonCompact_diagonal_mutuallySingular :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H), ¬ FiniteDimensional ℝ H ∧
      ∃ (b₁ b₂ : ℕ → (H →L[ℝ] H)) (d_op : H →L[ℝ] H),
        IsStrictlyPositiveSchoenbergOperatorSeq 1 b₁ ∧
        IsStrictlyPositiveSchoenbergOperatorSeq 1 b₂ ∧
        IsSelfAdjoint d_op ∧
        LinearMap.ker (1 + d_op : H →L[ℝ] H).toLinearMap = ⊥ ∧
        (∀ l : ℕ, b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_op) ∘L CFC.sqrt (b₂ l)) ∧
        ¬ d_op.IsHilbertSchmidt ∧
        (∀ l : ℕ, ¬ ∃ d_l : H →L[ℝ] H,
          d_l.IsHilbertSchmidt ∧ b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_l) ∘L CFC.sqrt (b₂ l)) ∧
        ∃ (instM : MeasurableSpace (Lp H 2 (σₛ 1)))
          (instB : @BorelSpace (Lp H 2 (σₛ 1)) _ instM)
          (instSC : SecondCountableTopology (Lp H 2 (σₛ 1))),
          let P₁ := @hilbertGaussian (Lp H 2 (σₛ 1)) _ _ _ instSC instM instB
            (0 : Lp H 2 (σₛ 1)) (schoenbergCovOp 1 b₁)
          let P₂ := @hilbertGaussian (Lp H 2 (σₛ 1)) _ _ _ instSC instM instB
            (0 : Lp H 2 (σₛ 1)) (schoenbergCovOp 1 b₂)
          ¬ MeasureEquiv P₁ P₂ ∧ P₁ ⟂ₘ P₂ := by
  let e : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))
  have hnot_fin : ¬ FiniteDimensional ℝ ℓ^2(ℕ, ℝ) := fun _ ↦
    not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)
      e.orthonormal.linearIndependent.finite
  refine ⟨ℓ^2(ℕ, ℝ), inferInstance, inferInstance, inferInstance,
    lp.separableSpace (by norm_num), hnot_fin, ?_⟩
  let lam₂ : ℕ → ℕ → ℝ := fun l k ↦ ((2 : ℝ)⁻¹) ^ (l + k + 2)
  let lam₁ : ℕ → ℕ → ℝ := fun l k ↦ ((2 : ℝ)⁻¹) ^ (l + 2 * k + 2)
  let δ : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹) ^ k - 1
  have hhalf_lt : (2 : ℝ)⁻¹ < 1 := by norm_num
  have hqtr_lt : (4 : ℝ)⁻¹ < 1 := by norm_num
  have hlam₂_sum (l : ℕ) : Summable fun k : ℕ ↦ |lam₂ l k| :=
    ((summable_geometric_of_lt_one (by norm_num) hhalf_lt).mul_left (((2 : ℝ)⁻¹) ^ (l + 2))).congr
      fun k ↦ by dsimp [lam₂]; rw [abs_of_nonneg (by positivity), pow_add, pow_add]; ring
  have hlam₁_sum (l : ℕ) : Summable fun k : ℕ ↦ |lam₁ l k| :=
    ((summable_geometric_of_lt_one (by norm_num) hqtr_lt).mul_left (((2 : ℝ)⁻¹) ^ (l + 2))).congr
      fun k ↦ by
        have h4 : ((4 : ℝ)⁻¹) ^ k = ((2 : ℝ)⁻¹) ^ (2 * k) := by rw [pow_mul]; norm_num
        dsimp [lam₁]; rw [abs_of_nonneg (by positivity), h4, ← pow_add]; congr 1; omega
  have hlam₂_bdd (l : ℕ) : Memℓp (lam₂ l) ∞ := memℓp_infty_of_abs_bound _ 1 fun k ↦ by
    dsimp [lam₂]; rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hlam₁_bdd (l : ℕ) : Memℓp (lam₁ l) ∞ := memℓp_infty_of_abs_bound _ 1 fun k ↦ by
    dsimp [lam₁]; rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδ_bdd : Memℓp δ ∞ := memℓp_infty_of_abs_bound _ 2 fun k ↦ by
    have h1 : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ k := by positivity
    have h2 : ((2 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [δ]; rw [abs_of_nonpos (by linarith)]; linarith
  let b₂ : ℕ → (ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) := fun l ↦ hilbertBasisDiagCLM e (lam₂ l)
  let b₁ : ℕ → (ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) := fun l ↦ hilbertBasisDiagCLM e (lam₁ l)
  let d_op : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := hilbertBasisDiagCLM e δ
  have htr₂ (l : ℕ) : (b₂ l).operatorTrace ≤ ((2 : ℝ)⁻¹) ^ l := by
    rw [operatorTrace_hilbertBasisDiagCLM e (hlam₂_sum l)]
    have hts : (∑' k : ℕ, lam₂ l k) = ((2 : ℝ)⁻¹) ^ (l + 2) * 2 := by
      have hc : (fun k ↦ lam₂ l k) = fun k ↦ ((2 : ℝ)⁻¹) ^ (l + 2) * ((2 : ℝ)⁻¹) ^ k :=
        funext fun k ↦ by dsimp [lam₂]; rw [pow_add, pow_add]; ring
      rw [hc, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) hhalf_lt]; norm_num
    rw [hts, pow_add]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) l]
  have htr₁ (l : ℕ) : (b₁ l).operatorTrace ≤ ((2 : ℝ)⁻¹) ^ l := by
    rw [operatorTrace_hilbertBasisDiagCLM e (hlam₁_sum l)]
    have hts : (∑' k : ℕ, lam₁ l k) = ((2 : ℝ)⁻¹) ^ (l + 2) * (4 / 3 : ℝ) := by
      have hc : (fun k ↦ lam₁ l k) = fun k ↦ ((2 : ℝ)⁻¹) ^ (l + 2) * ((4 : ℝ)⁻¹) ^ k :=
        funext fun k ↦ by
          dsimp [lam₁]; rw [pow_add, pow_add, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num]
          ring
      rw [hc, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) hqtr_lt]; norm_num
    rw [hts, pow_add]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) l]
  have hb₂_pos (l : ℕ) : (b₂ l).IsPositive :=
    isPositive_hilbertBasisDiagCLM e fun _ ↦ by dsimp [lam₂]; positivity
  have hb₁_pos (l : ℕ) : (b₁ l).IsPositive :=
    isPositive_hilbertBasisDiagCLM e fun _ ↦ by dsimp [lam₁]; positivity
  have hb₂_strict : IsStrictlyPositiveSchoenbergOperatorSeq 1 b₂ :=
    ⟨⟨hb₂_pos, fun l ↦ hilbertBasisDiagCLM_mem_traceClass e (hlam₂_sum l),
      Summable.of_nonneg_of_le
        (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (operatorTrace_nonneg_of_isPositive (hb₂_pos l)))
        (fun l ↦ mul_le_mul (sphericalHarmonicDim_one_le l) (htr₂ l)
          (operatorTrace_nonneg_of_isPositive (hb₂_pos l)) (by norm_num))
        ((summable_geometric_of_lt_one (by norm_num) hhalf_lt).mul_left 2)⟩,
      fun l ↦ (ker_hilbertBasisDiagCLM_eq_bot_iff e (hlam₂_bdd l)).mpr
        fun _ ↦ by dsimp [lam₂]; positivity⟩
  have hb₁_strict : IsStrictlyPositiveSchoenbergOperatorSeq 1 b₁ :=
    ⟨⟨hb₁_pos, fun l ↦ hilbertBasisDiagCLM_mem_traceClass e (hlam₁_sum l),
      Summable.of_nonneg_of_le
        (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (operatorTrace_nonneg_of_isPositive (hb₁_pos l)))
        (fun l ↦ mul_le_mul (sphericalHarmonicDim_one_le l) (htr₁ l)
          (operatorTrace_nonneg_of_isPositive (hb₁_pos l)) (by norm_num))
        ((summable_geometric_of_lt_one (by norm_num) hhalf_lt).mul_left 2)⟩,
      fun l ↦ (ker_hilbertBasisDiagCLM_eq_bot_iff e (hlam₁_bdd l)).mpr
        fun _ ↦ by dsimp [lam₁]; positivity⟩
  have hfac (l : ℕ) : b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_op) ∘L CFC.sqrt (b₂ l) := by
    refine hilbertBasisDiagCLM_factorization e (fun _ ↦ by dsimp [lam₂]; positivity)
      (hlam₁_bdd l) (hlam₂_bdd l) hδ_bdd (memℓp_infty_of_abs_bound _ 1 fun k ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.mpr (pow_le_one₀ (by norm_num) (by norm_num))) fun k ↦ ?_
    dsimp [δ, lam₂, lam₁]
    rw [show 1 + (((2 : ℝ)⁻¹) ^ k - 1) = ((2 : ℝ)⁻¹) ^ k by ring, ← pow_add]; congr 1; omega
  have hnot_hs : ¬ d_op.IsHilbertSchmidt := by
    intro hhs
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hhs.summable_norm_sq_apply e).tendsto_atTop_zero
      (1 / 4) (by norm_num)
    have h1 := hN (N + 1) (Nat.le_succ N)
    rw [hilbertBasisDiagCLM_apply_basis e hδ_bdd (N + 1), norm_smul, e.orthonormal.1 (N + 1),
      mul_one, Real.norm_eq_abs, sq_abs, Real.dist_eq, sub_zero,
      abs_of_nonneg (sq_nonneg _)] at h1
    have hpow_le : ((2 : ℝ)⁻¹) ^ (N + 1) ≤ (2 : ℝ)⁻¹ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 N)).trans_eq (pow_one _)
    have hδ_le : δ (N + 1) ≤ -(2 : ℝ)⁻¹ := by dsimp [δ]; linarith
    nlinarith [sq_nonneg (δ (N + 1) + (2 : ℝ)⁻¹)]
  have hno_level_hs (l : ℕ) : ¬ ∃ d_l : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ),
      d_l.IsHilbertSchmidt ∧ b₁ l = CFC.sqrt (b₂ l) ∘L (1 + d_l) ∘L CFC.sqrt (b₂ l) := by
    rintro ⟨d_l, hd_l_hs, hfac_l⟩
    have hb₂_pos := hb₂_strict.toIsSchoenbergOperatorSeq.isPositive l
    have hb₂_ker := hb₂_strict.ker_eq_bot l
    have hS₂_inj : Function.Injective (⇑(CFC.sqrt (b₂ l))) :=
      LinearMap.ker_eq_bot.mp (ker_cfc_sqrt_eq_bot_of_isPositive hb₂_pos hb₂_ker)
    have hd_eq : d_l = d_op := by
      refine ContinuousLinearMap.ext fun y ↦
        (denseRange_cfc_sqrt_of_isPositive_ker_eq_bot hb₂_pos hb₂_ker).induction_on y
          (isClosed_eq d_l.continuous d_op.continuous) fun x ↦ ?_
      have heq := congrArg (fun A ↦ A x) (hfac_l.symm.trans (hfac l))
      simp only [comp_apply] at heq
      have h1 := hS₂_inj heq
      simp only [add_apply, one_apply_eq_self] at h1
      exact add_left_cancel h1
    exact hnot_hs (hd_eq ▸ hd_l_hs)
  have hq_bdd : Memℓp (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) ∞ := memℓp_infty_of_abs_bound _ 1 fun k ↦ by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨b₁, b₂, d_op, hb₁_strict, hb₂_strict, isSelfAdjoint_hilbertBasisDiagCLM e δ, ?_, hfac,
    hnot_hs, hno_level_hs, ?_⟩
  · have h1d : (1 + d_op : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) =
        hilbertBasisDiagCLM e (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) := by
      refine ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span) ?_
      rintro _ ⟨k, rfl⟩
      rw [add_apply, one_apply_eq_self, hilbertBasisDiagCLM_apply_basis e hδ_bdd k,
        hilbertBasisDiagCLM_apply_basis e hq_bdd k]
      nth_rw 1 [← one_smul ℝ (e k)]; rw [← add_smul]; congr 1; dsimp [δ]; ring
    rw [h1d]; exact (ker_hilbertBasisDiagCLM_eq_bot_iff e hq_bdd).mpr fun _ ↦ by positivity
  · have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    have : TopologicalSpace.SeparableSpace (Lp ℓ^2(ℕ, ℝ) 2 (σₛ 1)) := separableSpace_lp_sphere 1
    let instM : MeasurableSpace (Lp ℓ^2(ℕ, ℝ) 2 (σₛ 1)) := borel _
    let instB : @BorelSpace (Lp ℓ^2(ℕ, ℝ) 2 (σₛ 1)) _ instM := ⟨rfl⟩
    let instSC : SecondCountableTopology (Lp ℓ^2(ℕ, ℝ) 2 (σₛ 1)) :=
      UniformSpace.secondCountable_of_separable _
    refine ⟨instM, instB, instSC, ?_⟩
    let _ := instM
    have _ : BorelSpace (Lp ℓ^2(ℕ, ℝ) 2 (σₛ 1)) := instB
    have _ : SecondCountableTopology (Lp ℓ^2(ℕ, ℝ) 2 (σₛ 1)) := instSC
    let B₁ := schoenbergCovOp 1 b₁; let B₂ := schoenbergCovOp 1 b₂
    let P₁ := hilbertGaussian (0 : Lp ℓ^2(ℕ, ℝ) 2 (σₛ 1)) B₁
    let P₂ := hilbertGaussian (0 : Lp ℓ^2(ℕ, ℝ) 2 (σₛ 1)) B₂
    have hcov₁ : centeredCovarianceOperator P₁ = B₁ := centeredCovarianceOperator_hilbertGaussian 0
      (isPositive_schoenbergCovOp 1 hb₁_strict.isPositive
        (summable_schoenbergCovOp_term le_rfl hb₁_strict.toIsSchoenbergOperatorSeq))
      (schoenbergCovOp_mem_traceClass le_rfl hb₁_strict.toIsSchoenbergOperatorSeq)
    have hcov₂ : centeredCovarianceOperator P₂ = B₂ := centeredCovarianceOperator_hilbertGaussian 0
      (isPositive_schoenbergCovOp 1 hb₂_strict.isPositive
        (summable_schoenbergCovOp_term le_rfl hb₂_strict.toIsSchoenbergOperatorSeq))
      (schoenbergCovOp_mem_traceClass le_rfl hb₂_strict.toIsSchoenbergOperatorSeq)
    have hnot_equiv : ¬ MeasureEquiv P₁ P₂ := fun heq ↦ by
      obtain ⟨d_seq, hd_prop, -⟩ := (measureEquiv_iff_summable_hilbertSchmidtNorm_sq le_rfl
        hb₁_strict hb₂_strict (integral_id_hilbertGaussian 0 B₁)
        (integral_id_hilbertGaussian 0 B₂) hcov₁ hcov₂).mp heq
      exact hno_level_hs 0 ⟨d_seq 0, (hd_prop 0).2.1, (hd_prop 0).2.2.2⟩
    have hker₁ : LinearMap.ker (centeredCovarianceOperator P₁).toLinearMap = ⊥ := by
      rw [hcov₁]; exact (ker_schoenbergCovOp_eq_bot_iff le_rfl
        hb₁_strict.toIsSchoenbergOperatorSeq).mpr hb₁_strict.ker_eq_bot
    have hker₂ : LinearMap.ker (centeredCovarianceOperator P₂).toLinearMap = ⊥ := by
      rw [hcov₂]; exact (ker_schoenbergCovOp_eq_bot_iff le_rfl
        hb₂_strict.toIsSchoenbergOperatorSeq).mpr hb₂_strict.ker_eq_bot
    exact ⟨hnot_equiv, (ProbabilityTheory.isGaussian_measureEquiv_or_mutuallySingular
      (integral_id_hilbertGaussian 0 B₁) (integral_id_hilbertGaussian 0 B₂)
      hker₁ hker₂).resolve_left hnot_equiv⟩

end Theorem31

end Papers.arxiv_2511_23008
