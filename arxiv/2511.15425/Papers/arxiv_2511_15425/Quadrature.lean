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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_15425.ConvexHulls

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Exact Quadrature and Tchakaloff's Theorem

Formalization of exact quadrature with general `𝕜`-weights, real weights, and non-negative
(Tchakaloff) weights in finite-dimensional subspaces of `L¹`, together with finite-measure
normalization, zero-integral subspaces, and the minimal-node-count family `V_{m,n}` in Lean
with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.exists_exact_quadrature_kMeasure`,
  `exists_exact_quadrature_vectorMeasure`, `exists_exact_quadrature_measure`:
  exact `n`-node `𝕜`-weighted quadrature for `n`-dimensional subspaces of `L¹(μ)`.
* `Papers.arxiv_2511_15425.KMeasure.ofExtendedSigned`, `exists_exact_quadrature_real`,
  `exists_exact_quadrature_kMeasure_real`, `exists_exact_quadrature_signedMeasure`,
  `effDim_bounds`, `effDim_eq_finrank_real`: exact `effDim V`-node real-weighted quadrature for
  extended signed measures and effective-dimension bounds.
* `Papers.arxiv_2511_15425.exists_tchakaloff_quadrature`,
  `exists_tchakaloff_quadrature_of_le`: Tchakaloff's theorem for positive measures and its
  padded `M`-node variant (`effDim V ≤ M`).
* `Papers.arxiv_2511_15425.exists_tchakaloff_quadrature_sum_eq`,
  `exists_exact_quadrature_kMeasure_sum_eq`, `exists_exact_quadrature_real_sum_eq`:
  `(N + 1)`- and `(n + 1)`-node quadrature with prescribed weight sum for finite measures.
* `Papers.arxiv_2511_15425.exists_one_node_zero_weight_of_integral_eq_zero`,
  `nOptPhi`, `nOptPsi`, `nOptSubspace`, `nOptSubspace_integrable`, `finrank_nOptSubspace`,
  `nOptSubspace_exists_quadrature`, `nOptSubspace_min_nodes`:
  1-node zero-weight remark and minimal-node-count family `V_{m,n}` (`N_opt = m`).

## Source correspondence

* `thm:quad1`, `Modified proof of Theorem 2.3`: `exists_exact_quadrature_kMeasure`,
  `exists_exact_quadrature_vectorMeasure`, `exists_exact_quadrature_measure`.
* `thm:quad2`, Remark after `thm:quad2`: `exists_exact_quadrature_real`,
  `exists_exact_quadrature_kMeasure_real`, `exists_exact_quadrature_signedMeasure`,
  `effDim_bounds`, `effDim_eq_finrank_real`.
* `thm:tchak` (Proof Steps 1–4): `exists_tchakaloff_quadrature`,
  `exists_tchakaloff_quadrature_of_le`.
* `rem:finite_measure`: `exists_tchakaloff_quadrature_sum_eq`,
  `exists_exact_quadrature_kMeasure_sum_eq`, `exists_exact_quadrature_real_sum_eq`.
* Remark on `ker Λ_int` and `ex:Nopt`: `exists_one_node_zero_weight_of_integral_eq_zero`,
  `nOptPhi`, `nOptPsi`, `nOptSubspace`, `nOptSubspace_integrable`, `finrank_nOptSubspace`,
  `nOptSubspace_exists_quadrature`, `nOptSubspace_min_nodes`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Function

universe u

/-! ### 1. Exact Quadrature with General `𝕜`-Weights -/

section GeneralQuadrature

private lemma sum_fin_pad_zero {M : Type*} [AddCommMonoid M] {k m : ℕ} (hle : k ≤ m)
    (f : Fin k → M) :
    (∑ j : Fin m, if h : j.1 < k then f ⟨j.1, h⟩ else 0) = ∑ i : Fin k, f i := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
  have hsub : (∑ j : Fin m, if h : j.1 < k then f ⟨j.1, h⟩ else 0) =
      ∑ j ∈ S, if h : j.1 < k then f ⟨j.1, h⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hnot : ¬j.1 < k := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact dite_eq_right hnot
  rw [hsub]
  refine Finset.sum_bij'
    (fun (j : Fin m) (hj : j ∈ S) ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
    (fun (i : Fin k) _ ↦ (⟨i.1, i.2.trans_le hle⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun j hj ↦ dite_eq_left (Finset.mem_filter.mp hj).2)

private lemma sum_pad_quadrature {Ω 𝕜 : Type*} [CommSemiring 𝕜] {M K : ℕ} (hle : M ≤ K)
    (x₀ : Fin M → Ω) (w₀ : Fin M → 𝕜) (ω₀ : Ω) (f : Ω → 𝕜) :
    ∑ j : Fin K, (if h : j.1 < M then w₀ ⟨j.1, h⟩ else 0) *
        f (if h : j.1 < M then x₀ ⟨j.1, h⟩ else ω₀) =
      ∑ i : Fin M, w₀ i * f (x₀ i) := by
  calc
    ∑ j : Fin K, (if h : j.1 < M then w₀ ⟨j.1, h⟩ else 0) *
        f (if h : j.1 < M then x₀ ⟨j.1, h⟩ else ω₀)
      = ∑ j : Fin K, if h : j.1 < M then w₀ ⟨j.1, h⟩ * f (x₀ ⟨j.1, h⟩) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ i : Fin M, w₀ i * f (x₀ i) := sum_fin_pad_zero hle fun i ↦ w₀ i * f (x₀ i)

private lemma integrable_pi_of_components {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {ν : Measure Ω} {n : ℕ} {φ : Fin n → Ω → 𝕜} (hφ : ∀ j, Integrable (φ j) ν) :
    Integrable (fun ω j ↦ φ j ω) ν := by
  classical
  let sj (j : Fin n) : 𝕜 →L[ℝ] (Fin n → 𝕜) :=
    (LinearMap.single ℝ (fun _ : Fin n ↦ 𝕜) j).toContinuousLinearMap
  have hsum : (fun ω j ↦ φ j ω) = fun ω ↦ ∑ j : Fin n, sj j (φ j ω) := by
    ext ω k; simp [sj, Pi.single_apply]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (sj j).integrable_comp (hφ j)

private lemma span_finBasis_range {Ω 𝕜 : Type*} [Ring 𝕜] (V : Submodule 𝕜 (Ω → 𝕜))
    {n : ℕ} (b : Module.Basis (Fin n) 𝕜 V) :
    Submodule.span 𝕜 (Set.range fun j : Fin n ↦ fun ω ↦ (b j : Ω → 𝕜) ω) = V := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact (b j).2
  · intro f hf
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    rw [← hrepr]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma eval_quadrature_of_basis {Ω 𝕜 : Type*} [CommRing 𝕜] (V : Submodule 𝕜 (Ω → 𝕜))
    {n N : ℕ} (b : Module.Basis (Fin n) 𝕜 V) (I : (Ω → 𝕜) → 𝕜)
    (hI_sum : ∀ g : Fin n → Ω → 𝕜, (∀ j, g j ∈ V) →
      I (fun ω ↦ ∑ j : Fin n, g j ω) = ∑ j : Fin n, I (g j))
    (hI_smul : ∀ (c : 𝕜) (g : Ω → 𝕜), g ∈ V → I (c • g) = c * I g)
    (x : Fin N → Ω) (w : Fin N → 𝕜)
    (hbasis : ∀ j : Fin n,
      I (fun ω ↦ (b j : Ω → 𝕜) ω) = ∑ i : Fin N, w i * (b j : Ω → 𝕜) (x i)) :
    ∀ f ∈ V, I f = ∑ i : Fin N, w i * f (x i) := by
  intro f hf
  let φ : Fin n → Ω → 𝕜 := fun j ω ↦ (b j : Ω → 𝕜) ω
  let c := b.repr ⟨f, hf⟩
  have hf_eq : f = fun ω ↦ ∑ j : Fin n, (c j • φ j) ω := by
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    ext ω
    simpa [φ, c, Finset.sum_apply] using congr_fun hrepr.symm ω
  conv_lhs => rw [hf_eq]
  rw [hI_sum (fun j ↦ c j • φ j) fun j ↦ V.smul_mem (c j) (b j).2]
  calc
    ∑ j : Fin n, I (c j • φ j)
      = ∑ j : Fin n, c j * I (φ j) :=
        Finset.sum_congr rfl fun j _ ↦ hI_smul (c j) (φ j) (b j).2
    _ = ∑ j : Fin n, c j * ∑ i : Fin N, w i * φ j (x i) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hbasis j]
    _ = ∑ j : Fin n, ∑ i : Fin N, w i * (c j * φ j (x i)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin N, w i * ∑ j : Fin n, c j * φ j (x i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin N, w i * f (x i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [hf_eq]
        simp [smul_eq_mul]

private lemma kMeasure_integral_eval_sum {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : KMeasure Ω 𝕜) {n : ℕ} (φ : Fin n → Ω → 𝕜)
    (hφ : ∀ j, Integrable (φ j) μ.totalVariation)
    {k : ℕ} (x : Fin k → Ω) (w : Fin k → 𝕜)
    (hvec : μ.integral (fun ω j ↦ φ j ω) = ∑ i : Fin k, w i • (fun j ↦ φ j (x i))) :
    ∀ j, μ.integral (φ j) = ∑ i : Fin k, w i * φ j (x i) := by
  intro j
  let vec : Ω → Fin n → 𝕜 := fun ω j ↦ φ j ω
  have hvec_int : Integrable vec μ.totalVariation := integrable_pi_of_components hφ
  let ej : (Fin n → 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.proj (R := 𝕜) j
  have hcomm : ej (μ.integral vec) = μ.integral (ej ∘ vec) := μ.integral_comp_comm ej hvec_int
  have hcomp : ej ∘ vec = φ j := rfl
  rw [hcomp] at hcomm
  rw [← hcomm, hvec, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [ej, smul_eq_mul]

/-- **Exact quadrature with general `𝕜`-weights**: for any `KMeasure Ω 𝕜` and any
`n`-dimensional subspace `V` of proper `μ.totalVariation`-integrable functions `Ω → 𝕜`,
there exist `n` distinct nodes `x : Fin n → Ω` and weights `w : Fin n → 𝕜` such that
`μ.integral f = ∑ j, w j * f (x j)` for all `f ∈ V`. -/
theorem exists_exact_quadrature_kMeasure {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : KMeasure Ω 𝕜) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, Integrable f μ.totalVariation) :
    let n := Module.finrank 𝕜 V
    ∃ (x : Fin n → Ω) (w : Fin n → 𝕜),
      Function.Injective x ∧ ∀ f ∈ V, μ.integral f = ∑ j : Fin n, w j * f (x j) := by
  let n := Module.finrank 𝕜 V
  let b := Module.finBasis 𝕜 V
  let φ : Fin n → Ω → 𝕜 := fun j ω ↦ (b j : Ω → 𝕜) ω
  have hN_eq : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range φ)) = n := by
    rw [span_finBasis_range V b]
  let vec : Ω → Fin n → 𝕜 := fun ω j ↦ φ j ω
  have hφ_int : ∀ j, Integrable (φ j) μ.totalVariation := fun j ↦ hV _ (b j).2
  have hmem_int : μ.integral vec ∈ intLinHull.{u} 𝕜 (Set.range vec) := by
    rw [intLinHull_def]
    exact ⟨Ω, ‹MeasurableSpace Ω›, μ, vec, fun ω ↦ ⟨ω, rfl⟩,
      integrable_pi_of_components hφ_int, rfl⟩
  obtain ⟨x₀, hli₀, heq₀⟩ := exists_nodes_column_basis φ
  let e : Fin n ≃ Fin (Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range φ))) := finCongr hN_eq.symm
  let x : Fin n → Ω := x₀ ∘ e
  have hli : LinearIndependent 𝕜 (fun k : Fin n ↦ vec (x k)) := hli₀.comp e e.injective
  have hx_inj : Function.Injective x := by
    have hinj : Function.Injective (vec ∘ x) := hli.injective
    exact Function.Injective.of_comp hinj
  have hrange_eq :
      Set.range (fun k : Fin n ↦ vec (x k)) =
        Set.range (fun k : Fin (Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range φ))) ↦
          vec (x₀ k)) := by
    ext v; simp only [Set.mem_range, x]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩
  rw [intLinHull_eq_linHull.{u} 𝕜, heq₀, ← hrange_eq, mem_linHull_iff] at hmem_int
  obtain ⟨w, hw_sum⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hmem_int
  refine ⟨x, w, hx_inj, eval_quadrature_of_basis V b μ.integral ?_ ?_ x w
    (kMeasure_integral_eval_sum μ φ hφ_int x w hw_sum.symm)⟩
  · intro g hg
    exact μ.integral_finset_sum Finset.univ fun j _ ↦ hV _ (hg j)
  · intro c g _
    rw [μ.integral_smul c g, smul_eq_mul]

private lemma integrable_ofVectorMeasure_of_integrable {Ω 𝕜 E : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] [NormedAddCommGroup E] (μ : VectorMeasure Ω 𝕜) {f : Ω → E}
    (hf : μ.Integrable f) :
    Integrable f (KMeasure.ofVectorMeasure μ).totalVariation := by
  rw [KMeasure.integrable_totalVariation_iff]
  simp only [KMeasure.ofVectorMeasure_re, KMeasure.ofVectorMeasure_im,
    KMeasure.posPart_signedMeasureToExtended, KMeasure.negPart_signedMeasureToExtended]
  have hre : (VectorMeasure.scalarMeasureRealPart μ).Integrable f := hf.scalarMeasureRealPart
  have him : (VectorMeasure.scalarMeasureImagPart μ).Integrable f := hf.scalarMeasureImagPart
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation] at hre him
  have hre_add : Integrable f
      ((VectorMeasure.scalarMeasureRealPart μ).toJordanDecomposition.posPart +
        (VectorMeasure.scalarMeasureRealPart μ).toJordanDecomposition.negPart) := hre
  have him_add : Integrable f
      ((VectorMeasure.scalarMeasureImagPart μ).toJordanDecomposition.posPart +
        (VectorMeasure.scalarMeasureImagPart μ).toJordanDecomposition.negPart) := him
  exact ⟨hre_add.left_of_add_measure, hre_add.right_of_add_measure,
    him_add.left_of_add_measure, him_add.right_of_add_measure⟩

private lemma integral_eq_re_add_I_im {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (ν : Measure Ω) {f : Ω → 𝕜} (hf : Integrable f ν) :
    ∫ x, f x ∂ν = ((∫ x, reFun f x ∂ν : ℝ) : 𝕜) +
      (RCLike.I : 𝕜) * ((∫ x, imFun f x ∂ν : ℝ) : 𝕜) := by
  have hre : Integrable (reFun f) ν := by
    simpa only [Function.comp_def, RCLike.reCLM_apply, ← reFun_apply] using
      (RCLike.reCLM (K := 𝕜)).integrable_comp hf
  have him : Integrable (imFun f) ν := by
    simpa only [Function.comp_def, RCLike.imCLM_apply, ← imFun_apply] using
      (RCLike.imCLM (K := 𝕜)).integrable_comp hf
  have hf_split : f = fun x ↦ (reFun f x : 𝕜) + (RCLike.I : 𝕜) * (imFun f x : 𝕜) := by
    ext x; simp only [reFun_apply, imFun_apply]; rw [mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  conv_lhs => rw [hf_split]
  rw [integral_add hre.ofReal (him.ofReal.const_mul (RCLike.I : 𝕜)), integral_const_mul,
    integral_ofReal, integral_ofReal]

private lemma integral_scalarMeasureOfReal_eq_jordan {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (σ : SignedMeasure Ω) {f : Ω → 𝕜} (hf : σ.Integrable f) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; VectorMeasure.scalarMeasureOfReal σ] =
      ∫ x, f x ∂σ.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
  have hf_tot :
      Integrable f (σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart) := by
    rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation] at hf
  have hre : σ.Integrable (reFun f) := by
    simpa only [Function.comp_def, RCLike.reCLM_apply, ← reFun_apply] using
      (RCLike.reCLM (K := 𝕜)).integrable_comp hf
  have him : σ.Integrable (imFun f) := by
    simpa only [Function.comp_def, RCLike.imCLM_apply, ← imFun_apply] using
      (RCLike.imCLM (K := 𝕜)).integrable_comp hf
  have hre_k : (VectorMeasure.scalarMeasureOfReal σ : VectorMeasure Ω 𝕜).Integrable
      fun x ↦ (reFun f x : 𝕜) := by
    rw [VectorMeasure.integrable_scalarMeasureOfReal_iff]
    exact (RCLike.ofRealCLM (K := 𝕜)).integrable_comp hre
  have him_k : (VectorMeasure.scalarMeasureOfReal σ : VectorMeasure Ω 𝕜).Integrable
      fun x ↦ (RCLike.I : 𝕜) * (imFun f x : 𝕜) := by
    rw [VectorMeasure.integrable_scalarMeasureOfReal_iff]
    exact ((RCLike.ofRealCLM (K := 𝕜)).integrable_comp him).const_mul (RCLike.I : 𝕜)
  have hf_split : f = (fun x ↦ (reFun f x : 𝕜)) + fun x ↦ (RCLike.I : 𝕜) * (imFun f x : 𝕜) := by
    ext x; simp only [Pi.add_apply, reFun_apply, imFun_apply]
    rw [mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  conv_lhs => rw [hf_split]
  rw [VectorMeasure.integral_add hre_k him_k, VectorMeasure.integral_const_mul,
    VectorMeasure.integral_ofReal_scalarMeasureOfReal,
    VectorMeasure.integral_ofReal_scalarMeasureOfReal,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hre,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ him,
    integral_eq_re_add_I_im _ hf_tot.left_of_add_measure,
    integral_eq_re_add_I_im _ hf_tot.right_of_add_measure]
  push_cast; ring

private lemma integral_ofVectorMeasure {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : VectorMeasure Ω 𝕜) {f : Ω → 𝕜} (hf : μ.Integrable f) :
    (KMeasure.ofVectorMeasure μ).integral f =
      ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ] := by
  have hre_int : (VectorMeasure.scalarMeasureRealPart μ).Integrable f := hf.scalarMeasureRealPart
  have him_int : (VectorMeasure.scalarMeasureImagPart μ).Integrable f := hf.scalarMeasureImagPart
  have hre_k : (VectorMeasure.scalarMeasureOfReal (VectorMeasure.scalarMeasureRealPart μ) :
      VectorMeasure Ω 𝕜).Integrable f :=
    VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr hre_int
  have him_k : ((RCLike.I : 𝕜) •
      (VectorMeasure.scalarMeasureOfReal (VectorMeasure.scalarMeasureImagPart μ) :
        VectorMeasure Ω 𝕜)).Integrable f := by
    have h1 : (VectorMeasure.scalarMeasureOfReal (VectorMeasure.scalarMeasureImagPart μ) :
        VectorMeasure Ω 𝕜).Integrable f :=
      VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr him_int
    rw [VectorMeasure.Integrable, VectorMeasure.variation_smul, ENNReal.smul_def]
    exact h1.smul_measure (by simp)
  rw [KMeasure.integral_def]
  simp only [KMeasure.ofVectorMeasure_re, KMeasure.ofVectorMeasure_im,
    KMeasure.posPart_signedMeasureToExtended, KMeasure.negPart_signedMeasureToExtended,
    smul_eq_mul]
  rw [← integral_scalarMeasureOfReal_eq_jordan _ hre_int,
    ← integral_scalarMeasureOfReal_eq_jordan _ him_int]
  conv_rhs => rw [← VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart μ]
  rw [VectorMeasure.integral_add_vectorMeasure hre_k him_k,
    VectorMeasure.integral_smul_vectorMeasure_mul]

/-- Specialization of exact `𝕜`-weighted quadrature to a Mathlib `VectorMeasure Ω 𝕜`. -/
theorem exists_exact_quadrature_vectorMeasure {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] (μ : VectorMeasure Ω 𝕜) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, μ.Integrable f) :
    let n := Module.finrank 𝕜 V
    ∃ (x : Fin n → Ω) (w : Fin n → 𝕜),
      Function.Injective x ∧
        ∀ f ∈ V, ∫ᵛ ω, f ω ∂[ContinuousLinearMap.mul ℝ 𝕜; μ] = ∑ j : Fin n, w j * f (x j) := by
  obtain ⟨x, w, hx, hq⟩ := exists_exact_quadrature_kMeasure (KMeasure.ofVectorMeasure μ) V
    fun f hf ↦ integrable_ofVectorMeasure_of_integrable μ (hV f hf)
  refine ⟨x, w, hx, fun f hf ↦ ?_⟩
  rw [← integral_ofVectorMeasure μ (hV f hf)]
  exact hq f hf

/-- Specialization of exact `𝕜`-weighted quadrature to a positive `Measure Ω`. -/
theorem exists_exact_quadrature_measure {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, Integrable f μ) :
    let n := Module.finrank 𝕜 V
    ∃ (x : Fin n → Ω) (w : Fin n → 𝕜),
      Function.Injective x ∧ ∀ f ∈ V, ∫ ω, f ω ∂μ = ∑ j : Fin n, w j * f (x j) := by
  obtain ⟨x, w, hx, hq⟩ := exists_exact_quadrature_kMeasure (KMeasure.ofMeasure (𝕜 := 𝕜) μ) V
    fun f hf ↦ by simpa [KMeasure.totalVariation_ofMeasure] using hV f hf
  refine ⟨x, w, hx, fun f hf ↦ ?_⟩
  simpa [KMeasure.integral_ofMeasure] using hq f hf

end GeneralQuadrature

/-! ### 2. Exact Quadrature with Real Weights -/

section RealQuadrature

private lemma posPart_zero_extendedSigned {Ω : Type*} [MeasurableSpace Ω] :
    (0 : ExtendedSignedMeasure Ω).posPart = 0 := by
  have h0 : KMeasure.signedMeasureToExtended (0 : SignedMeasure Ω) = 0 := by ext s; simp
  rw [← h0, KMeasure.posPart_signedMeasureToExtended, SignedMeasure.toJordanDecomposition_zero]; rfl

private lemma negPart_zero_extendedSigned {Ω : Type*} [MeasurableSpace Ω] :
    (0 : ExtendedSignedMeasure Ω).negPart = 0 := by
  have h0 : KMeasure.signedMeasureToExtended (0 : SignedMeasure Ω) = 0 := by ext s; simp
  rw [← h0, KMeasure.negPart_signedMeasureToExtended, SignedMeasure.toJordanDecomposition_zero]; rfl

/-- Embed an extended signed measure `ν : ExtendedSignedMeasure Ω` as a `KMeasure Ω 𝕜`
with zero imaginary part. -/
noncomputable def KMeasure.ofExtendedSigned {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (ν : ExtendedSignedMeasure Ω) : KMeasure Ω 𝕜 := ⟨ν, 0, fun _ ↦ rfl⟩

theorem KMeasure.ofExtendedSigned_def {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (ν : ExtendedSignedMeasure Ω) :
    KMeasure.ofExtendedSigned (𝕜 := 𝕜) ν = ⟨ν, 0, fun _ ↦ rfl⟩ := by rw [KMeasure.ofExtendedSigned]

@[simp, grind =] theorem KMeasure.ofExtendedSigned_re {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (ν : ExtendedSignedMeasure Ω) : (KMeasure.ofExtendedSigned (𝕜 := 𝕜) ν).re = ν := by
  rw [KMeasure.ofExtendedSigned]

@[simp, grind =] theorem KMeasure.ofExtendedSigned_im {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (ν : ExtendedSignedMeasure Ω) : (KMeasure.ofExtendedSigned (𝕜 := 𝕜) ν).im = 0 := by
  rw [KMeasure.ofExtendedSigned]

@[simp, grind =]
theorem KMeasure.integral_ofExtendedSigned {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    (ν : ExtendedSignedMeasure Ω) (f : Ω → E) :
    (KMeasure.ofExtendedSigned (𝕜 := 𝕜) ν).integral f =
      ∫ x, f x ∂ν.posPart - ∫ x, f x ∂ν.negPart := by
  simp [KMeasure.integral_def, posPart_zero_extendedSigned, negPart_zero_extendedSigned]

theorem KMeasure.integrable_totalVariation_ofExtendedSigned_iff {Ω 𝕜 E : Type*}
    [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup E]
    (ν : ExtendedSignedMeasure Ω) (f : Ω → E) :
    Integrable f (KMeasure.ofExtendedSigned (𝕜 := 𝕜) ν).totalVariation ↔
      Integrable f (ν.posPart + ν.negPart) := by
  rw [KMeasure.integrable_totalVariation_iff, KMeasure.ofExtendedSigned_re,
    KMeasure.ofExtendedSigned_im, posPart_zero_extendedSigned, negPart_zero_extendedSigned,
    integrable_add_measure]
  simp

/-- Effective real dimension bounds: `dim_𝕜 V ≤ effDim V ≤ 2 * dim_𝕜 V`. -/
theorem effDim_bounds {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜))
    [FiniteDimensional 𝕜 V] :
    Module.finrank 𝕜 V ≤ effDim V ∧ effDim V ≤ 2 * Module.finrank 𝕜 V :=
  ⟨finrank_le_effDim V, effDim_le_two_mul_finrank V⟩

/-- Over `ℝ`, the effective real dimension equals the real dimension: `effDim V = dim_ℝ V`. -/
theorem effDim_eq_finrank_real {Ω : Type*} (V : Submodule ℝ (Ω → ℝ)) :
    effDim V = Module.finrank ℝ V := effDim_real_eq_finrank V

/-- **Exact quadrature with real weights**: for any `ExtendedSignedMeasure Ω` and any
finite-dimensional subspace `V` of `(μ.posPart + μ.negPart)`-integrable functions `Ω → 𝕜`,
there exist `N = effDim V` distinct nodes `x : Fin N → Ω` and real weights `w : Fin N → ℝ`
such that `(KMeasure.ofExtendedSigned μ).integral f = ∑ j, (w j : 𝕜) * f (x j)` for all
`f ∈ V`. -/
theorem exists_exact_quadrature_real {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : ExtendedSignedMeasure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, Integrable f (μ.posPart + μ.negPart)) :
    let N := effDim V
    ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
      Function.Injective x ∧
        ∀ f ∈ V, (KMeasure.ofExtendedSigned (𝕜 := 𝕜) μ).integral f =
          ∑ j : Fin N, (w j : 𝕜) * f (x j) := by
  have hre_int : ∀ g ∈ reSubspace V,
      Integrable g (KMeasure.ofExtendedSigned (𝕜 := ℝ) μ).totalVariation := by
    intro g hg
    rw [mem_reSubspace_iff] at hg
    rcases hg with ⟨f, hf, rfl⟩
    rw [KMeasure.integrable_totalVariation_ofExtendedSigned_iff]
    simpa only [Function.comp_def, RCLike.reCLM_apply, ← reFun_apply] using
      (RCLike.reCLM (K := 𝕜)).integrable_comp (hV f hf)
  obtain ⟨x₀, w₀, hx₀, hq₀⟩ :=
    exists_exact_quadrature_kMeasure (KMeasure.ofExtendedSigned (𝕜 := ℝ) μ) (reSubspace V) hre_int
  let e : Fin (effDim V) ≃ Fin (Module.finrank ℝ (reSubspace V)) := finCongr (effDim_def V)
  let x : Fin (effDim V) → Ω := x₀ ∘ e
  let w : Fin (effDim V) → ℝ := w₀ ∘ e
  refine ⟨x, w, hx₀.comp e.injective, fun f hf ↦ ?_⟩
  have hf_int := hV f hf
  have hsum_eq : ∀ g ∈ reSubspace V,
      (KMeasure.ofExtendedSigned (𝕜 := ℝ) μ).integral g = ∑ j : Fin (effDim V), w j * g (x j) :=
    fun g hg ↦ (hq₀ g hg).trans (Equiv.sum_comp e (fun i ↦ w₀ i * g (x₀ i))).symm
  have hre_eval := hsum_eq (reFun f) (reFun_mem_reSubspace hf)
  have him_eval := hsum_eq (imFun f) (imFun_mem_reSubspace hf)
  rw [KMeasure.integral_ofExtendedSigned]
  apply RCLike.ext
  · have hp : RCLike.re (∫ ω, f ω ∂μ.posPart) = ∫ ω, reFun f ω ∂μ.posPart := by
      simpa only [Function.comp_def, RCLike.reCLM_apply, ← reFun_apply] using
        ((RCLike.reCLM (K := 𝕜)).integral_comp_comm hf_int.left_of_add_measure).symm
    have hn : RCLike.re (∫ ω, f ω ∂μ.negPart) = ∫ ω, reFun f ω ∂μ.negPart := by
      simpa only [Function.comp_def, RCLike.reCLM_apply, ← reFun_apply] using
        ((RCLike.reCLM (K := 𝕜)).integral_comp_comm hf_int.right_of_add_measure).symm
    rw [map_sub, hp, hn, ← KMeasure.integral_ofExtendedSigned (𝕜 := ℝ), hre_eval]
    simp [reFun_apply]
  · have hp : RCLike.im (∫ ω, f ω ∂μ.posPart) = ∫ ω, imFun f ω ∂μ.posPart := by
      simpa only [Function.comp_def, RCLike.imCLM_apply, ← imFun_apply] using
        ((RCLike.imCLM (K := 𝕜)).integral_comp_comm hf_int.left_of_add_measure).symm
    have hn : RCLike.im (∫ ω, f ω ∂μ.negPart) = ∫ ω, imFun f ω ∂μ.negPart := by
      simpa only [Function.comp_def, RCLike.imCLM_apply, ← imFun_apply] using
        ((RCLike.imCLM (K := 𝕜)).integral_comp_comm hf_int.right_of_add_measure).symm
    rw [map_sub, hp, hn, ← KMeasure.integral_ofExtendedSigned (𝕜 := ℝ), him_eval]
    simp [imFun_apply]

/-- Specialization of real-weighted quadrature to a real `KMeasure Ω ℝ` lifted to `𝕜`. -/
theorem exists_exact_quadrature_kMeasure_real {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] (μ : KMeasure Ω ℝ) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, Integrable f μ.totalVariation) :
    let N := effDim V
    ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
      Function.Injective x ∧
        ∀ f ∈ V, (KMeasure.ofExtendedSigned (𝕜 := 𝕜) μ.re).integral f =
          ∑ j : Fin N, (w j : 𝕜) * f (x j) := by
  refine exists_exact_quadrature_real μ.re V fun f hf ↦ ?_
  have htv := (KMeasure.integrable_totalVariation_iff μ f).mp (hV f hf)
  exact integrable_add_measure.mpr ⟨htv.1, htv.2.1⟩

/-- Specialization of real-weighted quadrature to a Mathlib `SignedMeasure Ω` lifted to `𝕜`. -/
theorem exists_exact_quadrature_signedMeasure {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] (σ : SignedMeasure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, σ.Integrable f) :
    let N := effDim V
    ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
      Function.Injective x ∧
        ∀ f ∈ V, ∫ ω, f ω ∂σ.toJordanDecomposition.posPart -
            ∫ ω, f ω ∂σ.toJordanDecomposition.negPart =
          ∑ j : Fin N, (w j : 𝕜) * f (x j) := by
  have hV' : ∀ f ∈ V, Integrable f (KMeasure.signedMeasureToExtended σ).posPart ∧
      Integrable f (KMeasure.signedMeasureToExtended σ).negPart := fun f hf ↦ by
    have h1 := hV f hf
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation,
      SignedMeasure.totalVariation, integrable_add_measure] at h1
    simpa [KMeasure.posPart_signedMeasureToExtended, KMeasure.negPart_signedMeasureToExtended]
      using h1
  obtain ⟨x, w, hx, hq⟩ := exists_exact_quadrature_real (KMeasure.signedMeasureToExtended σ) V
    fun f hf ↦ integrable_add_measure.mpr (hV' f hf)
  refine ⟨x, w, hx, fun f hf ↦ ?_⟩
  simpa [KMeasure.integral_ofExtendedSigned, KMeasure.posPart_signedMeasureToExtended,
    KMeasure.negPart_signedMeasureToExtended] using hq f hf

end RealQuadrature

/-! ### 3. Tchakaloff Quadrature -/

section TchakaloffQuadrature

private lemma exists_weights_of_mem_coneHull_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} {f : Fin N → E} {y : E} (hy : y ∈ coneHull (Set.range f)) :
    ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j • f j = y := by
  classical
  rw [mem_coneHull_iff, PointedCone.mem_hull_set] at hy
  rcases hy with ⟨c, hc_supp, hc_nonneg, rfl⟩
  let idx : {z // z ∈ c.support} → Fin N := fun z ↦ (hc_supp z.2).choose
  have hidx_eq : ∀ z : {z // z ∈ c.support}, f (idx z) = z.1 :=
    fun z ↦ (hc_supp z.2).choose_spec
  let w : Fin N → ℝ := fun j ↦ ∑ z ∈ c.support.attach with idx z = j, c z.1
  refine ⟨w, fun j ↦ Finset.sum_nonneg fun z _ ↦ hc_nonneg z.1, ?_⟩
  calc
    ∑ j : Fin N, w j • f j
      = ∑ j : Fin N, ∑ z ∈ c.support.attach with idx z = j, c z.1 • f j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w]; rw [Finset.sum_smul]
    _ = ∑ j : Fin N, ∑ z ∈ c.support.attach with idx z = j, c z.1 • z.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
        rw [← (Finset.mem_filter.mp hz).2, hidx_eq z]
    _ = ∑ z ∈ c.support.attach, c z.1 • z.1 :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    _ = ∑ z ∈ c.support, c z • z := Finset.sum_attach c.support (fun z ↦ c z • z)

/-- **Tchakaloff's theorem**: for any positive measure space `(Ω, Σ, μ)` and any
finite-dimensional subspace `V` of proper `μ`-integrable functions `Ω → 𝕜` (`𝕜 ∈ {ℝ, ℂ}`),
there exist `N = effDim V` nodes `x : Fin N → Ω` and non-negative real weights `w : Fin N → ℝ`
such that `∫ ω, f ω ∂μ = ∑ j, (w j : 𝕜) * f (x j)` for all `f ∈ V`. -/
theorem exists_tchakaloff_quadrature {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, Integrable f μ) :
    let N := effDim V
    ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f ∈ V, ∫ ω, f ω ∂μ = ∑ j : Fin N, (w j : 𝕜) * f (x j) := by
  let N := effDim V
  by_cases hN0 : N = 0
  · have hbot : V = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ((finrank_le_effDim V).trans_eq hN0))
    refine ⟨Fin.elim0 ∘ Fin.cast hN0, 0, fun _ ↦ le_rfl, fun f hf ↦ ?_⟩
    rw [hbot, Submodule.mem_bot] at hf; subst hf; simp
  · have hΩ : Nonempty Ω := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hVbot : V = ⊥ := by ext f; simp [Subsingleton.elim f 0]
      apply hN0
      change effDim V = 0
      rw [hVbot, effDim_bot]
    let n := Module.finrank 𝕜 V
    let b := Module.finBasis 𝕜 V
    let φ : Fin n → Ω → 𝕜 := fun j ω ↦ (b j : Ω → 𝕜) ω
    let vec : Ω → Fin n → 𝕜 := fun ω j ↦ φ j ω
    have hφ_int : ∀ j, Integrable (φ j) μ := fun j ↦ hV _ (b j).2
    have hvec_int : Integrable vec μ := integrable_pi_of_components hφ_int
    have hmem_int : ∫ ω, vec ω ∂μ ∈ intConeHull.{u} (Set.range vec) := by
      rw [intConeHull_def]
      exact ⟨Ω, ‹MeasurableSpace Ω›, μ, vec, fun ω ↦ ⟨ω, rfl⟩, hvec_int, rfl⟩
    have hN_eq : Module.finrank ℝ (Submodule.span ℝ (Set.range vec)) = N := by
      dsimp [N]
      rw [← span_finBasis_range V b, effDim_eq_finrank_span_range φ]
    obtain ⟨x₀, hx₀⟩ := caratheodory_tchakaloff_subsampling_cone.{u} vec hΩ hmem_int
    let e : Fin N ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range vec))) :=
      finCongr hN_eq.symm
    let x : Fin N → Ω := x₀ ∘ e
    have hrange_eq :
        Set.range (fun j : Fin N ↦ vec (x j)) =
          Set.range (fun j : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range vec))) ↦
            vec (x₀ j)) := by
      ext v; simp only [Set.mem_range, x]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
    rw [← hrange_eq] at hx₀
    obtain ⟨w, hw0, hw_sum⟩ := exists_weights_of_mem_coneHull_range hx₀
    have hbasis_quad : ∀ j, ∫ ω, φ j ω ∂μ = ∑ i : Fin N, (w i : 𝕜) * φ j (x i) := by
      intro j
      let ej : (Fin n → 𝕜) →L[ℝ] 𝕜 := (ContinuousLinearMap.proj (R := 𝕜) j).restrictScalars ℝ
      have hcomm : ej (∫ ω, vec ω ∂μ) = ∫ ω, ej (vec ω) ∂μ := (ej.integral_comp_comm hvec_int).symm
      have hej_vec : (fun ω ↦ ej (vec ω)) = φ j := rfl
      rw [hej_vec] at hcomm
      rw [← hcomm, ← hw_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ej.map_smul]
      change w i • φ j (x i) = (w i : 𝕜) * φ j (x i)
      exact RCLike.real_smul_eq_coe_mul _ _
    refine ⟨x, w, hw0, eval_quadrature_of_basis V b (fun g ↦ ∫ ω, g ω ∂μ) ?_ ?_ x
      (fun i ↦ (w i : 𝕜)) hbasis_quad⟩
    · intro g hg
      exact integral_finsetSum Finset.univ fun j _ ↦ hV _ (hg j)
    · intro c g _
      change ∫ ω, c • g ω ∂μ = c * ∫ ω, g ω ∂μ
      rw [integral_smul c g, smul_eq_mul]

/-- Padded `M`-node Tchakaloff quadrature for any `M ≥ effDim V` on a nonempty domain `Ω`. -/
theorem exists_tchakaloff_quadrature_of_le {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [Nonempty Ω] (μ : Measure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, Integrable f μ) {M : ℕ} (hle : effDim V ≤ M) :
    ∃ (x : Fin M → Ω) (w : Fin M → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f ∈ V, ∫ ω, f ω ∂μ = ∑ j : Fin M, (w j : 𝕜) * f (x j) := by
  obtain ⟨x₀, w₀, hw₀, hq₀⟩ := exists_tchakaloff_quadrature μ V hV
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  let x : Fin M → Ω := fun j ↦ if h : j.1 < effDim V then x₀ ⟨j.1, h⟩ else ω₀
  let w : Fin M → ℝ := fun j ↦ if h : j.1 < effDim V then w₀ ⟨j.1, h⟩ else 0
  refine ⟨x, w, fun j ↦ by dsimp [w]; split_ifs with h; exacts [hw₀ _, le_rfl], fun f hf ↦ ?_⟩
  rw [hq₀ f hf, ← sum_pad_quadrature hle x₀ (fun i ↦ (w₀ i : 𝕜)) ω₀ f]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [w, x]; split_ifs <;> simp

end TchakaloffQuadrature

/-! ### 4. Finite-Measure Normalization -/

section FiniteMeasure

private lemma mem_sup_span_one_integrable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {ν : Measure Ω} (hfin : IsFiniteMeasure ν) {V : Submodule 𝕜 (Ω → 𝕜)}
    (hV : ∀ f ∈ V, Integrable f ν) :
    ∀ f ∈ V ⊔ Submodule.span 𝕜 ({(fun _ : Ω ↦ (1 : 𝕜))} : Set (Ω → 𝕜)), Integrable f ν := by
  intro f hf
  rcases Submodule.mem_sup.mp hf with ⟨v, hv, u, hu, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  exact (hV v hv).add ((integrable_const (1 : 𝕜)).smul c)

/-- Finite-measure Tchakaloff quadrature with `effDim V + 1` nodes and `∑ j, w j = μ.real univ`.
-/
theorem exists_tchakaloff_quadrature_sum_eq {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V] (hV : ∀ f ∈ V, Integrable f μ) :
    let N := effDim V
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j : Fin (N + 1), w j = μ.real Set.univ ∧
        ∀ f ∈ V, ∫ ω, f ω ∂μ = ∑ j : Fin (N + 1), (w j : 𝕜) * f (x j) := by
  let g : Ω → 𝕜 := fun _ ↦ 1
  let W : Submodule 𝕜 (Ω → 𝕜) := V ⊔ Submodule.span 𝕜 {g}
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 {g}) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton g)
  have hW_int := mem_sup_span_one_integrable ‹IsFiniteMeasure μ› hV
  have hdim : effDim W ≤ effDim V + 1 :=
    effDim_sup_span_singleton_le_of_im_eq_zero V (g := g) fun _ ↦ RCLike.one_im
  obtain ⟨x, w, hw0, hq⟩ := exists_tchakaloff_quadrature_of_le μ W hW_int hdim
  refine ⟨x, w, hw0, ?_, fun f hf ↦ hq f (Submodule.mem_sup_left hf)⟩
  have hg_quad := hq g (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have hint1 : ∫ ω, g ω ∂μ = (μ.real Set.univ : 𝕜) := by
    simp [g, RCLike.real_smul_eq_coe_mul]
  have hsum_cast : (∑ j : Fin (effDim V + 1), (w j : 𝕜) * g (x j)) =
      ((∑ j : Fin (effDim V + 1), w j : ℝ) : 𝕜) := by simp [g]
  rw [hint1, hsum_cast] at hg_quad
  exact (RCLike.ofReal_inj.mp hg_quad).symm

/-- For `μ : KMeasure Ω 𝕜` with finite total variation `|μ|(Ω) < ∞`, `μ.integral 1` equals
`μ.re(Ω) + I * μ.im(Ω)`. -/
theorem KMeasure.integral_const_one_eq_re_add_I_mul_im {Ω 𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] (μ : KMeasure Ω 𝕜) (hfin : μ.totalVariation Set.univ < ⊤) :
    μ.re Set.univ ≠ ⊤ ∧ μ.im Set.univ ≠ ⊤ ∧
      μ.integral (fun _ ↦ (1 : 𝕜)) =
        ((WithTop.untopD (0 : ℝ) (μ.re Set.univ) : ℝ) : 𝕜) +
          (RCLike.I : 𝕜) * ((WithTop.untopD (0 : ℝ) (μ.im Set.univ) : ℝ) : 𝕜) := by
  have : IsFiniteMeasure μ.totalVariation := ⟨hfin⟩
  have h1 : Integrable (fun _ : Ω ↦ (1 : 𝕜)) μ.totalVariation := integrable_const 1
  obtain ⟨hp1, -, hp2, -⟩ := (KMeasure.integrable_totalVariation_iff μ _).mp h1
  have hfp : μ.re.posPart Set.univ < ⊤ :=
    ((integrable_const_iff.mp hp1).resolve_left one_ne_zero).measure_univ_lt_top
  have hip : μ.im.posPart Set.univ < ⊤ :=
    ((integrable_const_iff.mp hp2).resolve_left one_ne_zero).measure_univ_lt_top
  have hre_j := μ.re.apply_eq_posPart_sub_negPart MeasurableSet.univ
  have him_j := μ.im.apply_eq_posPart_sub_negPart MeasurableSet.univ
  rw [ennrealToWithTopReal_def, ite_eq_right hfp.ne, ← measureReal_def] at hre_j
  rw [ennrealToWithTopReal_def, ite_eq_right hip.ne, ← measureReal_def] at him_j
  refine ⟨hre_j ▸ WithTop.coe_ne_top, him_j ▸ WithTop.coe_ne_top, ?_⟩
  rw [KMeasure.integral_const_one, hre_j, him_j]
  rfl

/-- Finite-measure `(n + 1)`-node quadrature for `KMeasure Ω 𝕜` with weight sum equal to
`μ.integral 1`. -/
theorem exists_exact_quadrature_kMeasure_sum_eq {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] (μ : KMeasure Ω 𝕜) (hfin : μ.totalVariation Set.univ < ⊤) [Nonempty Ω]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, Integrable f μ.totalVariation) :
    let n := Module.finrank 𝕜 V
    ∃ (x : Fin (n + 1) → Ω) (w : Fin (n + 1) → 𝕜),
      ∑ j : Fin (n + 1), w j = μ.integral (fun _ ↦ 1) ∧
        ∀ f ∈ V, μ.integral f = ∑ j : Fin (n + 1), w j * f (x j) := by
  let g : Ω → 𝕜 := fun _ ↦ 1
  let W : Submodule 𝕜 (Ω → 𝕜) := V ⊔ Submodule.span 𝕜 {g}
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 {g}) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton g)
  have hW_int := mem_sup_span_one_integrable ⟨hfin⟩ hV
  have hspan_le : Module.finrank 𝕜 (Submodule.span 𝕜 {g}) ≤ 1 := by
    simpa using finrank_span_le_card ({g} : Set (Ω → 𝕜))
  have hle : Module.finrank 𝕜 W ≤ Module.finrank 𝕜 V + 1 :=
    (Submodule.finrank_add_le_finrank_add_finrank V _).trans (Nat.add_le_add_left hspan_le _)
  obtain ⟨x₀, w₀, -, hq₀⟩ := exists_exact_quadrature_kMeasure μ W hW_int
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  let x : Fin (Module.finrank 𝕜 V + 1) → Ω :=
    fun j ↦ if h : j.1 < Module.finrank 𝕜 W then x₀ ⟨j.1, h⟩ else ω₀
  let w : Fin (Module.finrank 𝕜 V + 1) → 𝕜 :=
    fun j ↦ if h : j.1 < Module.finrank 𝕜 W then w₀ ⟨j.1, h⟩ else 0
  have hquad_W : ∀ f ∈ W, μ.integral f =
      ∑ j : Fin (Module.finrank 𝕜 V + 1), w j * f (x j) := fun f hf ↦ by
    rw [hq₀ f hf]
    exact (sum_pad_quadrature hle x₀ w₀ ω₀ f).symm
  refine ⟨x, w, ?_, fun f hf ↦ hquad_W f (Submodule.mem_sup_left hf)⟩
  have hg_quad := hquad_W g (Submodule.mem_sup_right (Submodule.subset_span rfl))
  simpa [g] using hg_quad.symm

/-- Finite-measure `(N + 1)`-node quadrature with real weights for `ExtendedSignedMeasure Ω`
with weight sum `μ.posPart.real univ - μ.negPart.real univ` (which equals `(μ univ).untopD 0`). -/
theorem exists_exact_quadrature_real_sum_eq {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] (μ : ExtendedSignedMeasure Ω) (hfin : (μ.posPart + μ.negPart) Set.univ < ⊤)
    [Nonempty Ω] (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, Integrable f (μ.posPart + μ.negPart)) :
    let N := effDim V
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      ∑ j : Fin (N + 1), w j = μ.posPart.real Set.univ - μ.negPart.real Set.univ ∧
        ∀ f ∈ V, (KMeasure.ofExtendedSigned (𝕜 := 𝕜) μ).integral f =
          ∑ j : Fin (N + 1), (w j : 𝕜) * f (x j) := by
  have : IsFiniteMeasure (μ.posPart + μ.negPart) := ⟨hfin⟩
  let g : Ω → 𝕜 := fun _ ↦ 1
  let W : Submodule 𝕜 (Ω → 𝕜) := V ⊔ Submodule.span 𝕜 {g}
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 {g}) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton g)
  have hW_int := mem_sup_span_one_integrable ⟨hfin⟩ hV
  have hle : effDim W ≤ effDim V + 1 :=
    effDim_sup_span_singleton_le_of_im_eq_zero V (g := g) fun _ ↦ RCLike.one_im
  obtain ⟨x₀, w₀, -, hq₀⟩ := exists_exact_quadrature_real μ W hW_int
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  let x : Fin (effDim V + 1) → Ω := fun j ↦ if h : j.1 < effDim W then x₀ ⟨j.1, h⟩ else ω₀
  let w : Fin (effDim V + 1) → ℝ := fun j ↦ if h : j.1 < effDim W then w₀ ⟨j.1, h⟩ else 0
  have hquad_W : ∀ f ∈ W, (KMeasure.ofExtendedSigned (𝕜 := 𝕜) μ).integral f =
      ∑ j : Fin (effDim V + 1), (w j : 𝕜) * f (x j) := fun f hf ↦ by
    rw [hq₀ f hf, ← sum_pad_quadrature hle x₀ (fun i ↦ (w₀ i : 𝕜)) ω₀ f]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [w, x]; split_ifs <;> simp
  refine ⟨x, w, ?_, fun f hf ↦ hquad_W f (Submodule.mem_sup_left hf)⟩
  have hg_quad := hquad_W g (Submodule.mem_sup_right (Submodule.subset_span rfl))
  rw [KMeasure.integral_ofExtendedSigned] at hg_quad
  have hfin_pos : IsFiniteMeasure μ.posPart :=
    isFiniteMeasure_of_le (μ.posPart + μ.negPart) (Measure.le_add_right le_rfl)
  have hint_pos : ∫ _ : Ω, (1 : 𝕜) ∂μ.posPart = (μ.posPart.real Set.univ : 𝕜) := by
    simp [RCLike.real_smul_eq_coe_mul]
  have hint_neg : ∫ _ : Ω, (1 : 𝕜) ∂μ.negPart = (μ.negPart.real Set.univ : 𝕜) := by
    simp [RCLike.real_smul_eq_coe_mul]
  have h_one : (∫ ω, g ω ∂μ.posPart) - (∫ ω, g ω ∂μ.negPart) =
      ((μ.posPart.real Set.univ - μ.negPart.real Set.univ : ℝ) : 𝕜) := by
    change ∫ _ : Ω, (1 : 𝕜) ∂μ.posPart - ∫ _ : Ω, (1 : 𝕜) ∂μ.negPart = _
    rw [hint_pos, hint_neg, RCLike.ofReal_sub]
  have hsum_cast : (∑ j : Fin (effDim V + 1), (w j : 𝕜) * g (x j)) =
      ((∑ j : Fin (effDim V + 1), w j : ℝ) : 𝕜) := by simp [g]
  rw [h_one, hsum_cast] at hg_quad
  exact (RCLike.ofReal_inj.mp hg_quad).symm

end FiniteMeasure

/-! ### 5. Zero-Integral Subspaces and Minimal-Node-Count Example -/

section ZeroIntegralAndExample

/-- Any subspace `V` of functions with vanishing `μ`-integral on a nonempty domain admits a
trivial 1-node exact positive quadrature rule with weight `0`. -/
theorem exists_one_node_zero_weight_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    [Nonempty Ω] (μ : Measure Ω) {𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜))
    (hV : ∀ f ∈ V, ∫ ω, f ω ∂μ = 0) :
    ∃ (x : Fin 1 → Ω) (w : Fin 1 → ℝ),
      (∀ j, 0 ≤ w j) ∧ w = 0 ∧
        ∀ f ∈ V, ∫ ω, f ω ∂μ = ∑ j : Fin 1, (w j : 𝕜) * f (x j) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  exact ⟨fun _ ↦ ω₀, 0, fun _ ↦ le_rfl, rfl, fun f hf ↦ by simp [hV f hf]⟩

/-- Indicator of the unit open interval `(j, j + 1)` on `ℝ`. -/
noncomputable def nOptPhi (j : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ioo (j : ℝ) (j + 1)) 1

theorem nOptPhi_def (j : ℕ) :
    nOptPhi j = Set.indicator (Set.Ioo (j : ℝ) (j + 1)) 1 := by
  rw [nOptPhi]

@[simp, grind =]
theorem nOptPhi_apply (j : ℕ) (x : ℝ) :
    nOptPhi j x = Set.indicator (Set.Ioo (j : ℝ) (j + 1)) 1 x := by
  rw [nOptPhi]

/-- Centered linear function `(x - j - 1 / 2) * χ_{(j, j + 1)}(x)` on `ℝ`. -/
noncomputable def nOptPsi (j : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ioo (j : ℝ) (j + 1)) fun x ↦ x - j - 1 / 2

theorem nOptPsi_def (j : ℕ) :
    nOptPsi j = Set.indicator (Set.Ioo (j : ℝ) (j + 1)) fun x ↦ x - j - 1 / 2 := by
  rw [nOptPsi]

@[simp, grind =]
theorem nOptPsi_apply (j : ℕ) (x : ℝ) :
    nOptPsi j x = Set.indicator (Set.Ioo (j : ℝ) (j + 1)) (fun t ↦ t - j - 1 / 2) x := by
  rw [nOptPsi]

/-- Subspace `V_{m, n}` spanned by `{nOptPhi j | j < m} ∪ {nOptPsi k | m ≤ k < n}` on `ℝ`. -/
noncomputable def nOptSubspace (m n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ
    ({f : ℝ → ℝ | ∃ j, j < m ∧ nOptPhi j = f} ∪
      {f : ℝ → ℝ | ∃ k, m ≤ k ∧ k < n ∧ nOptPsi k = f})

theorem nOptSubspace_def (m n : ℕ) :
    nOptSubspace m n =
      Submodule.span ℝ
        ({f : ℝ → ℝ | ∃ j, j < m ∧ nOptPhi j = f} ∪
          {f : ℝ → ℝ | ∃ k, m ≤ k ∧ k < n ∧ nOptPsi k = f}) := by
  rw [nOptSubspace]

theorem nOptPhi_mem_nOptSubspace {m n j : ℕ} (hj : j < m) :
    nOptPhi j ∈ nOptSubspace m n :=
  Submodule.subset_span (Or.inl ⟨j, hj, rfl⟩)

theorem nOptPsi_mem_nOptSubspace {m n k : ℕ} (hmk : m ≤ k) (hkn : k < n) :
    nOptPsi k ∈ nOptSubspace m n :=
  Submodule.subset_span (Or.inr ⟨k, hmk, hkn, rfl⟩)

private lemma nOptSubspace_eq_span_fin {m n : ℕ} (hmn : m ≤ n) :
    nOptSubspace m n =
      Submodule.span ℝ
        (Set.range fun j : Fin n ↦ if j.1 < m then nOptPhi j.1 else nOptPsi j.1) := by
  rw [nOptSubspace_def]
  congr 1
  ext f
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨k, hmk, hkn, rfl⟩)
    · exact ⟨⟨j, hj.trans_le hmn⟩, by simp [hj]⟩
    · exact ⟨⟨k, hkn⟩, by simp [Nat.not_lt.mpr hmk]⟩
  · rintro ⟨j, rfl⟩
    by_cases h : j.1 < m
    · exact Or.inl ⟨j.1, h, by simp [h]⟩
    · exact Or.inr ⟨j.1, Nat.le_of_not_lt h, j.2, by simp [h]⟩

private lemma Ioo_nat_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Set.Ioo (i : ℝ) (i + 1)) (Set.Ioo (j : ℝ) (j + 1)) := by
  rw [Set.disjoint_iff_forall_ne]
  rintro x hx y hy rfl
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [hx.2, hy.1]
  · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [hx.1, hy.2]

/-- Every function in `nOptSubspace m n` is Lebesgue integrable on `ℝ`. -/
theorem nOptSubspace_integrable (m n : ℕ) :
    ∀ f ∈ nOptSubspace m n, Integrable f volume := by
  have hint_phi : ∀ j : ℕ, Integrable (nOptPhi j) volume := fun j ↦ by
    rw [nOptPhi_def, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_psi : ∀ k : ℕ, Integrable (nOptPsi k) volume := fun k ↦ by
    rw [nOptPsi_def, integrable_indicator_iff measurableSet_Ioo]
    have hcont : ContinuousOn (fun x : ℝ ↦ x - k - 1 / 2) (Set.Icc (k : ℝ) (k + 1)) :=
      ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  intro f hf
  rw [nOptSubspace_def] at hf
  refine Submodule.span_induction ?_ (integrable_zero _ _ _)
    (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.smul c) hf
  rintro _ (⟨j, _, rfl⟩ | ⟨k, _, _, rfl⟩)
  · exact hint_phi j
  · exact hint_psi k

/-- For `m ≤ n`, `Module.finrank ℝ (nOptSubspace m n) = n`. -/
theorem finrank_nOptSubspace {m n : ℕ} (hmn : m ≤ n) :
    Module.finrank ℝ (nOptSubspace m n) = n := by
  let g : Fin n → ℝ → ℝ := fun j ↦ if j.1 < m then nOptPhi j.1 else nOptPsi j.1
  have hli : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hzero : ∀ x : ℝ, ∑ j : Fin n, c j * g j x = 0 := fun x ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc x
    have hnot : ∀ j : Fin n, j ≠ i → ∀ x ∈ Set.Ioo (i.1 : ℝ) (i.1 + 1), g j x = 0 := by
      intro j hji x hx
      have hxnot : x ∉ Set.Ioo (j.1 : ℝ) (j.1 + 1) :=
        Set.disjoint_left.mp (Ioo_nat_disjoint (fun h ↦ hji (Fin.ext h.symm))) hx
      dsimp [g]; split_ifs <;> simp [Set.indicator_of_notMem hxnot]
    by_cases him : i.1 < m
    · let x₀ : ℝ := (i.1 : ℝ) + 1 / 2
      have hx₀ : x₀ ∈ Set.Ioo (i.1 : ℝ) (i.1 + 1) := by
        dsimp [x₀]; exact ⟨by linarith, by linarith⟩
      have hterm := hzero x₀
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hnot j hj x₀ hx₀, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hterm
      have hval : g i x₀ = 1 := by
        dsimp [g]; rw [ite_eq_left him, nOptPhi_apply, Set.indicator_of_mem hx₀, Pi.one_apply]
      rw [hval, mul_one] at hterm; exact hterm
    · let x₀ : ℝ := (i.1 : ℝ) + 3 / 4
      have hx₀ : x₀ ∈ Set.Ioo (i.1 : ℝ) (i.1 + 1) := by
        dsimp [x₀]; exact ⟨by linarith, by linarith⟩
      have hterm := hzero x₀
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hnot j hj x₀ hx₀, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hterm
      have hval : g i x₀ = 1 / 4 := by
        dsimp [g]; rw [ite_eq_right him, nOptPsi_apply, Set.indicator_of_mem hx₀]
        dsimp [x₀]; ring
      rw [hval] at hterm; linarith
  rw [nOptSubspace_eq_span_fin hmn, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exact Lebesgue integral `∫ x, nOptPhi j x = 1`. -/
theorem integral_nOptPhi (j : ℕ) : ∫ x : ℝ, nOptPhi j x = 1 := by
  rw [nOptPhi_def, integral_indicator measurableSet_Ioo]
  change ∫ _ in Set.Ioo (j : ℝ) (j + 1), (1 : ℝ) = 1
  rw [setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le (by linarith : (j : ℝ) ≤ j + 1)]
  ring

/-- Exact Lebesgue integral `∫ x, nOptPsi k x = 0`. -/
theorem integral_nOptPsi (k : ℕ) : ∫ x : ℝ, nOptPsi k x = 0 := by
  have hsymm : ∀ x : ℝ, nOptPsi k (2 * (k : ℝ) + 1 - x) = -nOptPsi k x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo (k : ℝ) (k + 1)
    · have hx' : 2 * (k : ℝ) + 1 - x ∈ Set.Ioo (k : ℝ) (k + 1) :=
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [nOptPsi_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      ring
    · have hx' : 2 * (k : ℝ) + 1 - x ∉ Set.Ioo (k : ℝ) (k + 1) := fun h ↦
        hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [nOptPsi_apply, hx, hx']
  have heq : ∫ x : ℝ, nOptPsi k x = ∫ x : ℝ, nOptPsi k (2 * (k : ℝ) + 1 - x) :=
    (integral_sub_left_eq_self (nOptPsi k) volume (2 * (k : ℝ) + 1)).symm
  have hneg : ∫ x : ℝ, nOptPsi k x = -∫ x : ℝ, nOptPsi k x := by
    conv_lhs => rw [heq]
    simp_rw [hsymm, integral_neg]
  linarith

/-- `nOptSubspace m n` admits an exact `m`-node positive quadrature rule with nodes
`x j = j + 1 / 2` and unit weights `w j = 1`. -/
theorem nOptSubspace_exists_quadrature (m n : ℕ) :
    ∃ (x : Fin m → ℝ) (w : Fin m → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∀ f ∈ nOptSubspace m n, ∫ t : ℝ, f t = ∑ j : Fin m, w j * f (x j) := by
  let x : Fin m → ℝ := fun j ↦ (j.1 : ℝ) + 1 / 2
  let w : Fin m → ℝ := fun _ ↦ 1
  refine ⟨x, w, fun _ ↦ zero_le_one, fun f hf ↦ ?_⟩
  rw [nOptSubspace_def] at hf
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hf
  · rintro _ (⟨i, hi, rfl⟩ | ⟨k, hmk, _, rfl⟩)
    · rw [integral_nOptPhi]
      let i₀ : Fin m := ⟨i, hi⟩
      have huniq : ∀ j : Fin m, j ≠ i₀ → nOptPhi i (x j) = 0 := fun j hji ↦ by
        have hne : j.1 ≠ i := fun h ↦ hji (Fin.ext h)
        have hxnot : x j ∉ Set.Ioo (i : ℝ) (i + 1) := by
          intro hmem; dsimp [x] at hmem
          have h1 : i ≤ j.1 := Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith [hmem.1] :
            (i : ℝ) < j.1 + 1))
          have h2 : j.1 ≤ i := Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith [hmem.2] :
            (j.1 : ℝ) < i + 1))
          exact hne (le_antisymm h2 h1)
        simp [nOptPhi_apply, hxnot]
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [huniq j hj, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
      have hi₀_mem : x i₀ ∈ Set.Ioo (i : ℝ) (i + 1) := by
        dsimp [x, i₀]; exact ⟨by linarith, by linarith⟩
      simp [w, nOptPhi_apply, hi₀_mem]
    · rw [integral_nOptPsi]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_lt : x j < (k : ℝ) := by
        have hjk : (j.1 : ℝ) + 1 ≤ k := by exact_mod_cast j.2.trans_le hmk
        dsimp [x]; linarith
      have hxnot : x j ∉ Set.Ioo (k : ℝ) (k + 1) := fun h ↦ absurd h.1 (not_lt.mpr hj_lt.le)
      simp [nOptPsi_apply, hxnot]
  · intro f g hf_mem hg_mem hf_eq hg_eq
    change ∫ t : ℝ, f t + g t = ∑ j : Fin m, w j * (f (x j) + g (x j))
    rw [integral_add (nOptSubspace_integrable m n f hf_mem)
      (nOptSubspace_integrable m n g hg_mem), hf_eq, hg_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro c f _ hf_eq
    change ∫ t : ℝ, c • f t = ∑ j : Fin m, w j * (c • f (x j))
    rw [integral_smul, hf_eq, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul]; ring

/-- Every exact quadrature rule (even with arbitrary real weights) on `nOptSubspace m n` uses at
least `m` nodes (`m ≤ k`). Combined with `nOptSubspace_exists_quadrature`, `N_opt = m`. -/
theorem nOptSubspace_min_nodes {m n k : ℕ} (x : Fin k → ℝ) (w : Fin k → ℝ)
    (hq : ∀ f ∈ nOptSubspace m n, ∫ t : ℝ, f t = ∑ j : Fin k, w j * f (x j)) :
    m ≤ k := by
  have hex : ∀ i : Fin m, ∃ j : Fin k, x j ∈ Set.Ioo (i.1 : ℝ) (i.1 + 1) := fun i ↦ by
    by_contra hnone
    push Not at hnone
    have hq_i := hq (nOptPhi i.1) (nOptPhi_mem_nOptSubspace i.2)
    rw [integral_nOptPhi] at hq_i
    have hzero : ∑ j : Fin k, w j * nOptPhi i.1 (x j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [nOptPhi_apply, hnone j]
    linarith
  choose idx hidx using hex
  have hidx_inj : Function.Injective idx := by
    intro i₁ i₂ heq
    by_contra hne
    have h1 := hidx i₁
    have h2 := hidx i₂
    rw [heq] at h1
    exact Set.disjoint_left.mp (Ioo_nat_disjoint (fun h ↦ hne (Fin.ext h))) h1 h2
  simpa using Fintype.card_le_of_injective idx hidx_inj

end ZeroIntegralAndExample

end Papers.arxiv_2511_15425
