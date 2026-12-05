module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13920.OracleMoments

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Block L² Preservation, Multi-Batch Moment Bounds, and Trajectory Integrability

Continuous linear map API and `L²(μ)` preservation for network block operators (`blockSlice`,
`blockCol`, `centroid`, `matAct`, `batchAvg`, and coupled DAMA runs), generic multi-batch
orthogonality and variance bounds, and `L²(μ)` preservation along `damaStochasticRun`.

## Main declarations

* `continuous_blockSlice`, `continuous_blockCol`, `continuous_centroid`, `continuous_matAct`:
  continuity of network block slicing, stacking, centroid, and matrix-action operators.
* `memLp_blockSlice`, `memLp_blockCol`, `memLp_centroid`, `memLp_matAct`, `memLp_batchAvg`,
  `memLp_if_measurable`, `memLp_damaStochasticRun`: `L²(μ)` preservation across Algorithm 4.
* `batch_centroid_var_le`, `batch_block_var_le`, `batch_centroid_orth_of_slice_orth`,
  `batch_block_orth_of_fin_orth`: pairwise-orthogonal centroid and block batch variance/inner
  product estimates.
* `memLp_batchAvg_localGrad`, `integral_inner_centroid_batchAvg_sub_eq_zero`,
  `integral_inner_blockCol_batchAvg_sub_eq_zero`, `integral_norm_centroid_batchAvg_sub_sq_le`,
  `integral_norm_blockCol_batchAvg_sub_sq_le`, and `diff` counterparts: generic multi-batch
  oracle moment and orthogonality theorems.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 2.3 lines 974–1075 and Section 3.3 lines
  1623–1663): Algorithm 4 and Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Block Continuity, Continuous Linear Maps & `L²(μ)` Preservation -/

section BlockCLMs

private def blockSliceCLM (K d : ℕ) (k : Fin K) : BlockVec K d →L[ℝ] LocalVec d :=
  ((LinearMap.proj k).comp (blockColEquiv K d).symm.toLinearMap).toContinuousLinearMap

private def singleBlockCLM (K d : ℕ) (k : Fin K) : LocalVec d →L[ℝ] BlockVec K d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ blockCol fun j ↦ if j = k then v else 0
      map_add' := fun u v ↦ by
        apply blockVec_ext; intro j
        simp only [blockSlice_blockCol, blockSlice_add]; split_ifs <;> simp
      map_smul' := fun c v ↦ by
        apply blockVec_ext; intro j
        simp only [blockSlice_blockCol, blockSlice_smul]; split_ifs <;> simp }

private def centroidCLM (K d : ℕ) : BlockVec K d →L[ℝ] LocalVec d :=
  LinearMap.toContinuousLinearMap
    { toFun := centroid
      map_add' := fun X Y ↦ centroid_add X Y
      map_smul' := fun c X ↦ centroid_smul c X }

private def matActCLM {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := matAct A
      map_add' := fun u v ↦ matAct_add A u v
      map_smul' := fun c v ↦ matAct_smul A c v }

private lemma blockCol_eq_sum_singleBlock {K d : ℕ} (x : Fin K → LocalVec d) :
    blockCol x = ∑ k : Fin K, singleBlockCLM K d k (x k) := by
  apply blockVec_ext; intro j; simp [singleBlockCLM]

end BlockCLMs

/-- Continuity of extracting the `k`-th local block `blockSlice X k`. -/
theorem continuous_blockSlice {K d : ℕ} (k : Fin K) :
    Continuous (fun X : BlockVec K d ↦ blockSlice X k) :=
  (blockSliceCLM K d k).continuous

/-- Continuity of stacking `K` local vectors via `blockCol`. -/
theorem continuous_blockCol {K d : ℕ} :
    Continuous (blockCol (K := K) (d := d)) :=
  (blockColEquiv K d).toLinearMap.continuous_of_finiteDimensional

/-- Continuity of the network centroid map `centroid : BlockVec K d → LocalVec d`. -/
theorem continuous_centroid {K d : ℕ} :
    Continuous (centroid (K := K) (d := d)) :=
  (centroidCLM K d).continuous

/-- Continuity of real matrix action `matAct A` on `EuclideanSpace`. -/
theorem continuous_matAct {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) :
    Continuous (matAct A) := by
  refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ ?_
  have hS : ∀ s : Finset ι,
      Continuous fun v : EuclideanSpace ℝ ι ↦ ∑ j ∈ s, A i j * v.ofLp j := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))).add ih
  exact hS Finset.univ

section LpPreservation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Extracting `blockSlice (X ω) k` preserves `L²(μ)`. -/
theorem memLp_blockSlice {K d : ℕ} {X : Ω → BlockVec K d} (hX : MemLp X 2 μ) (k : Fin K) :
    MemLp (fun ω ↦ blockSlice (X ω) k) 2 μ :=
  hX.continuousLinearMap_comp (blockSliceCLM K d k)

/-- Stacking `K` `L²(μ)` local vector processes via `blockCol` remains in `L²(μ)`. -/
theorem memLp_blockCol {K d : ℕ} {x : Fin K → Ω → LocalVec d}
    (hx : ∀ k, MemLp (x k) 2 μ) :
    MemLp (fun ω ↦ blockCol fun k ↦ x k ω) 2 μ := by
  rw [show (fun ω ↦ blockCol fun k ↦ x k ω) =
      fun ω ↦ ∑ k : Fin K, singleBlockCLM K d k (x k ω) from
    funext fun ω ↦ blockCol_eq_sum_singleBlock _]
  classical
  have hS : ∀ s : Finset (Fin K),
      MemLp (fun ω ↦ ∑ k ∈ s, singleBlockCLM K d k (x k ω)) 2 μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hx a).continuousLinearMap_comp (singleBlockCLM K d a)).add ih
  exact hS Finset.univ

/-- The network centroid `centroid (X ω)` preserves `L²(μ)`. -/
theorem memLp_centroid {K d : ℕ} {X : Ω → BlockVec K d} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ centroid (X ω)) 2 μ :=
  hX.continuousLinearMap_comp (centroidCLM K d)

/-- Matrix action `matAct A (v ω)` preserves `L²(μ)`. -/
theorem memLp_matAct {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ)
    {v : Ω → EuclideanSpace ℝ ι} (hv : MemLp v 2 μ) :
    MemLp (fun ω ↦ matAct A (v ω)) 2 μ :=
  hv.continuousLinearMap_comp (matActCLM A)

/-- Empirical batch averaging preserves `L²(μ)`. -/
theorem memLp_batchAvg {m d : ℕ} {v : Fin m → Ω → LocalVec d} (hv : ∀ s, MemLp (v s) 2 μ) :
    MemLp (fun ω ↦ batchAvg fun s ↦ v s ω) 2 μ := by
  classical
  have hS : ∀ s : Finset (Fin m), MemLp (fun ω ↦ ∑ j ∈ s, v j ω) 2 μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hv a).add ih
  exact (hS Finset.univ).continuousLinearMap_comp
    ((m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (LocalVec d))

/-- Measurable Boolean switching preserves `L²(μ)`. -/
theorem memLp_if_measurable {E : Type*} [NormedAddCommGroup E]
    {π : Ω → Bool} (hπ : Measurable π) {fTrue fFalse : Ω → E}
    (hT : MemLp fTrue 2 μ) (hF : MemLp fFalse 2 μ) :
    MemLp (fun ω ↦ if π ω then fTrue ω else fFalse ω) 2 μ := by
  let S : Set Ω := {ω | π ω = true}
  have hS : MeasurableSet S := hπ (MeasurableSet.singleton true)
  have heq : (fun ω ↦ if π ω then fTrue ω else fFalse ω) =
      S.indicator fTrue + Sᶜ.indicator fFalse := by
    ext ω; cases h : π ω <;> simp [S, h]
  rw [heq]
  exact (hT.indicator hS.nullMeasurableSet).add (hF.indicator hS.compl.nullMeasurableSet)

end LpPreservation

private lemma memLp_fun_sub {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun ω ↦ f ω - g ω) 2 μ := by
  rw [show (fun ω ↦ f ω - g ω) = f - g by ext ω; simp]
  exact hf.sub hg

private lemma memLp_fun_add {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun ω ↦ f ω + g ω) 2 μ := by
  rw [show (fun ω ↦ f ω + g ω) = f + g by ext ω; simp]
  exact hf.add hg

private lemma memLp_fun_smul {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) {f : Ω → E} (hf : MemLp f 2 μ) :
    MemLp (fun ω ↦ c • f ω) 2 μ :=
  hf.continuousLinearMap_comp (c • ContinuousLinearMap.id ℝ E)

private lemma integrable_sq_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero

/-! ### 2. Generic Multi-Batch Orthogonality, Variance & Oracle Bounds -/

section BatchHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K d m : ℕ}

private lemma sum_fin_integral_norm_sq_le {err : Fin m → Ω → LocalVec d} {V : ℝ}
    (hvar : ∀ s, ∫ ω, ‖err s ω‖ ^ 2 ∂μ ≤ V) :
    ∑ s : Fin m, ∫ ω, ‖err s ω‖ ^ 2 ∂μ ≤ (m : ℝ) * V :=
  calc ∑ s : Fin m, ∫ ω, ‖err s ω‖ ^ 2 ∂μ
      ≤ ∑ _s : Fin m, V := Finset.sum_le_sum fun s _ ↦ hvar s
    _ = (m : ℝ) * V := by simp

/-- Centroid variance bound for pairwise-orthogonal `Fin K × Fin m` batch errors in `L²(μ)`. -/
theorem batch_centroid_var_le [NeZero K] [NeZero m] {err : Fin K → Fin m → Ω → LocalVec d}
    {V : Fin K → ℝ} (herr_L2 : ∀ k s, MemLp (err k s) 2 μ)
    (horth : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      ∫ ω, ⟪err q₁.1 q₁.2 ω, err q₂.1 q₂.2 ω⟫ ∂μ = 0)
    (hvar : ∀ k s, ∫ ω, ‖err k s ω‖ ^ 2 ∂μ ≤ V k) :
    ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦ err k s ω)‖ ^ 2 ∂μ ≤
      ((K : ℝ) ^ 2 * (m : ℝ))⁻¹ * ∑ k : Fin K, V k := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hrew : (fun ω ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦ err k s ω)‖ ^ 2) =
      fun ω ↦ (((K : ℝ) * (m : ℝ))⁻¹) ^ 2 * ‖∑ q : Fin K × Fin m, err q.1 q.2 ω‖ ^ 2 := by
    ext ω
    have hsm : (K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦ err k s ω) =
        ((K : ℝ) * (m : ℝ))⁻¹ • ∑ q : Fin K × Fin m, err q.1 q.2 ω := by
      simp only [batchAvg_def, ← Finset.smul_sum, smul_smul, Fintype.sum_prod_type]; ring_nf
    rw [hsm, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hrew, integral_const_mul,
    norm_sum_sq_eq_sum_norm_sq_of_integral_inner_eq_zero
      (fun q₁ q₂ ↦ (herr_L2 q₁.1 q₁.2).integrable_inner (herr_L2 q₂.1 q₂.2)) horth,
    Fintype.sum_prod_type]
  have hsum : ∑ k : Fin K, ∑ s : Fin m, ∫ ω, ‖err k s ω‖ ^ 2 ∂μ ≤ (m : ℝ) * ∑ k : Fin K, V k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ sum_fin_integral_norm_sq_le (hvar k)
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (((K : ℝ) * (m : ℝ))⁻¹) ^ 2)
  have hcoef : (((K : ℝ) * (m : ℝ))⁻¹) ^ 2 * ((m : ℝ) * ∑ k : Fin K, V k) =
      ((K : ℝ) ^ 2 * (m : ℝ))⁻¹ * ∑ k : Fin K, V k := by field_simp [hK, hm]
  exact hmul.trans_eq hcoef

/-- Network-averaged block variance bound for per-agent pairwise-orthogonal batch errors. -/
theorem batch_block_var_le [NeZero m] {err : Fin K → Fin m → Ω → LocalVec d}
    {V : Fin K → ℝ} (herr_L2 : ∀ k s, MemLp (err k s) 2 μ)
    (horth : ∀ k (s₁ s₂ : Fin m), s₁ ≠ s₂ → ∫ ω, ⟪err k s₁ ω, err k s₂ ω⟫ ∂μ = 0)
    (hvar : ∀ k s, ∫ ω, ‖err k s ω‖ ^ 2 ∂μ ≤ V k) :
    (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦ batchAvg (fun s ↦ err k s ω)‖ ^ 2 ∂μ ≤
      ((K : ℝ) * (m : ℝ))⁻¹ * ∑ k : Fin K, V k := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hterm : ∀ k : Fin K, Integrable (fun ω ↦ ‖batchAvg (fun s ↦ err k s ω)‖ ^ 2) μ :=
    fun k ↦ integrable_sq_of_memLp (memLp_batchAvg fun s ↦ herr_L2 k s)
  have hrew : ∫ ω, ‖blockCol fun k ↦ batchAvg (fun s ↦ err k s ω)‖ ^ 2 ∂μ =
      ∑ k : Fin K, ∫ ω, ‖batchAvg (fun s ↦ err k s ω)‖ ^ 2 ∂μ := by
    simp_rw [norm_blockCol_sq]; exact integral_finsetSum Finset.univ fun k _ ↦ hterm k
  have hk_le : ∀ k : Fin K, ∫ ω, ‖batchAvg (fun s ↦ err k s ω)‖ ^ 2 ∂μ ≤ (m : ℝ)⁻¹ * V k :=
    fun k ↦ by
      have hsc : (fun ω ↦ ‖batchAvg (fun s ↦ err k s ω)‖ ^ 2) =
          fun ω ↦ ((m : ℝ)⁻¹) ^ 2 * ‖∑ s : Fin m, err k s ω‖ ^ 2 := by
        ext ω; rw [batchAvg_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      rw [hsc, integral_const_mul, norm_sum_sq_eq_sum_norm_sq_of_integral_inner_eq_zero
        (fun s₁ s₂ ↦ (herr_L2 k s₁).integrable_inner (herr_L2 k s₂)) (horth k)]
      have hs := sum_fin_integral_norm_sq_le (hvar k)
      calc ((m : ℝ)⁻¹) ^ 2 * ∑ s : Fin m, ∫ ω, ‖err k s ω‖ ^ 2 ∂μ
          ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * V k) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (m : ℝ)⁻¹ * V k := by field_simp [hm]
  rw [hrew]
  calc (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖batchAvg (fun s ↦ err k s ω)‖ ^ 2 ∂μ
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ((m : ℝ)⁻¹ * V k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hk_le k) (by positivity)
    _ = ((K : ℝ) * (m : ℝ))⁻¹ * ∑ k : Fin K, V k := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_inv_rev, mul_comm (m : ℝ)⁻¹ (K : ℝ)⁻¹]

/-- Centroid orthogonality from per-sample inner-product orthogonality across `(k, s)`. -/
theorem batch_centroid_orth_of_slice_orth {u : Ω → LocalVec d}
    {err : Fin K → Fin m → Ω → LocalVec d} (hU : MemLp u 2 μ)
    (herr : ∀ k s, MemLp (err k s) 2 μ)
    (horth : ∀ k s, ∫ ω, ⟪u ω, err k s ω⟫ ∂μ = 0) :
    ∫ ω, ⟪u ω, (K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦ err k s ω)⟫ ∂μ = 0 := by
  have hint : ∀ k s, Integrable (fun ω ↦ ⟪u ω, err k s ω⟫) μ :=
    fun k s ↦ hU.integrable_inner (herr k s)
  have hrew : (fun ω ↦ ⟪u ω, (K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦ err k s ω)⟫) =
      fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, (m : ℝ)⁻¹ * ∑ s : Fin m, ⟪u ω, err k s ω⟫ := by
    ext ω; simp only [batchAvg_def, real_inner_smul_right, inner_sum]
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
    (integrable_finsetSum Finset.univ fun s _ ↦ hint k s).const_mul _]
  simp [integral_const_mul, integral_finsetSum Finset.univ fun s _ ↦ hint _ s, horth]

/-- Block orthogonality from agentwise and samplewise inner-product orthogonality. -/
theorem batch_block_orth_of_fin_orth {u : Fin K → Ω → LocalVec d}
    {err : Fin K → Fin m → Ω → LocalVec d} (hU : ∀ k, MemLp (u k) 2 μ)
    (herr : ∀ k s, MemLp (err k s) 2 μ)
    (horth : ∀ k s, ∫ ω, ⟪u k ω, err k s ω⟫ ∂μ = 0) :
    ∫ ω, ⟪blockCol (fun k ↦ u k ω),
        blockCol (fun k ↦ batchAvg (fun s ↦ err k s ω))⟫ ∂μ = 0 := by
  have hint1 : ∀ k : Fin K,
      Integrable (fun ω ↦ ⟪u k ω, batchAvg (fun s ↦ err k s ω)⟫) μ :=
    fun k ↦ (hU k).integrable_inner (memLp_batchAvg fun s ↦ herr k s)
  simp_rw [inner_blockVec_eq_sum, blockSlice_blockCol]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint1 k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hint : ∀ s, Integrable (fun ω ↦ ⟪u k ω, err k s ω⟫) μ :=
    fun s ↦ (hU k).integrable_inner (herr k s)
  simp_rw [batchAvg_def, real_inner_smul_right, inner_sum]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun s _ ↦ hint s]
  simp [horth]

end BatchHelpers

private structure PlayerSpec {Ξ : Type*} [MeasurableSpace Ξ] {K d₁ d₂ d : ℕ}
    (ν_data : Fin K → Measure Ξ) (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d) (L_f σ : ℝ) : Prop where
  hProb : ∀ k, IsProbabilityMeasure (ν_data k)
  hLf : 0 ≤ L_f
  hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k)
  hLipQ : ∀ k x₁ x₂ y₁ y₂,
    ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2
  hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y
  hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2
  hLipJ : ∀ k x₁ x₂ y₁ y₂,
    ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)

private lemma playerSpec_x {K d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν_data : Fin K → Measure Ξ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f σ : ℝ}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) :
    PlayerSpec ν_data gradXQ gradXJ L_f σ := by
  have hLip := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).1
  rw [localOracleAssumption_iff] at hO
  rcases hO with ⟨hP, hLf, _, hMX, _, hLX, _, hMsX, _, hUX, _, hVX, _⟩
  exact ⟨hP, hLf.le, hMX, hLX, hMsX, hUX, hVX, hLip⟩

private lemma playerSpec_y {K d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν_data : Fin K → Measure Ξ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f σ : ℝ}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) :
    PlayerSpec ν_data gradYQ gradYJ L_f σ := by
  have hLip := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).2
  rw [localOracleAssumption_iff] at hO
  rcases hO with ⟨hP, hLf, _, _, hMY, _, hLY, _, hMsY, _, hUY, _, hVY⟩
  exact ⟨hP, hLf.le, hMY, hLY, hMsY, hUY, hVY, hLip⟩

private structure BatchSpec {Ω α Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace Ξ] {K m : ℕ} (μ : Measure Ω) (ν_data : Fin K → Measure Ξ) (Z : Ω → α)
    (ξ : Ω → Fin K → Fin m → Ξ) : Prop where
  hZ : AEMeasurable Z μ
  hMeas : ∀ k s, Measurable (fun ω ↦ ξ ω k s)
  hLaw : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k
  hInd : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ
  hPair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
    IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ

section GenericBatch

variable {Ω α Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K d₁ d₂ d m : ℕ} {ν_data : Fin K → Measure Ξ}
  {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
  {gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d} {L_f σ : ℝ}
  {Z : Ω → α} {ξ : Ω → Fin K → Fin m → Ξ}

private lemma PlayerSpec.gradJ_meas (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (k : Fin K) :
    Measurable (fun p : LocalVec d₁ × LocalVec d₂ ↦ gradJ k p.1 p.2) :=
  (continuous_of_localLip_sq hO.hLf (hO.hLipJ k)).measurable

private lemma PlayerSpec.comp_memLp (hO : PlayerSpec ν_data gradQ gradJ L_f σ)
    (hB : BatchSpec μ ν_data Z ξ) {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (k : Fin K) (s : Fin m) :
    MemLp (fun ω ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) 2 μ := by
  have _ := hO.hProb k
  have hIndXY : IndepFun (fun ω ↦ (fx k (Z ω), fy k (Z ω))) (fun ω ↦ ξ ω k s) μ :=
    (hB.hInd k s).comp ((hfx_m k).prodMk (hfy_m k)) measurable_id
  exact memLp_localGrad_of_indepFun (hO.hProb k) hO.hLf (hO.hMem k) (hO.hLipQ k) (hO.hMeas k)
    (hO.hUnb k) (hO.hVar k) (hO.hLipJ k) (hfx k) (hfy k) (hB.hMeas k s) (hB.hLaw k s) hIndXY

private lemma PlayerSpec.gradErr_memLp (hO : PlayerSpec ν_data gradQ gradJ L_f σ)
    (hB : BatchSpec μ ν_data Z ξ) {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (k : Fin K) (s : Fin m) :
    MemLp (fun ω ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s) -
      gradJ k (fx k (Z ω)) (fy k (Z ω))) 2 μ :=
  memLp_fun_sub (hO.comp_memLp hB hfx_m hfy_m hfx hfy k s)
    (memLp_of_localLip_sq hO.hLf (hO.hLipJ k) (hfx k) (hfy k))

private lemma PlayerSpec.gradErr_orth_left (hO : PlayerSpec ν_data gradQ gradJ L_f σ)
    (hB : BatchSpec μ ν_data Z ξ) {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    {U : Ω → LocalVec d} (hU : MemLp U 2 μ) (k : Fin K) (s : Fin m)
    (hIndU : IndepFun (fun ω ↦ (U ω, Z ω)) (fun ω ↦ ξ ω k s) μ) :
    ∫ ω, ⟪U ω, gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s) -
      gradJ k (fx k (Z ω)) (fy k (Z ω))⟫ ∂μ = 0 := by
  have _ := hO.hProb k
  let q : α × Ξ → LocalVec d := fun p ↦
    gradQ k (fx k p.1) (fy k p.1) p.2 - gradJ k (fx k p.1) (fy k p.1)
  have hq_m : Measurable q :=
    ((hO.hMeas k).comp ((hfx_m k |>.comp measurable_fst).prodMk
      ((hfy_m k |>.comp measurable_fst).prodMk measurable_snd))).sub
      ((hO.gradJ_meas k).comp ((hfx_m k |>.comp measurable_fst).prodMk
        (hfy_m k |>.comp measurable_fst)))
  exact integral_inner_zeroMean_localVec_eq_zero (q := q) hB.hZ hU (hB.hMeas k s) (hB.hLaw k s)
    hIndU hq_m
    (fun z ↦ by
      dsimp only [q]
      exact ((hO.hMem k (fx k z) (fy k z)).integrable one_le_two).sub (integrable_const _))
    (fun z ↦ by
      dsimp only [q]
      rw [integral_sub ((hO.hMem k (fx k z) (fy k z)).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, hO.hUnb, sub_self])
    (hO.gradErr_memLp hB hfx_m hfy_m hfx hfy k s)

private lemma PlayerSpec.diffErr_memLp (hO : PlayerSpec ν_data gradQ gradJ L_f σ)
    (hB : BatchSpec μ ν_data Z ξ) {fx fx' : Fin K → α → LocalVec d₁}
    {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ)
    (k : Fin K) (s : Fin m) :
    MemLp (fun ω ↦
      (gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))) 2 μ :=
  memLp_fun_sub
    (memLp_fun_sub (hO.comp_memLp hB hfx'_m hfy'_m hfx' hfy' k s)
      (hO.comp_memLp hB hfx_m hfy_m hfx hfy k s))
    (memLp_fun_sub (memLp_of_localLip_sq hO.hLf (hO.hLipJ k) (hfx' k) (hfy' k))
      (memLp_of_localLip_sq hO.hLf (hO.hLipJ k) (hfx k) (hfy k)))

private lemma PlayerSpec.diffErr_orth_left (hO : PlayerSpec ν_data gradQ gradJ L_f σ)
    (hB : BatchSpec μ ν_data Z ξ) {fx fx' : Fin K → α → LocalVec d₁}
    {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ)
    {U : Ω → LocalVec d} (hU : MemLp U 2 μ) (k : Fin K) (s : Fin m)
    (hIndU : IndepFun (fun ω ↦ (U ω, Z ω)) (fun ω ↦ ξ ω k s) μ) :
    ∫ ω, ⟪U ω,
      (gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))⟫ ∂μ = 0 := by
  have _ := hO.hProb k
  let q : α × Ξ → LocalVec d := fun p ↦
    (gradQ k (fx' k p.1) (fy' k p.1) p.2 - gradQ k (fx k p.1) (fy k p.1) p.2) -
      (gradJ k (fx' k p.1) (fy' k p.1) - gradJ k (fx k p.1) (fy k p.1))
  have hq_m : Measurable q :=
    (((hO.hMeas k).comp ((hfx'_m k |>.comp measurable_fst).prodMk
        ((hfy'_m k |>.comp measurable_fst).prodMk measurable_snd))).sub
      ((hO.hMeas k).comp ((hfx_m k |>.comp measurable_fst).prodMk
        ((hfy_m k |>.comp measurable_fst).prodMk measurable_snd)))).sub
      (((hO.gradJ_meas k).comp ((hfx'_m k |>.comp measurable_fst).prodMk
          (hfy'_m k |>.comp measurable_fst))).sub
        ((hO.gradJ_meas k).comp ((hfx_m k |>.comp measurable_fst).prodMk
          (hfy_m k |>.comp measurable_fst))))
  exact integral_inner_zeroMean_localVec_eq_zero (q := q) hB.hZ hU (hB.hMeas k s) (hB.hLaw k s)
    hIndU hq_m
    (fun z ↦ by
      dsimp only [q]
      exact (((hO.hMem k (fx' k z) (fy' k z)).integrable one_le_two).sub
        ((hO.hMem k (fx k z) (fy k z)).integrable one_le_two)).sub (integrable_const _))
    (fun z ↦ by
      dsimp only [q]
      have h1 := (hO.hMem k (fx' k z) (fy' k z)).integrable one_le_two
      have h2 := (hO.hMem k (fx k z) (fy k z)).integrable one_le_two
      have hdiff : Integrable (fun ξ' ↦
          gradQ k (fx' k z) (fy' k z) ξ' - gradQ k (fx k z) (fy k z) ξ') (ν_data k) :=
        h1.sub h2
      rw [integral_sub hdiff (integrable_const _), integral_sub h1 h2,
        hO.hUnb, hO.hUnb, integral_const, probReal_univ, one_smul, sub_self])
    (hO.diffErr_memLp hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' k s)

private lemma pair_indep_err (hO : PlayerSpec ν_data gradQ gradJ L_f σ)
    (hB : BatchSpec μ ν_data Z ξ) {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (q₁ q₂ : Fin K × Fin m) (hq : q₁ ≠ q₂) :
    ∫ ω, ⟪gradQ q₁.1 (fx q₁.1 (Z ω)) (fy q₁.1 (Z ω)) (ξ ω q₁.1 q₁.2) -
        gradJ q₁.1 (fx q₁.1 (Z ω)) (fy q₁.1 (Z ω)),
      gradQ q₂.1 (fx q₂.1 (Z ω)) (fy q₂.1 (Z ω)) (ξ ω q₂.1 q₂.2) -
        gradJ q₂.1 (fx q₂.1 (Z ω)) (fy q₂.1 (Z ω))⟫ ∂μ = 0 := by
  have hU_m : Measurable (fun p : α × Ξ ↦
      (gradQ q₁.1 (fx q₁.1 p.1) (fy q₁.1 p.1) p.2 - gradJ q₁.1 (fx q₁.1 p.1) (fy q₁.1 p.1),
        p.1)) :=
    (((hO.hMeas q₁.1).comp ((hfx_m q₁.1 |>.comp measurable_fst).prodMk
        ((hfy_m q₁.1 |>.comp measurable_fst).prodMk measurable_snd))).sub
      ((hO.gradJ_meas q₁.1).comp ((hfx_m q₁.1 |>.comp measurable_fst).prodMk
        (hfy_m q₁.1 |>.comp measurable_fst)))).prodMk measurable_fst
  exact hO.gradErr_orth_left hB hfx_m hfy_m hfx hfy
    (hO.gradErr_memLp hB hfx_m hfy_m hfx hfy q₁.1 q₁.2) q₂.1 q₂.2
    ((hB.hPair q₁ q₂ hq).comp hU_m measurable_id)

private lemma pair_indep_diffErr (hO : PlayerSpec ν_data gradQ gradJ L_f σ)
    (hB : BatchSpec μ ν_data Z ξ) {fx fx' : Fin K → α → LocalVec d₁}
    {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ)
    (q₁ q₂ : Fin K × Fin m) (hq : q₁ ≠ q₂) :
    ∫ ω, ⟪(gradQ q₁.1 (fx' q₁.1 (Z ω)) (fy' q₁.1 (Z ω)) (ξ ω q₁.1 q₁.2) -
          gradQ q₁.1 (fx q₁.1 (Z ω)) (fy q₁.1 (Z ω)) (ξ ω q₁.1 q₁.2)) -
        (gradJ q₁.1 (fx' q₁.1 (Z ω)) (fy' q₁.1 (Z ω)) -
          gradJ q₁.1 (fx q₁.1 (Z ω)) (fy q₁.1 (Z ω))),
      (gradQ q₂.1 (fx' q₂.1 (Z ω)) (fy' q₂.1 (Z ω)) (ξ ω q₂.1 q₂.2) -
          gradQ q₂.1 (fx q₂.1 (Z ω)) (fy q₂.1 (Z ω)) (ξ ω q₂.1 q₂.2)) -
        (gradJ q₂.1 (fx' q₂.1 (Z ω)) (fy' q₂.1 (Z ω)) -
          gradJ q₂.1 (fx q₂.1 (Z ω)) (fy q₂.1 (Z ω)))⟫ ∂μ = 0 := by
  have hU_m : Measurable (fun p : α × Ξ ↦
      ((gradQ q₁.1 (fx' q₁.1 p.1) (fy' q₁.1 p.1) p.2 -
          gradQ q₁.1 (fx q₁.1 p.1) (fy q₁.1 p.1) p.2) -
        (gradJ q₁.1 (fx' q₁.1 p.1) (fy' q₁.1 p.1) - gradJ q₁.1 (fx q₁.1 p.1) (fy q₁.1 p.1)),
        p.1)) :=
    ((((hO.hMeas q₁.1).comp ((hfx'_m q₁.1 |>.comp measurable_fst).prodMk
          ((hfy'_m q₁.1 |>.comp measurable_fst).prodMk measurable_snd))).sub
        ((hO.hMeas q₁.1).comp ((hfx_m q₁.1 |>.comp measurable_fst).prodMk
          ((hfy_m q₁.1 |>.comp measurable_fst).prodMk measurable_snd)))).sub
      (((hO.gradJ_meas q₁.1).comp ((hfx'_m q₁.1 |>.comp measurable_fst).prodMk
          (hfy'_m q₁.1 |>.comp measurable_fst))).sub
        ((hO.gradJ_meas q₁.1).comp ((hfx_m q₁.1 |>.comp measurable_fst).prodMk
          (hfy_m q₁.1 |>.comp measurable_fst))))).prodMk measurable_fst
  exact hO.diffErr_orth_left hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy'
    (hO.diffErr_memLp hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' q₁.1 q₁.2) q₂.1 q₂.2
    ((hB.hPair q₁ q₂ hq).comp hU_m measurable_id)

private lemma PlayerSpec.centroid_batchAvg_sub_orth [NeZero m]
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (hB : BatchSpec μ ν_data Z ξ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    {u : α → LocalVec d} (hu_m : Measurable u) (hu : MemLp (fun ω ↦ u (Z ω)) 2 μ) :
    ∫ ω, ⟪u (Z ω), (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω)))⟫ ∂μ = 0 := by
  have heq : (fun ω ↦ ⟪u (Z ω), (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω)))⟫) =
      fun ω ↦ ⟪u (Z ω), (K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦
        gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s) - gradJ k (fx k (Z ω)) (fy k (Z ω)))⟫ := by
    ext ω; simp [batchAvg_sub]
  rw [heq]
  exact batch_centroid_orth_of_slice_orth hu
    (fun k s ↦ hO.gradErr_memLp hB hfx_m hfy_m hfx hfy k s)
    (fun k s ↦ hO.gradErr_orth_left hB hfx_m hfy_m hfx hfy hu k s
      ((hB.hInd k s).comp (hu_m.prodMk measurable_id) measurable_id))

private lemma PlayerSpec.blockCol_batchAvg_sub_orth [NeZero m]
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (hB : BatchSpec μ ν_data Z ξ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    {u : Fin K → α → LocalVec d} (hu_m : ∀ k, Measurable (u k))
    (hu : ∀ k, MemLp (fun ω ↦ u k (Z ω)) 2 μ) :
    ∫ ω, ⟪blockCol (fun k ↦ u k (Z ω)), blockCol (fun k ↦
      batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω)))⟫ ∂μ = 0 := by
  have heq : (fun ω ↦ ⟪blockCol (fun k ↦ u k (Z ω)), blockCol (fun k ↦
      batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω)))⟫) =
      fun ω ↦ ⟪blockCol (fun k ↦ u k (Z ω)), blockCol (fun k ↦ batchAvg (fun s ↦
        gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s) - gradJ k (fx k (Z ω)) (fy k (Z ω))))⟫ := by
    ext ω; simp [batchAvg_sub]
  rw [heq]
  exact batch_block_orth_of_fin_orth hu
    (fun k s ↦ hO.gradErr_memLp hB hfx_m hfy_m hfx hfy k s)
    (fun k s ↦ hO.gradErr_orth_left hB hfx_m hfy_m hfx hfy (hu k) k s
      ((hB.hInd k s).comp ((hu_m k).prodMk measurable_id) measurable_id))

private lemma PlayerSpec.centroid_batchAvg_sub_sq_le [NeZero K] [NeZero m]
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (hB : BatchSpec μ ν_data Z ξ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ) :
    ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
        (batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2 ∂μ ≤
      σ ^ 2 / ((K : ℝ) * (m : ℝ)) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have heq : (fun ω ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2) =
      fun ω ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦
        gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s) - gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2 := by
    ext ω; simp [batchAvg_sub]
  rw [heq]
  refine (batch_centroid_var_le (V := fun _ ↦ σ ^ 2)
    (fun k s ↦ hO.gradErr_memLp hB hfx_m hfy_m hfx hfy k s)
    (fun q₁ q₂ hq ↦ pair_indep_err hO hB hfx_m hfy_m hfx hfy q₁ q₂ hq)
    (fun k s ↦ integral_norm_localGrad_sub_sq_le (hO.hProb k) hO.hLf (hO.hMem k) (hO.hLipQ k)
      (hO.hMeas k) (hO.hUnb k) (hO.hVar k) (hO.hLipJ k) (hfx k) (hfy k) (hB.hMeas k s)
      (hB.hLaw k s) ((hB.hInd k s).comp ((hfx_m k).prodMk (hfy_m k)) measurable_id))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK, hm]

private lemma PlayerSpec.blockCol_batchAvg_sub_sq_le [NeZero K] [NeZero m]
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (hB : BatchSpec μ ν_data Z ξ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ) :
    (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          gradJ k (fx k (Z ω)) (fy k (Z ω))‖ ^ 2 ∂μ ≤
      σ ^ 2 / (m : ℝ) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have heq : (fun ω ↦ ‖blockCol fun k ↦
      batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω))‖ ^ 2) =
      fun ω ↦ ‖blockCol fun k ↦ batchAvg (fun s ↦
        gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s) - gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2 := by
    ext ω; simp [batchAvg_sub]
  rw [heq]
  refine (batch_block_var_le (V := fun _ ↦ σ ^ 2)
    (fun k s ↦ hO.gradErr_memLp hB hfx_m hfy_m hfx hfy k s)
    (fun k s₁ s₂ hs ↦ pair_indep_err hO hB hfx_m hfy_m hfx hfy (k, s₁) (k, s₂) (by simp [hs]))
    (fun k s ↦ integral_norm_localGrad_sub_sq_le (hO.hProb k) hO.hLf (hO.hMem k) (hO.hLipQ k)
      (hO.hMeas k) (hO.hUnb k) (hO.hVar k) (hO.hLipJ k) (hfx k) (hfy k) (hB.hMeas k s)
      (hB.hLaw k s) ((hB.hInd k s).comp ((hfx_m k).prodMk (hfy_m k)) measurable_id))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK, hm]

private lemma PlayerSpec.centroid_batchAvg_diff_sub_orth [NeZero m]
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (hB : BatchSpec μ ν_data Z ξ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ)
    {u : α → LocalVec d} (hu_m : Measurable u) (hu : MemLp (fun ω ↦ u (Z ω)) 2 μ) :
    ∫ ω, ⟪u (Z ω), (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))⟫ ∂μ = 0 := by
  have heq : (fun ω ↦ ⟪u (Z ω), (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))⟫) =
      fun ω ↦ ⟪u (Z ω), (K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦
        (gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))⟫ := by
    ext ω; simp [batchAvg_sub]
  rw [heq]
  exact batch_centroid_orth_of_slice_orth hu
    (fun k s ↦ hO.diffErr_memLp hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' k s)
    (fun k s ↦ hO.diffErr_orth_left hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' hu k s
      ((hB.hInd k s).comp (hu_m.prodMk measurable_id) measurable_id))

private lemma PlayerSpec.blockCol_batchAvg_diff_sub_orth [NeZero m]
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (hB : BatchSpec μ ν_data Z ξ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ)
    {u : Fin K → α → LocalVec d} (hu_m : ∀ k, Measurable (u k))
    (hu : ∀ k, MemLp (fun ω ↦ u k (Z ω)) 2 μ) :
    ∫ ω, ⟪blockCol (fun k ↦ u k (Z ω)), blockCol (fun k ↦
      batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))⟫ ∂μ = 0 := by
  have heq : (fun ω ↦ ⟪blockCol (fun k ↦ u k (Z ω)), blockCol (fun k ↦
      batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))⟫) =
      fun ω ↦ ⟪blockCol (fun k ↦ u k (Z ω)), blockCol (fun k ↦ batchAvg (fun s ↦
        (gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))))⟫ := by
    ext ω; simp [batchAvg_sub]
  rw [heq]
  exact batch_block_orth_of_fin_orth hu
    (fun k s ↦ hO.diffErr_memLp hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' k s)
    (fun k s ↦ hO.diffErr_orth_left hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' (hu k) k s
      ((hB.hInd k s).comp ((hu_m k).prodMk measurable_id) measurable_id))

private lemma PlayerSpec.centroid_batchAvg_diff_sub_sq_le [NeZero K] [NeZero m]
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (hB : BatchSpec μ ν_data Z ξ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ) :
    ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
        (batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / ((K : ℝ) * (m : ℝ)) * ((K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, (‖fx' k (Z ω) - fx k (Z ω)‖ ^ 2 + ‖fy' k (Z ω) - fy k (Z ω)‖ ^ 2) ∂μ) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let V : Fin K → ℝ := fun k ↦
    L_f ^ 2 * ∫ ω, (‖fx' k (Z ω) - fx k (Z ω)‖ ^ 2 + ‖fy' k (Z ω) - fy k (Z ω)‖ ^ 2) ∂μ
  have heq : (fun ω ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))‖ ^ 2) =
      fun ω ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K, batchAvg (fun s ↦
        (gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))‖ ^ 2 := by
    ext ω; simp [batchAvg_sub]
  rw [heq]
  refine (batch_centroid_var_le (V := V)
    (fun k s ↦ hO.diffErr_memLp hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' k s)
    (fun q₁ q₂ hq ↦ pair_indep_diffErr hO hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' q₁ q₂ hq)
    (fun k s ↦ integral_norm_localGrad_diff_sub_sq_le (hO.hProb k) hO.hLf (hO.hMem k)
      (hO.hLipQ k) (hO.hMeas k) (hO.hUnb k) (hO.hVar k) (hO.hLipJ k) (hfx k) (hfy k) (hfx' k)
      (hfy' k) (hB.hMeas k s) (hB.hLaw k s) ((hB.hInd k s).comp ((hfx_m k).prodMk
        ((hfy_m k).prodMk ((hfx'_m k).prodMk (hfy'_m k)))) measurable_id))).trans_eq ?_
  dsimp only [V]; rw [← Finset.mul_sum]; field_simp [hK, hm]

private lemma PlayerSpec.blockCol_batchAvg_diff_sub_sq_le [NeZero K] [NeZero m]
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ) (hB : BatchSpec μ ν_data Z ξ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ) :
    (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / (m : ℝ) * ((K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, (‖fx' k (Z ω) - fx k (Z ω)‖ ^ 2 + ‖fy' k (Z ω) - fy k (Z ω)‖ ^ 2) ∂μ) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let V : Fin K → ℝ := fun k ↦
    L_f ^ 2 * ∫ ω, (‖fx' k (Z ω) - fx k (Z ω)‖ ^ 2 + ‖fy' k (Z ω) - fy k (Z ω)‖ ^ 2) ∂μ
  have heq : (fun ω ↦ ‖blockCol fun k ↦
      batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2) =
      fun ω ↦ ‖blockCol fun k ↦ batchAvg (fun s ↦
        (gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))‖ ^ 2 := by
    ext ω; simp [batchAvg_sub]
  rw [heq]
  refine (batch_block_var_le (V := V)
    (fun k s ↦ hO.diffErr_memLp hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' k s)
    (fun k s₁ s₂ hs ↦ pair_indep_diffErr hO hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy'
      (k, s₁) (k, s₂) (by simp [hs]))
    (fun k s ↦ integral_norm_localGrad_diff_sub_sq_le (hO.hProb k) hO.hLf (hO.hMem k)
      (hO.hLipQ k) (hO.hMeas k) (hO.hUnb k) (hO.hVar k) (hO.hLipJ k) (hfx k) (hfy k) (hfx' k)
      (hfy' k) (hB.hMeas k s) (hB.hLaw k s) ((hB.hInd k s).comp ((hfx_m k).prodMk
        ((hfy_m k).prodMk ((hfx'_m k).prodMk (hfy'_m k)))) measurable_id))).trans_eq ?_
  dsimp only [V]; rw [← Finset.mul_sum]; field_simp [hK, hm]

/-- Batch-averaged stochastic gradient `L²(μ)` integrability under conditionally i.i.d. draws. -/
theorem memLp_batchAvg_localGrad
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ) :
    MemLp (fun ω ↦ blockCol fun k ↦
      batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω))) 2 μ :=
  memLp_blockCol fun k ↦ memLp_fun_sub (memLp_batchAvg fun s ↦
    (PlayerSpec.comp_memLp ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
      ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx hfy k s))
    (memLp_of_localLip_sq hLf (hLipJ k) (hfx k) (hfy k))

/-- Centroid batch-average orthogonality against any measurable `L²(μ)` map of `Z`. -/
theorem integral_inner_centroid_batchAvg_sub_eq_zero [NeZero m]
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    {u : α → LocalVec d} (hu_m : Measurable u) (hu : MemLp (fun ω ↦ u (Z ω)) 2 μ) :
    ∫ ω, ⟪u (Z ω), (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω)))⟫ ∂μ = 0 :=
  PlayerSpec.centroid_batchAvg_sub_orth ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx hfy hu_m hu

/-- Block batch-average orthogonality against any agentwise measurable `L²(μ)` map of `Z`. -/
theorem integral_inner_blockCol_batchAvg_sub_eq_zero [NeZero m]
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    {u : Fin K → α → LocalVec d} (hu_m : ∀ k, Measurable (u k))
    (hu : ∀ k, MemLp (fun ω ↦ u k (Z ω)) 2 μ) :
    ∫ ω, ⟪blockCol (fun k ↦ u k (Z ω)), blockCol (fun k ↦
      batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        gradJ k (fx k (Z ω)) (fy k (Z ω)))⟫ ∂μ = 0 :=
  PlayerSpec.blockCol_batchAvg_sub_orth ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx hfy hu_m hu

/-- Centroid batch variance bound `𝔼‖centroid (blockAvg Q - gradJ)‖² ≤ σ² / (K m)`. -/
theorem integral_norm_centroid_batchAvg_sub_sq_le [NeZero K] [NeZero m]
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ) :
    ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
        (batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2 ∂μ ≤
      σ ^ 2 / ((K : ℝ) * (m : ℝ)) :=
  PlayerSpec.centroid_batchAvg_sub_sq_le ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx hfy

/-- Network-averaged block batch variance bound `K⁻¹ 𝔼‖blockAvg Q - gradJ‖² ≤ σ² / m`. -/
theorem integral_norm_blockCol_batchAvg_sub_sq_le [NeZero K] [NeZero m]
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx : Fin K → α → LocalVec d₁} {fy : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ) :
    (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          gradJ k (fx k (Z ω)) (fy k (Z ω))‖ ^ 2 ∂μ ≤
      σ ^ 2 / (m : ℝ) :=
  PlayerSpec.blockCol_batchAvg_sub_sq_le ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx hfy

/-- Batch-averaged stochastic gradient difference `L²(μ)` integrability. -/
theorem memLp_batchAvg_localGrad_diff
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ) :
    MemLp (fun ω ↦ blockCol fun k ↦
      batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))) 2 μ := by
  let hO : PlayerSpec ν_data gradQ gradJ L_f σ :=
    ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
  let hB : BatchSpec μ ν_data Z ξ := ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have heq0 : (fun ω ↦ blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))) =
        fun ω ↦ blockCol fun k ↦
          -(gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))) := by
      ext ω p; simp [batchAvg_def]
    rw [heq0]
    exact memLp_blockCol fun k ↦ (memLp_fun_sub
      (memLp_of_localLip_sq hLf (hLipJ k) (hfx' k) (hfy' k))
      (memLp_of_localLip_sq hLf (hLipJ k) (hfx k) (hfy k))).neg
  · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have heq : (fun ω ↦ blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))) =
        fun ω ↦ blockCol fun k ↦ batchAvg (fun s ↦
          (gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
              gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
            (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))) := by
      ext ω p; simp [batchAvg_sub]
    rw [heq]
    exact memLp_blockCol fun k ↦ memLp_batchAvg fun s ↦
      hO.diffErr_memLp hB hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' k s

/-- Centroid batch-difference orthogonality against any measurable `L²(μ)` map of `Z`. -/
theorem integral_inner_centroid_batchAvg_diff_sub_eq_zero [NeZero m]
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ)
    {u : α → LocalVec d} (hu_m : Measurable u) (hu : MemLp (fun ω ↦ u (Z ω)) 2 μ) :
    ∫ ω, ⟪u (Z ω), (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))⟫ ∂μ = 0 :=
  PlayerSpec.centroid_batchAvg_diff_sub_orth ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' hu_m hu

/-- Block batch-difference orthogonality against any agentwise measurable `L²(μ)` map of `Z`. -/
theorem integral_inner_blockCol_batchAvg_diff_sub_eq_zero [NeZero m]
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ)
    {u : Fin K → α → LocalVec d} (hu_m : ∀ k, Measurable (u k))
    (hu : ∀ k, MemLp (fun ω ↦ u k (Z ω)) 2 μ) :
    ∫ ω, ⟪blockCol (fun k ↦ u k (Z ω)), blockCol (fun k ↦
      batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
          gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
        (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))⟫ ∂μ = 0 :=
  PlayerSpec.blockCol_batchAvg_diff_sub_orth ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy' hu_m hu

/-- Centroid batch-difference variance bound proportional to `L_f² / (K m)`. -/
theorem integral_norm_centroid_batchAvg_diff_sub_sq_le [NeZero K] [NeZero m]
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ) :
    ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
        (batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω))))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / ((K : ℝ) * (m : ℝ)) * ((K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, (‖fx' k (Z ω) - fx k (Z ω)‖ ^ 2 + ‖fy' k (Z ω) - fy k (Z ω)‖ ^ 2) ∂μ) :=
  PlayerSpec.centroid_batchAvg_diff_sub_sq_le ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy'

/-- Network-averaged block batch-difference variance bound proportional to `L_f² / m`. -/
theorem integral_norm_blockCol_batchAvg_diff_sub_sq_le [NeZero K] [NeZero m]
    (hProb : ∀ k, IsProbabilityMeasure (ν_data k)) (hLf : 0 ≤ L_f)
    (hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k))
    (hLipQ : ∀ k x₁ x₂ y₁ y₂, ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y)
    (hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2)
    (hLipJ : ∀ k x₁ x₂ y₁ y₂,
      ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hZ : AEMeasurable Z μ) (hξ_m : ∀ k s, Measurable (fun ω ↦ ξ ω k s))
    (hξ_law : ∀ k s, μ.map (fun ω ↦ ξ ω k s) = ν_data k)
    (hξ_ind : ∀ k s, IndepFun Z (fun ω ↦ ξ ω k s) μ)
    (hξ_pair : ∀ q₁ q₂ : Fin K × Fin m, q₁ ≠ q₂ →
      IndepFun (fun ω ↦ (Z ω, ξ ω q₁.1 q₁.2)) (fun ω ↦ ξ ω q₂.1 q₂.2) μ)
    {fx fx' : Fin K → α → LocalVec d₁} {fy fy' : Fin K → α → LocalVec d₂}
    (hfx_m : ∀ k, Measurable (fx k)) (hfy_m : ∀ k, Measurable (fy k))
    (hfx'_m : ∀ k, Measurable (fx' k)) (hfy'_m : ∀ k, Measurable (fy' k))
    (hfx : ∀ k, MemLp (fun ω ↦ fx k (Z ω)) 2 μ) (hfy : ∀ k, MemLp (fun ω ↦ fy k (Z ω)) 2 μ)
    (hfx' : ∀ k, MemLp (fun ω ↦ fx' k (Z ω)) 2 μ) (hfy' : ∀ k, MemLp (fun ω ↦ fy' k (Z ω)) 2 μ) :
    (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx' k (Z ω)) (fy' k (Z ω)) (ξ ω k s) -
            gradQ k (fx k (Z ω)) (fy k (Z ω)) (ξ ω k s)) -
          (gradJ k (fx' k (Z ω)) (fy' k (Z ω)) - gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / (m : ℝ) * ((K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ ω, (‖fx' k (Z ω) - fx k (Z ω)‖ ^ 2 + ‖fy' k (Z ω) - fy k (Z ω)‖ ^ 2) ∂μ) :=
  PlayerSpec.blockCol_batchAvg_diff_sub_sq_le ⟨hProb, hLf, hMem, hLipQ, hMeas, hUnb, hVar, hLipJ⟩
    ⟨hZ, hξ_m, hξ_law, hξ_ind, hξ_pair⟩ hfx_m hfy_m hfx'_m hfy'_m hfx hfy hfx' hfy'

end GenericBatch

/-! ### 3. Trajectory `L²(μ)` Preservation for `damaStochasticRun` -/

private lemma init_batchSpec {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} {μ : Measure Ω} {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp) :
    BatchSpec μ ν_data (fun ω ↦ ((inp.init ω).x, (inp.init ω).y)) inp.initBatch :=
  ⟨hS.hInitX.aestronglyMeasurable.aemeasurable.prodMk hS.hInitY.aestronglyMeasurable.aemeasurable,
    fun k s ↦ (hS.hInitLaw k s).1, fun k s ↦ (hS.hInitLaw k s).2, hS.hInitInd,
    fun q₁ q₂ hq ↦ (hS.hInitPair q₁ q₂ hq).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)) measurable_id⟩

/-- Almost-everywhere measurability of the step-`i` history tuple `damaStepHistory`. -/
theorem damaStepHistory_aemeasurable {Ω Ξ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K d₁ d₂ b₀ B b : ℕ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {μx μy β : ℝ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b} {i : ℕ}
    (hs : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dx) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dy) 2 μ ∧
      MemLp (damaRunMx M gradXQ gradYQ μx μy β inp i) 2 μ ∧
      MemLp (damaRunMy M gradXQ gradYQ μx μy β inp i) 2 μ)
    (hs1 : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dx) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dy) 2 μ) :
    AEMeasurable (damaStepHistory M gradXQ gradYQ μx μy β inp i) μ := by
  rw [show damaStepHistory M gradXQ gradYQ μx μy β inp i =
      fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω,
        damaRunMx M gradXQ gradYQ μx μy β inp i ω,
        damaRunMy M gradXQ gradYQ μx μy β inp i ω,
        damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω) from
    funext fun ω ↦ damaStepHistory_def M gradXQ gradYQ μx μy β inp i ω]
  exact (aemeasurable_primalDualState hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1).prodMk
    (hs.2.2.2.2.1.aestronglyMeasurable.aemeasurable.prodMk
      (hs.2.2.2.2.2.aestronglyMeasurable.aemeasurable.prodMk
        (aemeasurable_primalDualState hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2)))

private lemma step_state_memLp {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K d₁ d₂ b₀ B b : ℕ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {μx μy β : ℝ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b} {i : ℕ}
    (hs : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dx) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dy) 2 μ ∧
      MemLp (damaRunMx M gradXQ gradYQ μx μy β inp i) 2 μ ∧
      MemLp (damaRunMy M gradXQ gradYQ μx μy β inp i) 2 μ) :
    MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dx) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dy) 2 μ := by
  have hx1 : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x) 2 μ := by
    simp only [damaRunState_succ, damaPrimalDualStep_x]
    exact memLp_fun_sub (memLp_matAct M.matAx (memLp_fun_sub (memLp_matAct M.matCx hs.1)
      (memLp_fun_smul μx hs.2.2.2.2.1))) (memLp_matAct M.matBx hs.2.2.1)
  have hy1 : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y) 2 μ := by
    simp only [damaRunState_succ, damaPrimalDualStep_y]
    exact memLp_fun_sub (memLp_matAct M.matAy (memLp_fun_add (memLp_matAct M.matCy hs.2.1)
      (memLp_fun_smul μy hs.2.2.2.2.2))) (memLp_matAct M.matBy hs.2.2.2.1)
  have hdx1 : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dx) 2 μ := by
    have heq : (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dx) =
        fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dx +
          matAct M.matBx (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x := by
      ext ω
      simp only [damaRunState_eq_damaTrajectory, damaTrajectory_dx_succ]
    rw [heq]
    exact memLp_fun_add hs.2.2.1 (memLp_matAct M.matBx hx1)
  have hdy1 : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dy) 2 μ := by
    have heq : (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dy) =
        fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dy +
          matAct M.matBy (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y := by
      ext ω
      simp only [damaRunState_eq_damaTrajectory, damaTrajectory_dy_succ]
    rw [heq]
    exact memLp_fun_add hs.2.2.2.1 (memLp_matAct M.matBy hy1)
  exact ⟨hx1, hy1, hdx1, hdy1⟩

private lemma mini_batchSpec {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} {μ : Measure Ω} {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    {i : ℕ} (hi : i < T)
    (hZ : AEMeasurable (damaStepHistory M gradXQ gradYQ μx μy β inp i) μ) :
    BatchSpec μ ν_data (damaStepHistory M gradXQ gradYQ μx μy β inp i) (inp.miniBatch i) :=
  let hm := (hS.hStep i hi).2.1
  ⟨hZ, fun k s ↦ (hm.1 k s).1, fun k s ↦ (hm.1 k s).2, hm.2.1, hm.2.2⟩

private lemma large_batchSpec {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} {μ : Measure Ω} {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p : ℝ} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p true T inp)
    {i : ℕ} (hi : i < T)
    (hZ : AEMeasurable (damaStepHistory M gradXQ gradYQ μx μy β inp i) μ) :
    BatchSpec μ ν_data (damaStepHistory M gradXQ gradYQ μx μy β inp i) (inp.largeBatch i) := by
  have hl := (hS.hStep i hi).2.2
  simp only [↓reduceIte] at hl
  exact ⟨hZ, fun k s ↦ (hl.1 k s).1, fun k s ↦ (hl.1 k s).2, hl.2.1, hl.2.2⟩

private lemma grace_memLp_of_step {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ d b₀ B b : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ}
    {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
    {gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hO : PlayerSpec ν_data gradQ gradJ L_f σ)
    (hOff : isOnline = false → ∀ i < T, ∀ ω k,
      batchAvg (fun s : Fin B ↦
          gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
            (inp.largeBatch i ω k s)) =
        gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))
    {MSeq : ℕ → Ω → BlockVec K d} {i : ℕ} (hi : i < T)
    (hs : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dx) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dy) 2 μ ∧
      MemLp (damaRunMx M gradXQ gradYQ μx μy β inp i) 2 μ ∧
      MemLp (damaRunMy M gradXQ gradYQ μx μy β inp i) 2 μ)
    (hs1 : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dx) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).dy) 2 μ)
    (hMPrev : MemLp (MSeq i) 2 μ) :
    MemLp (fun ω ↦ damaBlockGraceStep gradQ β (inp.coin i ω) (MSeq i ω)
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
      (inp.largeBatch i ω) (inp.miniBatch i ω)) 2 μ := by
  let H := PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂
  let Z := damaStepHistory M gradXQ gradYQ μx μy β inp i
  have hZ : AEMeasurable Z μ := damaStepHistory_aemeasurable hs hs1
  have hB_mini := mini_batchSpec hS hi hZ
  let fx0 : Fin K → H → LocalVec d₁ := fun k z ↦ blockSlice z.1.x k
  let fy0 : Fin K → H → LocalVec d₂ := fun k z ↦ blockSlice z.1.y k
  let fx1 : Fin K → H → LocalVec d₁ := fun k z ↦ blockSlice z.2.2.2.x k
  let fy1 : Fin K → H → LocalVec d₂ := fun k z ↦ blockSlice z.2.2.2.y k
  have hZ_eq : ∀ ω, Z ω = (damaRunState M gradXQ gradYQ μx μy β inp i ω,
      damaRunMx M gradXQ gradYQ μx μy β inp i ω, damaRunMy M gradXQ gradYQ μx μy β inp i ω,
      damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω) :=
    fun ω ↦ damaStepHistory_def M gradXQ gradYQ μx μy β inp i ω
  have hfx0_m : ∀ k, Measurable (fx0 k) := fun k ↦
    (continuous_blockSlice k).measurable.comp (measurable_primalDualState_x.comp measurable_fst)
  have hfy0_m : ∀ k, Measurable (fy0 k) := fun k ↦
    (continuous_blockSlice k).measurable.comp (measurable_primalDualState_y.comp measurable_fst)
  have hfx1_m : ∀ k, Measurable (fx1 k) := fun k ↦ (continuous_blockSlice k).measurable.comp
    (measurable_primalDualState_x.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hfy1_m : ∀ k, Measurable (fy1 k) := fun k ↦ (continuous_blockSlice k).measurable.comp
    (measurable_primalDualState_y.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hfx0 : ∀ k, MemLp (fun ω ↦ fx0 k (Z ω)) 2 μ := by
    intro k; simp only [fx0, hZ_eq]; exact memLp_blockSlice hs.1 k
  have hfy0 : ∀ k, MemLp (fun ω ↦ fy0 k (Z ω)) 2 μ := by
    intro k; simp only [fy0, hZ_eq]; exact memLp_blockSlice hs.2.1 k
  have hfx1 : ∀ k, MemLp (fun ω ↦ fx1 k (Z ω)) 2 μ := by
    intro k; simp only [fx1, hZ_eq]; exact memLp_blockSlice hs1.1 k
  have hfy1 : ∀ k, MemLp (fun ω ↦ fy1 k (Z ω)) 2 μ := by
    intro k; simp only [fy1, hZ_eq]; exact memLp_blockSlice hs1.2.1 k
  have hTrue : MemLp (fun ω ↦ damaBlockGraceStep gradQ β true (MSeq i ω)
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
      (inp.largeBatch i ω) (inp.miniBatch i ω)) 2 μ := by
    cases hOn : isOnline
    · have hEq : (fun ω ↦ damaBlockGraceStep gradQ β true (MSeq i ω)
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
          (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
          (inp.largeBatch i ω) (inp.miniBatch i ω)) =
          fun ω ↦ blockCol fun k ↦ gradJ k (fx1 k (Z ω)) (fy1 k (Z ω)) := by
        ext ω p
        simp only [damaBlockGraceStep_def, blockCol_apply, damaGraceStep_true, fx1, fy1, hZ_eq]
        exact congrArg (fun v : LocalVec d ↦ v p.2) (hOff hOn i hi ω p.1)
      rw [hEq]
      exact memLp_blockCol fun k ↦ memLp_of_localLip_sq hO.hLf (hO.hLipJ k) (hfx1 k) (hfy1 k)
    · rw [hOn] at hS
      have hB_large := large_batchSpec hS hi hZ
      have heq : (fun ω ↦ damaBlockGraceStep gradQ β true (MSeq i ω)
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
          (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
          (inp.largeBatch i ω) (inp.miniBatch i ω)) =
          fun ω ↦ blockCol fun k ↦ batchAvg fun s ↦
            gradQ k (fx1 k (Z ω)) (fy1 k (Z ω)) (inp.largeBatch i ω k s) := by
        ext ω p; simp [damaBlockGraceStep_def, fx1, fy1, hZ_eq]
      rw [heq]
      exact memLp_blockCol fun k ↦ memLp_batchAvg fun s ↦
        hO.comp_memLp hB_large hfx1_m hfy1_m hfx1 hfy1 k s
  have hFalse : MemLp (fun ω ↦ damaBlockGraceStep gradQ β false (MSeq i ω)
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
      (inp.largeBatch i ω) (inp.miniBatch i ω)) 2 μ := by
    have heq : (fun ω ↦ damaBlockGraceStep gradQ β false (MSeq i ω)
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
        (inp.largeBatch i ω) (inp.miniBatch i ω)) =
        fun ω ↦ blockCol fun k ↦ (1 - β) • (blockSlice (MSeq i ω) k -
          batchAvg fun s ↦ gradQ k (fx0 k (Z ω)) (fy0 k (Z ω)) (inp.miniBatch i ω k s)) +
          batchAvg fun s ↦ gradQ k (fx1 k (Z ω)) (fy1 k (Z ω)) (inp.miniBatch i ω k s) := by
      ext ω p; simp [damaBlockGraceStep_def, fx0, fy0, fx1, fy1, hZ_eq]
    rw [heq]
    refine memLp_blockCol fun k ↦ ?_
    exact (memLp_fun_smul (1 - β) (memLp_fun_sub (memLp_blockSlice hMPrev k)
      (memLp_batchAvg fun s ↦ hO.comp_memLp hB_mini hfx0_m hfy0_m hfx0 hfy0 k s))).add
      (memLp_batchAvg fun s ↦ hO.comp_memLp hB_mini hfx1_m hfy1_m hfx1 hfy1 k s)
  have hIf : (fun ω ↦ damaBlockGraceStep gradQ β (inp.coin i ω) (MSeq i ω)
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
      (inp.largeBatch i ω) (inp.miniBatch i ω)) =
      fun ω ↦ if inp.coin i ω then
        damaBlockGraceStep gradQ β true (MSeq i ω)
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
          (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
          (inp.largeBatch i ω) (inp.miniBatch i ω)
      else
        damaBlockGraceStep gradQ β false (MSeq i ω)
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
          (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
          (inp.largeBatch i ω) (inp.miniBatch i ω) := by
    ext ω p; cases inp.coin i ω <;> rfl
  rw [hIf]
  exact memLp_if_measurable (hS.hStep i hi).1.1 hTrue hFalse

/-- Every iterate `(s_i, Mx_i, My_i)` of `damaStochasticRun` lies in `L²(μ)` for all `i ≤ T`. -/
theorem memLp_damaStochasticRun {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ}
    {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp) :
    ∀ i ≤ T,
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).y) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dx) 2 μ ∧
      MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).dy) 2 μ ∧
      MemLp (damaRunMx M gradXQ gradYQ μx μy β inp i) 2 μ ∧
      MemLp (damaRunMy M gradXQ gradYQ μx μy β inp i) 2 μ := by
  intro i hi
  induction i with
  | zero =>
    have hZ0 := init_batchSpec hS
    have fx_m : ∀ k : Fin K, Measurable (fun p : BlockVec K d₁ × BlockVec K d₂ ↦
        blockSlice p.1 k) := fun k ↦ (continuous_blockSlice k).measurable.comp measurable_fst
    have fy_m : ∀ k : Fin K, Measurable (fun p : BlockVec K d₁ × BlockVec K d₂ ↦
        blockSlice p.2 k) := fun k ↦ (continuous_blockSlice k).measurable.comp measurable_snd
    have hfx : ∀ k, MemLp (fun ω ↦ blockSlice (inp.init ω).x k) 2 μ :=
      fun k ↦ memLp_blockSlice hS.hInitX k
    have hfy : ∀ k, MemLp (fun ω ↦ blockSlice (inp.init ω).y k) 2 μ :=
      fun k ↦ memLp_blockSlice hS.hInitY k
    have hx0 : (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x) =
        fun ω ↦ (inp.init ω).x := funext fun ω ↦ by simp
    have hy0 : (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y) =
        fun ω ↦ (inp.init ω).y := funext fun ω ↦ by simp
    have hdx0 : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).dx) 2 μ := by
      have h0 : (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).dx) = 0 :=
        funext fun ω ↦ by simp [(hS.hInitCons ω).2.2.1]
      rw [h0]; exact MemLp.zero
    have hdy0 : MemLp (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).dy) 2 μ := by
      have h0 : (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).dy) = 0 :=
        funext fun ω ↦ by simp [(hS.hInitCons ω).2.2.2]
      rw [h0]; exact MemLp.zero
    have hMx0 : MemLp (damaRunMx M gradXQ gradYQ μx μy β inp 0) 2 μ := by
      rw [show damaRunMx M gradXQ gradYQ μx μy β inp 0 = fun ω ↦ blockCol fun k ↦
          batchAvg fun s ↦ gradXQ k (blockSlice (inp.init ω).x k) (blockSlice (inp.init ω).y k)
            (inp.initBatch ω k s) from
        funext fun ω ↦ by simp only [damaRunMx_zero, damaInitGrad_def]]
      exact memLp_blockCol fun k ↦ memLp_batchAvg fun s ↦
        (playerSpec_x hO).comp_memLp hZ0 fx_m fy_m hfx hfy k s
    have hMy0 : MemLp (damaRunMy M gradXQ gradYQ μx μy β inp 0) 2 μ := by
      rw [show damaRunMy M gradXQ gradYQ μx μy β inp 0 = fun ω ↦ blockCol fun k ↦
          batchAvg fun s ↦ gradYQ k (blockSlice (inp.init ω).x k) (blockSlice (inp.init ω).y k)
            (inp.initBatch ω k s) from
        funext fun ω ↦ by simp only [damaRunMy_zero, damaInitGrad_def]]
      exact memLp_blockCol fun k ↦ memLp_batchAvg fun s ↦
        (playerSpec_y hO).comp_memLp hZ0 fx_m fy_m hfx hfy k s
    rw [hx0, hy0]
    exact ⟨hS.hInitX, hS.hInitY, hdx0, hdy0, hMx0, hMy0⟩
  | succ i ih =>
    have hiT : i < T := hi
    have hPrev := ih (Nat.le_of_lt hiT)
    have hs1 := step_state_memLp hPrev
    have hOffX : isOnline = false → ∀ j < T, ∀ ω k,
        batchAvg (fun s : Fin B ↦
            gradXQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (j + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (j + 1) ω).y k)
              (inp.largeBatch j ω k s)) =
          gradXJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (j + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (j + 1) ω).y k) :=
      fun hOn j hj ω k ↦ by
        have h := (hS.hStep j hj).2.2
        rw [hOn] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact (h ω k).1
    have hOffY : isOnline = false → ∀ j < T, ∀ ω k,
        batchAvg (fun s : Fin B ↦
            gradYQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (j + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (j + 1) ω).y k)
              (inp.largeBatch j ω k s)) =
          gradYJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (j + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (j + 1) ω).y k) :=
      fun hOn j hj ω k ↦ by
        have h := (hS.hStep j hj).2.2
        rw [hOn] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact (h ω k).2
    have hMx1 : MemLp (damaRunMx M gradXQ gradYQ μx μy β inp (i + 1)) 2 μ := by
      rw [show damaRunMx M gradXQ gradYQ μx μy β inp (i + 1) =
          fun ω ↦ damaRunMx M gradXQ gradYQ μx μy β inp (i + 1) ω from rfl]
      simp_rw [damaRunMx_succ]
      exact grace_memLp_of_step hS (playerSpec_x hO) hOffX hiT hPrev hs1 hPrev.2.2.2.2.1
    have hMy1 : MemLp (damaRunMy M gradXQ gradYQ μx μy β inp (i + 1)) 2 μ := by
      rw [show damaRunMy M gradXQ gradYQ μx μy β inp (i + 1) =
          fun ω ↦ damaRunMy M gradXQ gradYQ μx μy β inp (i + 1) ω from rfl]
      simp_rw [damaRunMy_succ]
      exact grace_memLp_of_step hS (playerSpec_y hO) hOffY hiT hPrev hs1 hPrev.2.2.2.2.2
    exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2, hMx1, hMy1⟩

end

end Papers.arxiv_2512_13920
