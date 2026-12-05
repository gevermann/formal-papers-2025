module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2511_19163.IterateBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences

/-!
# Subsequential Stationarity Convergence of the Doubly Iteratively Reweighted Algorithm

This module formalizes Theorem 2 and its `IsSigmaNonDegenerate` corollaries from Section 4 of
Wanqin Nie, Kai Tu, Minglu Ye, and Shuqin Sun, *"A double iteratively reweighted algorithm for
solving group sparse nonconvex optimization models"*, `arXiv:2511.19163v1`, under standard Lean
axioms: eventual uniform positive lower bounds on the subproblem multipliers
(`exists_pos_eventually_le_lamTildeSeq`, `liminf_lamTildeSeq_pos`, `liminf_girLamTildeSeq_pos`),
asymptotic vanishing of the reweighted linear residual steps
(`tendsto_norm_girMatrix_xTilde_sub_xSeq_zero`, `tendsto_lossDeriv_mul_row_diff`), boundary
convergence of the constraint loss (`tendsto_residualLoss_xSeq`,
`residualLoss_eq_sigma_of_tendsto_subseq`, `residualLoss_eq_sigma_of_mapClusterPt`), multiplier
boundedness under `HoldsMFCQ` and `IsSigmaNonDegenerate` (`isBounded_lamTildeSeq`,
`isBounded_lamTildeSeq_of_isSigmaNonDegenerate`, `isBounded_girLamTildeSeq`,
`isBounded_girLamTildeSeq_of_isSigmaNonDegenerate`), KKT stationarity and existence of stationary
accumulation points (`isStationaryPoint_of_tendsto_subseq`,
`isStationaryPoint_of_tendsto_subseq_of_isSigmaNonDegenerate`,
`isStationaryPoint_of_mapClusterPt`, `isStationaryPoint_of_mapClusterPt_of_isSigmaNonDegenerate`,
`exists_stationary_clusterPt`, `exists_stationary_clusterPt_of_isSigmaNonDegenerate`), and the
unified five-part Theorem 2 summaries (`theorem2_subsequential_convergence`,
`theorem2_subsequential_convergence_of_isSigmaNonDegenerate`).

## Main declarations

- `exists_pos_eventually_le_lamTildeSeq`, `liminf_lamTildeSeq_pos`, `liminf_girLamTildeSeq_pos`:
  strictly positive asymptotic lower bounds for subproblem multipliers.
- `tendsto_norm_girMatrix_xTilde_sub_xSeq_zero`, `tendsto_lossDeriv_mul_row_diff`: vanishing of
  the reweighted linear residual step and coordinatewise weighted residual steps.
- `tendsto_residualLoss_xSeq`, `residualLoss_eq_sigma_of_tendsto_subseq`,
  `residualLoss_eq_sigma_of_mapClusterPt`: boundary constraint-loss convergence to `σ`.
- `isBounded_lamTildeSeq`, `isBounded_lamTildeSeq_of_isSigmaNonDegenerate`,
  `isBounded_girLamTildeSeq`, `isBounded_girLamTildeSeq_of_isSigmaNonDegenerate`: boundedness of
  subproblem multipliers under `HoldsMFCQ` and `IsSigmaNonDegenerate`.
- `isStationaryPoint_of_tendsto_subseq`,
  `isStationaryPoint_of_tendsto_subseq_of_isSigmaNonDegenerate`,
  `isStationaryPoint_of_mapClusterPt`,
  `isStationaryPoint_of_mapClusterPt_of_isSigmaNonDegenerate`,
  `exists_stationary_clusterPt`, `exists_stationary_clusterPt_of_isSigmaNonDegenerate`:
  KKT stationarity of accumulation points and existence of a stationary accumulation point.
- `theorem2_subsequential_convergence`,
  `theorem2_subsequential_convergence_of_isSigmaNonDegenerate`: unified five-part Theorem 2
  convergence summaries for the canonical multiplier sequence `girLamTildeSeq`.

## Source correspondence

- Theorem 2 (`\label{theorem}`, `main.tex:1015-1024`):
  `theorem2_subsequential_convergence`,
  `theorem2_subsequential_convergence_of_isSigmaNonDegenerate`.
- Theorem 2(i) (`\label{theorem}`, `main.tex:1015-1037`):
  `exists_pos_eventually_le_lamTildeSeq`, `liminf_lamTildeSeq_pos`, `liminf_girLamTildeSeq_pos`.
- Theorem 2(ii)–(iii) (`\label{theorem}`, `main.tex:1015-1024,1050-1114,1182`):
  `tendsto_norm_girMatrix_xTilde_sub_xSeq_zero`, `tendsto_lossDeriv_mul_row_diff`,
  `tendsto_residualLoss_xSeq`, `residualLoss_eq_sigma_of_tendsto_subseq`,
  `residualLoss_eq_sigma_of_mapClusterPt`.
- Theorem 2(iv)–(v) and Fact 2 corollaries (`\label{theorem}`,
  `main.tex:1015-1024,1215-1230,1273,1275-1336`):
  `isBounded_lamTildeSeq`, `isBounded_lamTildeSeq_of_isSigmaNonDegenerate`,
  `isBounded_girLamTildeSeq`, `isBounded_girLamTildeSeq_of_isSigmaNonDegenerate`,
  `isStationaryPoint_of_tendsto_subseq`,
  `isStationaryPoint_of_tendsto_subseq_of_isSigmaNonDegenerate`,
  `isStationaryPoint_of_mapClusterPt`,
  `isStationaryPoint_of_mapClusterPt_of_isSigmaNonDegenerate`,
  `exists_stationary_clusterPt`, `exists_stationary_clusterPt_of_isSigmaNonDegenerate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix Pointwise

noncomputable section

private lemma tendsto_sum_finset {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {g : ι → M} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_sum_finset {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuous_iff_continuousAt.mpr fun x ↦
    tendsto_sum_finset s fun i hi ↦ (hf i hi).tendsto x

private lemma exists_strictMono_of_forall_freq {P : ℕ → ℕ → Prop} (h : ∀ t N, ∃ k ≥ N, P t k) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ t, P t (κ t) := by
  let s : ℕ → ℕ := fun t ↦ Nat.recOn t (h 0 0).choose fun r p ↦ (h (r + 1) (p + 1)).choose
  refine ⟨s, strictMono_nat_of_lt_succ fun t ↦ (h (t + 1) (s t + 1)).choose_spec.1, ?_⟩
  rintro (_ | r); exacts [(h 0 0).choose_spec.2, (h (r + 1) (s r + 1)).choose_spec.2]

private lemma isBounded_range_of_norm_le {E : Type*} [SeminormedAddCommGroup E] (u : ℕ → E)
    (C : ℝ) (hC : ∀ k, ‖u k‖ ≤ C) : Bornology.IsBounded (Set.range u) :=
  (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨C, fun _ ⟨k, hk⟩ ↦ hk ▸ by rw [Metric.mem_closedBall, dist_zero_right]; exact hC k⟩

private lemma exists_norm_bound_of_isBounded {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    (hb : Bornology.IsBounded (Set.range u)) : ∃ C ≥ 0, ∀ k, ‖u k‖ ≤ C := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  have hle : ∀ k, ‖u k‖ ≤ R := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨k, rfl⟩
  exact ⟨R, (norm_nonneg (u 0)).trans (hle 0), hle⟩

private lemma isBounded_range_of_tendsto {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E} {a : E}
    (h : Tendsto u atTop (𝓝 a)) : Bornology.IsBounded (Set.range u) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  let B := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun k ↦ ‖u k‖
  refine isBounded_range_of_norm_le u (max (‖a‖ + 1) B) fun k ↦ ?_
  by_cases hk : N ≤ k
  · have hd : ‖u k - a‖ ≤ 1 := by simpa [dist_eq_norm] using (hN k hk).le
    have htri : ‖u k‖ ≤ ‖u k - a‖ + ‖a‖ := by simpa using norm_add_le (u k - a) a
    exact (by linarith : ‖u k‖ ≤ ‖a‖ + 1).trans (le_max_left _ _)
  · exact (Finset.le_sup' (f := fun j ↦ ‖u j‖) (Finset.mem_range.mpr (by omega))).trans
      (le_max_right _ _)

private lemma squeeze_norm_zero {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hle : ∀ k, ‖u k‖ ≤ g k) : Tendsto u atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ ↦ norm_nonneg _) hle)

private lemma conv_comb_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (u v : E) :
    c • u + (1 - c) • v - u = (1 - c) • (v - u) := by
  rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel

private lemma conv_comb_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (u v : E) :
    c • u + (1 - c) • v - v = c • (u - v) := by
  rw [sub_smul, one_smul, smul_sub]; abel

private lemma sub_mem_of_mem_add_singleton {E : Type*} [AddCommGroup E] {S : Set E} {a b : E}
    (h : a ∈ S + {b}) : a - b ∈ S := by
  obtain ⟨g, hg, _, rfl, heq⟩ := Set.mem_add.mp h; rwa [← eq_sub_of_add_eq heq]

section GirRunConvergence

variable {m n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {τSeq μSeq εSeq : ℕ → ℝ}
  {xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)}
  {uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)}

/-! ### Subsequential convergence and KKT stationarity of accumulation points -/

private lemma mem_weightedGroupSubdiff_of_tendsto (𝒢 : Fin q → Finset (Fin n))
    {ωSeq : ℕ → EuclideanSpace ℝ (Fin q)} {ω : EuclideanSpace ℝ (Fin q)}
    {xSeq' gSeq : ℕ → EuclideanSpace ℝ (Fin n)} {x g : EuclideanSpace ℝ (Fin n)}
    (hmem : ∀ t, gSeq t ∈ weightedGroupSubdiff (ωSeq t) 𝒢 (xSeq' t))
    (hω : Tendsto ωSeq atTop (𝓝 ω)) (hx : Tendsto xSeq' atTop (𝓝 x))
    (hg : Tendsto gSeq atTop (𝓝 g)) : g ∈ weightedGroupSubdiff ω 𝒢 x := by
  rw [mem_weightedGroupSubdiff_iff_forall_le]; intro u
  exact le_of_tendsto_of_tendsto
    ((tendsto_sum_finset Finset.univ fun i _ ↦
      (((PiLp.continuous_apply 2 _ i).tendsto ω).comp hω).mul
        (((continuous_groupBlock 𝒢 i).norm.tendsto x).comp hx)).add
      (((tendsto_const_nhds (x := u)).sub hx).inner hg))
    (tendsto_sum_finset Finset.univ fun i _ ↦
      (((PiLp.continuous_apply 2 _ i).tendsto ω).comp hω).mul
        (tendsto_const_nhds (x := ‖groupBlock 𝒢 i u‖)))
    (Eventually.of_forall fun t ↦ (mem_weightedGroupSubdiff_iff_forall_le _ _ _ _).mp (hmem t) u)

/-- Eventual uniform positive lower bound on any subproblem multiplier sequence `lamTildeSeq`. -/
theorem exists_pos_eventually_le_lamTildeSeq {ξSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamTildeSeq : ℕ → ℝ} (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hξ : ∀ k, bregmanDivergence f (ξSeq k) 0 ≤ εSeq k) (hlam_nn : ∀ k, 0 ≤ lamTildeSeq k)
    (hopt : ∀ k, ξSeq k ∈ weightedGroupSubdiff (girOmega ψ 𝒢 (xSeq k)) 𝒢 (xTildeSeq (k + 1)) +
      {lamTildeSeq k • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))}) :
    ∃ c > 0, ∀ᶠ k in atTop, c ≤ lamTildeSeq k := by
  by_contra! hnot
  obtain ⟨step, hstep, hlt⟩ := exists_strictMono_of_forall_freq
    (P := fun t k ↦ lamTildeSeq k < 1 / ((t : ℝ) + 1)) fun t ↦ Filter.frequently_atTop.mp
      (by simpa [Filter.not_eventually] using hnot (1 / ((t : ℝ) + 1)) (by positivity))
  have hlam0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun t ↦ hlam_nn (step t))
    fun t ↦ (hlt t).le
  obtain ⟨xStar, _, φ₁, hφ₁, hxStar⟩ :=
    tendsto_subseq_of_bounded (isBounded_xSeq h h𝒢 hrun) fun t ↦ ⟨step t, rfl⟩
  obtain ⟨xBar, _, φ₂, hφ₂, hxBar⟩ :=
    tendsto_subseq_of_bounded (isBounded_xTildeSeq h h𝒢 hrun) fun t ↦ ⟨step (φ₁ t) + 1, rfl⟩
  let κ := fun t ↦ step (φ₁ (φ₂ t)); have hκ : StrictMono κ := hstep.comp (hφ₁.comp hφ₂)
  have hxSeq : Tendsto (fun t ↦ xSeq (κ t)) atTop (𝓝 xStar) := hxStar.comp hφ₂.tendsto_atTop
  have hz_eq : groupNormVec 𝒢 xBar = groupNormVec 𝒢 xStar := sub_eq_zero.mp (tendsto_nhds_unique
    ((((continuous_groupNormVec 𝒢).tendsto xBar).comp hxBar).sub
      (((continuous_groupNormVec 𝒢).tendsto xStar).comp hxSeq))
    (tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_norm_groupNormVec_xTilde_sub_xSeq h h𝒢 hrun).comp hκ.tendsto_atTop)))
  let gSeq := fun t ↦
    ξSeq (κ t) - lamTildeSeq (κ t) • matVecLp (girMatrix φ A b (xSeq (κ t)))ᵀ (uTildeSeq (κ t + 1))
  have hg_lim : Tendsto gSeq atTop (𝓝 0) := by
    let C := Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖matVecLp A‖ * Real.sqrt σ
    have hlam_C : Tendsto (fun t ↦ lamTildeSeq (κ t) * C) atTop (𝓝 0) := by
      simpa [zero_mul] using Tendsto.mul_const C (hlam0.comp (hφ₁.comp hφ₂).tendsto_atTop)
    have hsm := squeeze_norm_zero hlam_C
      (u := fun t ↦ lamTildeSeq (κ t) •
        matVecLp (girMatrix φ A b (xSeq (κ t)))ᵀ (uTildeSeq (κ t + 1))) fun t ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hlam_nn (κ t))]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (opNorm_matVecLp_girMatrix_transpose_le h.2.1 A b _)
            (norm_uTildeSeq_succ_le h hrun _) (norm_nonneg _) (by positivity))) (hlam_nn (κ t))
    simpa [gSeq, sub_zero] using ((tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_norm_zero_of_bregmanDivergence_le_εSeq hf hrun hξ)).comp hκ.tendsto_atTop).sub hsm
  have hωPos : ∀ i : Fin q, 0 < penaltyPsiRightDerivVec ψ (groupNormVec 𝒢 xStar) i := fun i ↦ by
    rw [penaltyPsiRightDerivVec_apply]; exact h.1.derivWithin_pos (groupNormVec_nonneg _ _ _)
  have hblock := (mem_weightedGroupSubdiff_iff h𝒢 (fun i ↦ (hωPos i).le) xBar 0).mp
    (mem_weightedGroupSubdiff_of_tendsto 𝒢 (fun t ↦ sub_mem_of_mem_add_singleton (hopt (κ t)))
      (tendsto_girOmega h.1 𝒢 hxSeq) hxBar hg_lim)
  have hxBar0 : xBar = 0 := by
    rw [eq_zero_iff_forall_groupBlock_eq_zero h𝒢]; intro i; by_contra hbi
    have hn := congrArg norm ((hblock i).1 hbi); have hpos := norm_pos_iff.mpr hbi
    rw [groupBlock_zero, norm_zero, norm_smul,
      Real.norm_of_nonneg (div_nonneg (hωPos i).le hpos.le), div_mul_cancel₀ _ hpos.ne'] at hn
    linarith [hωPos i]
  have hxStar0 : xStar = 0 := by
    rw [← groupNormVec_eq_zero_iff h𝒢, ← hz_eq, hxBar0, groupNormVec_zero]
  exact zero_notMem_feasibleSet h (hxStar0 ▸ (isClosed_feasibleSet h.2.1 A b σ).mem_of_tendsto
    hxSeq (Eventually.of_forall fun t ↦ hrun.xSeq_mem_feasibleSet h (κ t)))

/-- Positive lower limit `0 < liminf_{k → ∞} lamTildeSeq k` in `EReal`. -/
theorem liminf_lamTildeSeq_pos {ξSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamTildeSeq : ℕ → ℝ} (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hξ : ∀ k, bregmanDivergence f (ξSeq k) 0 ≤ εSeq k) (hlam_nn : ∀ k, 0 ≤ lamTildeSeq k)
    (hopt : ∀ k, ξSeq k ∈ weightedGroupSubdiff (girOmega ψ 𝒢 (xSeq k)) 𝒢 (xTildeSeq (k + 1)) +
      {lamTildeSeq k • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))}) :
    (0 : EReal) < Filter.liminf (fun k ↦ (lamTildeSeq k : EReal)) atTop := by
  obtain ⟨c, hc, hev⟩ := exists_pos_eventually_le_lamTildeSeq h h𝒢 hf hrun hξ hlam_nn hopt
  rw [Filter.liminf_eq]
  exact (EReal.coe_pos.mpr hc).trans_le (le_sSup (hev.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk))

/-- Positive lower limit `0 < liminf_{k → ∞} girLamTildeSeq ... k` for the canonical multipliers. -/
theorem liminf_girLamTildeSeq_pos (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    (0 : EReal) < Filter.liminf
      (fun k ↦ (girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq k : EReal)) atTop := by
  have hs := girXiSeq_girLamTildeSeq_spec h h𝒢 hf hrun
  exact liminf_lamTildeSeq_pos h h𝒢 hf hrun hs.1 hs.2.2.1 hs.2.2.2.1

/-- Asymptotic vanishing `‖A_k (x̃^{k+1} - x^k)‖ → 0` of the reweighted linear residual step. -/
theorem tendsto_norm_girMatrix_xTilde_sub_xSeq_zero (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Tendsto (fun k ↦ ‖matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1) - xSeq k)‖)
      atTop (𝓝 0) := by
  let Ak := fun k ↦ matVecLp (girMatrix φ A b (xSeq k))
  let bk := fun k ↦ girRhs φ A b (xSeq k); let σk := fun k ↦ girSigma φ A b σ (xSeq k)
  let vk := fun k ↦ girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1)
  obtain ⟨ξSeq, lam, hξ, hξ0, hlam_nn, hopt, hcomp, _⟩ :=
    exists_girSubproblemMultipliers h h𝒢 hf hrun
  obtain ⟨c, hc_pos, hc_ev⟩ := exists_pos_eventually_le_lamTildeSeq h h𝒢 hf hrun hξ hlam_nn hopt
  let tSeq := fun k ↦ 1 - εSeq k / Real.sqrt (σk k)
  let xHat := fun k ↦ tSeq k • xSeq k + (1 - tSeq k) • pinvVec A b
  have ht : ∀ k, 0 ≤ tSeq k ∧ 0 ≤ 1 - tSeq k ∧ 1 - tSeq k ≤ Real.sqrt (εSeq k) := fun k ↦ by
    have hk := (isGirRun_iff.mp hrun).2.2.2.2.2 k
    have hsp := Real.sqrt_pos.mpr (hrun.girSigma_pos k)
    have := (div_le_one hsp).mpr (hk.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := div_nonneg hk.1.le hsp.le
    exact ⟨by dsimp [tSeq]; linarith, by dsimp [tSeq]; linarith,
      by dsimp [tSeq]; ring_nf; exact div_sqrt_girSigma_le_sqrt_εSeq hrun k⟩
  obtain ⟨Cx, _, hCx⟩ := exists_norm_bound_of_isBounded (isBounded_xSeq h h𝒢 hrun)
  obtain ⟨Cxt, _, hCxt⟩ := exists_norm_bound_of_isBounded (isBounded_xTildeSeq h h𝒢 hrun)
  have hxHat_bound : Tendsto (fun k ↦ Real.sqrt (εSeq k) * (‖pinvVec A b‖ + Cx)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, zero_mul] using Tendsto.mul_const (‖pinvVec A b‖ + Cx)
      ((Real.continuous_sqrt.tendsto 0).comp hrun.tendsto_εSeq_zero)
  have hxHat_sub0 : Tendsto (fun k ↦ ‖xHat k - xSeq k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hxHat_bound
      (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [conv_comb_sub_left (tSeq k) (xSeq k) (pinvVec A b), norm_smul,
        Real.norm_of_nonneg (ht k).2.1]
      exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hCx k]))
        (ht k).2.1).trans (mul_le_mul_of_nonneg_right (ht k).2.2 (by positivity))
  have hxHat_feas : ∀ k, ‖Ak k (xHat k) - bk k - vk k‖ ^ 2 ≤ σk k := fun k ↦ by
    have hlin : Ak k (xHat k) - bk k = tSeq k • (Ak k (xSeq k) - bk k) := by
      change Ak k (tSeq k • xSeq k + (1 - tSeq k) • pinvVec A b) - bk k = _
      rw [map_add, map_smul, map_smul, matVecLp_girMatrix_pinvVec_eq_girRhs φ h.2.2.1 b (xSeq k)]
      exact conv_comb_sub_right (tSeq k) _ _
    have hball : ‖Ak k (xSeq k) - bk k‖ ≤ Real.sqrt (σk k) := Real.le_sqrt_of_sq_le
      (mem_girSubFeasibleSet_iff.mp (self_mem_girSubFeasibleSet (hrun.xSeq_mem_feasibleSet h k)))
    have h1 : ‖Ak k (xHat k) - bk k‖ ≤ Real.sqrt (σk k) - εSeq k := by
      rw [hlin, norm_smul, Real.norm_of_nonneg (ht k).1]
      refine (mul_le_mul_of_nonneg_left hball (ht k).1).trans_eq ?_
      dsimp [tSeq, σk]
      have hsp : Real.sqrt (girSigma φ A b σ (xSeq k)) ≠ 0 :=
        (Real.sqrt_pos.mpr (hrun.girSigma_pos k)).ne'
      field_simp [hsp]
    have htri : ‖Ak k (xHat k) - bk k - vk k‖ ≤ Real.sqrt (σk k) :=
      (norm_sub_le _ _).trans (by linarith [norm_girVTildeSeq_succ_le hrun k])
    dsimp only [σk] at htri ⊢
    rw [← Real.sq_sqrt (hrun.girSigma_pos k).le]
    nlinarith [norm_nonneg (Ak k (xHat k) - bk k - vk k)]
  let g := groupNormVec 𝒢
  let rhs := fun k ↦ (groupPenaltyObj ψ 𝒢 (xSeq k) - groupPenaltyObj ψ 𝒢 (xSeq (k + 1))) +
    ⟪girOmega ψ 𝒢 (xSeq k), g (xSeq (k + 1)) - g (xTildeSeq (k + 1))⟫_ℝ +
    ⟪ξSeq k, xTildeSeq (k + 1) - xHat k⟫_ℝ + ⟪girOmega ψ 𝒢 (xSeq k), g (xHat k) - g (xSeq k)⟫_ℝ
  have hkey : ∀ k, (1 / 2 : ℝ) * lam k * ‖Ak k (xTildeSeq (k + 1) - xHat k)‖ ^ 2 ≤ rhs k :=
    fun k ↦ by
      have hω := girOmega_nonneg h.1 𝒢 (xSeq k)
      have hsc := girSubproblemStrongConvex_le hω 𝒢 (girMatrix φ A b (xSeq k)) (bk k)
        (uTildeSeq (k + 1)) (xTildeSeq (k + 1)) (ξSeq k) (lam k) (hopt k) (xHat k)
      dsimp only at hsc; rw [← girVTildeSeq_succ, weightedGroupL1_eq_inner_of_nonneg hω,
        weightedGroupL1_eq_inner_of_nonneg hω, ← map_sub (Ak k)] at hsc
      have hc1 : (1 / 2 : ℝ) * lam k * (‖Ak k (xTildeSeq (k + 1)) - bk k - vk k‖ ^ 2 - σk k) = 0 :=
        by dsimp [Ak, bk, vk, σk]; rw [girVTildeSeq_succ, sub_sub_self]
           linear_combination (1 / 2 : ℝ) * hcomp k
      have hc2 : (1 / 2 : ℝ) * lam k * (‖Ak k (xHat k) - bk k - vk k‖ ^ 2 - σk k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hlam_nn k))
          (sub_nonpos.mpr (hxHat_feas k))
      have hfang : ⟪girOmega ψ 𝒢 (xSeq k), g (xTildeSeq (k + 1)) - g (xHat k)⟫_ℝ ≤
          ⟪ξSeq k, xTildeSeq (k + 1) - xHat k⟫_ℝ -
            (1 / 2 : ℝ) * lam k * ‖Ak k (xTildeSeq (k + 1) - xHat k)‖ ^ 2 := by
        rw [inner_sub_right, inner_sub_right]; dsimp [Ak, bk, vk, σk, g] at hc1 hc2 ⊢; linarith
      have hmaj := groupPenaltyObj_le_add_weightedGroupL1_sub h.1 𝒢 (xSeq k) (xSeq (k + 1))
      rw [weightedGroupL1_eq_inner_of_nonneg hω, weightedGroupL1_eq_inner_of_nonneg hω,
        ← inner_sub_right] at hmaj
      have htel : ⟪girOmega ψ 𝒢 (xSeq k), g (xSeq (k + 1)) - g (xSeq k)⟫_ℝ =
          ⟪girOmega ψ 𝒢 (xSeq k), g (xSeq (k + 1)) - g (xTildeSeq (k + 1))⟫_ℝ +
          ⟪girOmega ψ 𝒢 (xSeq k), g (xTildeSeq (k + 1)) - g (xHat k)⟫_ℝ +
          ⟪girOmega ψ 𝒢 (xSeq k), g (xHat k) - g (xSeq k)⟫_ℝ := by
        rw [← inner_add_right, ← inner_add_right]; congr 1; abel
      dsimp [rhs]; linarith
  have hrhs0 : Tendsto rhs atTop (𝓝 0) := by
    obtain ⟨L, hL⟩ := exists_tendsto_groupPenaltyObj_xSeq h hrun
    have hω_in : ∀ {uSeq vSeq : ℕ → EuclideanSpace ℝ (Fin n)},
        Tendsto (fun k ↦ ‖uSeq k - vSeq k‖) atTop (𝓝 0) →
        Tendsto (fun k ↦ ⟪girOmega ψ 𝒢 (xSeq k), g (uSeq k) - g (vSeq k)⟫_ℝ) atTop (𝓝 0) := by
      intro uSeq vSeq h0
      let Cω := Real.sqrt q * derivWithin ψ (Set.Ici 0) 0
      have hb0 : Tendsto (fun k ↦ Cω * ‖uSeq k - vSeq k‖) atTop (𝓝 0) := by
        simpa [mul_zero] using Tendsto.const_mul Cω h0
      refine squeeze_norm_zero hb0 fun k ↦ ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_girOmega_le h.1 𝒢 _)
        (norm_groupNormVec_sub_le h𝒢 _ _) (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) h.1.derivWithin_zero_pos.le))
    have ht1 : Tendsto (fun k ↦ groupPenaltyObj ψ 𝒢 (xSeq k) - groupPenaltyObj ψ 𝒢 (xSeq (k + 1)))
        atTop (𝓝 0) := by simpa [sub_self] using hL.sub (hL.comp (tendsto_add_atTop_nat 1))
    have ht3 : Tendsto (fun k ↦ ⟪ξSeq k, xTildeSeq (k + 1) - xHat k⟫_ℝ) atTop (𝓝 0) := by
      have hξ_bnd : Tendsto (fun k ↦ ‖ξSeq k‖ * (Cxt + Cx + ‖pinvVec A b‖)) atTop (𝓝 0) := by
        simpa [zero_mul] using Tendsto.mul_const (Cxt + Cx + ‖pinvVec A b‖) hξ0
      refine squeeze_norm_zero hξ_bnd fun k ↦ ?_
      rw [Real.norm_eq_abs]
      have : ‖xHat k‖ ≤ Cx + ‖pinvVec A b‖ :=
        ((norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul,
          Real.norm_of_nonneg (ht k).1, Real.norm_of_nonneg (ht k).2.1])).trans
          (by nlinarith [hCx k, norm_nonneg (pinvVec A b), (ht k).1, (ht k).2.1])
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by linarith [hCxt (k + 1)])) (norm_nonneg _))
    simpa [rhs] using ((ht1.add (hω_in (tendsto_norm_xSeq_sub_xTildeSeq_zero h h𝒢 hrun))).add
      ht3).add (hω_in hxHat_sub0)
  have hsq0 : Tendsto (fun k ↦ ‖Ak k (xTildeSeq (k + 1) - xHat k)‖ ^ 2) atTop (𝓝 0) := by
    have hrhs_c : Tendsto (fun k ↦ (2 / c) * rhs k) atTop (𝓝 0) := by
      simpa [mul_zero] using Tendsto.const_mul (2 / c) hrhs0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_c
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hc_ev] with k hk
    have := (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) * c ≤ (1 / 2 : ℝ) * lam k)
      (sq_nonneg ‖Ak k (xTildeSeq (k + 1) - xHat k)‖)).trans (hkey k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
  have hhat0 : Tendsto (fun k ↦ ‖Ak k (xTildeSeq (k + 1) - xHat k)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0
  have hCA_hat : Tendsto
      (fun k ↦ (Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖matVecLp A‖) * ‖xHat k - xSeq k‖)
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      Tendsto.const_mul (Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖matVecLp A‖) hxHat_sub0
  have hdiff0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCA_hat
    (fun _ ↦ norm_nonneg _) fun k ↦ (ContinuousLinearMap.le_opNorm (Ak k) (xHat k - xSeq k)).trans
      (mul_le_mul_of_nonneg_right (opNorm_matVecLp_girMatrix_le h.2.1 A b _) (norm_nonneg _))
  have hsum0 : Tendsto
      (fun k ↦ ‖Ak k (xTildeSeq (k + 1) - xHat k)‖ + ‖Ak k (xHat k - xSeq k)‖) atTop (𝓝 0) := by
    simpa only [add_zero] using hhat0.add hdiff0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [show Ak k (xTildeSeq (k + 1) - xSeq k) =
    Ak k (xTildeSeq (k + 1) - xHat k) + Ak k (xHat k - xSeq k) by rw [← map_add]; congr 1; abel]
  exact norm_add_le _ _

/-- Coordinatewise weighted residual-step vanishing
`lim_{k → ∞} φ_+'((⟪a_i, x^k⟫ - b_i)^2) * ⟪a_i, x̃^{k+1} - x^k⟫ = 0` for every row `i`. -/
theorem tendsto_lossDeriv_mul_row_diff (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) (i : Fin m) :
    Tendsto (fun k ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xSeq k⟫_ℝ - b i) ^ 2) *
        ⟪rowVec A i, xTildeSeq (k + 1) - xSeq k⟫_ℝ) atTop (𝓝 0) := by
  have hbound : Tendsto (fun k ↦ Real.sqrt (derivWithin φ (Set.Ici 0) 0) *
      ‖matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1) - xSeq k)‖) atTop (𝓝 0) := by
    simpa [mul_zero] using Tendsto.const_mul (Real.sqrt (derivWithin φ (Set.Ici 0) 0))
      (tendsto_norm_girMatrix_xTilde_sub_xSeq_zero h h𝒢 hf hrun)
  refine squeeze_norm_zero hbound fun k ↦ ?_
  have hd := h.2.1.derivWithin_nonneg (sq_nonneg (⟪rowVec A i, xSeq k⟫_ℝ - b i))
  have hub := girUpsilon_apply_le h.2.1 A b (xSeq k) i
  rw [show derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xSeq k⟫_ℝ - b i) ^ 2) *
      ⟪rowVec A i, xTildeSeq (k + 1) - xSeq k⟫_ℝ = girUpsilon φ A b (xSeq k) i *
        (matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1) - xSeq k) i) by
    rw [matVecLp_apply, rowVec_girMatrix, real_inner_smul_left, ← mul_assoc,
      girUpsilon_apply, girRes_apply, Real.mul_self_sqrt hd],
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hub.1]
  have hc : |matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1) - xSeq k) i| ≤
      ‖matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1) - xSeq k)‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1) - xSeq k)) i
  exact mul_le_mul hub.2 hc (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Convergence of the constraint loss `residualLoss φ A b (xSeq k) → σ`. -/
theorem tendsto_residualLoss_xSeq (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Tendsto (fun k ↦ residualLoss φ A b (xSeq k)) atTop (𝓝 σ) := by
  obtain ⟨ξSeq, lam, hξ, _, hlam_nn, hopt, hcomp, _⟩ :=
    exists_girSubproblemMultipliers h h𝒢 hf hrun
  obtain ⟨c, hc_pos, hc_ev⟩ := exists_pos_eventually_le_lamTildeSeq h h𝒢 hf hrun hξ hlam_nn hopt
  let wSeq := fun k ↦
    matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) - girRhs φ A b (xSeq k)
  obtain ⟨CAw, _, hCAw⟩ :=
    exists_norm_bound_of_isBounded (isBounded_matVecLp_girMatrix_xTildeSeq h h𝒢 hrun)
  obtain ⟨Cb, _, hCb⟩ := exists_norm_bound_of_isBounded (isBounded_girRhs h.2.1 A b xSeq)
  have hε_bnd : Tendsto (fun k ↦ εSeq k * (CAw + Cb + Real.sqrt σ)) atTop (𝓝 0) := by
    simpa [zero_mul] using Tendsto.mul_const (CAw + Cb + Real.sqrt σ) hrun.tendsto_εSeq_zero
  have hwu0 : Tendsto (fun k ↦ ‖wSeq k‖ ^ 2 - ‖uTildeSeq (k + 1)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_norm_zero hε_bnd fun k ↦ by
      rw [show ‖wSeq k‖ ^ 2 - ‖uTildeSeq (k + 1)‖ ^ 2 =
        (‖wSeq k‖ - ‖uTildeSeq (k + 1)‖) * (‖wSeq k‖ + ‖uTildeSeq (k + 1)‖) by ring,
        Real.norm_eq_abs, abs_mul]
      have h1 : |‖wSeq k‖ - ‖uTildeSeq (k + 1)‖| ≤ εSeq k := by
        refine (abs_norm_sub_norm_le (wSeq k) (uTildeSeq (k + 1))).trans ?_
        simpa only [girVTildeSeq_succ, wSeq] using norm_girVTildeSeq_succ_le hrun k
      have hw : ‖wSeq k‖ ≤ CAw + Cb := (norm_sub_le _ _).trans (by linarith [hCAw k, hCb k])
      have h2 : |‖wSeq k‖ + ‖uTildeSeq (k + 1)‖| ≤ CAw + Cb + Real.sqrt σ := by
        rw [abs_of_nonneg (by positivity)]; linarith [norm_uTildeSeq_succ_le h hrun k]
      exact mul_le_mul h1 h2 (abs_nonneg _) ((isGirRun_iff.mp hrun).2.2.2.2.2 k).1.le
  obtain ⟨Cx, _, hCx⟩ := exists_norm_bound_of_isBounded (isBounded_xSeq h h𝒢 hrun)
  obtain ⟨Cxt, _, hCxt⟩ := exists_norm_bound_of_isBounded (isBounded_xTildeSeq h h𝒢 hrun)
  have hquad0 : Tendsto (fun k ↦
      ‖matVecLp (girMatrix φ A b (xSeq k)) (xSeq k) - girRhs φ A b (xSeq k)‖ ^ 2 - ‖wSeq k‖ ^ 2)
      atTop (𝓝 0) := by
    let df := fun i k ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xSeq k⟫_ℝ - b i) ^ 2) *
      ⟪rowVec A i, xTildeSeq (k + 1) - xSeq k⟫_ℝ
    rw [show (fun k ↦ ‖matVecLp (girMatrix φ A b (xSeq k)) (xSeq k) - girRhs φ A b (xSeq k)‖ ^ 2 -
        ‖wSeq k‖ ^ 2) = fun k ↦ ∑ i : Fin m, -df i k *
          ((⟪rowVec A i, xTildeSeq (k + 1)⟫_ℝ - b i) + (⟪rowVec A i, xSeq k⟫_ℝ - b i)) by
      ext k; dsimp [wSeq, df]
      rw [norm_matVecLp_girMatrix_sub_girRhs_sq h.2.1 A b (xSeq k) (xSeq k),
        norm_matVecLp_girMatrix_sub_girRhs_sq h.2.1 A b (xSeq k) (xTildeSeq (k + 1)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sub_right]; ring]
    simpa only [Finset.sum_const_zero] using
      tendsto_sum_finset (Finset.univ : Finset (Fin m)) (g := fun _ : Fin m ↦ (0 : ℝ)) fun i _ ↦ by
        let Ci := ‖rowVec A i‖ * (Cxt + Cx) + 2 * |b i|
        have hdf_bnd : Tendsto (fun k ↦ ‖df i k‖ * Ci) atTop (𝓝 0) := by
          simpa only [norm_zero, zero_mul] using
            Tendsto.mul_const Ci (tendsto_lossDeriv_mul_row_diff h h𝒢 hf hrun i).norm
        refine squeeze_norm_zero hdf_bnd fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_neg, ← Real.norm_eq_abs]
        let ai := rowVec A i
        have := (abs_real_inner_le_norm ai (xTildeSeq (k + 1))).trans
          (mul_le_mul_of_nonneg_left (hCxt (k + 1)) (norm_nonneg _))
        have := (abs_real_inner_le_norm ai (xSeq k)).trans
          (mul_le_mul_of_nonneg_left (hCx k) (norm_nonneg _))
        have htri : |(⟪ai, xTildeSeq (k + 1)⟫_ℝ - b i) + (⟪ai, xSeq k⟫_ℝ - b i)| ≤ Ci := by
          have := abs_add_le (⟪ai, xTildeSeq (k + 1)⟫_ℝ - b i) (⟪ai, xSeq k⟫_ℝ - b i)
          have := abs_sub (⟪ai, xTildeSeq (k + 1)⟫_ℝ) (b i)
          have := abs_sub (⟪ai, xSeq k⟫_ℝ) (b i); dsimp [Ci, ai]; linarith
        exact mul_le_mul_of_nonneg_left htri (norm_nonneg (df i k))
  have hqwu0 : Tendsto (fun k ↦
      (‖matVecLp (girMatrix φ A b (xSeq k)) (xSeq k) - girRhs φ A b (xSeq k)‖ ^ 2 -
        ‖wSeq k‖ ^ 2) + (‖wSeq k‖ ^ 2 - ‖uTildeSeq (k + 1)‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hquad0.add hwu0
  have hsub0 : Tendsto (fun k ↦ residualLoss φ A b (xSeq k) - σ) atTop (𝓝 0) := by
    refine hqwu0.congr' ?_
    filter_upwards [hc_ev] with k hk
    rw [sub_eq_zero.mp ((mul_eq_zero.mp (hcomp k)).resolve_left (by linarith)), girSigma_def]
    ring
  have haddσ : Tendsto (fun k ↦ σ + (residualLoss φ A b (xSeq k) - σ)) atTop (𝓝 σ) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := σ)).add hsub0
  exact haddσ.congr fun _ ↦ by ring

/-- Boundary activity `residualLoss φ A b xStar = σ` for the limit `xStar` of `xSeq ∘ κ`. -/
theorem residualLoss_eq_sigma_of_tendsto_subseq {κ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hκ : StrictMono κ) (hx : Tendsto (xSeq ∘ κ) atTop (𝓝 xStar)) :
    residualLoss φ A b xStar = σ :=
  tendsto_nhds_unique (((continuous_residualLoss h.2.1 A b).tendsto xStar).comp hx)
    ((tendsto_residualLoss_xSeq h h𝒢 hf hrun).comp hκ.tendsto_atTop)

/-- Boundary activity `residualLoss φ A b xStar = σ` for every accumulation point `xStar`. -/
theorem residualLoss_eq_sigma_of_mapClusterPt {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hx : MapClusterPt xStar atTop xSeq) : residualLoss φ A b xStar = σ := by
  obtain ⟨κ, hκ, hlim⟩ := hx.tendsto_subseq
  exact residualLoss_eq_sigma_of_tendsto_subseq h h𝒢 hf hrun hκ hlim

private lemma continuous_constraintGradHalf (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (constraintGradHalf φ A b) := by
  rw [show constraintGradHalf φ A b = fun x ↦ ∑ i : Fin m,
      (derivWithin φ (Set.Ici 0) ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2) *
        (⟪rowVec A i, x⟫_ℝ - b i)) • rowVec A i from funext (constraintGradHalf_def φ A b)]
  exact continuous_sum_finset Finset.univ fun i _ ↦
    ((hφ.continuousOn_derivWithin.comp_continuous
      (((continuous_const.inner continuous_id).sub continuous_const).pow 2) fun _ ↦ sq_nonneg _).mul
      ((continuous_const.inner continuous_id).sub continuous_const)).smul continuous_const

private lemma tendsto_girMatrix_transpose_uTilde_sub_constraintGradHalf_zero
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Tendsto (fun k ↦ matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1)) -
        constraintGradHalf φ A b (xSeq k)) atTop (𝓝 0) := by
  let d := fun i k ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xSeq k⟫_ℝ - b i) ^ 2)
  rw [show (fun k ↦ matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1)) -
      constraintGradHalf φ A b (xSeq k)) = fun k ↦
      (∑ i : Fin m, (d i k * ⟪rowVec A i, xTildeSeq (k + 1) - xSeq k⟫_ℝ) • rowVec A i) -
      matVecLp (girMatrix φ A b (xSeq k))ᵀ
        (girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1)) by
    funext k
    have htr : matVecLp (girMatrix φ A b (xSeq k))ᵀ
        (matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) - girRhs φ A b (xSeq k)) =
        ∑ i : Fin m, (d i k * (⟪rowVec A i, xTildeSeq (k + 1)⟫_ℝ - b i)) • rowVec A i := by
      rw [matVecLp_transpose_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [matVecLp_girMatrix_sub_girRhs_apply, rowVec_girMatrix, smul_smul]; congr 1
      rw [girUpsilon_apply, girRes_apply]
      linear_combination (⟪rowVec A i, xTildeSeq (k + 1)⟫_ℝ - b i) *
        Real.mul_self_sqrt (h.2.1.derivWithin_nonneg (sq_nonneg (⟪rowVec A i, xSeq k⟫_ℝ - b i)))
    rw [show uTildeSeq (k + 1) = (matVecLp (girMatrix φ A b (xSeq k)) (xTildeSeq (k + 1)) -
        girRhs φ A b (xSeq k)) - girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1) by
      rw [girVTildeSeq_succ, sub_sub_self], map_sub, htr, constraintGradHalf_def, sub_right_comm]
    apply sub_left_inj.mpr
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, inner_sub_right]; dsimp [d]; congr 1; ring]
  have h1 : Tendsto (fun k ↦ ∑ i : Fin m,
      (d i k * ⟪rowVec A i, xTildeSeq (k + 1) - xSeq k⟫_ℝ) • rowVec A i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_sum_finset (Finset.univ : Finset (Fin m))
        (g := fun _ : Fin m ↦ (0 : EuclideanSpace ℝ (Fin n))) fun i _ ↦ by
          simpa [zero_smul] using
            (tendsto_lossDeriv_mul_row_diff h h𝒢 hf hrun i).smul_const (rowVec A i)
  have h2_bnd : Tendsto
      (fun k ↦ (Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖matVecLp A‖) * εSeq k) atTop (𝓝 0) := by
    simpa [mul_zero] using Tendsto.const_mul
      (Real.sqrt (derivWithin φ (Set.Ici 0) 0) * ‖matVecLp A‖) hrun.tendsto_εSeq_zero
  have h2 := squeeze_norm_zero h2_bnd
    (u := fun k ↦ matVecLp (girMatrix φ A b (xSeq k))ᵀ
      (girVTildeSeq φ A b xSeq xTildeSeq uTildeSeq (k + 1))) fun k ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (opNorm_matVecLp_girMatrix_transpose_le h.2.1 A b _)
          (norm_girVTildeSeq_succ_le hrun k) (norm_nonneg _) (by positivity))
  simpa [sub_zero] using h1.sub h2

/-- Boundedness of any subproblem multiplier sequence `lamTildeSeq` under `HoldsMFCQ φ A b σ`. -/
theorem isBounded_lamTildeSeq {ξSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamTildeSeq : ℕ → ℝ} (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) (hmfcq : HoldsMFCQ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hξ : ∀ k, bregmanDivergence f (ξSeq k) 0 ≤ εSeq k) (hlam_nn : ∀ k, 0 ≤ lamTildeSeq k)
    (hopt : ∀ k, ξSeq k ∈ weightedGroupSubdiff (girOmega ψ 𝒢 (xSeq k)) 𝒢 (xTildeSeq (k + 1)) +
      {lamTildeSeq k • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))}) :
    Bornology.IsBounded (Set.range lamTildeSeq) := by
  by_contra hnot
  obtain ⟨step, hstep, hgt⟩ := exists_strictMono_of_forall_freq
    (P := fun t k ↦ (t : ℝ) + 1 < lamTildeSeq k) fun t N ↦ by
      by_contra! hall; apply hnot
      refine isBounded_range_of_norm_le lamTildeSeq (max ((t : ℝ) + 1) ((Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ lamTildeSeq)) fun k ↦ ?_
      rw [Real.norm_of_nonneg (hlam_nn k)]
      by_cases hk : N ≤ k
      · exact (hall k hk).trans (le_max_left _ _)
      · exact (Finset.le_sup' (f := lamTildeSeq) (Finset.mem_range.mpr (by omega))).trans
          (le_max_right _ _)
  obtain ⟨xStar, _, φ₁, hφ₁, hxStar⟩ :=
    tendsto_subseq_of_bounded (isBounded_xSeq h h𝒢 hrun) fun t ↦ ⟨step t, rfl⟩
  let κ := fun t ↦ step (φ₁ t); have hκ : StrictMono κ := hstep.comp hφ₁
  have hinv := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ₁.tendsto_atTop)
    (fun t ↦ inv_nonneg.mpr (hlam_nn (κ t))) fun t ↦ by
      simpa only [Function.comp_def, one_div] using inv_anti₀ (by positivity) (hgt (φ₁ t)).le
  let Au := fun k ↦ matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))
  let gSeq := fun t ↦ ξSeq (κ t) - lamTildeSeq (κ t) • Au (κ t)
  let Cd := Real.sqrt q * derivWithin ψ (Set.Ici 0) 0
  have hg_bnd : ∀ t, ‖gSeq t‖ ≤ Cd := fun t ↦
    (norm_le_of_mem_weightedGroupSubdiff h𝒢 (girOmega_nonneg h.1 𝒢 _)
      (sub_mem_of_mem_add_singleton (hopt (κ t)))).trans (norm_girOmega_le h.1 𝒢 _)
  have hAu0 : Tendsto (fun t ↦ Au (κ t)) atTop (𝓝 0) := by
    rw [show (fun t ↦ Au (κ t)) = fun t ↦ (lamTildeSeq (κ t))⁻¹ • (ξSeq (κ t) - gSeq t) by
      ext t; have hne := ne_of_gt (lt_trans (by positivity) (hgt (φ₁ t)))
      rw [show ξSeq (κ t) - gSeq t = lamTildeSeq (κ t) • Au (κ t) by dsimp [gSeq]; abel,
        smul_smul, inv_mul_cancel₀ hne, one_smul]]
    obtain ⟨Cξ, _, hCξ⟩ := exists_norm_bound_of_isBounded
      (isBounded_range_of_tendsto (tendsto_norm_zero_of_bregmanDivergence_le_εSeq hf hrun hξ))
    have hinv_bnd : Tendsto (fun t ↦ (lamTildeSeq (κ t))⁻¹ * (Cξ + Cd)) atTop (𝓝 0) := by
      simpa [zero_mul] using Tendsto.mul_const (Cξ + Cd) hinv
    refine squeeze_norm_zero hinv_bnd fun t ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hlam_nn (κ t)))]
    have hξk : ‖ξSeq (κ t)‖ ≤ Cξ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hCξ (κ t)
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hg_bnd t]))
      (inv_nonneg.mpr (hlam_nn (κ t)))
  have hgrad0 : Tendsto (fun t ↦ constraintGradHalf φ A b (xSeq (κ t))) atTop (𝓝 0) := by
    have hdiff := (tendsto_girMatrix_transpose_uTilde_sub_constraintGradHalf_zero
      h h𝒢 hf hrun).comp hκ.tendsto_atTop
    have hsub : Tendsto (fun t ↦ Au (κ t) - (Au (κ t) - constraintGradHalf φ A b (xSeq (κ t))))
        atTop (𝓝 (0 - 0)) := hAu0.sub hdiff
    simpa only [sub_sub_cancel, sub_zero] using hsub
  exact holdsMFCQ_iff.mp hmfcq xStar
    (residualLoss_eq_sigma_of_tendsto_subseq h h𝒢 hf hrun hκ hxStar)
    (tendsto_nhds_unique (((continuous_constraintGradHalf h.2.1 A b).tendsto xStar).comp hxStar)
      hgrad0)

/-- Corollary of `isBounded_lamTildeSeq` under `IsSigmaNonDegenerate φ m σ`. -/
theorem isBounded_lamTildeSeq_of_isSigmaNonDegenerate {ξSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamTildeSeq : ℕ → ℝ} (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) (hσ : IsSigmaNonDegenerate φ m σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hξ : ∀ k, bregmanDivergence f (ξSeq k) 0 ≤ εSeq k) (hlam_nn : ∀ k, 0 ≤ lamTildeSeq k)
    (hopt : ∀ k, ξSeq k ∈ weightedGroupSubdiff (girOmega ψ 𝒢 (xSeq k)) 𝒢 (xTildeSeq (k + 1)) +
      {lamTildeSeq k • matVecLp (girMatrix φ A b (xSeq k))ᵀ (uTildeSeq (k + 1))}) :
    Bornology.IsBounded (Set.range lamTildeSeq) :=
  isBounded_lamTildeSeq h h𝒢 hf (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hrun hξ hlam_nn hopt

/-- Boundedness of the canonical multiplier sequence `girLamTildeSeq` under `HoldsMFCQ φ A b σ`. -/
theorem isBounded_girLamTildeSeq (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) (hmfcq : HoldsMFCQ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded
      (Set.range (girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq)) := by
  have hs := girXiSeq_girLamTildeSeq_spec h h𝒢 hf hrun
  exact isBounded_lamTildeSeq h h𝒢 hf hmfcq hrun hs.1 hs.2.2.1 hs.2.2.2.1

/-- Corollary of `isBounded_girLamTildeSeq` under `IsSigmaNonDegenerate φ m σ`. -/
theorem isBounded_girLamTildeSeq_of_isSigmaNonDegenerate (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f) (hσ : IsSigmaNonDegenerate φ m σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded
      (Set.range (girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq)) :=
  isBounded_girLamTildeSeq h h𝒢 hf (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hrun

/-- Every subsequential limit `xStar = lim_{t → ∞} xSeq (κ t + 1)` of shifted outer iterates is a
KKT stationary point `IsStationaryPoint ψ φ 𝒢 A b σ xStar`. -/
theorem isStationaryPoint_of_tendsto_subseq {κ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hmfcq : HoldsMFCQ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hκ : StrictMono κ) (hx : Tendsto (fun t ↦ xSeq (κ t + 1)) atTop (𝓝 xStar)) :
    IsStationaryPoint ψ φ 𝒢 A b σ xStar := by
  obtain ⟨ξSeq, lam, hξ, hξ0, hlam_nn, hopt, _, _⟩ :=
    exists_girSubproblemMultipliers h h𝒢 hf hrun
  have hxTilde : Tendsto (fun t ↦ xTildeSeq (κ t + 1)) atTop (𝓝 xStar) := by
    have hd0 : Tendsto (fun t ↦ xTildeSeq (κ t + 1) - xSeq (κ t + 1)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Function.comp_def, norm_sub_rev] using
          (tendsto_norm_xSeq_sub_xTildeSeq_zero h h𝒢 hrun).comp hκ.tendsto_atTop)
    simpa only [add_sub_cancel, add_zero] using hx.add hd0
  obtain ⟨xBar, _, φ₁, hφ₁, hxBar⟩ :=
    tendsto_subseq_of_bounded (isBounded_xSeq h h𝒢 hrun) fun t ↦ ⟨κ t, rfl⟩
  obtain ⟨lamStar, _, φ₂, hφ₂, hlam⟩ := tendsto_subseq_of_bounded
    (isBounded_lamTildeSeq h h𝒢 hf hmfcq hrun hξ hlam_nn hopt) fun t ↦ ⟨κ (φ₁ t), rfl⟩
  let κ' := fun t ↦ κ (φ₁ (φ₂ t)); have hκ' : StrictMono κ' := hκ.comp (hφ₁.comp hφ₂)
  have hxStar' := hx.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hxTilde' := hxTilde.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hxBar' : Tendsto (fun t ↦ xSeq (κ' t)) atTop (𝓝 xBar) := hxBar.comp hφ₂.tendsto_atTop
  have hres_star : residualLoss φ A b xStar = σ := residualLoss_eq_sigma_of_tendsto_subseq
    h h𝒢 hf hrun (fun _ _ hst ↦ Nat.add_lt_add_right (hκ' hst) 1) hxStar'
  have hres_bar : residualLoss φ A b xBar = σ :=
    residualLoss_eq_sigma_of_tendsto_subseq h h𝒢 hf hrun hκ' hxBar'
  have hlamStar_nn : 0 ≤ lamStar := ge_of_tendsto hlam (Eventually.of_forall fun t ↦ hlam_nn (κ' t))
  let dp := fun i x ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2)
  have hinner_eq : ∀ i : Fin m, 0 < dp i xBar → ⟪rowVec A i, xStar⟫_ℝ = ⟪rowVec A i, xBar⟫_ℝ :=
    fun i hd_pos ↦ by
      have hd_lim : Tendsto (fun t ↦ dp i (xSeq (κ' t))) atTop (𝓝 (dp i xBar)) :=
        (h.2.1.continuousOn_derivWithin _ (sq_nonneg _)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((((continuous_const.inner continuous_id).sub continuous_const).pow 2).tendsto
              xBar).comp hxBar') (Eventually.of_forall fun _ ↦ sq_nonneg _))
      have hp0 := tendsto_nhds_unique
        (hd_lim.mul (((continuous_const.inner continuous_id).tendsto (xStar - xBar)).comp
          (hxTilde'.sub hxBar')))
        ((tendsto_lossDeriv_mul_row_diff h h𝒢 hf hrun i).comp hκ'.tendsto_atTop)
      have hsub0 : ⟪rowVec A i, xStar - xBar⟫_ℝ = 0 := (mul_eq_zero.mp hp0).resolve_left hd_pos.ne'
      rw [inner_sub_right] at hsub0; exact sub_eq_zero.mp hsub0
  have hd0 : ∀ i : Fin m, dp i xBar = 0 → dp i xStar = 0 := fun i hdb ↦ by
    by_contra hds
    have hlt := h.2.1.lt_of_derivWithin_pos_of_derivWithin_eq_zero (sq_nonneg _) (sq_nonneg _)
      (lt_of_le_of_ne (h.2.1.derivWithin_nonneg (sq_nonneg _)) (Ne.symm hds)) hdb
    have hle : ∀ j : Fin m,
        φ ((⟪rowVec A j, xStar⟫_ℝ - b j) ^ 2) ≤ φ ((⟪rowVec A j, xBar⟫_ℝ - b j) ^ 2) := fun j ↦ by
      by_cases hj : dp j xBar = 0
      · exact ((h.2.1.derivWithin_eq_zero_iff_forall_le (sq_nonneg _)).mp hj) _ (sq_nonneg _)
      · rw [hinner_eq j (lt_of_le_of_ne (h.2.1.derivWithin_nonneg (sq_nonneg _)) (Ne.symm hj))]
    have hsum_lt : residualLoss φ A b xStar < residualLoss φ A b xBar := by
      rw [residualLoss_eq_sum, residualLoss_eq_sum]
      exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith [hres_star, hres_bar]
  have hgrad_eq : constraintGradHalf φ A b xBar = constraintGradHalf φ A b xStar := by
    rw [constraintGradHalf_def, constraintGradHalf_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : dp i xBar = 0
    · change (dp i xBar * _) • _ = (dp i xStar * _) • _; rw [hi, hd0 i hi]; simp
    · rw [hinner_eq i (lt_of_le_of_ne (h.2.1.derivWithin_nonneg (sq_nonneg _)) (Ne.symm hi))]
  have hAu_lim : Tendsto
      (fun t ↦ matVecLp (girMatrix φ A b (xSeq (κ' t)))ᵀ (uTildeSeq (κ' t + 1))) atTop
      (𝓝 (constraintGradHalf φ A b xStar)) := by
    have hg_lim := hgrad_eq ▸ ((continuous_constraintGradHalf h.2.1 A b).tendsto xBar).comp hxBar'
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      ((tendsto_girMatrix_transpose_uTilde_sub_constraintGradHalf_zero h h𝒢 hf hrun).comp
        hκ'.tendsto_atTop).add hg_lim
  let gSeq := fun t ↦
    ξSeq (κ' t) - lam (κ' t) • matVecLp (girMatrix φ A b (xSeq (κ' t)))ᵀ (uTildeSeq (κ' t + 1))
  have hg_lim : Tendsto gSeq atTop (𝓝 (-lamStar • constraintGradHalf φ A b xStar)) := by
    have hξ' := (tendsto_zero_iff_norm_tendsto_zero.mpr hξ0).comp hκ'.tendsto_atTop
    have hlam' : Tendsto (fun t ↦ lam (κ' t)) atTop (𝓝 lamStar) := hlam
    simpa only [gSeq, Function.comp_def, zero_sub, neg_smul] using hξ'.sub (hlam'.smul hAu_lim)
  have hz_eq : groupNormVec 𝒢 xStar = groupNormVec 𝒢 xBar := sub_eq_zero.mp (tendsto_nhds_unique
    ((((continuous_groupNormVec 𝒢).tendsto xStar).comp hxTilde').sub
      (((continuous_groupNormVec 𝒢).tendsto xBar).comp hxBar'))
    (tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_norm_groupNormVec_xTilde_sub_xSeq h h𝒢 hrun).comp hκ'.tendsto_atTop)))
  have hsub := mem_weightedGroupSubdiff_of_tendsto 𝒢
    (fun t ↦ sub_mem_of_mem_add_singleton (hopt (κ' t)))
    (hz_eq ▸ tendsto_girOmega h.1 𝒢 hxBar') hxTilde' hg_lim
  rw [isStationaryPoint_iff]
  refine ⟨lamStar / 2, by positivity, by rw [hres_star, sub_self, mul_zero], le_of_eq hres_star, ?_⟩
  rw [show 2 * (lamStar / 2) = lamStar by ring]
  exact Set.mem_add.mpr ⟨-lamStar • constraintGradHalf φ A b xStar, hsub,
    lamStar • constraintGradHalf φ A b xStar, rfl, by simp⟩

/-- Corollary of `isStationaryPoint_of_tendsto_subseq` under `IsSigmaNonDegenerate φ m σ`. -/
theorem isStationaryPoint_of_tendsto_subseq_of_isSigmaNonDegenerate
    {κ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)} (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f) (hσ : IsSigmaNonDegenerate φ m σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hκ : StrictMono κ) (hx : Tendsto (fun t ↦ xSeq (κ t + 1)) atTop (𝓝 xStar)) :
    IsStationaryPoint ψ φ 𝒢 A b σ xStar :=
  isStationaryPoint_of_tendsto_subseq h h𝒢 hf (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hrun hκ hx

/-- Every accumulation point `xStar` of `{xSeq k}_{k ∈ ℕ}` is KKT stationary under `HoldsMFCQ`. -/
theorem isStationaryPoint_of_mapClusterPt {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hmfcq : HoldsMFCQ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hx : MapClusterPt xStar atTop xSeq) : IsStationaryPoint ψ φ 𝒢 A b σ xStar := by
  obtain ⟨mSeq, hm_mono, hm_lim⟩ := hx.tendsto_subseq
  let κ := fun t ↦ mSeq (t + 1) - 1
  have hge1 : ∀ t, 1 ≤ mSeq (t + 1) := fun t ↦
    Nat.succ_le_of_lt ((Nat.zero_le (mSeq 0)).trans_lt (hm_mono (Nat.zero_lt_succ t)))
  have hκ_mono : StrictMono κ := fun s t hst ↦ by
    have := hm_mono (Nat.add_lt_add_right hst 1); have := hge1 s; have := hge1 t; dsimp [κ]; omega
  exact isStationaryPoint_of_tendsto_subseq h h𝒢 hf hmfcq hrun hκ_mono
    (by simp_rw [show ∀ t, κ t + 1 = mSeq (t + 1) from fun t ↦ Nat.sub_add_cancel (hge1 t)]
        exact hm_lim.comp (tendsto_add_atTop_nat 1))

/-- Corollary of `isStationaryPoint_of_mapClusterPt` under `IsSigmaNonDegenerate φ m σ`. -/
theorem isStationaryPoint_of_mapClusterPt_of_isSigmaNonDegenerate
    {xStar : EuclideanSpace ℝ (Fin n)} (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) (hσ : IsSigmaNonDegenerate φ m σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq)
    (hx : MapClusterPt xStar atTop xSeq) : IsStationaryPoint ψ φ 𝒢 A b σ xStar :=
  isStationaryPoint_of_mapClusterPt h h𝒢 hf (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hrun hx

/-- Existence of a KKT stationary accumulation point of `{xSeq k}_{k ∈ ℕ}` under `HoldsMFCQ`. -/
theorem exists_stationary_clusterPt (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) (hmfcq : HoldsMFCQ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop xSeq ∧ IsStationaryPoint ψ φ 𝒢 A b σ xStar := by
  obtain ⟨xStar, _, κ, hκ, hx_lim⟩ :=
    tendsto_subseq_of_bounded (isBounded_xSeq h h𝒢 hrun) fun k ↦ ⟨k, rfl⟩
  have hcl : MapClusterPt xStar atTop xSeq :=
    (mapClusterPt_comp.mp hx_lim.mapClusterPt).mono hκ.tendsto_atTop
  exact ⟨xStar, hcl, isStationaryPoint_of_mapClusterPt h h𝒢 hf hmfcq hrun hcl⟩

/-- Corollary of `exists_stationary_clusterPt` under `IsSigmaNonDegenerate φ m σ`. -/
theorem exists_stationary_clusterPt_of_isSigmaNonDegenerate (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f) (hσ : IsSigmaNonDegenerate φ m σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop xSeq ∧ IsStationaryPoint ψ φ 𝒢 A b σ xStar :=
  exists_stationary_clusterPt h h𝒢 hf (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hrun

/-- Unified five-part subsequential convergence summary for the canonical multiplier sequence
`girLamTildeSeq` under `HoldsMFCQ φ A b σ`. -/
theorem theorem2_subsequential_convergence (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f) (hmfcq : HoldsMFCQ φ A b σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    (0 : EReal) < Filter.liminf
      (fun k ↦ (girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq k : EReal)) atTop ∧
    (∀ i : Fin m, Tendsto (fun k ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xSeq k⟫_ℝ - b i) ^ 2) *
        ⟪rowVec A i, xTildeSeq (k + 1) - xSeq k⟫_ℝ) atTop (𝓝 0)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop xSeq →
      residualLoss φ A b xStar = σ) ∧
    Bornology.IsBounded
      (Set.range (girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop xSeq →
      IsStationaryPoint ψ φ 𝒢 A b σ xStar) ∧
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop xSeq ∧ IsStationaryPoint ψ φ 𝒢 A b σ xStar :=
  ⟨liminf_girLamTildeSeq_pos h h𝒢 hf hrun,
   tendsto_lossDeriv_mul_row_diff h h𝒢 hf hrun,
   fun _ hxStar ↦ residualLoss_eq_sigma_of_mapClusterPt h h𝒢 hf hrun hxStar,
   isBounded_girLamTildeSeq h h𝒢 hf hmfcq hrun,
   fun _ hxStar ↦ isStationaryPoint_of_mapClusterPt h h𝒢 hf hmfcq hrun hxStar,
   exists_stationary_clusterPt h h𝒢 hf hmfcq hrun⟩

/-- Corollary of `theorem2_subsequential_convergence` under `IsSigmaNonDegenerate φ m σ`. -/
theorem theorem2_subsequential_convergence_of_isSigmaNonDegenerate
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hσ : IsSigmaNonDegenerate φ m σ)
    (hrun : IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    (0 : EReal) < Filter.liminf
      (fun k ↦ (girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq k : EReal)) atTop ∧
    (∀ i : Fin m, Tendsto (fun k ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xSeq k⟫_ℝ - b i) ^ 2) *
        ⟪rowVec A i, xTildeSeq (k + 1) - xSeq k⟫_ℝ) atTop (𝓝 0)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop xSeq →
      residualLoss φ A b xStar = σ) ∧
    Bornology.IsBounded
      (Set.range (girLamTildeSeq f ψ φ 𝒢 A b σ εSeq xSeq xTildeSeq uTildeSeq)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop xSeq →
      IsStationaryPoint ψ φ 𝒢 A b σ xStar) ∧
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop xSeq ∧ IsStationaryPoint ψ φ 𝒢 A b σ xStar :=
  theorem2_subsequential_convergence h h𝒢 hf (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hrun

end GirRunConvergence

end

end Papers.arxiv_2511_19163
