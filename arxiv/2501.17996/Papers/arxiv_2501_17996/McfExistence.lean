module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fangzhao Zhang, Stephen Boyd, "Solving Large Multicommodity Network Flow Problems on GPUs",
arXiv:2501.17996v2 (dated 2025-04-03), https://arxiv.org/abs/2501.17996v2. Original paper copyright
(c) 2025 Fangzhao Zhang and Stephen Boyd, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_17996.NetworkMcf

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MCF Feasibility, Superlevel Compactness, Existence, and Unique Optimal Traffic (arXiv:2501.17996)

Formalization of the shortest-path interior feasibility construction, utility superlevel
compactness (under the Inada boundary condition), existence of optimal multicommodity flows,
uniqueness of the optimal traffic matrix, non-uniqueness of optimal flows on parallel-arc networks,
and sharpness counterexamples without the Inada condition (Section 1.1, `L171–193`) from Fangzhao
Zhang and Stephen Boyd, *Solving Large Multicommodity Network Flow Problems on GPUs*
(`arXiv:2501.17996v2`, dated 2025-04-03).

## Main declarations

- **Main Section 1.1 theorems**: `Papers.arxiv_2501_17996.exists_uniform_interior_feasible_flow`,
  `Papers.arxiv_2501_17996.exists_strictly_interior_feasible_flow`,
  `Papers.arxiv_2501_17996.isCompact_mcfSuperlevel`,
  `Papers.arxiv_2501_17996.exists_isMcfOptimal`,
  `Papers.arxiv_2501_17996.unique_traffic_of_isMcfOptimal`.
- **Witnesses & boundary counterexamples**:
  `Papers.arxiv_2501_17996.bidirectedTwo_isMcfOptimal_log`,
  `Papers.arxiv_2501_17996.parallelFourSrc`, `Papers.arxiv_2501_17996.parallelFourTgt`,
  `Papers.arxiv_2501_17996.parallelFour_loopless`,
  `Papers.arxiv_2501_17996.parallelFour_stronglyConnected`,
  `Papers.arxiv_2501_17996.exists_two_distinct_isMcfOptimal_log`,
  `Papers.arxiv_2501_17996.cycleThreeLogOneAdd`,
  `Papers.arxiv_2501_17996.cycleThreeBaseFlow`, `Papers.arxiv_2501_17996.cycleThreePertDir`,
  `Papers.arxiv_2501_17996.cycleThreeEpsFlow`,
  `Papers.arxiv_2501_17996.cycleThree_not_isCompact_mcfSuperlevel_logOneAdd`,
  `Papers.arxiv_2501_17996.cycleThree_not_exists_isMcfOptimal_logOneAdd`.

## Source correspondence

Anchored to `flow_paper.tex` (`arXiv:2501.17996v2`, dated
2025-04-03):

- Section 1.1 (`L171–193`): `exists_uniform_interior_feasible_flow`,
  `exists_strictly_interior_feasible_flow`, `isCompact_mcfSuperlevel`, `exists_isMcfOptimal`,
  `unique_traffic_of_isMcfOptimal`, `exists_two_distinct_isMcfOptimal_log`.

## Formalization notes

In `flow_paper.tex` (`arXiv:2501.17996v2`, dated 2025-04-03,
Section 1.1 `L86–90`, `L104–105`, `L185–188`), the existence argument states that under strict
concavity, monotonicity, and differentiability of `u_{ij}` on `(0, \infty)`, adding the superlevel
constraint `U(T) \geq U^{\mathrm{sp}}` yields a compact feasible set and hence an optimal flow
with `T = -F A^\top \in \mathcal{T}`. Without an Inada boundary condition
`\lim_{s \to 0^+} u_{ij}(s) = -\infty` (satisfied by weighted logarithmic utilities `w_{ij} \log s`,
though not by weighted power utilities `w_{ij} s^\gamma` or shifted log utilities
`w_{ij} \log(s + 1)`), the superlevel set in `\mathcal{T}` need not be closed (hence not compact)
and the supremum can fail to be attained on `\mathcal{T}`. Theorems
`Papers.arxiv_2501_17996.isCompact_mcfSuperlevel` and
`Papers.arxiv_2501_17996.exists_isMcfOptimal` make the Inada hypothesis
`Filter.Tendsto (u i j) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot` explicit, while
`Papers.arxiv_2501_17996.cycleThree_not_isCompact_mcfSuperlevel_logOneAdd` and
`Papers.arxiv_2501_17996.cycleThree_not_exists_isMcfOptimal_logOneAdd` establish sharpness on the
strongly connected directed 3-cycle with smooth strictly concave increasing utilities
`w_{ij} \log(s + 1)`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2501_17996

/-! ### 4. Feasibility, Superlevel Compactness, Existence, and Unique Optimal Traffic -/

section MainTheorems

/-- Scaled unit-path construction: on a strongly connected network with at least two vertices and
positive capacities, there exist `α > 0` and a feasible flow `F ∈ ℱ` whose traffic matrix has
uniform strictly positive off-diagonal entries `(mcfFlowOp src tgt F) (i, j) = α` for `i ≠ j`. -/
theorem exists_uniform_interior_feasible_flow {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [Nontrivial V] {src tgt : E → V}
    (hconn : ∀ u v : V, Nonempty (@Quiver.Path V (DirectedGraph.DirectedEdgeQuiver src tgt) u v))
    {c : E → ℝ} (hc : ∀ e, 0 < c e) :
    ∃ α > 0, ∃ F ∈ mcfFeasibleFlows V E c, ∀ i j, i ≠ j → mcfFlowOp src tgt F (i, j) = α := by
  classical
  let pathChoice : ∀ j i : V, @Quiver.Path V (DirectedGraph.DirectedEdgeQuiver src tgt) j i :=
    fun j i ↦ Classical.choice (hconn j i)
  let Fsp : EuclideanSpace ℝ (V × E) := WithLp.toLp 2 fun p ↦
    ∑ j ∈ Finset.univ.erase p.1, DirectedGraph.unitPathFlow src tgt (pathChoice j p.1) p.2
  have hFsp_nonneg : ∀ i e, 0 ≤ Fsp (i, e) := fun i e ↦
    Finset.sum_nonneg fun j _ ↦ DirectedGraph.unitPathFlow_nonneg src tgt (pathChoice j i) e
  have hFsp_traffic : ∀ i k, i ≠ k → mcfFlowOp src tgt Fsp (i, k) = 1 := fun i k hik ↦ by
    rw [mcfFlowOp_apply]
    have hmul : (flowToMat V E Fsp * (mcfIncMatrix src tgt)ᵀ) i k =
        (DirectedGraph.directedIncMatrix ℝ src tgt *ᵥ
          ∑ j ∈ Finset.univ.erase i, DirectedGraph.unitPathFlow src tgt (pathChoice j i)) k := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mcfIncMatrix_def, Fsp, mul_comm,
        Finset.sum_apply]
    rw [hmul, Matrix.mulVec_sum, Finset.sum_apply]
    have hsingle : ∀ j ∈ Finset.univ.erase i,
        (DirectedGraph.directedIncMatrix ℝ src tgt *ᵥ DirectedGraph.unitPathFlow src tgt (pathChoice
        j i)) k =
        if j = k then (-1 : ℝ) else 0 := fun j hj ↦ by
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [DirectedGraph.directedIncMatrix_mulVec_unitPathFlow]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_right hji, ite_eq_right hik.symm, ite_eq_left rfl]
      · rw [ite_eq_right hji, ite_eq_right hik.symm, ite_eq_right (Ne.symm hjk), ite_eq_right hjk]
    rw [Finset.sum_congr rfl hsingle]; simp [Finset.mem_erase, hik.symm]
  obtain ⟨i₀, j₀, hne_v⟩ := ‹Nontrivial V›
  have hpos_sum : 0 < ∑ e : E, DirectedGraph.unitPathFlow src tgt (pathChoice j₀ i₀) e := by
    by_contra hle; push Not at hle
    have hzero : ∀ e : E, DirectedGraph.unitPathFlow src tgt (pathChoice j₀ i₀) e = 0 := fun e ↦
      le_antisymm ((Finset.single_le_sum (fun e' _ ↦
        DirectedGraph.unitPathFlow_nonneg src tgt _ e') (Finset.mem_univ e)).trans hle)
        (DirectedGraph.unitPathFlow_nonneg src tgt _ e)
    have hmul0 : (DirectedGraph.directedIncMatrix ℝ src tgt *ᵥ
        DirectedGraph.unitPathFlow src tgt (pathChoice j₀ i₀)) i₀ = 0 := by
      simp [Matrix.mulVec, dotProduct, hzero]
    have hmul1 : (DirectedGraph.directedIncMatrix ℝ src tgt *ᵥ
        DirectedGraph.unitPathFlow src tgt (pathChoice j₀ i₀)) i₀ = 1 :=
      DirectedGraph.directedIncMatrix_mulVec_unitPathFlow_target src tgt (pathChoice j₀ i₀)
      hne_v.symm
    linarith
  have hex_e₀ : ∃ e₀ : E, 0 < DirectedGraph.unitPathFlow src tgt (pathChoice j₀ i₀) e₀ := by
    by_contra hall; push Not at hall
    have hle0 : ∑ e : E, DirectedGraph.unitPathFlow src tgt (pathChoice j₀ i₀) e ≤ 0 :=
      Finset.sum_nonpos fun e _ ↦ hall e
    linarith
  obtain ⟨e₀, he₀_pos⟩ := hex_e₀
  have hFsp_e₀_pos : 0 < Fsp (i₀, e₀) := lt_of_lt_of_le he₀_pos (Finset.single_le_sum
    (fun j _ ↦ DirectedGraph.unitPathFlow_nonneg src tgt (pathChoice j i₀) e₀)
    (Finset.mem_erase.mpr ⟨hne_v.symm, Finset.mem_univ _⟩))
  have hcol_pos : 0 < ∑ i : V, Fsp (i, e₀) := lt_of_lt_of_le hFsp_e₀_pos
    (Finset.single_le_sum (fun i _ ↦ hFsp_nonneg i e₀) (Finset.mem_univ i₀))
  let loadRatio : E → ℝ := fun e ↦ (∑ i : V, Fsp (i, e)) / c e
  let maxRatio : ℝ := Finset.univ.sup' ⟨e₀, Finset.mem_univ e₀⟩ loadRatio
  have hmax_pos : 0 < maxRatio := lt_of_lt_of_le (div_pos hcol_pos (hc e₀))
    (Finset.le_sup' loadRatio (Finset.mem_univ e₀))
  let α : ℝ := 1 / maxRatio
  have hα_pos : 0 < α := one_div_pos.mpr hmax_pos
  refine ⟨α, hα_pos, α • Fsp, ⟨fun i e ↦ mul_nonneg hα_pos.le (hFsp_nonneg i e), fun e ↦ ?_⟩,
    fun i j hij ↦ ?_⟩
  · have hsum_le : ∑ i : V, Fsp (i, e) ≤ maxRatio * c e :=
      (div_le_iff₀ (hc e)).mp (Finset.le_sup' loadRatio (Finset.mem_univ e))
    calc ∑ i : V, (α • Fsp) (i, e) = α * ∑ i : V, Fsp (i, e) := by
          simp [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      _ ≤ α * (maxRatio * c e) := mul_le_mul_of_nonneg_left hsum_le hα_pos.le
      _ = c e := by simp only [α, one_div]; field_simp [hmax_pos.ne']
  · simp only [map_smul, PiLp.smul_apply, smul_eq_mul, hFsp_traffic i j hij, mul_one]

/-- Feasibility of the MCF problem on any strongly connected network with at least two vertices and
strictly positive capacities: there exists `F ∈ ℱ` such that `K(F) ∈ 𝒯`. -/
theorem exists_strictly_interior_feasible_flow {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [Nontrivial V] {src tgt : E → V}
    (hconn : ∀ u v : V, Nonempty (@Quiver.Path V (DirectedGraph.DirectedEdgeQuiver src tgt) u v))
    {c : E → ℝ} (hc : ∀ e, 0 < c e) :
    ∃ F ∈ mcfFeasibleFlows V E c, mcfFlowOp src tgt F ∈ mcfTrafficDomain V := by
  obtain ⟨α, hα, F, hF, hT⟩ := exists_uniform_interior_feasible_flow hconn hc
  exact ⟨F, hF, fun i j hij ↦ by rw [hT i j hij]; exact hα⟩

/-- Compactness of any utility superlevel set `{F ∈ ℱ | K(F) ∈ 𝒯 ∧ r ≤ U(K(F))}` under concavity,
monotonicity, and the Inada boundary condition `Tendsto (u i j) (𝓝[>] 0) atBot`. -/
theorem isCompact_mcfSuperlevel {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_mono : ∀ i j, i ≠ j → StrictMonoOn (u i j) (Ioi 0))
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot) (r : ℝ) :
    IsCompact {F ∈ mcfFeasibleFlows V E c |
      mcfFlowOp src tgt F ∈ mcfTrafficDomain V ∧ r ≤ mcfUtility u (mcfFlowOp src tgt F)} := by
  refine (isCompact_mcfFeasibleFlows c).of_isClosed_subset ?_ (fun _ hF ↦ hF.1)
  refine IsSeqClosed.isClosed fun F F₀ hFS hlim ↦ ?_
  have hF₀_feas : F₀ ∈ mcfFeasibleFlows V E c :=
    (isClosed_mcfFeasibleFlows c).mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hFS n).1)
  have hT_lim : Tendsto (fun n ↦ mcfFlowOp src tgt (F n)) atTop (𝓝 (mcfFlowOp src tgt F₀)) :=
    (mcfFlowOp src tgt).continuous.continuousAt.tendsto.comp hlim
  have hT₀_cl : mcfFlowOp src tgt F₀ ∈ closure (mcfTrafficDomain V) :=
    isClosed_closure.mem_of_tendsto hT_lim (Eventually.of_forall fun n ↦ subset_closure (hFS n).2.1)
  have hT₀_dom : mcfFlowOp src tgt F₀ ∈ mcfTrafficDomain V := by
    rw [closure_mcfTrafficDomain] at hT₀_cl
    by_contra hnot; simp only [mem_mcfTrafficDomain_iff, not_forall, not_lt] at hnot
    obtain ⟨i₀, j₀, hij₀, hle₀⟩ := hnot
    have hzero : mcfFlowOp src tgt F₀ (i₀, j₀) = 0 := le_antisymm hle₀ (hT₀_cl i₀ j₀ hij₀)
    have hcoord_lim : Tendsto (fun n ↦ mcfFlowOp src tgt (F n) (i₀, j₀)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        rw [← hzero]; exact (PiLp.continuous_apply 2 _ (i₀, j₀)).continuousAt.tendsto.comp hT_lim,
        Eventually.of_forall fun n ↦ (hFS n).2.1 i₀ j₀ hij₀⟩
    have hall_ev : ∀ᶠ n in atTop, ∀ p ∈ (Finset.univ : Finset V).offDiag,
        mcfFlowOp src tgt (F n) p ≤ mcfFlowOp src tgt F₀ p + 1 :=
      (Finset.eventually_all _).mpr fun p _ ↦
        ((PiLp.continuous_apply 2 _ p).continuousAt.tendsto.comp hT_lim).eventually
          (eventually_le_nhds (by linarith))
    let p₀ : V × V := (i₀, j₀)
    have hp₀_mem : p₀ ∈ (Finset.univ : Finset V).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ j₀, hij₀⟩
    let C : ℝ := ∑ p ∈ (Finset.univ : Finset V).offDiag.erase p₀,
      u p.1 p.2 (mcfFlowOp src tgt F₀ p + 1)
    have hlt_ev : ∀ᶠ n in atTop, u i₀ j₀ (mcfFlowOp src tgt (F n) p₀) < r - C :=
      ((hu_inada i₀ j₀ hij₀).comp hcoord_lim).eventually (eventually_lt_atBot (r - C))
    obtain ⟨n, hn_le, hn_lt⟩ := (hall_ev.and hlt_ev).exists
    have hbound : mcfUtility u (mcfFlowOp src tgt (F n)) ≤
        u i₀ j₀ (mcfFlowOp src tgt (F n) p₀) + C := by
      rw [mcfUtility_eq_sum_offDiag, ← Finset.add_sum_erase _ _ hp₀_mem]
      change u i₀ j₀ (mcfFlowOp src tgt (F n) p₀) +
        ∑ p ∈ (Finset.univ : Finset V).offDiag.erase p₀,
          u p.1 p.2 (mcfFlowOp src tgt (F n) p) ≤ _
      refine add_le_add (le_refl _) (Finset.sum_le_sum fun p hp ↦ ?_)
      have hp_off : p ∈ (Finset.univ : Finset V).offDiag := Finset.mem_of_mem_erase hp
      have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp_off).2.2
      have hp_nn : 0 ≤ mcfFlowOp src tgt F₀ p := hT₀_cl p.1 p.2 hpne
      exact (hu_mono p.1 p.2 hpne).monotoneOn ((hFS n).2.1 p.1 p.2 hpne)
        (mem_Ioi.mpr (by linarith)) (hn_le p hp_off)
    linarith [(hFS n).2.2]
  have hu_cont : ContinuousOn (mcfUtility u) (mcfTrafficDomain V) :=
    continuousOn_mcfUtility fun i j hij ↦ (hu_conc i j hij).continuousOn isOpen_Ioi
  have hU_lim : Tendsto (fun n ↦ mcfUtility u (mcfFlowOp src tgt (F n))) atTop
      (𝓝 (mcfUtility u (mcfFlowOp src tgt F₀))) := (hu_cont _ hT₀_dom).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hT_lim, Eventually.of_forall fun n ↦ (hFS n).2.1⟩)
  exact ⟨hF₀_feas, hT₀_dom, ge_of_tendsto hU_lim (Eventually.of_forall fun n ↦ (hFS n).2.2)⟩

/-- Existence of an optimal solution to the MCF problem under strong connectivity (`Nontrivial V`),
positive edge capacities, strict concavity, strict monotonicity, and the Inada condition. -/
theorem exists_isMcfOptimal {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Nontrivial V]
    {src tgt : E → V}
    (hconn : ∀ u v : V, Nonempty (@Quiver.Path V (DirectedGraph.DirectedEdgeQuiver src tgt) u v))
    {c : E → ℝ} (hc : ∀ e, 0 < c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (u i j))
    (hu_mono : ∀ i j, i ≠ j → StrictMonoOn (u i j) (Ioi 0))
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot) :
    ∃ F, IsMcfOptimal src tgt c u F := by
  obtain ⟨F₀, hF₀_feas, hF₀_dom⟩ := exists_strictly_interior_feasible_flow hconn hc
  let r : ℝ := mcfUtility u (mcfFlowOp src tgt F₀)
  let S : Set (EuclideanSpace ℝ (V × E)) := {F ∈ mcfFeasibleFlows V E c |
    mcfFlowOp src tgt F ∈ mcfTrafficDomain V ∧ r ≤ mcfUtility u (mcfFlowOp src tgt F)}
  have hS_compact : IsCompact S := isCompact_mcfSuperlevel src tgt c
    (fun i j hij ↦ (hu_conc i j hij).concaveOn) hu_mono hu_inada r
  have hS_cont : ContinuousOn (fun F ↦ mcfUtility u (mcfFlowOp src tgt F)) S :=
    (continuousOn_mcfUtility fun i j hij ↦
      (hu_conc i j hij).concaveOn.continuousOn isOpen_Ioi).comp
      (mcfFlowOp src tgt).continuous.continuousOn fun _ hF ↦ hF.2.1
  obtain ⟨FStar, hFStar_mem, hFStar_max⟩ :=
    hS_compact.exists_isMaxOn ⟨F₀, hF₀_feas, hF₀_dom, le_rfl⟩ hS_cont
  refine ⟨FStar, hFStar_mem.1, hFStar_mem.2.1, fun Z hZ_feas hZ_dom ↦ ?_⟩
  rcases le_or_gt (mcfUtility u (mcfFlowOp src tgt Z)) r with hle | hgt
  · exact hle.trans hFStar_mem.2.2
  · exact hFStar_max ⟨hZ_feas, hZ_dom, hgt.le⟩

/-- Uniqueness of the optimal traffic matrix `T = K(F)` under strict concavity of `u_{ij}` on
`(0, ∞)` (no Inada condition required). -/
theorem unique_traffic_of_isMcfOptimal {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src tgt : E → V} {c : E → ℝ} {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (u i j))
    {F₁ F₂ : EuclideanSpace ℝ (V × E)} (h₁ : IsMcfOptimal src tgt c u F₁)
    (h₂ : IsMcfOptimal src tgt c u F₂) : mcfFlowOp src tgt F₁ = mcfFlowOp src tgt F₂ := by
  by_contra hneq
  have hex_off : ∃ i j : V, i ≠ j ∧
      mcfFlowOp src tgt F₁ (i, j) ≠ mcfFlowOp src tgt F₂ (i, j) := by
    have hex_pair : ∃ p : V × V, mcfFlowOp src tgt F₁ p ≠ mcfFlowOp src tgt F₂ p := by
      by_contra hall; push Not at hall; exact hneq (PiLp.ext hall)
    obtain ⟨⟨i, j⟩, hij⟩ := hex_pair
    by_cases heq : i = j
    · subst heq
      have hdiag : ∑ k ∈ Finset.univ.erase i, mcfFlowOp src tgt F₁ (i, k) ≠
          ∑ k ∈ Finset.univ.erase i, mcfFlowOp src tgt F₂ (i, k) := fun hsum ↦ hij <| by
        rw [mcfFlowOp_diag_eq_neg_sum, mcfFlowOp_diag_eq_neg_sum, hsum]
      by_contra hno; push Not at hno
      exact hdiag (Finset.sum_congr rfl fun k hk ↦ hno i k (Finset.ne_of_mem_erase hk).symm)
    · exact ⟨i, j, heq, hij⟩
  obtain ⟨i, j, hij, hne⟩ := hex_off
  let Fm : EuclideanSpace ℝ (V × E) := (1 / 2 : ℝ) • F₁ + (1 / 2 : ℝ) • F₂
  have hFm_feas : Fm ∈ mcfFeasibleFlows V E c :=
    convex_mcfFeasibleFlows c h₁.1 h₂.1 (by positivity) (by positivity) (by norm_num)
  have hKFm : mcfFlowOp src tgt Fm =
      (1 / 2 : ℝ) • mcfFlowOp src tgt F₁ + (1 / 2 : ℝ) • mcfFlowOp src tgt F₂ := by
    simp only [Fm, map_add, map_smul]
  have hFm_dom : mcfFlowOp src tgt Fm ∈ mcfTrafficDomain V := by
    rw [hKFm]
    exact convex_mcfTrafficDomain V h₁.2.1 h₂.2.1 (by positivity) (by positivity) (by norm_num)
  have hlt := mcfUtility_strictConcave_midpoint hu_conc h₁.2.1 h₂.2.1 hij hne
  rw [← hKFm] at hlt
  have hle1 := h₁.2.2 F₂ h₂.1 h₂.2.1
  have hle2 := h₂.2.2 F₁ h₁.1 h₁.2.1
  have hm_le := h₁.2.2 Fm hFm_feas hFm_dom
  linarith

end MainTheorems

/-! ### 5. Intended-Domain Witnesses, Non-Uniqueness, and Boundary Counterexamples -/

section Witnesses

/-- Intended-domain non-vacuity and explicit optimal flow witness on `DirectedGraph.bidirectedTwo`:
all hypotheses of `Papers.arxiv_2501_17996.exists_isMcfOptimal` hold simultaneously for `c ≡ 1`
and `u = log`,
and the unit off-diagonal flow matrix `[[0, 1], [1, 0]]` is optimal. -/
theorem bidirectedTwo_isMcfOptimal_log :
    let src := DirectedGraph.bidirectedTwoSrc
    let tgt := DirectedGraph.bidirectedTwoTgt
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let u : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ s ↦ Real.log s
    let FStar : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      (flowToMat (Fin 2) (Fin 2)).symm (Matrix.of fun i e ↦ if i ≠ e then 1 else 0)
    (∀ u₀ v₀ : Fin 2,
        Nonempty (@Quiver.Path (Fin 2) (DirectedGraph.DirectedEdgeQuiver src tgt) u₀ v₀)) ∧
      (∀ e : Fin 2, 0 < c e) ∧ (∀ i j : Fin 2, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (u i j)) ∧
      (∀ i j : Fin 2, i ≠ j → StrictMonoOn (u i j) (Ioi 0)) ∧
      (∀ i j : Fin 2, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot) ∧
      IsMcfOptimal src tgt c u FStar := by
  intro src tgt c u FStar
  have hconn : ∀ u₀ v₀ : Fin 2,
      Nonempty (@Quiver.Path (Fin 2) (DirectedGraph.DirectedEdgeQuiver src tgt) u₀ v₀) := by
    let _ : Quiver (Fin 2) := DirectedGraph.DirectedEdgeQuiver src tgt
    let e01 : (0 : Fin 2) ⟶ 1 := ⟨0, rfl, rfl⟩
    let e10 : (1 : Fin 2) ⟶ 0 := ⟨1, rfl, rfl⟩
    intro u₀ v₀; fin_cases u₀ <;> fin_cases v₀
    exacts [⟨.nil⟩, ⟨e01.toPath⟩, ⟨e10.toPath⟩, ⟨.nil⟩]
  have hFStar_feas : FStar ∈ mcfFeasibleFlows (Fin 2) (Fin 2) c :=
    ⟨fun i e ↦ by dsimp [FStar]; split_ifs <;> norm_num,
      fun e ↦ by fin_cases e <;> simp [FStar, c, Fin.sum_univ_two]⟩
  have hT_bidir : ∀ Z : EuclideanSpace ℝ (Fin 2 × Fin 2),
      mcfFlowOp src tgt Z (0, 1) = Z (0, 1) - Z (0, 0) ∧
        mcfFlowOp src tgt Z (1, 0) = Z (1, 0) - Z (1, 1) := fun Z ↦ by
    refine ⟨?_, ?_⟩ <;> (simp only [mcfFlowOp_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, flowToMat_apply, mcfIncMatrix_apply, DirectedGraph.bidirectedTwoSrc_apply,
      DirectedGraph.bidirectedTwoTgt_apply, src, tgt]; norm_num; ring)
  have hT01 : mcfFlowOp src tgt FStar (0, 1) = 1 := by
    rw [(hT_bidir FStar).1]; simp [FStar]
  have hT10 : mcfFlowOp src tgt FStar (1, 0) = 1 := by
    rw [(hT_bidir FStar).2]; simp [FStar]
  have hFStar_opt : IsMcfOptimal src tgt c u FStar := by
    refine ⟨hFStar_feas, fun i j hij ↦ ?_, fun Z hZ_feas hZ_dom ↦ ?_⟩
    · match i, j with
      | 0, 1 => rw [hT01]; norm_num
      | 1, 0 => rw [hT10]; norm_num
      | 0, 0 | 1, 1 => exact absurd rfl hij
    · have h01_le : mcfFlowOp src tgt Z (0, 1) ≤ 1 := by
        have hsum : Z (0, 1) + Z (1, 1) ≤ 1 := by simpa [Fin.sum_univ_two, c] using hZ_feas.2 1
        linarith [(hT_bidir Z).1, hZ_feas.1 0 0, hZ_feas.1 1 1]
      have h10_le : mcfFlowOp src tgt Z (1, 0) ≤ 1 := by
        have hsum : Z (0, 0) + Z (1, 0) ≤ 1 := by simpa [Fin.sum_univ_two, c] using hZ_feas.2 0
        linarith [(hT_bidir Z).2, hZ_feas.1 0 0, hZ_feas.1 1 1]
      have hlog01 := Real.log_le_log (hZ_dom 0 1 (by decide)) h01_le
      have hlog10 := Real.log_le_log (hZ_dom 1 0 (by decide)) h10_le
      have hUZ : mcfUtility u (mcfFlowOp src tgt Z) =
          Real.log (mcfFlowOp src tgt Z (0, 1)) + Real.log (mcfFlowOp src tgt Z (1, 0)) := by
        simp [mcfUtility_def, u, Fin.sum_univ_two]
      have hUF : mcfUtility u (mcfFlowOp src tgt FStar) = 0 := by
        rw [mcfUtility_def, Fin.sum_univ_two]
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_add, add_zero, one_ne_zero,
          zero_ne_one, u]
        rw [hT01, hT10, Real.log_one, add_zero]
      simp only [Real.log_one] at hlog01 hlog10; linarith
  exact ⟨hconn, fun _ ↦ zero_lt_one, fun _ _ _ ↦ strictConcaveOn_log_Ioi,
    fun _ _ _ ↦ Real.strictMonoOn_log, fun _ _ _ ↦ Real.tendsto_log_nhdsGT_zero, hFStar_opt⟩

/-- Source map of the `3`-vertex, `4`-edge multigraph with two parallel arcs `0 → 1`, `1 → 2`,
and `2 → 0`. -/
def parallelFourSrc (e : Fin 4) : Fin 3 :=
  match e with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
theorem parallelFourSrc_def (e : Fin 4) :
    parallelFourSrc e = match e with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 := rfl
@[simp, grind =] theorem parallelFourSrc_apply (e : Fin 4) :
    parallelFourSrc e = match e with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 := rfl

/-- Target map of the `3`-vertex, `4`-edge multigraph with two parallel arcs `0 → 1`, `1 → 2`,
and `2 → 0`. -/
def parallelFourTgt (e : Fin 4) : Fin 3 :=
  match e with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 0
theorem parallelFourTgt_def (e : Fin 4) :
    parallelFourTgt e = match e with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 0 := rfl
@[simp, grind =] theorem parallelFourTgt_apply (e : Fin 4) :
    parallelFourTgt e = match e with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 0 := rfl

/-- `Papers.arxiv_2501_17996.parallelFourSrc` / `Papers.arxiv_2501_17996.parallelFourTgt` is
loopless. -/
theorem parallelFour_loopless : ∀ e : Fin 4, parallelFourSrc e ≠ parallelFourTgt e := by decide

/-- `Papers.arxiv_2501_17996.parallelFourSrc` / `Papers.arxiv_2501_17996.parallelFourTgt` is
strongly connected. -/
theorem parallelFour_stronglyConnected (u v : Fin 3) :
    Nonempty (@Quiver.Path (Fin 3)
      (DirectedGraph.DirectedEdgeQuiver parallelFourSrc parallelFourTgt) u v) := by
  let _ : Quiver (Fin 3) := DirectedGraph.DirectedEdgeQuiver parallelFourSrc parallelFourTgt
  let e01 : (0 : Fin 3) ⟶ 1 := ⟨0, rfl, rfl⟩
  let e12 : (1 : Fin 3) ⟶ 2 := ⟨2, rfl, rfl⟩
  let e20 : (2 : Fin 3) ⟶ 0 := ⟨3, rfl, rfl⟩
  fin_cases u <;> fin_cases v
  exacts [⟨.nil⟩, ⟨e01.toPath⟩, ⟨e01.toPath.cons e12⟩, ⟨e12.toPath.cons e20⟩, ⟨.nil⟩,
    ⟨e12.toPath⟩, ⟨e20.toPath⟩, ⟨e20.toPath.cons e01⟩, ⟨.nil⟩]

private noncomputable def parallelFourMat1 : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i e ↦ match i, e with
    | 0, 2 => 2 / 9 | 0, 3 => 2 / 3 | 1, 0 => 1 | 1, 1 => 2 / 3
    | 1, 3 => 1 / 3 | 2, 1 => 1 / 3 | 2, 2 => 7 / 9 | _, _ => 0

private noncomputable def parallelFourMat2 : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i e ↦ match i, e with
    | 0, 2 => 2 / 9 | 0, 3 => 2 / 3 | 1, 0 => 2 / 3 | 1, 1 => 1
    | 1, 3 => 1 / 3 | 2, 0 => 1 / 3 | 2, 2 => 7 / 9 | _, _ => 0

private lemma mcfFlowOp_parallelFour_apply (Z : EuclideanSpace ℝ (Fin 3 × Fin 4)) :
    mcfFlowOp parallelFourSrc parallelFourTgt Z (0, 1) = Z (0, 2) - (Z (0, 0) + Z (0, 1)) ∧
      mcfFlowOp parallelFourSrc parallelFourTgt Z (0, 2) = Z (0, 3) - Z (0, 2) ∧
      mcfFlowOp parallelFourSrc parallelFourTgt Z (1, 0) = Z (1, 0) + Z (1, 1) - Z (1, 3) ∧
      mcfFlowOp parallelFourSrc parallelFourTgt Z (1, 2) = Z (1, 3) - Z (1, 2) ∧
      mcfFlowOp parallelFourSrc parallelFourTgt Z (2, 0) = Z (2, 0) + Z (2, 1) - Z (2, 3) ∧
      mcfFlowOp parallelFourSrc parallelFourTgt Z (2, 1) = Z (2, 2) - (Z (2, 0) + Z (2, 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [mcfFlowOp_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      flowToMat_apply, mcfIncMatrix_apply, parallelFourSrc_apply, parallelFourTgt_apply]
     norm_num [Fin.ext_iff]; ring)

private lemma parallelFour_opt_of_vals {F : EuclideanSpace ℝ (Fin 3 × Fin 4)}
    (hFnn : ∀ i e, 0 ≤ F (i, e)) (hFcap : ∀ e, ∑ i : Fin 3, F (i, e) ≤ 1)
    (h01 : mcfFlowOp parallelFourSrc parallelFourTgt F (0, 1) = 2 / 9)
    (h02 : mcfFlowOp parallelFourSrc parallelFourTgt F (0, 2) = 4 / 9)
    (h10 : mcfFlowOp parallelFourSrc parallelFourTgt F (1, 0) = 4 / 3)
    (h12 : mcfFlowOp parallelFourSrc parallelFourTgt F (1, 2) = 1 / 3)
    (h20 : mcfFlowOp parallelFourSrc parallelFourTgt F (2, 0) = 1 / 3)
    (h21 : mcfFlowOp parallelFourSrc parallelFourTgt F (2, 1) = 4 / 9) :
    IsMcfOptimal parallelFourSrc parallelFourTgt (fun _ ↦ 1) (fun _ _ s ↦ Real.log s) F := by
  have hF_dom : mcfFlowOp parallelFourSrc parallelFourTgt F ∈ mcfTrafficDomain (Fin 3) := by
    intro i j hij; match i, j with
    | 0, 1 => rw [h01]; norm_num | 0, 2 => rw [h02]; norm_num
    | 1, 0 => rw [h10]; norm_num | 1, 2 => rw [h12]; norm_num
    | 2, 0 => rw [h20]; norm_num | 2, 1 => rw [h21]; norm_num
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
  refine ⟨⟨hFnn, hFcap⟩, hF_dom, fun Z hZ_feas hZ_dom ↦ ?_⟩
  set T := mcfFlowOp parallelFourSrc parallelFourTgt Z
  obtain ⟨z01, z02, z10, z12, z20, z21⟩ := mcfFlowOp_parallelFour_apply Z
  have hT_e2 : T (2, 0) + T (2, 1) + T (0, 1) ≤ 1 := by
    have hcap2 : Z (0, 2) + Z (1, 2) + Z (2, 2) ≤ 1 := by
      simpa [Fin.sum_univ_three] using hZ_feas.2 2
    change mcfFlowOp parallelFourSrc parallelFourTgt Z (2, 0) +
      mcfFlowOp parallelFourSrc parallelFourTgt Z (2, 1) +
      mcfFlowOp parallelFourSrc parallelFourTgt Z (0, 1) ≤ 1
    linarith [z20, z21, z01, hZ_feas.1 0 0, hZ_feas.1 0 1, hZ_feas.1 1 2, hZ_feas.1 2 3]
  have hT_e3 : T (0, 1) + T (0, 2) + T (1, 2) ≤ 1 := by
    have hcap3 : Z (0, 3) + Z (1, 3) + Z (2, 3) ≤ 1 := by
      simpa [Fin.sum_univ_three] using hZ_feas.2 3
    change mcfFlowOp parallelFourSrc parallelFourTgt Z (0, 1) +
      mcfFlowOp parallelFourSrc parallelFourTgt Z (0, 2) +
      mcfFlowOp parallelFourSrc parallelFourTgt Z (1, 2) ≤ 1
    linarith [z01, z02, z12, hZ_feas.1 0 0, hZ_feas.1 0 1, hZ_feas.1 1 2, hZ_feas.1 2 3]
  have hT_e01 : T (1, 0) + T (1, 2) + T (2, 0) ≤ 2 := by
    have hcap0 : Z (0, 0) + Z (1, 0) + Z (2, 0) ≤ 1 := by
      simpa [Fin.sum_univ_three] using hZ_feas.2 0
    have hcap1 : Z (0, 1) + Z (1, 1) + Z (2, 1) ≤ 1 := by
      simpa [Fin.sum_univ_three] using hZ_feas.2 1
    change mcfFlowOp parallelFourSrc parallelFourTgt Z (1, 0) +
      mcfFlowOp parallelFourSrc parallelFourTgt Z (1, 2) +
      mcfFlowOp parallelFourSrc parallelFourTgt Z (2, 0) ≤ 2
    linarith [z10, z12, z20, hZ_feas.1 0 0, hZ_feas.1 0 1, hZ_feas.1 1 2, hZ_feas.1 2 3]
  have hlog_b : ∀ s t : ℝ, 0 < s → 0 < t → Real.log s - Real.log t ≤ s / t - 1 := fun s t hs ht ↦
    (Real.log_div hs.ne' ht.ne').symm ▸ Real.log_le_sub_one_of_pos (div_pos hs ht)
  have hsum_le :
      (Real.log (T (0, 1)) - Real.log (2 / 9)) + (Real.log (T (0, 2)) - Real.log (4 / 9)) +
        (Real.log (T (1, 0)) - Real.log (4 / 3)) + (Real.log (T (1, 2)) - Real.log (1 / 3)) +
        (Real.log (T (2, 0)) - Real.log (1 / 3)) + (Real.log (T (2, 1)) - Real.log (4 / 9)) ≤
        0 := by
    linarith [hlog_b (T (0, 1)) (2 / 9) (hZ_dom 0 1 (by decide)) (by norm_num),
      hlog_b (T (0, 2)) (4 / 9) (hZ_dom 0 2 (by decide)) (by norm_num),
      hlog_b (T (1, 0)) (4 / 3) (hZ_dom 1 0 (by decide)) (by norm_num),
      hlog_b (T (1, 2)) (1 / 3) (hZ_dom 1 2 (by decide)) (by norm_num),
      hlog_b (T (2, 0)) (1 / 3) (hZ_dom 2 0 (by decide)) (by norm_num),
      hlog_b (T (2, 1)) (4 / 9) (hZ_dom 2 1 (by decide)) (by norm_num)]
  have hUZ : mcfUtility (fun _ _ ↦ Real.log) T = Real.log (T (0, 1)) + Real.log (T (0, 2)) +
      Real.log (T (1, 0)) + Real.log (T (1, 2)) + Real.log (T (2, 0)) +
      Real.log (T (2, 1)) := by simp [mcfUtility_def, Fin.sum_univ_three]; ring
  have hUF : mcfUtility (fun _ _ ↦ Real.log) (mcfFlowOp parallelFourSrc parallelFourTgt F) =
      Real.log (2 / 9) + Real.log (4 / 9) + Real.log (4 / 3) + Real.log (1 / 3) +
        Real.log (1 / 3) + Real.log (4 / 9) := by
    rw [mcfUtility_def, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, zero_add, add_zero, one_ne_zero,
      zero_ne_one, (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]
    rw [h01, h02, h10, h12, h20, h21]; ring
  linarith

/-- Non-uniqueness of optimal flows (with identical unique traffic matrix): on the strongly
connected loopless `3`-vertex `4`-edge multigraph (`parallelFourSrc`, `parallelFourTgt`) with
`c ≡ 1` and `u = log`, there exist two distinct optimal flow matrices `F₁ ≠ F₂`. -/
theorem exists_two_distinct_isMcfOptimal_log :
    let c : Fin 4 → ℝ := fun _ ↦ 1
    let u : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ s ↦ Real.log s
    ∃ F₁ F₂ : EuclideanSpace ℝ (Fin 3 × Fin 4), F₁ ≠ F₂ ∧
      IsMcfOptimal parallelFourSrc parallelFourTgt c u F₁ ∧
      IsMcfOptimal parallelFourSrc parallelFourTgt c u F₂ := by
  intro c u
  let F₁ : EuclideanSpace ℝ (Fin 3 × Fin 4) := (flowToMat (Fin 3) (Fin 4)).symm parallelFourMat1
  let F₂ : EuclideanSpace ℝ (Fin 3 × Fin 4) := (flowToMat (Fin 3) (Fin 4)).symm parallelFourMat2
  have hne : F₁ ≠ F₂ := fun heq ↦ by
    have h10 := congr_arg (fun F : EuclideanSpace ℝ (Fin 3 × Fin 4) ↦ F (1, 0)) heq
    dsimp [F₁, F₂, parallelFourMat1, parallelFourMat2] at h10; norm_num at h10
  have hF₁_opt : IsMcfOptimal parallelFourSrc parallelFourTgt c u F₁ := by
    obtain ⟨z01, z02, z10, z12, z20, z21⟩ := mcfFlowOp_parallelFour_apply F₁
    refine parallelFour_opt_of_vals ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i e; fin_cases i <;> fin_cases e <;> dsimp [F₁, parallelFourMat1] <;> norm_num
    · intro e; fin_cases e <;> simp only [Fin.sum_univ_three, F₁, flowToMat_symm_apply,
        parallelFourMat1, Matrix.of_apply] <;> norm_num
    · rw [z01]; dsimp [F₁, parallelFourMat1]; norm_num
    · rw [z02]; dsimp [F₁, parallelFourMat1]; norm_num
    · rw [z10]; dsimp [F₁, parallelFourMat1]; norm_num
    · rw [z12]; dsimp [F₁, parallelFourMat1]; norm_num
    · rw [z20]; dsimp [F₁, parallelFourMat1]; norm_num
    · rw [z21]; dsimp [F₁, parallelFourMat1]; norm_num
  have hF₂_opt : IsMcfOptimal parallelFourSrc parallelFourTgt c u F₂ := by
    obtain ⟨z01, z02, z10, z12, z20, z21⟩ := mcfFlowOp_parallelFour_apply F₂
    refine parallelFour_opt_of_vals ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i e; fin_cases i <;> fin_cases e <;> dsimp [F₂, parallelFourMat2] <;> norm_num
    · intro e; fin_cases e <;> simp only [Fin.sum_univ_three, F₂, flowToMat_symm_apply,
        parallelFourMat2, Matrix.of_apply] <;> norm_num
    · rw [z01]; dsimp [F₂, parallelFourMat2]; norm_num
    · rw [z02]; dsimp [F₂, parallelFourMat2]; norm_num
    · rw [z10]; dsimp [F₂, parallelFourMat2]; norm_num
    · rw [z12]; dsimp [F₂, parallelFourMat2]; norm_num
    · rw [z20]; dsimp [F₂, parallelFourMat2]; norm_num
    · rw [z21]; dsimp [F₂, parallelFourMat2]; norm_num
  exact ⟨F₁, F₂, hne, hF₁_opt, hF₂_opt⟩

/-- Shifted-log boundary counterexample utility on `Fin 3`:
`10 * log(s + 1)` on the 1-hop cycle arcs `(1, 0)`, `(2, 1)`, `(0, 2)` and `log(s + 1)` elsewhere.
-/
noncomputable def cycleThreeLogOneAdd (i j : Fin 3) (s : ℝ) : ℝ :=
  (if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then (10 : ℝ) else 1) *
    Real.log (s + 1)

private lemma cycleThreeLogOneAdd_props (i j : Fin 3) :
    StrictConcaveOn ℝ (Ioi 0) (cycleThreeLogOneAdd i j) ∧
      StrictMonoOn (cycleThreeLogOneAdd i j) (Ioi 0) ∧
      DifferentiableOn ℝ (cycleThreeLogOneAdd i j) (Ioi 0) := by
  have hw_pos : 0 <
      (if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then (10 : ℝ) else 1) := by
    split_ifs <;> norm_num
  refine ⟨⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩, fun x hx y hy hlt ↦ ?_, ?_⟩
  · have hlog := strictConcaveOn_log_Ioi.2 (by linarith [mem_Ioi.mp hx] : (0 : ℝ) < x + 1)
      (by linarith [mem_Ioi.mp hy] : (0 : ℝ) < y + 1) (fun h ↦ hxy (by linarith)) ha hb hab
    have hshift : a • (x + 1) + b • (y + 1) = (a • x + b • y) + 1 := by
      simp only [smul_eq_mul]; linear_combination hab
    rw [hshift] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hw_pos
    simp only [smul_eq_mul] at hmul
    rw [cycleThreeLogOneAdd, cycleThreeLogOneAdd, cycleThreeLogOneAdd]
    simp only [smul_eq_mul]; linarith
  · have hlog : Real.log (x + 1) < Real.log (y + 1) := Real.strictMonoOn_log
      (mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])) (mem_Ioi.mpr (by linarith [mem_Ioi.mp hy]))
      (by linarith)
    exact mul_lt_mul_of_pos_left hlog hw_pos
  · intro s hs
    have hadd : DifferentiableAt ℝ (fun t : ℝ ↦ t + 1) s :=
      (differentiableAt_id : DifferentiableAt ℝ id s).add (differentiableAt_const (1 : ℝ))
    exact ((DifferentiableAt.log hadd (by linarith [mem_Ioi.mp hs])).const_mul
      _).differentiableWithinAt

/-- Base circulation flow on the directed `3`-cycle (`0 → 1`, `1 → 2`, `2 → 0`). -/
noncomputable def cycleThreeBaseFlow : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  (flowToMat (Fin 3) (Fin 3)).symm <| Matrix.of fun i e ↦ if i = e + 1 then 1 else 0

/-- Feasible perturbation direction on the directed `3`-cycle. -/
noncomputable def cycleThreePertDir : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  (flowToMat (Fin 3) (Fin 3)).symm <| Matrix.of fun i e ↦
    if i = e + 1 then -1 else if i = e + 2 then 1 else 0

/-- Parametric feasible boundary-approaching flow on the directed `3`-cycle. -/
noncomputable def cycleThreeEpsFlow (ε : ℝ) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  cycleThreeBaseFlow + ε • cycleThreePertDir

private lemma mcfFlowOp_cycleThree_apply (Z : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (1, 0) = Z (1, 0) - Z (1, 2)
    ∧
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (2, 1) = Z (2, 1) - Z (2,
      0) ∧
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (0, 2) = Z (0, 2) - Z (0,
      1) ∧
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (2, 0) = Z (2, 0) - Z (2,
      2) ∧
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (0, 1) = Z (0, 1) - Z (0,
      0) ∧
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (1, 2) = Z (1, 2) - Z (1,
      1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [mcfFlowOp_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      flowToMat_apply, mcfIncMatrix_apply, DirectedGraph.cycleThreeSrc_apply,
      DirectedGraph.cycleThreeTgt_apply]
     norm_num [Fin.ext_iff, Fin.val_add]; ring)

private lemma cycleThreeEpsFlow_props {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    cycleThreeEpsFlow ε ∈ mcfFeasibleFlows (Fin 3) (Fin 3) (fun _ ↦ 1) ∧
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt (cycleThreeEpsFlow ε) ∈
        mcfTrafficDomain (Fin 3) ∧
      mcfUtility cycleThreeLogOneAdd
          (mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt (cycleThreeEpsFlow ε))
          =
        30 * Real.log (2 - 2 * ε) + 3 * Real.log (1 + ε) := by
  have hfeas : cycleThreeEpsFlow ε ∈ mcfFeasibleFlows (Fin 3) (Fin 3) (fun _ ↦ 1) := by
    refine ⟨fun i e ↦ ?_, fun e ↦ ?_⟩
    · fin_cases i <;> fin_cases e <;>
        simp [cycleThreeEpsFlow, cycleThreeBaseFlow, cycleThreePertDir] <;> linarith
    · fin_cases e <;>
        simp [cycleThreeEpsFlow, cycleThreeBaseFlow, cycleThreePertDir, Fin.sum_univ_three]
  obtain ⟨h10, h21, h02, h20, h01, h12⟩ := mcfFlowOp_cycleThree_apply (cycleThreeEpsFlow ε)
  have hT10 : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt
      (cycleThreeEpsFlow ε) (1, 0) = 1 - 2 * ε := by
    rw [h10]; simp [cycleThreeEpsFlow, cycleThreeBaseFlow, cycleThreePertDir]; ring
  have hT21 : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt
      (cycleThreeEpsFlow ε) (2, 1) = 1 - 2 * ε := by
    rw [h21]; simp [cycleThreeEpsFlow, cycleThreeBaseFlow, cycleThreePertDir]; ring
  have hT02 : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt
      (cycleThreeEpsFlow ε) (0, 2) = 1 - 2 * ε := by
    rw [h02]; simp [cycleThreeEpsFlow, cycleThreeBaseFlow, cycleThreePertDir]; ring
  have hT20 : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt
      (cycleThreeEpsFlow ε) (2, 0) = ε := by
    rw [h20]; simp [cycleThreeEpsFlow, cycleThreeBaseFlow, cycleThreePertDir]
  have hT01 : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt
      (cycleThreeEpsFlow ε) (0, 1) = ε := by
    rw [h01]; simp [cycleThreeEpsFlow, cycleThreeBaseFlow, cycleThreePertDir]
  have hT12 : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt
      (cycleThreeEpsFlow ε) (1, 2) = ε := by
    rw [h12]; simp [cycleThreeEpsFlow, cycleThreeBaseFlow, cycleThreePertDir]
  have hdom : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt
      (cycleThreeEpsFlow ε) ∈ mcfTrafficDomain (Fin 3) := fun i j hij ↦ by
    match i, j with
    | 1, 0 => rw [hT10]; linarith | 2, 1 => rw [hT21]; linarith
    | 0, 2 => rw [hT02]; linarith | 2, 0 => rw [hT20]; exact hε0
    | 0, 1 => rw [hT01]; exact hε0 | 1, 2 => rw [hT12]; exact hε0
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
  refine ⟨hfeas, hdom, ?_⟩
  rw [mcfUtility_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, zero_add, add_zero, one_ne_zero,
    zero_ne_one, (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]
  rw [hT01, hT02, hT10, hT12, hT20, hT21]; simp [cycleThreeLogOneAdd]; ring_nf

private lemma cycleThreeLogOneAdd_strict_lt_sup {Z : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hZ_feas : Z ∈ mcfFeasibleFlows (Fin 3) (Fin 3) (fun _ ↦ 1))
    (hZ_dom : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z ∈ mcfTrafficDomain
    (Fin 3)) :
    mcfUtility cycleThreeLogOneAdd
        (mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z) < 30 * Real.log 2 :=
        by
  set T := mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z
  obtain ⟨h10, h21, h02, h20, h01, h12⟩ := mcfFlowOp_cycleThree_apply Z
  have hT_e0 : T (1, 0) + T (1, 2) + T (2, 0) ≤ 1 := by
    have hcap0 : Z (0, 0) + Z (1, 0) + Z (2, 0) ≤ 1 := by
      simpa [Fin.sum_univ_three] using hZ_feas.2 0
    change mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (1, 0) +
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (1, 2) +
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (2, 0) ≤ 1
    linarith [h10, h12, h20, hZ_feas.1 0 0, hZ_feas.1 1 1, hZ_feas.1 2 2]
  have hT_e1 : T (2, 1) + T (2, 0) + T (0, 1) ≤ 1 := by
    have hcap1 : Z (0, 1) + Z (1, 1) + Z (2, 1) ≤ 1 := by
      simpa [Fin.sum_univ_three] using hZ_feas.2 1
    change mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (2, 1) +
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (2, 0) +
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (0, 1) ≤ 1
    linarith [h21, h20, h01, hZ_feas.1 0 0, hZ_feas.1 1 1, hZ_feas.1 2 2]
  have hT_e2 : T (0, 2) + T (0, 1) + T (1, 2) ≤ 1 := by
    have hcap2 : Z (0, 2) + Z (1, 2) + Z (2, 2) ≤ 1 := by
      simpa [Fin.sum_univ_three] using hZ_feas.2 2
    change mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (0, 2) +
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (0, 1) +
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt Z (1, 2) ≤ 1
    linarith [h02, h01, h12, hZ_feas.1 0 0, hZ_feas.1 1 1, hZ_feas.1 2 2]
  have hlog_half : ∀ s : ℝ, 0 < s → Real.log (s + 1) ≤ Real.log 2 + (s - 1) / 2 := fun s hs ↦ by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (s + 1) / 2)
    rw [Real.log_div (by linarith) (by norm_num)] at h1; linarith
  have hlog_lin : ∀ s : ℝ, 0 < s → Real.log (s + 1) ≤ s := fun s hs ↦ by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s + 1)]
  have hU : mcfUtility cycleThreeLogOneAdd T =
      10 * (Real.log (T (1, 0) + 1) + Real.log (T (2, 1) + 1) + Real.log (T (0, 2) + 1)) +
        (Real.log (T (2, 0) + 1) + Real.log (T (0, 1) + 1) + Real.log (T (1, 2) + 1)) := by
    simp [mcfUtility_def, Fin.sum_univ_three, cycleThreeLogOneAdd]; ring
  linarith [hlog_half (T (1, 0)) (hZ_dom 1 0 (by decide)),
    hlog_half (T (2, 1)) (hZ_dom 2 1 (by decide)), hlog_half (T (0, 2)) (hZ_dom 0 2 (by decide)),
    hlog_lin (T (2, 0)) (hZ_dom 2 0 (by decide)), hlog_lin (T (0, 1)) (hZ_dom 0 1 (by decide)),
    hlog_lin (T (1, 2)) (hZ_dom 1 2 (by decide)), hZ_dom 2 0 (by decide), hZ_dom 0 1 (by decide),
    hZ_dom 1 2 (by decide)]

/-- Sharpness of the Inada condition for superlevel compactness (`L185–188`): on the strongly
connected directed `3`-cycle with unit capacities and smooth strictly concave increasing utilities
`u_{ij}(s) = w_{ij} log(s + 1)`, the superlevel set `{F ∈ ℱ | K(F) ∈ 𝒯 ∧ r ≤ U(K(F))}` at the
uniform interior flow threshold `r = U(K(cycleThreeEpsFlow (1 / 3)))` fails to be compact. -/
theorem cycleThree_not_isCompact_mcfSuperlevel_logOneAdd :
    let r : ℝ := mcfUtility cycleThreeLogOneAdd
      (mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt (cycleThreeEpsFlow (1 /
      3)))
    (∀ i j : Fin 3, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (cycleThreeLogOneAdd i j) ∧
        StrictMonoOn (cycleThreeLogOneAdd i j) (Ioi 0) ∧
        DifferentiableOn ℝ (cycleThreeLogOneAdd i j) (Ioi 0)) ∧
      ¬ IsCompact {F ∈ mcfFeasibleFlows (Fin 3) (Fin 3) (fun _ ↦ 1) |
        mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt F ∈ mcfTrafficDomain (Fin
        3) ∧
        r ≤ mcfUtility cycleThreeLogOneAdd
          (mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt F)} := by
  intro r; refine ⟨fun i j _ ↦ cycleThreeLogOneAdd_props i j, fun hcomp ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
    {F ∈ mcfFeasibleFlows (Fin 3) (Fin 3) (fun _ ↦ 1) |
      mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt F ∈ mcfTrafficDomain (Fin 3)
      ∧
      r ≤ mcfUtility cycleThreeLogOneAdd
        (mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt F)}
  have hr_eq : r = 33 * Real.log (4 / 3) := by
    have hprops := cycleThreeEpsFlow_props (ε := 1 / 3) (by norm_num) (by norm_num)
    have hr' : r = 30 * Real.log (2 - 2 * (1 / 3)) + 3 * Real.log (1 + 1 / 3) := by
      dsimp [r]; exact hprops.2.2
    rw [hr', show (2 : ℝ) - 2 * (1 / 3) = 4 / 3 by norm_num,
      show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num]; ring
  have hpow : (33 : ℝ) * Real.log (4 / 3) ≤ 30 * Real.log (3 / 2) := by
    have h33 : (33 : ℝ) * Real.log (4 / 3) = 3 * Real.log ((4 / 3 : ℝ) ^ (11 : ℕ)) := by
      rw [Real.log_pow]; ring
    have h30 : (30 : ℝ) * Real.log (3 / 2) = 3 * Real.log ((3 / 2 : ℝ) ^ (10 : ℕ)) := by
      rw [Real.log_pow]; ring
    rw [h33, h30]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by norm_num)) (by norm_num)
  let seq : ℕ → EuclideanSpace ℝ (Fin 3 × Fin 3) := fun n ↦ cycleThreeEpsFlow (1 / ((n : ℝ) + 4))
  have hseq_mem : ∀ n : ℕ, seq n ∈ S := fun n ↦ by
    have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    have hε_half : (1 : ℝ) / ((n : ℝ) + 4) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    obtain ⟨hfeas, hdom, hU⟩ := cycleThreeEpsFlow_props hε0 hε_half
    refine ⟨hfeas, hdom, ?_⟩; rw [hU, hr_eq]
    have hε_le : 1 / ((n : ℝ) + 4) ≤ (1 : ℝ) / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog1 : Real.log (3 / 2) ≤ Real.log (2 - 2 * (1 / ((n : ℝ) + 4))) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog2 : 0 ≤ Real.log (1 + 1 / ((n : ℝ) + 4)) := Real.log_nonneg (by linarith)
    linarith
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto seq atTop (𝓝 cycleThreeBaseFlow) := by
    simpa [seq, cycleThreeEpsFlow] using tendsto_const_nhds.add (ht.smul_const cycleThreePertDir)
  have hF₀_mem : cycleThreeBaseFlow ∈ S :=
    hcomp.isClosed.mem_of_tendsto hlim (Eventually.of_forall hseq_mem)
  have hT20 : mcfFlowOp DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt
      cycleThreeBaseFlow (2, 0) = 0 := by
    rw [(mcfFlowOp_cycleThree_apply cycleThreeBaseFlow).2.2.2.1]; simp [cycleThreeBaseFlow]
  exact absurd (hF₀_mem.2.1 2 0 (by decide)) (by rw [hT20]; exact lt_irrefl 0)

/-- Sharpness of the Inada condition for existence (`L188`): on the strongly connected directed
`3`-cycle with unit capacities and smooth strictly concave increasing utilities
`u_{ij}(s) = w_{ij} log(s + 1)`, no flow matrix satisfies `Papers.arxiv_2501_17996.IsMcfOptimal`.
-/
theorem cycleThree_not_exists_isMcfOptimal_logOneAdd :
    (∀ i j : Fin 3, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (cycleThreeLogOneAdd i j) ∧
        StrictMonoOn (cycleThreeLogOneAdd i j) (Ioi 0) ∧
        DifferentiableOn ℝ (cycleThreeLogOneAdd i j) (Ioi 0)) ∧
      ¬ ∃ F : EuclideanSpace ℝ (Fin 3 × Fin 3),
        IsMcfOptimal DirectedGraph.cycleThreeSrc DirectedGraph.cycleThreeTgt (fun _ ↦ 1)
          cycleThreeLogOneAdd F := by
  refine ⟨fun i j _ ↦ cycleThreeLogOneAdd_props i j, ?_⟩; rintro ⟨F, hF⟩
  have hlt := cycleThreeLogOneAdd_strict_lt_sup hF.1 hF.2.1
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (2 - 2 * (1 / ((n : ℝ) + 4)))) atTop (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp (by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul ht))
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / ((n : ℝ) + 4))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (x := (1 : ℝ)) (by norm_num)).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht)
  have hlim : Tendsto (fun n : ℕ ↦ 30 * Real.log (2 - 2 * (1 / ((n : ℝ) + 4))) +
      3 * Real.log (1 + 1 / ((n : ℝ) + 4))) atTop (𝓝 (30 * Real.log 2)) := by
    simpa using ((tendsto_const_nhds (x := (30 : ℝ))).mul h1).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul h2)
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds hlt)).exists
  have hε_half : (1 : ℝ) / ((n : ℝ) + 4) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hfeas, hdom, hU⟩ := cycleThreeEpsFlow_props (by positivity) hε_half
  have hle := hF.2.2 (cycleThreeEpsFlow (1 / ((n : ℝ) + 4))) hfeas hdom; linarith

end Witnesses

end Papers.arxiv_2501_17996
