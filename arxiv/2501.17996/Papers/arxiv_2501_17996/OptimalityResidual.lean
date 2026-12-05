module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fangzhao Zhang, Stephen Boyd, "Solving Large Multicommodity Network Flow Problems on GPUs",
arXiv:2501.17996 (dated 2025-04-03), https://arxiv.org/abs/2501.17996. Original paper copyright
(c) 2025 Fangzhao Zhang and Stephen Boyd, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_17996.McfExistence

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MCF First-Order Optimality Conditions, Projection Characterization, and Residual
(arXiv:2501.17996)

Formalization of the objective gradient `G = ∇_F (-U)(-F Aᵀ) = U' A`, the variational first-order
optimality condition on the closure `ℱ̃ = ℱ ∩ {F | -F Aᵀ ∈ closure 𝒯}`, the projection-based
optimality characterization via `Π`, and the closed-form optimality residual `r(Q)` from Fangzhao
Zhang and Stephen Boyd, *Solving Large Multicommodity Network Flow Problems on GPUs*
(`arXiv:2501.17996`, dated 2025-04-03), Section 1.2 (`L209–275`).

## Main declarations

- **Objective gradient**: `Papers.arxiv_2501_17996.mcfTrafficNegGrad`,
  `Papers.arxiv_2501_17996.mcfFlowGrad`, `Papers.arxiv_2501_17996.mcfFlowGrad_eq_adjoint`,
  `Papers.arxiv_2501_17996.flowToMat_mcfFlowGrad_apply`,
  `Papers.arxiv_2501_17996.inner_sub_mcfFlowGrad_eq_trace`,
  `Papers.arxiv_2501_17996.hasFDerivAt_neg_mcfUtility_comp_mcfFlowOp`.
- **Variational & projection optimality**:
  `Papers.arxiv_2501_17996.dense_inter_mcfTrafficDomain_mcfFeasibleClosure`,
  `Papers.arxiv_2501_17996.isMcfOptimal_iff_inner_grad_nonneg`,
  `Papers.arxiv_2501_17996.isMcfOptimal_iff_inner_grad_nonneg_feasible`,
  `Papers.arxiv_2501_17996.inner_sub_mcfFlowProj_nonneg_of_mem_mcfFeasibleClosure`,
  `Papers.arxiv_2501_17996.isMcfOptimal_of_mcfFlowProj_grad_eq_smul`,
  `Papers.arxiv_2501_17996.exists_proj_grad_eq_smul_of_isMcfOptimal`.
- **Optimality residual**: `Papers.arxiv_2501_17996.mcfOptResidual`,
  `Papers.arxiv_2501_17996.mcfOptResidual_of_mem_mcfTrafficDomain`,
  `Papers.arxiv_2501_17996.mcfOptResidual_of_notMem_mcfTrafficDomain`,
  `Papers.arxiv_2501_17996.mcfOptResidual_nonneg`,
  `Papers.arxiv_2501_17996.mcfOptResidual_le_norm_sq`,
  `Papers.arxiv_2501_17996.mcfOptResidual_eq_zero_iff_exists_smul`,
  `Papers.arxiv_2501_17996.isMcfOptimal_of_mcfOptResidual_eq_zero`,
  `Papers.arxiv_2501_17996.isMcfOptimal_iff_exists_mcfOptResidual_eq_zero`,
  `Papers.arxiv_2501_17996.bidirectedTwo_mcfOptResidual_witness`.

## Source correspondence

Anchored to `flow_paper.tex` (`arXiv:2501.17996`, dated
2025-04-03):

- Section 1.2 (`L210–228`): `mcfTrafficNegGrad`, `mcfFlowGrad`,
  `hasFDerivAt_neg_mcfUtility_comp_mcfFlowOp`, `isMcfOptimal_iff_inner_grad_nonneg`.
- Section 1.2 (`L229–253`): `inner_sub_mcfFlowProj_nonneg_of_mem_mcfFeasibleClosure`,
  `isMcfOptimal_of_mcfFlowProj_grad_eq_smul`, `exists_proj_grad_eq_smul_of_isMcfOptimal`.
- Section 1.2 (`L254–275`): `mcfOptResidual`,
  `mcfOptResidual_of_mem_mcfTrafficDomain`, `mcfOptResidual_of_notMem_mcfTrafficDomain`,
  `mcfOptResidual_eq_zero_iff_exists_smul`, `isMcfOptimal_of_mcfOptResidual_eq_zero`,
  `isMcfOptimal_iff_exists_mcfOptResidual_eq_zero`, `bidirectedTwo_mcfOptResidual_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2501_17996

/-! ### 1. Objective Gradient `G = ∇_F (-U)(-F Aᵀ) = U' A` -/

section Gradient

/-- Traffic-space gradient `∇_T (-U)(T)` with entries `-u'_{ij}(T_{ij})` for `i ≠ j` and `0` on
the diagonal. -/
noncomputable def mcfTrafficNegGrad {V : Type*} [DecidableEq V] (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) : EuclideanSpace ℝ (V × V) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then 0 else -deriv (u p.1 p.2) (T p)
theorem mcfTrafficNegGrad_def {V : Type*} [DecidableEq V] (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) :
    mcfTrafficNegGrad u T =
      WithLp.toLp 2 fun p ↦ if p.1 = p.2 then 0 else -deriv (u p.1 p.2) (T p) := rfl
@[simp, grind =] theorem mcfTrafficNegGrad_apply_self {V : Type*} [DecidableEq V]
    (u : V → V → ℝ → ℝ) (T : EuclideanSpace ℝ (V × V)) (i : V) :
    mcfTrafficNegGrad u T (i, i) = 0 := ite_eq_left rfl
@[simp, grind =] theorem mcfTrafficNegGrad_apply_ne {V : Type*} [DecidableEq V]
    (u : V → V → ℝ → ℝ) (T : EuclideanSpace ℝ (V × V)) {i j : V} (hij : i ≠ j) :
    mcfTrafficNegGrad u T (i, j) = -deriv (u i j) (T (i, j)) := ite_eq_right hij

/-- Flow-space gradient `G = ∇_F (-U)(-F Aᵀ) = U' A`, where `U'_{ij} = u'_{ij}((-F Aᵀ)_{ij})` for
`i ≠ j` and `U'_{ii} = 0`. -/
noncomputable def mcfFlowGrad {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (u : V → V → ℝ → ℝ) (F : EuclideanSpace ℝ (V × E)) :
    EuclideanSpace ℝ (V × E) :=
  (flowToMat V E).symm
    (-(trafficToMat V (mcfTrafficNegGrad u (mcfFlowOp src tgt F)) * mcfIncMatrix src tgt))
theorem mcfFlowGrad_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (u : V → V → ℝ → ℝ) (F : EuclideanSpace ℝ (V × E)) :
    mcfFlowGrad src tgt u F = (flowToMat V E).symm
      (-(trafficToMat V (mcfTrafficNegGrad u (mcfFlowOp src tgt F)) * mcfIncMatrix src tgt)) := rfl

/-- Adjoint representation `G = K†(∇_T (-U)(K(F)))`. -/
theorem mcfFlowGrad_eq_adjoint {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (u : V → V → ℝ → ℝ) (F : EuclideanSpace ℝ (V × E)) :
    mcfFlowGrad src tgt u F =
      ContinuousLinearMap.adjoint (mcfFlowOp src tgt)
        (mcfTrafficNegGrad u (mcfFlowOp src tgt F)) := by
  rw [mcfFlowGrad_def, mcfFlowOp_adjoint]

/-- Entrywise formula `(G)_{ie} = ∑_{j ≠ i} u'_{ij}((-F Aᵀ)_{ij}) A_{je}`. -/
theorem flowToMat_mcfFlowGrad_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (u : V → V → ℝ → ℝ) (F : EuclideanSpace ℝ (V × E)) (i : V) (e : E) :
    flowToMat V E (mcfFlowGrad src tgt u F) i e =
      ∑ j ∈ Finset.univ.erase i,
        deriv (u i j) (mcfFlowOp src tgt F (i, j)) * mcfIncMatrix src tgt j e := by
  rw [mcfFlowGrad_def, (flowToMat V E).apply_symm_apply]
  simp only [Matrix.neg_apply, Matrix.mul_apply, trafficToMat_apply, ← Finset.sum_neg_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [mcfTrafficNegGrad_apply_self, zero_mul, neg_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [mcfTrafficNegGrad_apply_ne u _ hij, neg_mul, neg_neg]

/-- Matrix trace expression `inner ℝ (Z - F) G = Tr((Z - F)ᵀ G)`. -/
theorem inner_sub_mcfFlowGrad_eq_trace {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (u : V → V → ℝ → ℝ) (Z F : EuclideanSpace ℝ (V × E)) :
    inner ℝ (Z - F) (mcfFlowGrad src tgt u F) =
      Matrix.trace ((flowToMat V E (Z - F))ᵀ * flowToMat V E (mcfFlowGrad src tgt u F)) := by
  rw [inner_flowToMat]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Fréchet derivative of `Z ↦ -U(K(Z))` at an interior traffic point `K(F) ∈ 𝒯`. -/
theorem hasFDerivAt_neg_mcfUtility_comp_mcfFlowOp {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) {u : V → V → ℝ → ℝ} {F : EuclideanSpace ℝ (V × E)}
    (hdiff : ∀ i j, i ≠ j → DifferentiableAt ℝ (u i j) (mcfFlowOp src tgt F (i, j))) :
    HasFDerivAt (fun Z ↦ -mcfUtility u (mcfFlowOp src tgt Z))
      (innerSL ℝ (mcfFlowGrad src tgt u F)) F := by
  let projCoord : V × V → EuclideanSpace ℝ (V × E) →L[ℝ] ℝ := fun p ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V × V ↦ ℝ) p).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V × V ↦ ℝ)).toContinuousLinearMap).comp
      (mcfFlowOp src tgt)
  have hcoord : ∀ p : V × V, p ∈ (Finset.univ : Finset V).offDiag →
      HasFDerivAt (fun Z : EuclideanSpace ℝ (V × E) ↦ -u p.1 p.2 (mcfFlowOp src tgt Z p))
        ((-deriv (u p.1 p.2) (mcfFlowOp src tgt F p)) • projCoord p) F := fun p hp ↦ by
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hK : HasFDerivAt (fun Z : EuclideanSpace ℝ (V × E) ↦ mcfFlowOp src tgt Z p)
        (projCoord p) F := (projCoord p).hasFDerivAt
    have hu_deriv : HasDerivAt (u p.1 p.2) (deriv (u p.1 p.2) (mcfFlowOp src tgt F p))
        (mcfFlowOp src tgt F p) := (hdiff p.1 p.2 hpne).hasDerivAt
    simpa [Function.comp_def] using (hu_deriv.neg.comp_hasFDerivAt F hK)
  have hsum : HasFDerivAt
      (fun Z : EuclideanSpace ℝ (V × E) ↦
        ∑ p ∈ (Finset.univ : Finset V).offDiag, -u p.1 p.2 (mcfFlowOp src tgt Z p))
      (∑ p ∈ (Finset.univ : Finset V).offDiag,
        (-deriv (u p.1 p.2) (mcfFlowOp src tgt F p)) • projCoord p) F :=
    HasFDerivAt.fun_sum fun p hp ↦ hcoord p hp
  have hfn_eq : (fun Z : EuclideanSpace ℝ (V × E) ↦
      ∑ p ∈ (Finset.univ : Finset V).offDiag, -u p.1 p.2 (mcfFlowOp src tgt Z p)) =
      (fun Z ↦ -mcfUtility u (mcfFlowOp src tgt Z)) := funext fun Z ↦ by
    rw [mcfUtility_eq_sum_offDiag, Finset.sum_neg_distrib]
  have hlin_eq : (∑ p ∈ (Finset.univ : Finset V).offDiag,
      (-deriv (u p.1 p.2) (mcfFlowOp src tgt F p)) • projCoord p) =
      innerSL ℝ (mcfFlowGrad src tgt u F) := by
    ext H
    rw [innerSL_apply_apply, mcfFlowGrad_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [sum_apply, smul_apply, projCoord,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hdiag_zero : ∀ p ∈ (Finset.univ : Finset (V × V)),
        p ∉ (Finset.univ : Finset V).offDiag →
          mcfFlowOp src tgt H p * mcfTrafficNegGrad u (mcfFlowOp src tgt F) p = 0 := fun p _ hp ↦ by
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, not_not] at hp
      have hp_eq : p = (p.1, p.1) := Prod.ext rfl hp.symm
      rw [hp_eq, mcfTrafficNegGrad_apply_self, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) hdiag_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    rw [mcfTrafficNegGrad_apply_ne u _ hpne, mul_comm]
  rw [hfn_eq, hlin_eq] at hsum
  exact hsum

end Gradient

/-! ### 2. Variational First-Order Optimality and Projection Characterization -/

section Optimality

/-- Every point in `ℱ̃` is a limit of strictly interior feasible flows in `ℱ ∩ K⁻¹(𝒯)` whenever at
least one strictly interior feasible flow exists. -/
theorem dense_inter_mcfTrafficDomain_mcfFeasibleClosure {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ}
    (hint : ∃ F₀ ∈ mcfFeasibleFlows V E c, mcfFlowOp src tgt F₀ ∈ mcfTrafficDomain V)
    {Z : EuclideanSpace ℝ (V × E)} (hZ : Z ∈ mcfFeasibleClosure src tgt c) :
    ∃ seq : ℕ → EuclideanSpace ℝ (V × E),
      (∀ n, seq n ∈ mcfFeasibleFlows V E c ∧ mcfFlowOp src tgt (seq n) ∈ mcfTrafficDomain V) ∧
      Tendsto seq atTop (𝓝 Z) := by
  obtain ⟨F₀, hF₀_feas, hF₀_dom⟩ := hint
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht0 : ∀ n, 0 < t n := fun _ ↦ by dsimp [t]; positivity
  have ht1 : ∀ n, t n < 1 := fun n ↦ by
    dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let seq : ℕ → EuclideanSpace ℝ (V × E) := fun n ↦ (1 - t n) • Z + t n • F₀
  refine ⟨seq, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · exact convex_mcfFeasibleFlows c hZ.1 hF₀_feas (by linarith [ht1 n]) (ht0 n).le (by ring)
  · intro i j hij
    have hZ_cl := hZ.2
    rw [closure_mcfTrafficDomain] at hZ_cl
    simp only [seq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [ht1 n]) (hZ_cl i j hij))
      (mul_pos (ht0 n) (hF₀_dom i j hij))
  · have ht_lim : Tendsto t atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n ↦ (1 - t n) • Z) atTop (𝓝 Z) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).smul_const Z
    have h2 : Tendsto (fun n ↦ t n • F₀) atTop (𝓝 0) := by
      simpa using ht_lim.smul_const F₀
    simpa [seq] using h1.add h2

/-- First-order variational optimality condition (`L219–227`): under concavity and differentiability
of `u_{ij}` on `(0, ∞)`, `F` is optimal iff `F ∈ ℱ`, `-F Aᵀ ∈ 𝒯`, and `⟪Z - F, G⟫ ≥ 0` for all
`Z ∈ ℱ̃`. -/
theorem isMcfOptimal_iff_inner_grad_nonneg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src tgt : E → V} {c : E → ℝ} {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {F : EuclideanSpace ℝ (V × E)} :
    IsMcfOptimal src tgt c u F ↔
      F ∈ mcfFeasibleFlows V E c ∧ mcfFlowOp src tgt F ∈ mcfTrafficDomain V ∧
        ∀ Z ∈ mcfFeasibleClosure src tgt c, 0 ≤ inner ℝ (Z - F) (mcfFlowGrad src tgt u F) := by
  have hdiffAt : ∀ {H : EuclideanSpace ℝ (V × E)}, mcfFlowOp src tgt H ∈ mcfTrafficDomain V →
      ∀ i j, i ≠ j → DifferentiableAt ℝ (u i j) (mcfFlowOp src tgt H (i, j)) := fun hH i j hij ↦
    (hu_diff i j hij).differentiableAt (isOpen_Ioi.mem_nhds (hH i j hij))
  refine ⟨fun ⟨hF_feas, hF_dom, hF_max⟩ ↦ ⟨hF_feas, hF_dom, fun Z hZ ↦ ?_⟩,
    fun ⟨hF_feas, hF_dom, hgrad⟩ ↦ ⟨hF_feas, hF_dom, fun Z hZ_feas hZ_dom ↦ ?_⟩⟩
  · obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
      dense_inter_mcfTrafficDomain_mcfFeasibleClosure ⟨F, hF_feas, hF_dom⟩ hZ
    have hseq_inner : ∀ n, 0 ≤ inner ℝ (seq n - F) (mcfFlowGrad src tgt u F) := fun n ↦ by
      set W := seq n
      have hW_feas := (hseq_mem n).1
      have hW_dom := (hseq_mem n).2
      let γ : ℝ → EuclideanSpace ℝ (V × E) := fun t ↦ F + t • (W - F)
      have hγ_deriv : HasDerivAt γ (W - F) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (W - F)).const_add F
      have hfderiv := hasFDerivAt_neg_mcfUtility_comp_mcfFlowOp src tgt (hdiffAt hF_dom)
      have h0 : γ 0 = F := by simp [γ]
      rw [← h0] at hfderiv
      have hcomp : HasDerivAt (fun t : ℝ ↦ -mcfUtility u (mcfFlowOp src tgt (γ t)))
          (inner ℝ (mcfFlowGrad src tgt u (γ 0)) (W - F)) 0 := by
        simpa [Function.comp_def, innerSL_apply_apply] using hfderiv.comp_hasDerivAt 0 hγ_deriv
      rw [h0] at hcomp
      have hnonneg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
          0 ≤ -mcfUtility u (mcfFlowOp src tgt (γ t)) - (-mcfUtility u (mcfFlowOp src tgt (γ 0)))
          := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
        have hγ_eq : γ t = (1 - t) • F + t • W := by dsimp [γ]; module
        have hγ_feas : γ t ∈ mcfFeasibleFlows V E c := by
          rw [hγ_eq]
          exact convex_mcfFeasibleFlows c hF_feas hW_feas (by linarith) ht0.le (by ring)
        have hγ_dom : mcfFlowOp src tgt (γ t) ∈ mcfTrafficDomain V := by
          rw [hγ_eq, map_add, map_smul, map_smul]
          exact convex_mcfTrafficDomain V hF_dom hW_dom (by linarith) ht0.le (by ring)
        rw [h0]
        linarith [hF_max (γ t) hγ_feas hγ_dom]
      have hslope : Tendsto
          (fun t : ℝ ↦ t⁻¹ • (-mcfUtility u (mcfFlowOp src tgt (γ t)) -
            (-mcfUtility u (mcfFlowOp src tgt (γ 0))))) (𝓝[>] 0)
          (𝓝 (inner ℝ (W - F) (mcfFlowGrad src tgt u F))) := by
        rw [real_inner_comm]
        simpa [slope_def_field, div_eq_inv_mul] using
          hcomp.tendsto_slope_zero.mono_left
            (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
      refine ge_of_tendsto hslope ?_
      filter_upwards [hnonneg_ev, self_mem_nhdsWithin] with t ht_diff ht_pos
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) ht_diff
    have hcont : Continuous (fun W : EuclideanSpace ℝ (V × E) ↦
        inner ℝ (W - F) (mcfFlowGrad src tgt u F)) :=
      (continuous_id.sub continuous_const).inner continuous_const
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hseq_lim) (Eventually.of_forall hseq_inner)
  · have hZ_cl : Z ∈ mcfFeasibleClosure src tgt c := ⟨hZ_feas, subset_closure hZ_dom⟩
    have hinner := hgrad Z hZ_cl
    have hK_conv : Convex ℝ {W : EuclideanSpace ℝ (V × E) |
        mcfFlowOp src tgt W ∈ mcfTrafficDomain V} :=
      (convex_mcfTrafficDomain V).linear_preimage (mcfFlowOp src tgt).toLinearMap
    have hnegU_conv : ConvexOn ℝ {W : EuclideanSpace ℝ (V × E) |
        mcfFlowOp src tgt W ∈ mcfTrafficDomain V}
        (fun W ↦ -mcfUtility u (mcfFlowOp src tgt W)) := by
      refine ⟨hK_conv, fun W₁ h₁ W₂ h₂ a b ha hb hab ↦ ?_⟩
      have hc := (concaveOn_mcfUtility hu_conc).2 h₁ h₂ ha hb hab
      rw [← map_smul, ← map_smul, ← map_add] at hc
      simp only [smul_eq_mul] at hc ⊢
      linarith
    have hfderiv := hasFDerivAt_neg_mcfUtility_comp_mcfFlowOp src tgt (hdiffAt hF_dom)
    have hdiff_quot : Tendsto
        (fun t : ℝ ↦ (-mcfUtility u (mcfFlowOp src tgt (F + t • (Z - F))) -
          (-mcfUtility u (mcfFlowOp src tgt F))) / t) (𝓝[>] 0)
        (𝓝 (inner ℝ (Z - F) (mcfFlowGrad src tgt u F))) := by
      let γ : ℝ → EuclideanSpace ℝ (V × E) := fun t ↦ F + t • (Z - F)
      have hγ_deriv : HasDerivAt γ (Z - F) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (Z - F)).const_add F
      have h0 : γ 0 = F := by simp [γ]
      rw [← h0] at hfderiv
      have hcomp : HasDerivAt (fun t : ℝ ↦ -mcfUtility u (mcfFlowOp src tgt (γ t)))
          (inner ℝ (mcfFlowGrad src tgt u (γ 0)) (Z - F)) 0 := by
        simpa [Function.comp_def, innerSL_apply_apply] using hfderiv.comp_hasDerivAt 0 hγ_deriv
      rw [h0] at hcomp
      rw [real_inner_comm]
      simpa [γ, h0, slope_def_field, div_eq_inv_mul] using
        hcomp.tendsto_slope_zero.mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
    have hle_quot : inner ℝ (Z - F) (mcfFlowGrad src tgt u F) ≤
        -mcfUtility u (mcfFlowOp src tgt Z) - (-mcfUtility u (mcfFlowOp src tgt F)) := by
      refine le_of_tendsto hdiff_quot ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
      have hcomb : F + t • (Z - F) = (1 - t) • F + t • Z := by module
      have ha : 0 ≤ 1 - t := by linarith
      have hab : (1 - t) + t = 1 := by ring
      have hconv_step := hnegU_conv.2 hF_dom hZ_dom ha ht0.le hab
      rw [← hcomb] at hconv_step
      simp only [smul_eq_mul] at hconv_step
      rw [div_le_iff₀ ht0]
      linarith
    linarith

/-- Variational optimality inequality extended to all `Z ∈ ℱ` (using openness of `𝒯` around
`K(F)`). -/
theorem isMcfOptimal_iff_inner_grad_nonneg_feasible {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {F : EuclideanSpace ℝ (V × E)} :
    IsMcfOptimal src tgt c u F ↔
      F ∈ mcfFeasibleFlows V E c ∧ mcfFlowOp src tgt F ∈ mcfTrafficDomain V ∧
        ∀ Z ∈ mcfFeasibleFlows V E c, 0 ≤ inner ℝ (Z - F) (mcfFlowGrad src tgt u F) := by
  rw [isMcfOptimal_iff_inner_grad_nonneg hu_conc hu_diff]
  refine ⟨fun ⟨hF_feas, hF_dom, hgrad⟩ ↦ ⟨hF_feas, hF_dom, fun Z hZ ↦ ?_⟩,
    fun ⟨hF_feas, hF_dom, hgrad⟩ ↦ ⟨hF_feas, hF_dom, fun Z hZ ↦ hgrad Z hZ.1⟩⟩
  let γ : ℝ → EuclideanSpace ℝ (V × E) := fun t ↦ (1 - t) • F + t • Z
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hopen : IsOpen {t : ℝ | mcfFlowOp src tgt (γ t) ∈ mcfTrafficDomain V} :=
    (isOpen_mcfTrafficDomain V).preimage ((mcfFlowOp src tgt).continuous.comp hγ_cont)
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | mcfFlowOp src tgt (γ t) ∈ mcfTrafficDomain V} := by
    simpa [γ] using hF_dom
  have hmem1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ⟨ht0, ht1⟩, ht_dom⟩ :=
    (hmem1.and (nhdsWithin_le_nhds (hopen.mem_nhds h0_mem))).exists
  have ht_feas : γ t ∈ mcfFeasibleFlows V E c :=
    convex_mcfFeasibleFlows c hF_feas hZ (by linarith) ht0.le (by ring)
  have hsub : γ t - F = t • (Z - F) := by dsimp [γ]; module
  have hnonneg := hgrad (γ t) ⟨ht_feas, subset_closure ht_dom⟩
  rw [hsub, inner_smul_left, RCLike.conj_to_real] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg ht0

/-- Variational inequality for `F = Π(Q)` over `ℱ̃` whenever `∀ e, 0 ≤ c e` (`L233–238`). -/
theorem inner_sub_mcfFlowProj_nonneg_of_mem_mcfFeasibleClosure {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] {src tgt : E → V} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e)
    (Q : EuclideanSpace ℝ (V × E)) {Z : EuclideanSpace ℝ (V × E)}
    (hZ : Z ∈ mcfFeasibleClosure src tgt c) :
    0 ≤ inner ℝ (Z - mcfFlowProj c Q) (mcfFlowProj c Q - Q) := by
  have hobtuse := inner_sub_mcfFlowProj_nonpos hc Q hZ.1
  have hswap : inner ℝ (Z - mcfFlowProj c Q) (mcfFlowProj c Q - Q) =
      -inner ℝ (Q - mcfFlowProj c Q) (Z - mcfFlowProj c Q) := by
    rw [real_inner_comm, ← neg_sub Q (mcfFlowProj c Q), inner_neg_left]
  linarith

/-- Sufficient projection-gradient optimality condition (`L239–246`): if `F = Π(Q)`, `-F Aᵀ ∈ 𝒯`,
and `G = γ (F - Q)` for some `γ ≥ 0`, then `F` is optimal. -/
theorem isMcfOptimal_of_mcfFlowProj_grad_eq_smul {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {Q : EuclideanSpace ℝ (V × E)}
    (hdom : mcfFlowOp src tgt (mcfFlowProj c Q) ∈ mcfTrafficDomain V)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgrad : mcfFlowGrad src tgt u (mcfFlowProj c Q) = γ • (mcfFlowProj c Q - Q)) :
    IsMcfOptimal src tgt c u (mcfFlowProj c Q) := by
  rw [isMcfOptimal_iff_inner_grad_nonneg hu_conc hu_diff]
  refine ⟨mcfFlowProj_mem hc Q, hdom, fun Z hZ ↦ ?_⟩
  rw [hgrad, inner_smul_right]
  exact mul_nonneg hγ (inner_sub_mcfFlowProj_nonneg_of_mem_mcfFeasibleClosure hc Q hZ)

/-- Necessary projection-gradient representation (`L247–252`): if `F` is optimal, then `F = Π(Q)`,
`-F Aᵀ ∈ 𝒯`, and `G = γ (F - Q)` with `γ = 1` and `Q = F - G`. -/
theorem exists_proj_grad_eq_smul_of_isMcfOptimal {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {F : EuclideanSpace ℝ (V × E)} (hopt : IsMcfOptimal src tgt c u F) :
    ∃ (Q : EuclideanSpace ℝ (V × E)) (γ : ℝ),
      0 ≤ γ ∧ F = mcfFlowProj c Q ∧ mcfFlowOp src tgt F ∈ mcfTrafficDomain V ∧
        mcfFlowGrad src tgt u F = γ • (F - Q) := by
  obtain ⟨hF_feas, hF_dom, hgrad⟩ :=
    (isMcfOptimal_iff_inner_grad_nonneg_feasible hu_conc hu_diff).mp hopt
  let Q : EuclideanSpace ℝ (V × E) := F - mcfFlowGrad src tgt u F
  refine ⟨Q, 1, zero_le_one, ?_, hF_dom, ?_⟩
  · refine (eq_mcfFlowProj_iff hc).mpr ⟨hF_feas, fun Z hZ ↦ ?_⟩
    have hQF : Q - F = -mcfFlowGrad src tgt u F := by simp [Q]
    rw [hQF, inner_neg_left, real_inner_comm]
    linarith [hgrad Z hZ]
  · simp [Q]

end Optimality

/-! ### 3. Closed-Form Optimality Residual `r(Q)` -/

section Residual

private lemma sInf_ray_sq_of_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G D : H} (hD : D ≠ 0) (hGD : 0 ≤ inner ℝ G D) :
    sInf {r : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ‖G - γ • D‖ ^ 2} =
      ‖G‖ ^ 2 - (inner ℝ G D) ^ 2 / ‖D‖ ^ 2 := by
  have hD_pos : 0 < ‖D‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hD)
  let γStar : ℝ := inner ℝ G D / ‖D‖ ^ 2
  have hγStar_nonneg : 0 ≤ γStar := div_nonneg hGD hD_pos.le
  have hval : ‖G - γStar • D‖ ^ 2 = ‖G‖ ^ 2 - (inner ℝ G D) ^ 2 / ‖D‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγStar_nonneg, inner_smul_right]
    dsimp [γStar]
    field_simp [hD_pos.ne']
    ring
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun r ⟨γ, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨γStar, hγStar_nonneg, hval.symm⟩
  · refine le_csInf ⟨‖G‖ ^ 2, 0, le_rfl, by simp⟩ fun r ⟨γ, hγ, hr⟩ ↦ ?_
    rw [hr, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, inner_smul_right]
    have hsq : 0 ≤ ‖D‖ ^ 2 * (γ - inner ℝ G D / ‖D‖ ^ 2) ^ 2 :=
      mul_nonneg hD_pos.le (sq_nonneg _)
    have hid : ‖G‖ ^ 2 - 2 * (γ * inner ℝ G D) + γ ^ 2 * ‖D‖ ^ 2 -
        (‖G‖ ^ 2 - (inner ℝ G D) ^ 2 / ‖D‖ ^ 2) =
        ‖D‖ ^ 2 * (γ - inner ℝ G D / ‖D‖ ^ 2) ^ 2 := by
      field_simp [hD_pos.ne']
      ring
    linarith

private lemma sInf_ray_sq_of_zero_or_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G D : H} (hcase : D = 0 ∨ inner ℝ G D < 0) :
    sInf {r : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ‖G - γ • D‖ ^ 2} = ‖G‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun r ⟨γ, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨0, le_rfl, by simp⟩
  · refine le_csInf ⟨‖G‖ ^ 2, 0, le_rfl, by simp⟩ fun r ⟨γ, hγ, hr⟩ ↦ ?_
    rw [hr]
    rcases hcase with rfl | hneg
    · simp
    · rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, inner_smul_right]
      have hterm2 : 0 ≤ γ ^ 2 * ‖D‖ ^ 2 := by positivity
      nlinarith

/-- Optimality residual `r(Q)` (`L254–275`): `min_{γ ≥ 0} ‖G - γ (F - Q)‖_F^2` when `-F Aᵀ ∈ 𝒯`
(with `F = Π(Q)` and `G = ∇_F (-U)(-F Aᵀ)`), and `⊤` (`∞`) otherwise. -/
noncomputable def mcfOptResidual {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (Q : EuclideanSpace ℝ (V × E)) : EReal :=
  let F := mcfFlowProj c Q
  let G := mcfFlowGrad src tgt u F
  @dite _ (mcfFlowOp src tgt F ∈ mcfTrafficDomain V) (Classical.propDecidable _)
    (fun _ ↦ ((sInf {r : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ r = ‖G - γ • (F - Q)‖ ^ 2} : ℝ) : EReal))
    (fun _ ↦ ⊤)

/-- Explicit closed-form residual formula (`\eqref{e-res}`, `L268–271`) when `-Π(Q) Aᵀ ∈ 𝒯`. -/
theorem mcfOptResidual_of_mem_mcfTrafficDomain {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    {Q : EuclideanSpace ℝ (V × E)}
    (hdom : mcfFlowOp src tgt (mcfFlowProj c Q) ∈ mcfTrafficDomain V) :
    let F := mcfFlowProj c Q
    let G := mcfFlowGrad src tgt u F
    mcfOptResidual src tgt c u Q =
      if F ≠ Q ∧ 0 ≤ inner ℝ G (F - Q) then
        ((‖G‖ ^ 2 - (inner ℝ G (F - Q)) ^ 2 / ‖F - Q‖ ^ 2 : ℝ) : EReal)
      else
        ((‖G‖ ^ 2 : ℝ) : EReal) := by
  intro F G
  dsimp only [mcfOptResidual]
  rw [dite_eq_left hdom]
  split_ifs with hbranch
  · rw [sInf_ray_sq_of_pos (sub_ne_zero.mpr hbranch.1) hbranch.2]
  · have hcase : F - Q = 0 ∨ inner ℝ G (F - Q) < 0 := by
      by_cases hFQ : F = Q
      · exact Or.inl (sub_eq_zero.mpr hFQ)
      · exact Or.inr (lt_of_not_ge fun hge ↦ hbranch ⟨hFQ, hge⟩)
    rw [sInf_ray_sq_of_zero_or_neg hcase]

/-- Exterior branch (`\eqref{e-res}`, `L272`): `r(Q) = ⊤` when `-Π(Q) Aᵀ ∉ 𝒯`. -/
theorem mcfOptResidual_of_notMem_mcfTrafficDomain {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    {Q : EuclideanSpace ℝ (V × E)}
    (hdom : mcfFlowOp src tgt (mcfFlowProj c Q) ∉ mcfTrafficDomain V) :
    mcfOptResidual src tgt c u Q = ⊤ := by
  dsimp only [mcfOptResidual]
  exact dite_eq_right hdom

/-- Nonnegativity of `Papers.arxiv_2501_17996.mcfOptResidual src tgt c u Q`. -/
theorem mcfOptResidual_nonneg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (Q : EuclideanSpace ℝ (V × E)) :
    0 ≤ mcfOptResidual src tgt c u Q := by
  by_cases hdom : mcfFlowOp src tgt (mcfFlowProj c Q) ∈ mcfTrafficDomain V
  · dsimp only [mcfOptResidual]; rw [dite_eq_left hdom]
    exact EReal.coe_nonneg.mpr (le_csInf ⟨‖mcfFlowGrad src tgt u (mcfFlowProj c Q)‖ ^ 2, 0,
      le_rfl, by simp⟩ fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _)
  · rw [mcfOptResidual_of_notMem_mcfTrafficDomain src tgt c u hdom]; exact le_top

/-- Upper bound `r(Q) ≤ ‖G - γ (F - Q)‖_F^2` for any `γ ≥ 0` when `-F Aᵀ ∈ 𝒯`. -/
theorem mcfOptResidual_le_norm_sq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    {Q : EuclideanSpace ℝ (V × E)}
    (hdom : mcfFlowOp src tgt (mcfFlowProj c Q) ∈ mcfTrafficDomain V)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    mcfOptResidual src tgt c u Q ≤
      ((‖mcfFlowGrad src tgt u (mcfFlowProj c Q) - γ • (mcfFlowProj c Q - Q)‖ ^ 2 : ℝ) : EReal)
      := by
  dsimp only [mcfOptResidual]
  rw [dite_eq_left hdom, EReal.coe_le_coe_iff]
  exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨γ, hγ, rfl⟩

/-- Exact characterization of `r(Q) = 0` (`L257–260`, `L275`): `r(Q) = 0` iff `-Π(Q) Aᵀ ∈ 𝒯` and
`G = γ (Π(Q) - Q)` for some `γ ≥ 0`. -/
theorem mcfOptResidual_eq_zero_iff_exists_smul {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (Q : EuclideanSpace ℝ (V × E)) :
    mcfOptResidual src tgt c u Q = 0 ↔
      mcfFlowOp src tgt (mcfFlowProj c Q) ∈ mcfTrafficDomain V ∧
        ∃ γ : ℝ, 0 ≤ γ ∧ mcfFlowGrad src tgt u (mcfFlowProj c Q) = γ • (mcfFlowProj c Q - Q) := by
  set F := mcfFlowProj c Q
  set G := mcfFlowGrad src tgt u F
  refine ⟨fun hzero ↦ ?_, fun ⟨hdom, γ, hγ, hgrad⟩ ↦ ?_⟩
  · by_cases hdom : mcfFlowOp src tgt F ∈ mcfTrafficDomain V
    · rw [mcfOptResidual_of_mem_mcfTrafficDomain src tgt c u hdom] at hzero
      split_ifs at hzero with hbranch
      · rw [← EReal.coe_zero, EReal.coe_eq_coe_iff] at hzero
        have hD : F - Q ≠ 0 := sub_ne_zero.mpr hbranch.1
        have hD_pos : 0 < ‖F - Q‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hD)
        let γStar : ℝ := inner ℝ G (F - Q) / ‖F - Q‖ ^ 2
        have hγStar_nn : 0 ≤ γStar := div_nonneg hbranch.2 hD_pos.le
        have hid : ‖G - γStar • (F - Q)‖ ^ 2 =
            ‖G‖ ^ 2 - (inner ℝ G (F - Q)) ^ 2 / ‖F - Q‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγStar_nn, inner_smul_right]
          dsimp [γStar]; field_simp [hD_pos.ne']; ring
        have hnorm0 : ‖G - γStar • (F - Q)‖ = 0 := sq_eq_zero_iff.mp (hid.trans hzero)
        exact ⟨hdom, γStar, hγStar_nn, sub_eq_zero.mp (norm_eq_zero.mp hnorm0)⟩
      · rw [← EReal.coe_zero, EReal.coe_eq_coe_iff] at hzero
        have hG0 : G = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
        exact ⟨hdom, 0, le_rfl, by simp [hG0]⟩
    · rw [mcfOptResidual_of_notMem_mcfTrafficDomain src tgt c u hdom] at hzero
      exact absurd hzero EReal.top_ne_zero
  · refine le_antisymm ?_ (mcfOptResidual_nonneg src tgt c u Q)
    have hle := mcfOptResidual_le_norm_sq src tgt c u hdom hγ
    change mcfOptResidual src tgt c u Q ≤ ((‖G - γ • (F - Q)‖ ^ 2 : ℝ) : EReal) at hle
    rw [hgrad, sub_self, norm_zero, sq, mul_zero, EReal.coe_zero] at hle
    exact hle

/-- Soundness of the zero-residual stopping test (`L275`): if `r(Q) = 0`, then `F = Π(Q)` is
optimal for MCF. -/
theorem isMcfOptimal_of_mcfOptResidual_eq_zero {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {Q : EuclideanSpace ℝ (V × E)} (hres : mcfOptResidual src tgt c u Q = 0) :
    IsMcfOptimal src tgt c u (mcfFlowProj c Q) := by
  obtain ⟨hdom, γ, hγ, hgrad⟩ := (mcfOptResidual_eq_zero_iff_exists_smul src tgt c u Q).mp hres
  exact isMcfOptimal_of_mcfFlowProj_grad_eq_smul hc hu_conc hu_diff hdom hγ hgrad

/-- Complete characterization of MCF optimality via zero residual (`L245–250`, `L275`): `F` is
optimal iff there exists `Q` with `F = Π(Q)` and `r(Q) = 0`. -/
theorem isMcfOptimal_iff_exists_mcfOptResidual_eq_zero {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {F : EuclideanSpace ℝ (V × E)} :
    IsMcfOptimal src tgt c u F ↔
      ∃ Q : EuclideanSpace ℝ (V × E), F = mcfFlowProj c Q ∧ mcfOptResidual src tgt c u Q = 0 := by
  refine ⟨fun hopt ↦ ?_, fun ⟨Q, hF, hres⟩ ↦ ?_⟩
  · obtain ⟨Q, γ, hγ, hF, hdom, hgrad⟩ :=
      exists_proj_grad_eq_smul_of_isMcfOptimal hc hu_conc hu_diff hopt
    refine ⟨Q, hF, (mcfOptResidual_eq_zero_iff_exists_smul src tgt c u Q).mpr ?_⟩
    rw [← hF]; exact ⟨hdom, γ, hγ, hgrad⟩
  · rw [hF]; exact isMcfOptimal_of_mcfOptResidual_eq_zero hc hu_conc hu_diff hres

/-- Concrete residual evaluation on `DirectedGraph.bidirectedTwo`: at the optimal flow `FStar`,
taking `Q = FStar - G` yields `mcfFlowProj c Q = FStar` and `mcfOptResidual = 0`, whereas at
`Q = 0` (`Π(0) = 0`, `-0 Aᵀ ∉ 𝒯`) the residual equals `⊤`. -/
theorem bidirectedTwo_mcfOptResidual_witness :
    let src := DirectedGraph.bidirectedTwoSrc
    let tgt := DirectedGraph.bidirectedTwoTgt
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let u : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ s ↦ Real.log s
    let FStar : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      (flowToMat (Fin 2) (Fin 2)).symm (Matrix.of fun i e ↦ if i ≠ e then 1 else 0)
    let QStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := FStar - mcfFlowGrad src tgt u FStar
    mcfFlowProj c QStar = FStar ∧
      mcfOptResidual src tgt c u QStar = 0 ∧
      mcfOptResidual src tgt c u 0 = ⊤ := by
  intro src tgt c u FStar QStar
  have hc : ∀ e : Fin 2, 0 ≤ c e := fun _ ↦ zero_le_one
  have hu_conc : ∀ i j : Fin 2, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j) := fun _ _ _ ↦
    strictConcaveOn_log_Ioi.concaveOn
  have hu_diff : ∀ i j : Fin 2, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0) := fun _ _ _ s hs ↦
    (Real.hasDerivAt_log (ne_of_gt hs)).differentiableAt.differentiableWithinAt
  have hopt : IsMcfOptimal src tgt c u FStar := bidirectedTwo_isMcfOptimal_log.2.2.2.2.2
  have hQ : FStar = mcfFlowProj c QStar := by
    obtain ⟨hF_feas, _, hgrad⟩ :=
      (isMcfOptimal_iff_inner_grad_nonneg_feasible hu_conc hu_diff).mp hopt
    refine (eq_mcfFlowProj_iff hc).mpr ⟨hF_feas, fun Z hZ ↦ ?_⟩
    have hQF : QStar - FStar = -mcfFlowGrad src tgt u FStar := by simp [QStar]
    rw [hQF, inner_neg_left, real_inner_comm]
    linarith [hgrad Z hZ]
  have hres_zero : mcfOptResidual src tgt c u QStar = 0 := by
    rw [mcfOptResidual_eq_zero_iff_exists_smul, ← hQ]
    exact ⟨hopt.2.1, 1, zero_le_one, by simp [QStar]⟩
  have hres_top : mcfOptResidual src tgt c u 0 = ⊤ := by
    rw [mcfOptResidual_of_notMem_mcfTrafficDomain]
    have hproj0 : mcfFlowProj c (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) = 0 :=
      mcfFlowProj_eq_self ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp [c]⟩
    rw [hproj0]
    intro hdom
    have h01 := hdom 0 1 (by decide)
    simp at h01
  exact ⟨hQ.symm, hres_zero, hres_top⟩

end Residual

end Papers.arxiv_2501_17996
