module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fangzhao Zhang, Stephen Boyd, "Solving Large Multicommodity Network Flow Problems on GPUs",
arXiv:2501.17996 (dated 2025-04-03), https://arxiv.org/abs/2501.17996. Original paper copyright
(c) 2025 Fangzhao Zhang and Stephen Boyd, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Network.DirectedLaplacian
public import PaperLib.Optimization.BoxProjection.BudgetSimplex

/-!
# Multicommodity Network Flow Problem and Projection Operators (arXiv:2501.17996)

Formalization of the destination-aggregated all-pairs multicommodity network flow (MCF) problem,
matrix–vector space equivalences, flow-conservation operator `K(F) = -F Aᵀ`, feasible flow
projection `Π`, optimality predicates, feasibility, superlevel compactness, existence, and unique
optimal traffic matrix (Section 1.1, plus projection and dual-initialization primitives for Sections
1.2, 2.1, 2.3, and 2.5) from Fangzhao Zhang and Stephen Boyd, *Solving Large Multicommodity Network
Flow Problems on GPUs* (`arXiv:2501.17996`, dated 2025-04-03).

## Main declarations

- **Matrix & column views**: `Papers.arxiv_2501_17996.flowToMat`,
  `Papers.arxiv_2501_17996.flowToMat_apply`,
  `Papers.arxiv_2501_17996.flowToMat_symm_apply`, `Papers.arxiv_2501_17996.inner_flowToMat`,
  `Papers.arxiv_2501_17996.norm_sq_flowToMat`,
  `Papers.arxiv_2501_17996.trafficToMat`, `Papers.arxiv_2501_17996.trafficToMat_apply`,
  `Papers.arxiv_2501_17996.trafficToMat_symm_apply`,
  `Papers.arxiv_2501_17996.inner_trafficToMat`, `Papers.arxiv_2501_17996.norm_sq_trafficToMat`,
  `Papers.arxiv_2501_17996.flowCol`,
  `Papers.arxiv_2501_17996.flowCol_def`, `Papers.arxiv_2501_17996.flowCol_apply`,
  `Papers.arxiv_2501_17996.norm_sq_eq_sum_flowCol`,
  `Papers.arxiv_2501_17996.inner_eq_sum_flowCol`, `Papers.arxiv_2501_17996.mcfDualInit`,
  `Papers.arxiv_2501_17996.mcfDualInit_def`,
  `Papers.arxiv_2501_17996.mcfDualInit_apply_self`,
  `Papers.arxiv_2501_17996.mcfDualInit_apply_ne`.
- **Incidence & coupling operator**: `Papers.arxiv_2501_17996.mcfIncMatrix`,
  `Papers.arxiv_2501_17996.mcfIncMatrix_def`,
  `Papers.arxiv_2501_17996.mcfIncMatrix_apply`, `Papers.arxiv_2501_17996.mcfFlowOp`,
  `Papers.arxiv_2501_17996.mcfFlowOp_def`,
  `Papers.arxiv_2501_17996.mcfFlowOp_apply`, `Papers.arxiv_2501_17996.trafficToMat_mcfFlowOp`,
  `Papers.arxiv_2501_17996.mcfFlowOp_apply_eq_sub`,
  `Papers.arxiv_2501_17996.mcfFlowOp_mulVec_one`,
  `Papers.arxiv_2501_17996.mcfFlowOp_diag_eq_neg_sum`,
  `Papers.arxiv_2501_17996.mcfFlowOp_adjoint`,
  `Papers.arxiv_2501_17996.adjoint_mcfFlowOp_apply`,
  `Papers.arxiv_2501_17996.neg_adjoint_mcfFlowOp_apply`,
  `Papers.arxiv_2501_17996.opNorm_mcfFlowOp_eq`,
  `Papers.arxiv_2501_17996.opNorm_mcfFlowOp_le_sqrt_two_mul_maxDegree`.
- **Domains, projection, utility & optimality**: `Papers.arxiv_2501_17996.mcfTrafficDomain`,
  `Papers.arxiv_2501_17996.mem_mcfTrafficDomain_iff`,
  `Papers.arxiv_2501_17996.convex_mcfTrafficDomain`,
  `Papers.arxiv_2501_17996.isOpen_mcfTrafficDomain`,
  `Papers.arxiv_2501_17996.closure_mcfTrafficDomain`,
  `Papers.arxiv_2501_17996.mcfFeasibleFlows`,
  `Papers.arxiv_2501_17996.mem_mcfFeasibleFlows_iff`,
  `Papers.arxiv_2501_17996.mem_mcfFeasibleFlows_iff_flowCol`,
  `Papers.arxiv_2501_17996.mcfFeasibleFlows_nonempty_iff`,
  `Papers.arxiv_2501_17996.convex_mcfFeasibleFlows`,
  `Papers.arxiv_2501_17996.isClosed_mcfFeasibleFlows`,
  `Papers.arxiv_2501_17996.isBounded_mcfFeasibleFlows`,
  `Papers.arxiv_2501_17996.isCompact_mcfFeasibleFlows`,
  `Papers.arxiv_2501_17996.isComplete_mcfFeasibleFlows`,
  `Papers.arxiv_2501_17996.mcfFeasibleClosure`,
  `Papers.arxiv_2501_17996.mem_mcfFeasibleClosure_iff`,
  `Papers.arxiv_2501_17996.convex_mcfFeasibleClosure`,
  `Papers.arxiv_2501_17996.isCompact_mcfFeasibleClosure`, `Papers.arxiv_2501_17996.mcfFlowProj`,
  `Papers.arxiv_2501_17996.mcfFlowProj_mem`,
  `Papers.arxiv_2501_17996.inner_sub_mcfFlowProj_nonpos`,
  `Papers.arxiv_2501_17996.eq_mcfFlowProj_iff`, `Papers.arxiv_2501_17996.mcfFlowProj_eq_self`,
  `Papers.arxiv_2501_17996.mcfFlowProj_idem`,
  `Papers.arxiv_2501_17996.lipschitzWith_one_mcfFlowProj`,
  `Papers.arxiv_2501_17996.continuous_mcfFlowProj`,
  `Papers.arxiv_2501_17996.flowCol_mcfFlowProj_eq`, `Papers.arxiv_2501_17996.mcfUtility`,
  `Papers.arxiv_2501_17996.mcfUtility_eq_sum_offDiag`,
  `Papers.arxiv_2501_17996.continuousOn_mcfUtility`,
  `Papers.arxiv_2501_17996.concaveOn_mcfUtility`,
  `Papers.arxiv_2501_17996.mcfUtility_strictConcave_midpoint`,
  `Papers.arxiv_2501_17996.IsMcfOptimal`, `Papers.arxiv_2501_17996.IsMcfPairOptimal`,
  `Papers.arxiv_2501_17996.isMcfPairOptimal_iff_isMcfOptimal`.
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

Anchored to `flow_paper.tex` (`arXiv:2501.17996`, dated
2025-04-03):

- Section 1.1 (`\label{prob}`, `L55–84`): `mcfIncMatrix`, `mcfFlowOp`, `mcfFlowOp_mulVec_one`,
  `mcfFlowOp_diag_eq_neg_sum`.
- Section 1.1 (`L85–107`): `mcfUtility`, `mcfTrafficDomain`, `closure_mcfTrafficDomain`,
  `continuousOn_mcfUtility`, `concaveOn_mcfUtility`, `mcfUtility_strictConcave_midpoint`.
- Section 1.1 (`L108–170`): `flowToMat`,
  `trafficToMat`, `mcfFlowOp_apply_eq_sub`, `mcfFeasibleFlows`, `IsMcfOptimal`.
- Section 1.1 (`L171–193`): `exists_strictly_interior_feasible_flow`, `isCompact_mcfSuperlevel`,
  `exists_isMcfOptimal`, `unique_traffic_of_isMcfOptimal`, `exists_two_distinct_isMcfOptimal_log`.
- Section 1.2 (`L210–217`, `L229–238`), Section 2.1 (`\label{e-prob-FT}`, `L448–453`),
  Section 2.3 (`L547–568`), Section 2.5 (`L759–760`): `mcfFeasibleClosure`, `IsMcfPairOptimal`,
  `mcfFlowProj`, `flowCol_mcfFlowProj_eq`, `mcfFlowOp_adjoint`, `opNorm_mcfFlowOp_eq`,
  `opNorm_mcfFlowOp_le_sqrt_two_mul_maxDegree`, `mcfDualInit`.

## Formalization Notes

In `flow_paper.tex` (`arXiv:2501.17996`, dated 2025-04-03,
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
strongly
connected directed 3-cycle with smooth strictly concave increasing utilities
`w_{ij} \log(s + 1)`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2501_17996

/-! ### 1. Matrix Equivalences, Column Views, and Dual Initialization -/

section MatrixEquiv

/-- Linear equivalence identifying `EuclideanSpace ℝ (V × E)` with `Matrix V E ℝ`. -/
def flowToMat (V E : Type*) : EuclideanSpace ℝ (V × E) ≃ₗ[ℝ] Matrix V E ℝ where
  toFun F := Matrix.of fun i e ↦ F (i, e)
  invFun M := WithLp.toLp 2 fun p ↦ M p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem flowToMat_def (V E : Type*) (F : EuclideanSpace ℝ (V × E)) :
    flowToMat V E F = Matrix.of fun i e ↦ F (i, e) := rfl
@[simp, grind =] theorem flowToMat_apply {V E : Type*} (F : EuclideanSpace ℝ (V × E))
    (i : V) (e : E) : flowToMat V E F i e = F (i, e) := rfl
@[simp, grind =] theorem flowToMat_symm_apply {V E : Type*} (M : Matrix V E ℝ) (p : V × E) :
    (flowToMat V E).symm M p = M p.1 p.2 := rfl

/-- Frobenius inner product on `EuclideanSpace ℝ (V × E)` expressed via
`Papers.arxiv_2501_17996.flowToMat`. -/
theorem inner_flowToMat {V E : Type*} [Fintype V] [Fintype E] (F G : EuclideanSpace ℝ (V × E)) :
    inner ℝ F G = ∑ i : V, ∑ e : E, flowToMat V E F i e * flowToMat V E G i e := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ mul_comm _ _

/-- Squared Frobenius norm on `EuclideanSpace ℝ (V × E)` expressed via
`Papers.arxiv_2501_17996.flowToMat`. -/
theorem norm_sq_flowToMat {V E : Type*} [Fintype V] [Fintype E] (F : EuclideanSpace ℝ (V × E)) :
    ‖F‖ ^ 2 = ∑ i : V, ∑ e : E, flowToMat V E F i e ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl

/-- Linear equivalence identifying `EuclideanSpace ℝ (V × V)` with `Matrix V V ℝ`. -/
def trafficToMat (V : Type*) : EuclideanSpace ℝ (V × V) ≃ₗ[ℝ] Matrix V V ℝ where
  toFun T := Matrix.of fun i j ↦ T (i, j)
  invFun M := WithLp.toLp 2 fun p ↦ M p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem trafficToMat_def (V : Type*) (T : EuclideanSpace ℝ (V × V)) :
    trafficToMat V T = Matrix.of fun i j ↦ T (i, j) := rfl
@[simp, grind =] theorem trafficToMat_apply {V : Type*} (T : EuclideanSpace ℝ (V × V))
    (i j : V) : trafficToMat V T i j = T (i, j) := rfl
@[simp, grind =] theorem trafficToMat_symm_apply {V : Type*} (M : Matrix V V ℝ) (p : V × V) :
    (trafficToMat V).symm M p = M p.1 p.2 := rfl

/-- Frobenius inner product on `EuclideanSpace ℝ (V × V)` via
`Papers.arxiv_2501_17996.trafficToMat`. -/
theorem inner_trafficToMat {V : Type*} [Fintype V] (T₁ T₂ : EuclideanSpace ℝ (V × V)) :
    inner ℝ T₁ T₂ = ∑ i : V, ∑ j : V, trafficToMat V T₁ i j * trafficToMat V T₂ i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Squared Frobenius norm on `EuclideanSpace ℝ (V × V)` via
`Papers.arxiv_2501_17996.trafficToMat`. -/
theorem norm_sq_trafficToMat {V : Type*} [Fintype V] (T : EuclideanSpace ℝ (V × V)) :
    ‖T‖ ^ 2 = ∑ i : V, ∑ j : V, trafficToMat V T i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl

/-- Column `e` of a flow matrix `F : EuclideanSpace ℝ (V × E)` in `EuclideanSpace ℝ V`. -/
def flowCol {V E : Type*} (F : EuclideanSpace ℝ (V × E)) (e : E) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦ F (i, e)
theorem flowCol_def {V E : Type*} (F : EuclideanSpace ℝ (V × E)) (e : E) :
    flowCol F e = WithLp.toLp 2 fun i ↦ F (i, e) := rfl
@[simp, grind =] theorem flowCol_apply {V E : Type*} (F : EuclideanSpace ℝ (V × E)) (e : E)
    (i : V) : flowCol F e i = F (i, e) := rfl

/-- Squared Frobenius norm decomposed across edge columns `Papers.arxiv_2501_17996.flowCol`. -/
theorem norm_sq_eq_sum_flowCol {V E : Type*} [Fintype V] [Fintype E]
    (F : EuclideanSpace ℝ (V × E)) : ‖F‖ ^ 2 = ∑ e : E, ‖flowCol F e‖ ^ 2 := by
  rw [norm_sq_flowToMat, Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- Frobenius inner product decomposed across edge columns `Papers.arxiv_2501_17996.flowCol`. -/
theorem inner_eq_sum_flowCol {V E : Type*} [Fintype V] [Fintype E]
    (F G : EuclideanSpace ℝ (V × E)) :
    inner ℝ F G = ∑ e : E, inner ℝ (flowCol F e) (flowCol G e) := by
  rw [inner_flowToMat, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Standard dual initialization `Y⁰ = I - 1 1ᵀ` with zero diagonal and `-1` off-diagonal. -/
def mcfDualInit (V : Type*) [DecidableEq V] : EuclideanSpace ℝ (V × V) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then 0 else -1
theorem mcfDualInit_def (V : Type*) [DecidableEq V] :
    mcfDualInit V = WithLp.toLp 2 fun p ↦ if p.1 = p.2 then 0 else -1 := rfl
@[simp, grind =] theorem mcfDualInit_apply_self {V : Type*} [DecidableEq V] (i : V) :
    mcfDualInit V (i, i) = 0 := ite_eq_left rfl
@[simp, grind =] theorem mcfDualInit_apply_ne {V : Type*} [DecidableEq V] {i j : V}
    (hij : i ≠ j) : mcfDualInit V (i, j) = -1 := ite_eq_right hij

end MatrixEquiv

/-! ### 2. Incidence Matrix and Flow-Conservation Linear Operator -/

section FlowOperator

/-- Oriented vertex–edge incidence matrix `A ∈ ℝ^{V × E}` of `(src, tgt)`. -/
def mcfIncMatrix {V E : Type*} [DecidableEq V] (src tgt : E → V) : Matrix V E ℝ :=
  DirectedGraph.directedIncMatrix ℝ src tgt
theorem mcfIncMatrix_def {V E : Type*} [DecidableEq V] (src tgt : E → V) :
    mcfIncMatrix src tgt = DirectedGraph.directedIncMatrix ℝ src tgt := rfl
@[simp, grind =] theorem mcfIncMatrix_apply {V E : Type*} [DecidableEq V] (src tgt : E → V)
    (i : V) (e : E) :
    mcfIncMatrix src tgt i e =
      (if i = tgt e then (1 : ℝ) else 0) - (if i = src e then 1 else 0) := rfl

/-- Bounded linear operator `K(F) = -F Aᵀ` mapping destination-aggregated flows `F` to the
implied traffic matrix `T = -F Aᵀ`. -/
noncomputable def mcfFlowOp {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) : EuclideanSpace ℝ (V × E) →L[ℝ] EuclideanSpace ℝ (V × V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F ↦ (trafficToMat V).symm (-(flowToMat V E F * (mcfIncMatrix src tgt)ᵀ))
      map_add' := fun _ _ ↦ by simp only [map_add, Matrix.add_mul, neg_add]
      map_smul' := fun r F ↦ by
        simp only [RingHom.id_apply]; rw [map_smul, Matrix.smul_mul, ← smul_neg, ← map_smul] }
theorem mcfFlowOp_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (F : EuclideanSpace ℝ (V × E)) :
    mcfFlowOp src tgt F =
      (trafficToMat V).symm (-(flowToMat V E F * (mcfIncMatrix src tgt)ᵀ)) := rfl
@[simp, grind =] theorem mcfFlowOp_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (F : EuclideanSpace ℝ (V × E)) (i j : V) :
    mcfFlowOp src tgt F (i, j) = -(flowToMat V E F * (mcfIncMatrix src tgt)ᵀ) i j := rfl

/-- Matrix view of `Papers.arxiv_2501_17996.mcfFlowOp src tgt F`. -/
theorem trafficToMat_mcfFlowOp {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (F : EuclideanSpace ℝ (V × E)) :
    trafficToMat V (mcfFlowOp src tgt F) = -(flowToMat V E F * (mcfIncMatrix src tgt)ᵀ) :=
  (trafficToMat V).apply_symm_apply _

/-- Entrywise flow-balance formula: `(mcfFlowOp src tgt F) (i, j)` equals outgoing flow at `j`
destined to `i` minus incoming flow at `j` destined to `i`. -/
theorem mcfFlowOp_apply_eq_sub {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (F : EuclideanSpace ℝ (V × E)) (i j : V) :
    mcfFlowOp src tgt F (i, j) =
      (∑ e : E with src e = j, F (i, e)) - (∑ e : E with tgt e = j, F (i, e)) := by
  rw [mcfFlowOp_apply, mcfIncMatrix_def, DirectedGraph.mul_directedIncMatrix_transpose_apply]
  simp only [flowToMat_apply, neg_sub]

/-- Every row of `trafficToMat V (mcfFlowOp src tgt F)` sums to `0`: `T *ᵥ 1 = 0`. -/
theorem mcfFlowOp_mulVec_one {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (F : EuclideanSpace ℝ (V × E)) :
    trafficToMat V (mcfFlowOp src tgt F) *ᵥ 1 = 0 := by
  rw [trafficToMat_mcfFlowOp, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, mcfIncMatrix_def,
    DirectedGraph.directedIncMatrix_transpose_mulVec_one, Matrix.mulVec_zero, neg_zero]

/-- Diagonal entries satisfy `T_{ii} = -∑_{j ≠ i} T_{ij}`. -/
theorem mcfFlowOp_diag_eq_neg_sum {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (F : EuclideanSpace ℝ (V × E)) (i : V) :
    mcfFlowOp src tgt F (i, i) = -∑ j ∈ Finset.univ.erase i, mcfFlowOp src tgt F (i, j) := by
  have hrow : ∑ j : V, mcfFlowOp src tgt F (i, j) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (mcfFlowOp_mulVec_one src tgt F) i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow; linarith

/-- Hilbert adjoint of `Papers.arxiv_2501_17996.mcfFlowOp`: `K†(Y) = -Y A`. -/
theorem mcfFlowOp_adjoint {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (Y : EuclideanSpace ℝ (V × V)) :
    ContinuousLinearMap.adjoint (mcfFlowOp src tgt) Y =
      (flowToMat V E).symm (-(trafficToMat V Y * mcfIncMatrix src tgt)) := by
  apply ext_inner_left ℝ; intro F
  rw [ContinuousLinearMap.adjoint_inner_right, inner_trafficToMat, inner_flowToMat]
  have hinner : ∀ i : V,
      (∑ j : V, (∑ e : E, F (i, e) * mcfIncMatrix src tgt j e) * Y (i, j)) =
        ∑ e : E, F (i, e) * ∑ j : V, Y (i, j) * mcfIncMatrix src tgt j e := fun i ↦ by
    calc ∑ j : V, (∑ e : E, F (i, e) * mcfIncMatrix src tgt j e) * Y (i, j)
        = ∑ j : V, ∑ e : E, F (i, e) * (Y (i, j) * mcfIncMatrix src tgt j e) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = ∑ e : E, F (i, e) * ∑ j : V, Y (i, j) * mcfIncMatrix src tgt j e := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
  simp only [mcfFlowOp_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    neg_mul, Finset.sum_neg_distrib, flowToMat_symm_apply, flowToMat_apply, trafficToMat_apply,
    mul_neg, hinner]

@[simp, grind =] theorem adjoint_mcfFlowOp_apply {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) (Y : EuclideanSpace ℝ (V × V)) (i : V) (e : E) :
    ContinuousLinearMap.adjoint (mcfFlowOp src tgt) Y (i, e) =
      -(trafficToMat V Y * mcfIncMatrix src tgt) i e := by rw [mcfFlowOp_adjoint]; rfl

/-- Negated Hilbert adjoint action `(-K† Y)_{ie} = (Y A)_{ie}` used in PDHG primal updates. -/
theorem neg_adjoint_mcfFlowOp_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (Y : EuclideanSpace ℝ (V × V)) (i : V) (e : E) :
    (-ContinuousLinearMap.adjoint (mcfFlowOp src tgt) Y) (i, e) =
      (trafficToMat V Y * mcfIncMatrix src tgt) i e := by simp

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- Exact operator norm identity `‖mcfFlowOp src tgt‖ = ‖mcfIncMatrix src tgt‖`. -/
theorem opNorm_mcfFlowOp_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) : ‖mcfFlowOp src tgt‖ = ‖mcfIncMatrix src tgt‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦
      le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsq :=
      DirectedGraph.sum_sq_mul_directedIncMatrix_transpose_le_opNorm_sq src tgt (flowToMat V E F)
    have hlhs : ‖mcfFlowOp src tgt F‖ ^ 2 =
        ∑ i : V, ∑ j : V, (flowToMat V E F * (DirectedGraph.directedIncMatrix ℝ src tgt)ᵀ) i j ^ 2
        := by
      rw [norm_sq_trafficToMat]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [mcfIncMatrix_def]
    have hrhs : (‖mcfIncMatrix src tgt‖ * ‖F‖) ^ 2 =
        ‖DirectedGraph.directedIncMatrix ℝ src tgt‖ ^ 2 * ∑ i : V, ∑ e : E, flowToMat V E F i e ^ 2
        := by
      rw [mul_pow, norm_sq_flowToMat, mcfIncMatrix_def]
    linarith
  · by_cases hne : Nonempty V
    · obtain ⟨i₀⟩ := hne
      rw [mcfIncMatrix_def, Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      let F : EuclideanSpace ℝ (V × E) :=
        (flowToMat V E).symm (Matrix.of fun i e ↦ if i = i₀ then x e else 0)
      have hF_sq : ‖F‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_flowToMat, EuclideanSpace.real_norm_sq_eq]
        have hrows : ∀ i : V, ∑ e : E, flowToMat V E F i e ^ 2 =
            if i = i₀ then ∑ e : E, ‖x e‖ ^ 2 else 0 := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; rw [ite_eq_left rfl]
            exact Finset.sum_congr rfl fun e _ ↦ by simp [F, Real.norm_eq_abs, sq_abs]
          · rw [ite_eq_right hi]; exact Finset.sum_eq_zero fun e _ ↦ by simp [F, hi]
        simp_rw [hrows]; simp
      have hKF_sq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
          (DirectedGraph.directedIncMatrix ℝ src tgt) x‖ ^ 2 = ‖mcfFlowOp src tgt F‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, norm_sq_trafficToMat]
        have hrow : ∀ i j : V, trafficToMat V (mcfFlowOp src tgt F) i j =
            if i = i₀ then -(DirectedGraph.directedIncMatrix ℝ src tgt *ᵥ x.ofLp) j else 0 :=
          fun i j ↦ by
            simp only [trafficToMat_mcfFlowOp, mcfIncMatrix_def, Matrix.neg_apply, Matrix.mul_apply,
              Matrix.transpose_apply]
            by_cases hi : i = i₀
            · subst hi; simp [F, Matrix.mulVec, dotProduct, mul_comm]
            · simp [F, hi]
        have hsum_i : ∀ i : V, ∑ j : V, trafficToMat V (mcfFlowOp src tgt F) i j ^ 2 =
            if i = i₀ then ∑ j : V, (DirectedGraph.directedIncMatrix ℝ src tgt *ᵥ x.ofLp) j ^ 2
            else 0 := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; rw [ite_eq_left rfl]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow i j, ite_eq_left rfl, neg_sq]
          · rw [ite_eq_right hi]; exact Finset.sum_eq_zero fun j _ ↦ by
              rw [hrow i j, ite_eq_right hi, zero_pow (by decide : 2 ≠ 0)]
        simp_rw [hsum_i]; simp
      have hF_norm : ‖F‖ = ‖x‖ := le_antisymm
        (le_of_sq_le_sq hF_sq.le (norm_nonneg _)) (le_of_sq_le_sq hF_sq.ge (norm_nonneg _))
      have hKF_norm : ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
          (DirectedGraph.directedIncMatrix ℝ src tgt) x‖ = ‖mcfFlowOp src tgt F‖ := le_antisymm
        (le_of_sq_le_sq hKF_sq.le (norm_nonneg _)) (le_of_sq_le_sq hKF_sq.ge (norm_nonneg _))
      rw [hKF_norm, ← hF_norm]; exact (mcfFlowOp src tgt).le_opNorm F
    · have hEmpty : IsEmpty V := not_nonempty_iff.mp hne
      have hA : mcfIncMatrix src tgt = 0 := by ext i e; exact isEmptyElim i
      rw [hA, norm_zero]; exact norm_nonneg _

/-- Degree-governed operator norm bound `‖mcfFlowOp src tgt‖ ≤ √(2 d_max)`. -/
theorem opNorm_mcfFlowOp_le_sqrt_two_mul_maxDegree {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) :
    ‖mcfFlowOp src tgt‖ ≤ Real.sqrt (2 * (DirectedGraph.directedMaxDegree src tgt : ℝ)) := by
  classical
  rw [opNorm_mcfFlowOp_eq, mcfIncMatrix_def]
  exact DirectedGraph.l2_opNorm_directedIncMatrix_le src tgt

end OpNorm

end FlowOperator

/-! ### 3. Traffic Domain, Feasible Flow Set, Projection, and Utility -/

section DomainsAndObjective

/-- Open positive off-diagonal traffic domain `𝒯 = {T | ∀ i ≠ j, 0 < T (i, j)}`. -/
def mcfTrafficDomain (V : Type*) : Set (EuclideanSpace ℝ (V × V)) :=
  {T | ∀ i j, i ≠ j → 0 < T (i, j)}
theorem mcfTrafficDomain_def (V : Type*) :
    mcfTrafficDomain V = {T | ∀ i j, i ≠ j → 0 < T (i, j)} := rfl
@[simp, grind =] theorem mem_mcfTrafficDomain_iff {V : Type*} {T : EuclideanSpace ℝ (V × V)} :
    T ∈ mcfTrafficDomain V ↔ ∀ i j, i ≠ j → 0 < T (i, j) := Iff.rfl

/-- Convexity of `Papers.arxiv_2501_17996.mcfTrafficDomain V`. -/
theorem convex_mcfTrafficDomain (V : Type*) : Convex ℝ (mcfTrafficDomain V) := by
  intro T₁ h₁ T₂ h₂ a b ha hb hab i j hij
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst b; simpa using h₂ i j hij
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁ i j hij)) (mul_nonneg hb (h₂ i j hij).le)

/-- Openness of `Papers.arxiv_2501_17996.mcfTrafficDomain V` for finite `V`. -/
theorem isOpen_mcfTrafficDomain (V : Type*) [Finite V] : IsOpen (mcfTrafficDomain V) := by
  have heq : mcfTrafficDomain V =
      ⋂ p : {p : V × V // p.1 ≠ p.2}, {T : EuclideanSpace ℝ (V × V) | 0 < T p.1} := by
    ext T; simp [mcfTrafficDomain]
  rw [heq]; exact isOpen_iInter_of_finite fun p ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ p.1)

/-- Closure of `Papers.arxiv_2501_17996.mcfTrafficDomain V` equals
`{T | ∀ i ≠ j, 0 ≤ T (i, j)}`. -/
theorem closure_mcfTrafficDomain (V : Type*) [Finite V] :
    closure (mcfTrafficDomain V) = {T | ∀ i j, i ≠ j → 0 ≤ T (i, j)} := by
  classical
  let _ := Fintype.ofFinite V
  let S : Set (EuclideanSpace ℝ (V × V)) := {T | ∀ i j, i ≠ j → 0 ≤ T (i, j)}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ p : {p : V × V // p.1 ≠ p.2},
        {T : EuclideanSpace ℝ (V × V) | 0 ≤ T p.1} := by ext T; simp [S]
    rw [heq]
    exact isClosed_iInter fun p ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ p.1)
  refine subset_antisymm (closure_minimal (fun T hT i j hij ↦ (hT i j hij).le) hS_closed) ?_
  intro T hT
  let ones : EuclideanSpace ℝ (V × V) := WithLp.toLp 2 fun _ ↦ 1
  let seq : ℕ → EuclideanSpace ℝ (V × V) := fun n ↦ T + ((n : ℝ) + 1)⁻¹ • ones
  have hmem : ∀ n : ℕ, seq n ∈ mcfTrafficDomain V := fun n i j hij ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hnn : 0 ≤ T (i, j) := hT i j hij
    simp only [seq, ones, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one]; linarith
  have hlim : Tendsto seq atTop (𝓝 T) := by
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [seq] using tendsto_const_nhds.add (ht.smul_const ones)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

/-- Feasible destination-aggregated flow set `ℱ = {F | 0 ≤ F ∧ ∑_i F_{ie} ≤ c_e}`. -/
def mcfFeasibleFlows (V E : Type*) [Fintype V] (c : E → ℝ) :
    Set (EuclideanSpace ℝ (V × E)) :=
  {F | (∀ i e, 0 ≤ F (i, e)) ∧ ∀ e, ∑ i : V, F (i, e) ≤ c e}
theorem mcfFeasibleFlows_def (V E : Type*) [Fintype V] (c : E → ℝ) :
    mcfFeasibleFlows V E c = {F | (∀ i e, 0 ≤ F (i, e)) ∧ ∀ e, ∑ i : V, F (i, e) ≤ c e} := rfl
@[simp, grind =] theorem mem_mcfFeasibleFlows_iff {V E : Type*} [Fintype V] {c : E → ℝ}
    {F : EuclideanSpace ℝ (V × E)} :
    F ∈ mcfFeasibleFlows V E c ↔ (∀ i e, 0 ≤ F (i, e)) ∧ ∀ e, ∑ i : V, F (i, e) ≤ c e := Iff.rfl

/-- Columnwise characterization: `F ∈ mcfFeasibleFlows V E c` iff each column `flowCol F e`
belongs to `BoxProjection.budgetSimplexSet (c e)`. -/
theorem mem_mcfFeasibleFlows_iff_flowCol {V E : Type*} [Fintype V] {c : E → ℝ}
    {F : EuclideanSpace ℝ (V × E)} :
    F ∈ mcfFeasibleFlows V E c ↔ ∀ e : E, flowCol F e ∈ BoxProjection.budgetSimplexSet (c e) := by
  simp only [mem_mcfFeasibleFlows_iff, BoxProjection.mem_budgetSimplexSet_iff, flowCol_apply]
  exact ⟨fun ⟨hnn, hsum⟩ e ↦ ⟨fun i ↦ hnn i e, hsum e⟩,
    fun h ↦ ⟨fun i e ↦ (h e).1 i, fun e ↦ (h e).2⟩⟩

/-- Nonemptiness characterization of `Papers.arxiv_2501_17996.mcfFeasibleFlows`: nonempty iff `∀
e, 0 ≤ c e`. -/
theorem mcfFeasibleFlows_nonempty_iff {V E : Type*} [Fintype V] {c : E → ℝ} :
    (mcfFeasibleFlows V E c).Nonempty ↔ ∀ e, 0 ≤ c e :=
  ⟨fun ⟨_, hnn, hsum⟩ e ↦ (Finset.sum_nonneg fun i _ ↦ hnn i e).trans (hsum e),
    fun hc ↦ ⟨0, fun _ _ ↦ le_rfl, fun e ↦ by simpa using hc e⟩⟩

/-- Convexity of `Papers.arxiv_2501_17996.mcfFeasibleFlows V E c`. -/
theorem convex_mcfFeasibleFlows {V E : Type*} [Fintype V] (c : E → ℝ) :
    Convex ℝ (mcfFeasibleFlows V E c) := by
  intro F₁ h₁ F₂ h₂ a b ha hb hab
  simp only [mem_mcfFeasibleFlows_iff] at h₁ h₂ ⊢
  refine ⟨fun i e ↦ ?_, fun e ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.1 i e)) (mul_nonneg hb (h₂.1 i e))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i : V, F₁ (i, e) + b * ∑ i : V, F₂ (i, e)
        ≤ a * c e + b * c e := add_le_add (mul_le_mul_of_nonneg_left (h₁.2 e) ha)
          (mul_le_mul_of_nonneg_left (h₂.2 e) hb)
      _ = c e := by rw [← add_mul, hab, one_mul]

/-- Closedness of `Papers.arxiv_2501_17996.mcfFeasibleFlows V E c`. -/
theorem isClosed_mcfFeasibleFlows {V E : Type*} [Fintype V] (c : E → ℝ) :
    IsClosed (mcfFeasibleFlows V E c) := by
  have heq : mcfFeasibleFlows V E c =
      (⋂ i : V, ⋂ e : E, {F : EuclideanSpace ℝ (V × E) | 0 ≤ F (i, e)}) ∩
        (⋂ e : E, {F : EuclideanSpace ℝ (V × E) | ∑ i : V, F (i, e) ≤ c e}) := by
    ext F; simp [mcfFeasibleFlows]
  rw [heq]; exact (isClosed_iInter fun i ↦ isClosed_iInter fun e ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ (i, e))).inter
    (isClosed_iInter fun e ↦ isClosed_le
      (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ (i, e)) continuous_const)

/-- Boundedness of `Papers.arxiv_2501_17996.mcfFeasibleFlows V E c`. -/
theorem isBounded_mcfFeasibleFlows {V E : Type*} [Fintype V] [Finite E] (c : E → ℝ) :
    Bornology.IsBounded (mcfFeasibleFlows V E c) := by
  let _ := Fintype.ofFinite E
  let R : ℝ := Real.sqrt (∑ _i : V, ∑ e : E, (max 0 (c e)) ^ 2)
  have hb : Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (V × E)) R) :=
    Metric.isBounded_closedBall
  refine hb.subset fun F hF ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [norm_sq_flowToMat, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
  have hle : F (i, e) ≤ max 0 (c e) := (Finset.single_le_sum (fun j _ ↦ hF.1 j e)
    (Finset.mem_univ i)).trans ((hF.2 e).trans (le_max_right 0 (c e)))
  have habs : |F (i, e)| ≤ max 0 (c e) := by rwa [abs_of_nonneg (hF.1 i e)]
  simpa [flowToMat_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Compactness of `Papers.arxiv_2501_17996.mcfFeasibleFlows V E c`. -/
theorem isCompact_mcfFeasibleFlows {V E : Type*} [Fintype V] [Finite E] (c : E → ℝ) :
    IsCompact (mcfFeasibleFlows V E c) := by
  let _ := Fintype.ofFinite E
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_mcfFeasibleFlows c)
    (isBounded_mcfFeasibleFlows c)

/-- Completeness of `Papers.arxiv_2501_17996.mcfFeasibleFlows V E c`. -/
theorem isComplete_mcfFeasibleFlows {V E : Type*} [Fintype V] [Finite E] (c : E → ℝ) :
    IsComplete (mcfFeasibleFlows V E c) := by
  let _ := Fintype.ofFinite E; exact (isCompact_mcfFeasibleFlows c).isComplete

/-- Closure of the feasible set including the implicit nonnegativity constraint on traffic:
`ℱ̃ = ℱ ∩ {F | K(F) ∈ closure 𝒯}`. -/
def mcfFeasibleClosure {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) : Set (EuclideanSpace ℝ (V × E)) :=
  mcfFeasibleFlows V E c ∩ {F | mcfFlowOp src tgt F ∈ closure (mcfTrafficDomain V)}
theorem mcfFeasibleClosure_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) :
    mcfFeasibleClosure src tgt c =
      mcfFeasibleFlows V E c ∩ {F | mcfFlowOp src tgt F ∈ closure (mcfTrafficDomain V)} := rfl
@[simp, grind =] theorem mem_mcfFeasibleClosure_iff {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} {F : EuclideanSpace ℝ (V × E)} :
    F ∈ mcfFeasibleClosure src tgt c ↔
      F ∈ mcfFeasibleFlows V E c ∧ mcfFlowOp src tgt F ∈ closure (mcfTrafficDomain V) := Iff.rfl

/-- Convexity of `Papers.arxiv_2501_17996.mcfFeasibleClosure src tgt c`. -/
theorem convex_mcfFeasibleClosure {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) : Convex ℝ (mcfFeasibleClosure src tgt c) :=
  (convex_mcfFeasibleFlows c).inter
    ((convex_mcfTrafficDomain V).closure.linear_preimage (mcfFlowOp src tgt).toLinearMap)

/-- Compactness of `Papers.arxiv_2501_17996.mcfFeasibleClosure src tgt c`. -/
theorem isCompact_mcfFeasibleClosure {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) : IsCompact (mcfFeasibleClosure src tgt c) :=
  (isCompact_mcfFeasibleFlows c).of_isClosed_subset
    ((isClosed_mcfFeasibleFlows c).inter
      (isClosed_closure.preimage (mcfFlowOp src tgt).continuous)) Set.inter_subset_left

/-- Euclidean metric projection `Π` onto `Papers.arxiv_2501_17996.mcfFeasibleFlows V E c`, guarded
by `0` when any edge capacity `c e` is negative. -/
noncomputable def mcfFlowProj {V E : Type*} [Fintype V] [Fintype E] (c : E → ℝ)
    (Q : EuclideanSpace ℝ (V × E)) : EuclideanSpace ℝ (V × E) :=
  @dite _ (∀ e, 0 ≤ c e) (Classical.propDecidable _)
    (fun h ↦ GameTheory.hilbertProjection (mcfFeasibleFlows V E c)
      (mcfFeasibleFlows_nonempty_iff.mpr h) (isComplete_mcfFeasibleFlows c)
      (convex_mcfFeasibleFlows c) Q)
    (fun _ ↦ 0)
theorem mcfFlowProj_def {V E : Type*} [Fintype V] [Fintype E] (c : E → ℝ)
    (Q : EuclideanSpace ℝ (V × E)) :
    mcfFlowProj c Q = @dite _ (∀ e, 0 ≤ c e) (Classical.propDecidable _)
      (fun h ↦ GameTheory.hilbertProjection (mcfFeasibleFlows V E c)
        (mcfFeasibleFlows_nonempty_iff.mpr h) (isComplete_mcfFeasibleFlows c)
        (convex_mcfFeasibleFlows c) Q) (fun _ ↦ 0) := rfl

/-- Primal feasibility `mcfFlowProj c Q ∈ mcfFeasibleFlows V E c` when `∀ e, 0 ≤ c e`. -/
theorem mcfFlowProj_mem {V E : Type*} [Fintype V] [Fintype E] {c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) (Q : EuclideanSpace ℝ (V × E)) :
    mcfFlowProj c Q ∈ mcfFeasibleFlows V E c := by
  rw [mcfFlowProj_def, dite_eq_left hc]; exact GameTheory.hilbertProjection_mem _ _ _ _ Q

/-- Obtuse-angle variational inequality for `Papers.arxiv_2501_17996.mcfFlowProj` when `∀ e, 0 ≤ c
e`. -/
theorem inner_sub_mcfFlowProj_nonpos {V E : Type*} [Fintype V] [Fintype E] {c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) (Q : EuclideanSpace ℝ (V × E)) {Y : EuclideanSpace ℝ (V × E)}
    (hY : Y ∈ mcfFeasibleFlows V E c) :
    inner ℝ (Q - mcfFlowProj c Q) (Y - mcfFlowProj c Q) ≤ 0 := by
  rw [mcfFlowProj_def, dite_eq_left hc]; exact GameTheory.inner_hilbertProjection_le_zero _ _ _ Q hY

/-- Unique variational characterization of `Papers.arxiv_2501_17996.mcfFlowProj` when `∀ e, 0 ≤ c
e`. -/
theorem eq_mcfFlowProj_iff {V E : Type*} [Fintype V] [Fintype E] {c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) {Q P : EuclideanSpace ℝ (V × E)} :
    P = mcfFlowProj c Q ↔
      P ∈ mcfFeasibleFlows V E c ∧ ∀ Y ∈ mcfFeasibleFlows V E c, inner ℝ (Q - P) (Y - P) ≤ 0 := by
  rw [mcfFlowProj_def, dite_eq_left hc]; exact GameTheory.eq_hilbertProjection_iff _ _ _

/-- Points already in `Papers.arxiv_2501_17996.mcfFeasibleFlows V E c` are fixed by
`Papers.arxiv_2501_17996.mcfFlowProj`.
-/
@[simp] theorem mcfFlowProj_eq_self {V E : Type*} [Fintype V] [Fintype E] {c : E → ℝ}
    {Q : EuclideanSpace ℝ (V × E)} (hQ : Q ∈ mcfFeasibleFlows V E c) :
    mcfFlowProj c Q = Q := by
  have hc : ∀ e, 0 ≤ c e := mcfFeasibleFlows_nonempty_iff.mp ⟨Q, hQ⟩
  rw [mcfFlowProj_def, dite_eq_left hc]; exact GameTheory.hilbertProjection_eq_self _ _ _ hQ

/-- Idempotence of `Papers.arxiv_2501_17996.mcfFlowProj`. -/
@[simp] theorem mcfFlowProj_idem {V E : Type*} [Fintype V] [Fintype E] (c : E → ℝ)
    (Q : EuclideanSpace ℝ (V × E)) : mcfFlowProj c (mcfFlowProj c Q) = mcfFlowProj c Q := by
  by_cases hc : ∀ e, 0 ≤ c e
  · exact mcfFlowProj_eq_self (mcfFlowProj_mem hc Q)
  · simp [mcfFlowProj_def, dite_eq_right hc]

/-- `1`-Lipschitz non-expansiveness of `Papers.arxiv_2501_17996.mcfFlowProj`. -/
theorem lipschitzWith_one_mcfFlowProj {V E : Type*} [Fintype V] [Fintype E] (c : E → ℝ) :
    LipschitzWith 1 (mcfFlowProj (V := V) (E := E) c) := by
  by_cases hc : ∀ e, 0 ≤ c e
  · have heq : mcfFlowProj (V := V) (E := E) c =
        GameTheory.hilbertProjection (mcfFeasibleFlows V E c)
          (mcfFeasibleFlows_nonempty_iff.mpr hc) (isComplete_mcfFeasibleFlows c)
          (convex_mcfFeasibleFlows c) := funext fun Q ↦ by rw [mcfFlowProj_def, dite_eq_left hc]
    rw [heq]; exact GameTheory.lipschitzWith_one_hilbertProjection _ _ _ _
  · have heq : mcfFlowProj (V := V) (E := E) c = fun _ ↦ 0 := funext fun Q ↦ by
      rw [mcfFlowProj_def, dite_eq_right hc]
    rw [heq]; exact (LipschitzWith.const (0 : EuclideanSpace ℝ (V × E))).weaken (by norm_num)

/-- Global continuity of `Papers.arxiv_2501_17996.mcfFlowProj`. -/
@[fun_prop] theorem continuous_mcfFlowProj {V E : Type*} [Fintype V] [Fintype E] (c : E → ℝ) :
    Continuous (mcfFlowProj (V := V) (E := E) c) :=
  (lipschitzWith_one_mcfFlowProj c).continuous

/-- Columnwise decomposition of the feasible-flow projection onto `BoxProjection.budgetSimplexProj`.
-/
theorem flowCol_mcfFlowProj_eq {V E : Type*} [Fintype V] [Fintype E] {c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) (Q : EuclideanSpace ℝ (V × E)) (e : E) :
    flowCol (mcfFlowProj c Q) e = BoxProjection.budgetSimplexProj (c e) (flowCol Q e) := by
  let P : EuclideanSpace ℝ (V × E) :=
    WithLp.toLp 2 fun p ↦ BoxProjection.budgetSimplexProj (c p.2) (flowCol Q p.2) p.1
  have hcol : ∀ e' : E, flowCol P e' = BoxProjection.budgetSimplexProj (c e') (flowCol Q e') :=
    fun e' ↦ by ext i; rfl
  have hP_mem : P ∈ mcfFeasibleFlows V E c :=
    mem_mcfFeasibleFlows_iff_flowCol.mpr fun e' ↦ by
      rw [hcol e']; exact BoxProjection.budgetSimplexProj_mem (hc e') _
  have hP_vi : ∀ Y ∈ mcfFeasibleFlows V E c, inner ℝ (Q - P) (Y - P) ≤ 0 := fun Y hY ↦ by
    rw [inner_eq_sum_flowCol]; refine Finset.sum_nonpos fun e' _ ↦ ?_
    have hsub₁ : flowCol (Q - P) e' = flowCol Q e' - flowCol P e' := by ext i; rfl
    have hsub₂ : flowCol (Y - P) e' = flowCol Y e' - flowCol P e' := by ext i; rfl
    rw [hsub₁, hsub₂, hcol e']
    exact BoxProjection.inner_sub_budgetSimplexProj_nonpos (hc e') (flowCol Q e')
      (mem_mcfFeasibleFlows_iff_flowCol.mp hY e')
  have hP_eq : P = mcfFlowProj c Q := (eq_mcfFlowProj_iff hc).mpr ⟨hP_mem, hP_vi⟩
  rw [← hP_eq, hcol e]

/-- Total off-diagonal network utility `U(T) = ∑_{i ≠ j} u_{ij}(T_{ij})`. -/
def mcfUtility {V : Type*} [Fintype V] [DecidableEq V] (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) : ℝ :=
  ∑ i : V, ∑ j : V, if i = j then 0 else u i j (T (i, j))
theorem mcfUtility_def {V : Type*} [Fintype V] [DecidableEq V] (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) :
    mcfUtility u T = ∑ i : V, ∑ j : V, if i = j then 0 else u i j (T (i, j)) := rfl

/-- Expression of `Papers.arxiv_2501_17996.mcfUtility` as a single sum over
`Finset.univ.offDiag`. -/
theorem mcfUtility_eq_sum_offDiag {V : Type*} [Fintype V] [DecidableEq V] (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) :
    mcfUtility u T = ∑ p ∈ (Finset.univ : Finset V).offDiag, u p.1 p.2 (T p) := by
  rw [mcfUtility_def]
  have heq : (Finset.univ : Finset V).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ p.1 ≠ p.2) := by
    ext ⟨i, j⟩; simp [Finset.mem_offDiag]
  rw [heq, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j <;> simp [hij]

/-- Continuity of `Papers.arxiv_2501_17996.mcfUtility u` on
`Papers.arxiv_2501_17996.mcfTrafficDomain V`. -/
theorem continuousOn_mcfUtility {V : Type*} [Fintype V] [DecidableEq V] {u : V → V → ℝ → ℝ}
    (hu : ∀ i j, i ≠ j → ContinuousOn (u i j) (Ioi 0)) :
    ContinuousOn (mcfUtility u) (mcfTrafficDomain V) := by
  rw [show mcfUtility u = fun T ↦ ∑ p ∈ (Finset.univ : Finset V).offDiag, u p.1 p.2 (T p) from
    funext (mcfUtility_eq_sum_offDiag u)]
  refine continuousOn_finsetSum _ fun p hp ↦ ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  exact (hu p.1 p.2 hne).comp (PiLp.continuous_apply 2 _ p).continuousOn fun _ hT ↦ hT p.1 p.2 hne

/-- Concavity of `Papers.arxiv_2501_17996.mcfUtility u` on
`Papers.arxiv_2501_17996.mcfTrafficDomain V`. -/
theorem concaveOn_mcfUtility {V : Type*} [Fintype V] [DecidableEq V] {u : V → V → ℝ → ℝ}
    (hu : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j)) :
    ConcaveOn ℝ (mcfTrafficDomain V) (mcfUtility u) := by
  refine ⟨convex_mcfTrafficDomain V, fun T₁ h₁ T₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mcfUtility_eq_sum_offDiag, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    (hu p.1 p.2 hne).2 (h₁ p.1 p.2 hne) (h₂ p.1 p.2 hne) ha hb hab

/-- Strict midpoint concavity of `Papers.arxiv_2501_17996.mcfUtility u` when `T₁, T₂ ∈
mcfTrafficDomain V`
differ at some off-diagonal pair `(i, j)`. -/
theorem mcfUtility_strictConcave_midpoint {V : Type*} [Fintype V] [DecidableEq V]
    {u : V → V → ℝ → ℝ} (hu : ∀ i j, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (u i j))
    {T₁ T₂ : EuclideanSpace ℝ (V × V)} (h₁ : T₁ ∈ mcfTrafficDomain V)
    (h₂ : T₂ ∈ mcfTrafficDomain V) {i j : V} (hij : i ≠ j) (hne : T₁ (i, j) ≠ T₂ (i, j)) :
    (1 / 2 : ℝ) * mcfUtility u T₁ + (1 / 2 : ℝ) * mcfUtility u T₂ <
      mcfUtility u ((1 / 2 : ℝ) • T₁ + (1 / 2 : ℝ) • T₂) := by
  simp only [mcfUtility_eq_sum_offDiag, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun p hp ↦ ?_)
    ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, ?_⟩
  · have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (hu p.1 p.2 hpne).concaveOn.2 (h₁ p.1 p.2 hpne) (h₂ p.1 p.2 hpne)
        (by positivity) (by positivity) (by norm_num)
  · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (hu i j hij).2 (h₁ i j hij) (h₂ i j hij) hne (by positivity) (by positivity) (by norm_num)

/-- Optimality predicate for the compact flow formulation (Problem (2)): `F` is feasible,
produces strictly positive off-diagonal traffic, and maximizes `U(-F Aᵀ)` over such flows. -/
def IsMcfOptimal {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (F : EuclideanSpace ℝ (V × E)) : Prop :=
  F ∈ mcfFeasibleFlows V E c ∧ mcfFlowOp src tgt F ∈ mcfTrafficDomain V ∧
    ∀ Z ∈ mcfFeasibleFlows V E c, mcfFlowOp src tgt Z ∈ mcfTrafficDomain V →
      mcfUtility u (mcfFlowOp src tgt Z) ≤ mcfUtility u (mcfFlowOp src tgt F)
theorem isMcfOptimal_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (F : EuclideanSpace ℝ (V × E)) :
    IsMcfOptimal src tgt c u F =
      (F ∈ mcfFeasibleFlows V E c ∧ mcfFlowOp src tgt F ∈ mcfTrafficDomain V ∧
        ∀ Z ∈ mcfFeasibleFlows V E c, mcfFlowOp src tgt Z ∈ mcfTrafficDomain V →
          mcfUtility u (mcfFlowOp src tgt Z) ≤ mcfUtility u (mcfFlowOp src tgt F)) := rfl
@[simp, grind =] theorem isMcfOptimal_iff {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src tgt : E → V} {c : E → ℝ} {u : V → V → ℝ → ℝ} {F : EuclideanSpace ℝ (V × E)} :
    IsMcfOptimal src tgt c u F ↔
      F ∈ mcfFeasibleFlows V E c ∧ mcfFlowOp src tgt F ∈ mcfTrafficDomain V ∧
        ∀ Z ∈ mcfFeasibleFlows V E c, mcfFlowOp src tgt Z ∈ mcfTrafficDomain V →
          mcfUtility u (mcfFlowOp src tgt Z) ≤ mcfUtility u (mcfFlowOp src tgt F) := Iff.rfl

/-- Optimality predicate for the split primal formulation (Problem (3)): `(T, F)` satisfies
`T ∈ 𝒯`, `F ∈ ℱ`, `T = -F Aᵀ`, and minimizes `-U(T)` over all feasible `(T', F')`. -/
def IsMcfPairOptimal {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) (F : EuclideanSpace ℝ (V × E)) : Prop :=
  T ∈ mcfTrafficDomain V ∧ F ∈ mcfFeasibleFlows V E c ∧ T = mcfFlowOp src tgt F ∧
    ∀ T' ∈ mcfTrafficDomain V, ∀ F' ∈ mcfFeasibleFlows V E c, T' = mcfFlowOp src tgt F' →
      -mcfUtility u T ≤ -mcfUtility u T'
theorem isMcfPairOptimal_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) (F : EuclideanSpace ℝ (V × E)) :
    IsMcfPairOptimal src tgt c u T F =
      (T ∈ mcfTrafficDomain V ∧ F ∈ mcfFeasibleFlows V E c ∧ T = mcfFlowOp src tgt F ∧
        ∀ T' ∈ mcfTrafficDomain V, ∀ F' ∈ mcfFeasibleFlows V E c, T' = mcfFlowOp src tgt F' →
          -mcfUtility u T ≤ -mcfUtility u T') := rfl
@[simp, grind =] theorem isMcfPairOptimal_iff {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src tgt : E → V} {c : E → ℝ} {u : V → V → ℝ → ℝ}
    {T : EuclideanSpace ℝ (V × V)} {F : EuclideanSpace ℝ (V × E)} :
    IsMcfPairOptimal src tgt c u T F ↔
      T ∈ mcfTrafficDomain V ∧ F ∈ mcfFeasibleFlows V E c ∧ T = mcfFlowOp src tgt F ∧
        ∀ T' ∈ mcfTrafficDomain V, ∀ F' ∈ mcfFeasibleFlows V E c, T' = mcfFlowOp src tgt F' →
          -mcfUtility u T ≤ -mcfUtility u T' := Iff.rfl

/-- Equivalence between split `(T, F)` optimality and compact flow optimality `T = K(F)`. -/
theorem isMcfPairOptimal_iff_isMcfOptimal {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src tgt : E → V} {c : E → ℝ} {u : V → V → ℝ → ℝ}
    {T : EuclideanSpace ℝ (V × V)} {F : EuclideanSpace ℝ (V × E)} :
    IsMcfPairOptimal src tgt c u T F ↔ T = mcfFlowOp src tgt F ∧ IsMcfOptimal src tgt c u F := by
  refine ⟨fun ⟨hT, hF, heq, hmin⟩ ↦ ⟨heq, hF, heq ▸ hT, fun Z hZ hKZ ↦ ?_⟩,
    fun ⟨heq, hF, hKF, hmax⟩ ↦ ⟨heq ▸ hKF, hF, heq, fun T' hT' F' hF' hTF' ↦ ?_⟩⟩
  · have hle := hmin (mcfFlowOp src tgt Z) hKZ Z hZ rfl
    have hU : mcfUtility u T = mcfUtility u (mcfFlowOp src tgt F) := by rw [heq]
    linarith
  · have hle := hmax F' hF' (hTF' ▸ hT')
    have hU : mcfUtility u T' = mcfUtility u (mcfFlowOp src tgt F') := by rw [hTF']
    have hUT : mcfUtility u T = mcfUtility u (mcfFlowOp src tgt F) := by rw [heq]
    linarith

end DomainsAndObjective

end Papers.arxiv_2501_17996
