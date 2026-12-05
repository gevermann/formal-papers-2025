module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhui Zhang, Patrick Jaillet,
   "Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization",
   arXiv:2506.15387, https://arxiv.org/abs/2506.15387. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15387.MultiTimescalePDHG
public import Papers.arxiv_2506_15387.PenaltyAndSimilarity

/-!
# Distributed Primal Decomposition, Algorithm 3, and General Convex Rates

Formalization of `Section 4.3.2`, `Section 4.4`, and `Section 4.5` of `arXiv:2506.15387v2`:
* Variance interpretation of the hierarchical projection (`\eqref{eq:var_interp}`).
* Distributed primal subproblem decomposition and `Algorithm 3` distributed implementation
  (`\eqref{eq:primal-md-obj-decompose}`, `\eqref{eq:primal-approx-prop-decompose}`).
* General convex distributed convergence (`Corollary 4.2`), with the
  repaired `‖K_s‖`-weighted dual sampling distribution `ρ_s ∝ ‖K_s‖ √(D_s^y)` in part (2)
  and a counterexample showing the paper's omitted `‖K_s‖` factor fails.

## Main declarations

* `Papers.arxiv_2506_15387.hierBlockOp_norm_sq_eq_variance`: hierarchical variance identity
  (`\eqref{eq:var_interp}`).
* `Papers.arxiv_2506_15387.localPrimalSubproblemObj`,
  `Papers.arxiv_2506_15387.SatisfiesLocalPrimalApproxProp`,
  `Papers.arxiv_2506_15387.satisfiesLocalPrimalApproxProp_of_isMinOn`,
  `Papers.arxiv_2506_15387.satisfiesLocalPrimalApproxProp_of_gradientSliding_nonstronglyConvex`,
  `Papers.arxiv_2506_15387.satisfiesLocalPrimalApproxProp_of_gradientSliding_stronglyConvex`:
  node-level primal subproblem objective (`\eqref{eq:primal-md-obj-decompose}`), distributed
  approximate optimality (`\eqref{eq:primal-approx-prop-decompose}`), and exact-minimizer /
  gradient-sliding producers.
* `Papers.arxiv_2506_15387.satisfiesPrimalApproxProp_of_localPrimalApproxProp`,
  `Papers.arxiv_2506_15387.distributed_isMultiTimescalePDHGSeq`,
  `Papers.arxiv_2506_15387.distributed_isGradientSlidingSeq_halfNormSq_nonstronglyConvex`,
  `Papers.arxiv_2506_15387.distributed_isGradientSlidingSeq_halfNormSq_stronglyConvex`:
  local-to-global primal reduction (`Algorithm 3`).
* `Papers.arxiv_2506_15387.distributed_general_convex_convergence_global`,
  `Papers.arxiv_2506_15387.distributed_general_convex_convergence_block`:
  `Corollary 4.2`.
* `Papers.arxiv_2506_15387.cor_main1_block_literal_rho_counterexample`: genuine 3-agent
  real-carrier counterexample to omitting `‖K_s‖` in `Corollary 4.2(2)` / `Corollary 4.4(2)`.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Sections
4.3–4.5:
* `\eqref{eq:var_interp}` (lines 1049–1051): `hierBlockOp_norm_sq_eq_variance`.
* `\eqref{eq:primal-md-obj-decompose}`, `\eqref{eq:primal-approx-prop-decompose}`,
  `\label{alg:main-algo-distributed}` (lines 1114–1156): `localPrimalSubproblemObj`,
  `SatisfiesLocalPrimalApproxProp`, `satisfiesLocalPrimalApproxProp_of_isMinOn`,
  `satisfiesLocalPrimalApproxProp_of_gradientSliding_nonstronglyConvex`,
  `satisfiesLocalPrimalApproxProp_of_gradientSliding_stronglyConvex`,
  `satisfiesPrimalApproxProp_of_localPrimalApproxProp`, `distributed_isMultiTimescalePDHGSeq`,
  `distributed_isGradientSlidingSeq_halfNormSq_nonstronglyConvex`,
  `distributed_isGradientSlidingSeq_halfNormSq_stronglyConvex`.
* `\label{cor:main1}` (lines 1171–1190):
  `distributed_general_convex_convergence_global`, `distributed_general_convex_convergence_block`.

## Formalization notes

In `Corollary 4.2(2)` (`main_v2.tex` lines 1184, 1186), the paper writes
`ρ_s = (lam_s) / (∑_{s'} lam_{s'})` omitting the factor `‖K_s‖` required by `Corollary 3.3`
(`ρ_s = ‖K_s‖ √(D_s^y) / ∑_{s'} ‖K_{s'}‖ √(D_{s'}^y)`). `cor_main1_block_literal_rho_counterexample`
exhibits an explicit 3-agent distributed instance satisfying `HasConsensusKernel`, pairwise block
orthogonality, and `IsBlockFunctionSimilar` where the literal formula violates the rate identity
`∑_s ‖K_s‖^2 D_s^y / ρ_s = A^2 / 2` in both cases (2a) and (2b), and
`distributed_general_convex_convergence_block` proves the sharp bound with `ρ_s ∝ ‖K_s‖ lam_s`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2506_15387

/-! ### 1. Hierarchical Variance Interpretation (`\eqref{eq:var_interp}`) -/

section HierarchicalVariance

/-- **Variance interpretation of hierarchical projection (`\eqref{eq:var_interp}`, `main_v2.tex`
lines 1049–1051)**: for a finite rooted hierarchical tree `(child, desc)` under the Euclidean
`ℓ₂` norm, letting `\mu_s(i) = |desc i| / |desc s|` and `gBar i = nodeMean desc i g`,
`‖P_s g‖^2 = |desc s| * ∑ i : child s, \mu_s(i) * ‖gBar i.1 - ∑ j, \mu_s(j) • gBar j.1‖^2`,
matching `|Descendant(s)| * \mathrm{Var}_{i ~ \mu_s}(\overline{f'}_i)` in
`\eqref{eq:var_interp}`. -/
theorem hierBlockOp_norm_sq_eq_variance {S V Ebar : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
    {child : S → Finset (S ⊕ V)} {desc : S ⊕ V → Finset V}
    (ht : IsHierarchicalTree child desc) (s : S) (g : PiLp 2 (fun _ : V ↦ Ebar)) :
    let K_s := hierBlockOp (Ebar := Ebar) child desc s
    let P_s := K_s.adjoint ∘L (K_s ∘L K_s.adjoint).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _) ∘L K_s
    let μ_s : child s → ℝ := fun i ↦ ((desc i.1).card : ℝ) / ((desc (Sum.inl s)).card : ℝ)
    let gBar : S ⊕ V → Ebar := fun u ↦ nodeMean desc u g
    ‖P_s g‖ ^ 2 =
      ((desc (Sum.inl s)).card : ℝ) *
        ∑ i : child s, μ_s i * ‖gBar i.1 - ∑ j : child s, μ_s j • gBar j.1‖ ^ 2 := by
  intro K_s P_s μ_s gBar
  obtain ⟨hinner1, hinner2⟩ := hierBlockOp_proj_inner_eq ht s g g
  have hnorm : ‖P_s g‖ ^ 2 =
      ∑ i : child s, ((desc i.1).card : ℝ) * ‖K_s g i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hinner1, hinner2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
  have hmean_sum : ∑ j : child s, μ_s j • gBar j.1 = nodeMean desc (Sum.inl s) g := by
    have hsum_d : ∑ j : child s, ((desc j.1).card : ℝ) • nodeMean desc j.1 g =
        ∑ v ∈ desc (Sum.inl s), g v := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (child s)),
          ((desc j.1).card : ℝ) • nodeMean desc j.1 g = ∑ v ∈ desc j.1, g v := fun j _ ↦ by
        have hpos : 0 < (desc j.1).card := by
          cases h : j.1 with
          | inl u => exact (ht.2.1 u).card_pos
          | inr v => rw [ht.1 v]; exact Finset.card_singleton v ▸ zero_lt_one
        have hne : ((desc j.1).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
        rw [nodeMean_apply, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_coe_sort (s := child s) (f := fun j ↦ ∑ v ∈ desc j, g v),
        ht.2.2.2.1 s, Finset.sum_biUnion (ht.2.2.2.2.1 s)]
    have hrew : ∀ j : child s, μ_s j • gBar j.1 =
        ((desc (Sum.inl s)).card : ℝ)⁻¹ • (((desc j.1).card : ℝ) • nodeMean desc j.1 g) :=
      fun j ↦ by
        dsimp only [μ_s, gBar]
        rw [smul_smul, div_eq_inv_mul]
    simp_rw [hrew, ← Finset.smul_sum, hsum_d, nodeMean_apply]
  have hs_pos : 0 < (desc (Sum.inl s)).card := (ht.2.1 s).card_pos
  have hs_ne : ((desc (Sum.inl s)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs_pos.ne'
  rw [hnorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hmean_sum]
  dsimp only [K_s, μ_s, gBar]
  rw [hierBlockOp_apply]
  have hcoef : ((desc (Sum.inl s)).card : ℝ) *
      (((desc i.1).card : ℝ) / ((desc (Sum.inl s)).card : ℝ)) = ((desc i.1).card : ℝ) := by
    field_simp
  rw [← mul_assoc, hcoef]

end HierarchicalVariance

/-! ### 2. Distributed Primal Decomposition and Algorithm 3 -/

section DistributedAlgorithm3

variable {S V Ebar : Type*} [Fintype S] [Fintype V]
  [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [CompleteSpace Ebar]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
  [∀ s, CompleteSpace (Y s)]

/-- Local per-agent primal mirror-descent objective `\phi_v^k(x_v)`
(`\eqref{eq:primal-md-obj-decompose}`, `main_v2.tex` line 1116). Restricting
`(blockDiagOp K).adjoint yBar` to coordinate `v` matches `∑ s, K_{s, v}^* \overline{y}_s^k`. -/
def localPrimalSubproblemObj (f : V → Ebar → ℝ) (w_x : Ebar → ℝ)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (xPrev : S → Ebar) (v : V) (x : Ebar) : ℝ :=
  f v x + ⟪(blockDiagOp K).adjoint yBar v, x⟫_ℝ +
    ∑ s : S, η_s s * bregmanDivergence w_x x (xPrev s)

/-- Defining formula of `localPrimalSubproblemObj`. -/
theorem localPrimalSubproblemObj_def (f : V → Ebar → ℝ) (w_x : Ebar → ℝ)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (xPrev : S → Ebar) (v : V) (x : Ebar) :
    localPrimalSubproblemObj f w_x K yBar η_s xPrev v x =
      f v x + ⟪(blockDiagOp K).adjoint yBar v, x⟫_ℝ +
        ∑ s : S, η_s s * bregmanDivergence w_x x (xPrev s) := rfl

@[simp, grind =]
theorem localPrimalSubproblemObj_apply (f : V → Ebar → ℝ) (w_x : Ebar → ℝ)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (xPrev : S → Ebar) (v : V) (x : Ebar) :
    localPrimalSubproblemObj f w_x K yBar η_s xPrev v x =
      f v x + ⟪(blockDiagOp K).adjoint yBar v, x⟫_ℝ +
        ∑ s : S, η_s s * bregmanDivergence w_x x (xPrev s) := rfl

/-- Global separable primal subproblem objective decomposes as the sum of
`localPrimalSubproblemObj` over all agents `v ∈ V` (`main_v2.tex` line 1114–1116). -/
theorem primalSubproblemObj_eq_sum_localPrimalSubproblemObj (f : V → Ebar → ℝ) (w_x : Ebar → ℝ)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (XPrev : S → PiLp 2 (fun _ : V ↦ Ebar))
    (hw_x : Differentiable ℝ w_x) (X : PiLp 2 (fun _ : V ↦ Ebar)) :
    primalSubproblemObj (liftedObj f) (piSumPotential (fun _ : V ↦ w_x)) K yBar η_s XPrev X =
      ∑ v : V, localPrimalSubproblemObj f w_x K yBar η_s (fun s ↦ XPrev s v) v (X v) := by
  rw [primalSubproblemObj_apply, liftedObj_apply, PiLp.inner_apply]
  have hbreg : ∀ s : S,
      bregmanDivergence (piSumPotential (fun _ : V ↦ w_x)) X (XPrev s) =
        ∑ v : V, bregmanDivergence w_x (X v) (XPrev s v) := fun s ↦
    bregmanDivergence_piSumPotential (fun v ↦ hw_x (XPrev s v)) X
  simp_rw [hbreg, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [localPrimalSubproblemObj_apply, Finset.sum_add_distrib]

/-- Node-level approximate optimality condition (`\eqref{eq:primal-approx-prop-decompose}`,
`main_v2.tex` line 1120). -/
def SatisfiesLocalPrimalApproxProp (Xbar : Set Ebar) (f : V → Ebar → ℝ) (w_x : Ebar → ℝ)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (xPrev : S → Ebar) (invC : ℝ) (v : V)
    (xCur xHat : Ebar) (δ_v : Ebar → ℝ) : Prop :=
  ∀ x ∈ Xbar,
    localPrimalSubproblemObj f w_x K yBar η_s xPrev v xHat ≤
      localPrimalSubproblemObj f w_x K yBar η_s xPrev v x -
        (invC + ∑ s : S, η_s s) * bregmanDivergence w_x x xCur + δ_v x

/-- Defining formula of `SatisfiesLocalPrimalApproxProp`. -/
theorem satisfiesLocalPrimalApproxProp_def (Xbar : Set Ebar) (f : V → Ebar → ℝ) (w_x : Ebar → ℝ)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (xPrev : S → Ebar) (invC : ℝ) (v : V)
    (xCur xHat : Ebar) (δ_v : Ebar → ℝ) :
    SatisfiesLocalPrimalApproxProp Xbar f w_x K yBar η_s xPrev invC v xCur xHat δ_v ↔
      ∀ x ∈ Xbar,
        localPrimalSubproblemObj f w_x K yBar η_s xPrev v xHat ≤
          localPrimalSubproblemObj f w_x K yBar η_s xPrev v x -
            (invC + ∑ s : S, η_s s) * bregmanDivergence w_x x xCur + δ_v x := Iff.rfl

/-- Exact local minimization of `localPrimalSubproblemObj` yields
`SatisfiesLocalPrimalApproxProp` with `xHat = xCur`, `invC = 0`, and `δ_v = 0`. -/
theorem satisfiesLocalPrimalApproxProp_of_isMinOn {Xbar : Set Ebar} {p_x : Seminorm ℝ Ebar}
    {f : V → Ebar → ℝ} {w_x : Ebar → ℝ}
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (xPrev : S → Ebar) (v : V) {xCur : Ebar}
    (hf : ConvexOn ℝ Xbar (f v)) (hw : IsDistanceGeneratingFun Xbar p_x 1 w_x)
    (hxCur : xCur ∈ Xbar)
    (hmin : ∀ x ∈ Xbar, localPrimalSubproblemObj f w_x K yBar η_s xPrev v xCur ≤
      localPrimalSubproblemObj f w_x K yBar η_s xPrev v x) :
    SatisfiesLocalPrimalApproxProp Xbar f w_x K yBar η_s xPrev 0 v xCur xCur (fun _ ↦ 0) := by
  intro x hx
  let q : Ebar → ℝ := fun z ↦ f v z + ⟪(blockDiagOp K).adjoint yBar v, z⟫_ℝ
  have h3 := bregman_sum_prox_le (q := q) (s := Finset.univ) (η_i := η_s) (x_i := xPrev)
    (hf.add ((innerSL ℝ ((blockDiagOp K).adjoint yBar v)).convexOn hw.1)) hw hxCur hx
    fun z hz ↦ by simpa only [q, localPrimalSubproblemObj_apply] using hmin z hz
  rw [show ∑ s : S, η_s s * bregmanDivergence w_x x xCur =
    (∑ s : S, η_s s) * bregmanDivergence w_x x xCur by rw [← Finset.sum_mul]] at h3
  simp only [q, localPrimalSubproblemObj_apply, zero_add, add_zero] at h3 ⊢
  linarith

/-- Running `T_k ≥ 1` local steps of generalized gradient sliding (`μ ≥ 0` regime) with
`λ_t = t + 1` and `β_t = t / 2` on agent `v` yields `SatisfiesLocalPrimalApproxProp` with
`invC = 0` and
`δ_v(x) = (2 η_k / (T_k (T_k + 3))) (D(x, xInit) - D(x, u T_k)) + 4 M_f^2 / (η_k (T_k + 3))`. -/
theorem satisfiesLocalPrimalApproxProp_of_gradientSliding_nonstronglyConvex
    {Xbar : Set Ebar} {p_x : Seminorm ℝ Ebar} {μ M_f : ℝ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar} {w_x : Ebar → ℝ}
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    {η_s : S → ℝ} (xPrev : S → Ebar) (v : V) {xInit : Ebar} {T_k : ℕ}
    {u : ℕ → Ebar} {xHat : Ebar}
    (hf : IsSubgradBregmanBounded Xbar p_x μ M_f (f v) (f' v))
    (hw : IsDistanceGeneratingFun Xbar p_x 1 w_x)
    (hη_nn : ∀ s, 0 ≤ η_s s) (hη_pos : 0 < ∑ s : S, η_s s)
    (hxInit : xInit ∈ Xbar) (hT : 1 ≤ T_k)
    (hgs : IsGradientSlidingSeq Xbar w_x (f' v) Finset.univ η_s
      ((blockDiagOp K).adjoint yBar v) xPrev xInit T_k
      (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) u xHat) :
    let η_k := ∑ s : S, η_s s
    SatisfiesLocalPrimalApproxProp Xbar f w_x K yBar η_s xPrev 0 v (u T_k) xHat
      (fun x ↦ (2 * η_k / ((T_k : ℝ) * ((T_k : ℝ) + 3))) *
        (bregmanDivergence w_x x xInit - bregmanDivergence w_x x (u T_k)) +
        4 * M_f ^ 2 / (η_k * ((T_k : ℝ) + 3))) := by
  intro η_k x hx
  have hcor := gradientSliding_bound_nonstronglyConvex hf hw (fun s _ ↦ hη_nn s) hη_pos hxInit
    hT hgs hx
  dsimp only at hcor
  have hT_pos : (0 : ℝ) < T_k := Nat.cast_pos.2 (by omega)
  have hT3 : (T_k : ℝ) + 3 ≠ 0 := by linarith
  have hcoef : (((T_k : ℝ) + 1) * ((T_k : ℝ) + 2)) / ((T_k : ℝ) * ((T_k : ℝ) + 3)) * η_k =
      η_k + 2 * η_k / ((T_k : ℝ) * ((T_k : ℝ) + 3)) := by field_simp [hT_pos.ne', hT3]; ring
  rw [hcoef] at hcor
  simp only [localPrimalSubproblemObj_apply, zero_add]
  rw [inner_sub_right] at hcor
  linarith

/-- Running `T_k ≥ 1` local steps of generalized gradient sliding (`μ > 0` and `C < ∞` regime)
with `λ_t = t` and `β_t = (t + 1) μ / (2 η_k C) + (t - 1) / 2` on agent `v` yields
`SatisfiesLocalPrimalApproxProp` with `invC = μ / C` and
`δ_v(x) = ((2 M_f^2 / η_k) / (T_k (T_k + 1))) ∑_{t=1}^{T_k} λ_t / β_t`. -/
theorem satisfiesLocalPrimalApproxProp_of_gradientSliding_stronglyConvex
    {Xbar : Set Ebar} {p_x : Seminorm ℝ Ebar} {μ M_f C : ℝ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar} {w_x : Ebar → ℝ}
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    {η_s : S → ℝ} (xPrev : S → Ebar) (v : V) {xInit : Ebar} {T_k : ℕ}
    {u : ℕ → Ebar} {xHat : Ebar}
    (hf : IsSubgradBregmanBounded Xbar p_x μ M_f (f v) (f' v)) (hμ : 0 < μ)
    (hw : IsDistanceGeneratingFun Xbar p_x 1 w_x) (hC : IsBregmanQuadBounded Xbar p_x C w_x)
    (hη_nn : ∀ s, 0 ≤ η_s s) (hη_pos : 0 < ∑ s : S, η_s s)
    (hxInit : xInit ∈ Xbar) (hT : 1 ≤ T_k)
    (hgs : IsGradientSlidingSeq Xbar w_x (f' v) Finset.univ η_s
      ((blockDiagOp K).adjoint yBar v) xPrev xInit T_k
      (fun t ↦ ((t : ℝ) + 1) * μ / (2 * (∑ s : S, η_s s) * C) + ((t : ℝ) - 1) / 2)
      (fun t ↦ (t : ℝ)) u xHat) :
    let η_k := ∑ s : S, η_s s
    let lam : ℕ → ℝ := fun t ↦ (t : ℝ)
    let β : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1) * μ / (2 * η_k * C) + ((t : ℝ) - 1) / 2
    SatisfiesLocalPrimalApproxProp Xbar f w_x K yBar η_s xPrev (μ / C) v (u T_k) xHat
      (fun _ ↦ (2 * M_f ^ 2 / η_k) / ((T_k : ℝ) * ((T_k : ℝ) + 1)) *
        ∑ t ∈ Finset.Icc 1 T_k, lam t / β t) := by
  intro η_k lam β x hx
  have hcor := gradientSliding_bound_stronglyConvex hf hμ hw hC (fun s _ ↦ hη_nn s) hη_pos hxInit
    hT hgs hx
  dsimp only at hcor
  simp only [localPrimalSubproblemObj_apply]
  rw [inner_sub_right] at hcor
  linarith

/-- Local per-node approximate optimality (`\eqref{eq:primal-approx-prop-decompose}`) sums across
`v : V` to global `SatisfiesPrimalApproxProp` (`\eqref{eq:primal-approx-prop}`) with
`δ X = ∑ v : V, δ_v (X v)`. -/
theorem satisfiesPrimalApproxProp_of_localPrimalApproxProp (Xbar : Set Ebar) (f : V → Ebar → ℝ)
    (w_x : Ebar → ℝ) (hw_x : Differentiable ℝ w_x)
    (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s) (yBar : PiLp 2 Y)
    (η_s : S → ℝ) (XPrev : S → PiLp 2 (fun _ : V ↦ Ebar)) (invC : ℝ)
    (XCur XHat : PiLp 2 (fun _ : V ↦ Ebar)) (δ_v : V → Ebar → ℝ)
    (hloc : ∀ v : V, SatisfiesLocalPrimalApproxProp Xbar f w_x K yBar η_s
      (fun s ↦ XPrev s v) invC v (XCur v) (XHat v) (δ_v v)) :
    SatisfiesPrimalApproxProp (liftedConvexSet (V := V) Xbar) (liftedObj f)
      (piSumPotential (fun _ : V ↦ w_x)) K yBar η_s XPrev invC XCur XHat
      (fun X ↦ ∑ v : V, δ_v v (X v)) := by
  intro X hX
  rw [primalSubproblemObj_eq_sum_localPrimalSubproblemObj f w_x K yBar η_s XPrev hw_x XHat,
    primalSubproblemObj_eq_sum_localPrimalSubproblemObj f w_x K yBar η_s XPrev hw_x X,
    bregmanDivergence_piSumPotential (fun v ↦ hw_x (XCur v)) X,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ ↦ hloc v (X v) (hX v)

/-- **Distributed Algorithm 3 trajectory bridge (`\label{alg:main-algo-distributed}`,
`main_v2.tex` lines 1135–1156)**: if each dual agent `s` runs the periodic multi-timescale update
and each primal agent `v` locally updates `(x_v^k, xHat_v^k)` satisfying
`SatisfiesLocalPrimalApproxProp` with error `δ_v k v`, then `(X, Xhat, y)` forms a valid global
`IsMultiTimescalePDHGSeq` trajectory with `δ k X = ∑ v : V, δ_v k v (X v)`. -/
theorem distributed_isMultiTimescalePDHGSeq {Xbar : Set Ebar} (f : V → Ebar → ℝ) {w_x : Ebar → ℝ}
    (hw_x : Differentiable ℝ w_x) (K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s)
    (Rstar : ∀ s, Y s → EReal) (wY : ∀ s, Y s → ℝ)
    {xInit : PiLp 2 (fun _ : V ↦ Ebar)} {yInit : ∀ s, Y s}
    {N : ℕ} {r N_s : S → ℕ} {α : S → ℕ → ℝ} {θ : ℤ → ℝ} {η_ks : ℕ → S → ℝ}
    {τ : S → ℕ → ℝ} {invC : ℝ} {δ_v : ℕ → V → Ebar → ℝ}
    {X Xhat : ℤ → PiLp 2 (fun _ : V ↦ Ebar)} {y : ∀ s, ℤ → Y s}
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = yInit s)
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let Θ_s : ℝ := ∑ i ∈ Finset.range (r s), θ ((r s : ℤ) * (i_s : ℤ) + (i : ℤ))
      let g_s : Y s := -(Θ_s⁻¹ • K s (multiTimescaleExtrap r α θ X Xhat s i_s))
      y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
        ∀ y_s ∈ erealEffDom (Rstar s),
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
            τ s i_s * bregmanDivergence (wY s) (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
            τ s i_s * bregmanDivergence (wY s) y_s (y s ((i_s : ℤ) - 1)))
    (hprimal_loc : ∀ k ∈ Finset.range (N + 1),
      X (k : ℤ) ∈ liftedConvexSet (V := V) Xbar ∧
        Xhat (k : ℤ) ∈ liftedConvexSet (V := V) Xbar ∧
        ∀ v : V, SatisfiesLocalPrimalApproxProp Xbar f w_x K (dualGlobalVec r y k)
          (fun s ↦ η_ks k s) (fun s ↦ X ((k : ℤ) - (r s : ℤ)) v) invC v
          (X (k : ℤ) v) (Xhat (k : ℤ) v) (δ_v k v)) :
    IsMultiTimescalePDHGSeq (liftedConvexSet (V := V) Xbar) (liftedObj f)
      (piSumPotential (fun _ : V ↦ w_x)) K Rstar wY xInit yInit N r N_s α θ η_ks τ invC
      (fun k X' ↦ ∑ v : V, δ_v k v (X' v)) X Xhat y :=
  ⟨hrNs, hinitX, hinitY, hdual, fun k hk ↦
    let ⟨hX, hXhat, hloc⟩ := hprimal_loc k hk
    ⟨hX, hXhat, satisfiesPrimalApproxProp_of_localPrimalApproxProp Xbar f w_x hw_x K
      (dualGlobalVec r y k) (fun s ↦ η_ks k s) (fun s ↦ X ((k : ℤ) - (r s : ℤ))) invC
      (X (k : ℤ)) (Xhat (k : ℤ)) (δ_v k) hloc⟩⟩

private lemma distributed_isGradientSlidingSeq_halfNormSq {Xbar : Set Ebar}
    {f' : V → Ebar → Ebar} {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {yBar : PiLp 2 Y} {η_s : S → ℝ} (XPrev : S → PiLp 2 (fun _ : V ↦ Ebar))
    {xInit : PiLp 2 (fun _ : V ↦ Ebar)} {T : ℕ} {β lam : ℕ → ℝ}
    {u_v : V → ℕ → Ebar} {uHat_v : V → Ebar}
    (hgs : ∀ v : V,
      IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) Finset.univ η_s
        ((blockDiagOp K).adjoint yBar v) (fun s ↦ XPrev s v) (xInit v) T β lam
        (u_v v) (uHat_v v)) :
    IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar)
      (piSumPotential (fun _ : V ↦ (halfNormSq : Ebar → ℝ))) (liftedSubgrad f') Finset.univ η_s
      ((blockDiagOp K).adjoint yBar) XPrev xInit T β lam
      (fun t ↦ (WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ u_v v t))
      ((WithLp.equiv 2 (∀ _ : V, Ebar)).symm uHat_v) := by
  refine ⟨?_, ?_, ?_⟩
  · ext v; simp only [WithLp.equiv_symm_apply]; exact (hgs v).1
  · intro t ht
    refine ⟨fun v ↦ ((hgs v).2.1 t ht).1, fun Y' hY' ↦ ?_⟩
    have hsum_step := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
      ((hgs v).2.1 t ht).2 (Y' v) (hY' v)
    have hinner_u :
        ⟪(blockDiagOp K).adjoint yBar + liftedSubgrad f'
            ((WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ u_v v (t - 1))),
          (WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ u_v v t)⟫_ℝ =
        ∑ v : V, ⟪(blockDiagOp K).adjoint yBar v + f' v (u_v v (t - 1)), u_v v t⟫_ℝ := by
      simp [PiLp.inner_apply, liftedSubgrad_apply]
    have hinner_Y :
        ⟪(blockDiagOp K).adjoint yBar + liftedSubgrad f'
            ((WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ u_v v (t - 1))), Y'⟫_ℝ =
        ∑ v : V, ⟪(blockDiagOp K).adjoint yBar v + f' v (u_v v (t - 1)), Y' v⟫_ℝ := by
      simp [PiLp.inner_apply, liftedSubgrad_apply]
    have hbreg_prev : ∀ X : PiLp 2 (fun _ : V ↦ Ebar),
        ∑ s : S, η_s s * bregmanDivergence (piSumPotential (fun _ : V ↦ halfNormSq)) X (XPrev s) =
          ∑ v : V, ∑ s : S, η_s s * bregmanDivergence halfNormSq (X v) (XPrev s v) := fun X ↦ by
      simp_rw [bregmanDivergence_piSumPotential (fun v ↦ differentiable_halfNormSq (XPrev _ v)) X,
        Finset.mul_sum]
      exact Finset.sum_comm
    have hbreg_cur : ∀ X : PiLp 2 (fun _ : V ↦ Ebar),
        bregmanDivergence (piSumPotential (fun _ : V ↦ halfNormSq)) X
            ((WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ u_v v (t - 1))) =
          ∑ v : V, bregmanDivergence halfNormSq (X v) (u_v v (t - 1)) := fun X ↦
      bregmanDivergence_piSumPotential (fun v ↦ differentiable_halfNormSq _) X
    have hdist : ∀ c : ℝ, ∀ f : V → ℝ, c * (∑ v : V, f v) = ∑ v : V, c * f v :=
      fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hinner_u, hinner_Y, hbreg_prev, hbreg_prev, hbreg_cur, hbreg_cur, hdist, hdist]
    simpa only [Finset.sum_add_distrib, WithLp.equiv_symm_apply] using hsum_step
  · ext v
    have hv := (hgs v).2.2
    simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact hv

/-- When each agent `v : V` runs `T_k ≥ 1` local steps of generalized gradient sliding on `f v`
using `halfNormSq` (with `β_t = t / 2` and `λ_t = t + 1`), the assembled vector `(X^k, Xhat^k)`
satisfies the global general-convex `IsGradientSlidingSeq` hypothesis needed by
`distributed_general_convex_convergence_global` and
`distributed_general_convex_convergence_block`. -/
lemma distributed_isGradientSlidingSeq_halfNormSq_nonstronglyConvex {Xbar : Set Ebar}
    {f' : V → Ebar → Ebar} {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {yBar : PiLp 2 Y} {η_s : S → ℝ} (XPrev : S → PiLp 2 (fun _ : V ↦ Ebar))
    {xInit : PiLp 2 (fun _ : V ↦ Ebar)} {T : ℕ}
    {u_v : V → ℕ → Ebar} {uHat_v : V → Ebar}
    (hgs : ∀ v : V,
      IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) Finset.univ η_s
        ((blockDiagOp K).adjoint yBar v) (fun s ↦ XPrev s v) (xInit v) T
        (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_v v) (uHat_v v)) :
    IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar)
      (piSumPotential (fun _ : V ↦ (halfNormSq : Ebar → ℝ))) (liftedSubgrad f') Finset.univ η_s
      ((blockDiagOp K).adjoint yBar) XPrev xInit T
      (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1)
      (fun t ↦ (WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ u_v v t))
      ((WithLp.equiv 2 (∀ _ : V, Ebar)).symm uHat_v) :=
  distributed_isGradientSlidingSeq_halfNormSq XPrev hgs

/-- When each agent `v : V` runs `T_k ≥ 1` local steps of generalized gradient sliding on
`f v` using `halfNormSq` (with `λ_t = t` and `β_t = (t + 1) μ / (2 η_k) + (t - 1) / 2`), the
assembled vector `(X^k, Xhat^k)` satisfies the global strongly-convex `IsGradientSlidingSeq`
hypothesis needed by `Corollary 3.5`. -/
lemma distributed_isGradientSlidingSeq_halfNormSq_stronglyConvex {Xbar : Set Ebar}
    {f' : V → Ebar → Ebar} {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {yBar : PiLp 2 Y} {η_s : S → ℝ} (XPrev : S → PiLp 2 (fun _ : V ↦ Ebar))
    {xInit : PiLp 2 (fun _ : V ↦ Ebar)} {T : ℕ} {μ : ℝ}
    {u_v : V → ℕ → Ebar} {uHat_v : V → Ebar}
    (hgs : ∀ v : V,
      IsGradientSlidingSeq Xbar (halfNormSq : Ebar → ℝ) (f' v) Finset.univ η_s
        ((blockDiagOp K).adjoint yBar v) (fun s ↦ XPrev s v) (xInit v) T
        (fun t ↦ ((t : ℝ) + 1) * μ / (2 * (∑ s : S, η_s s) * 1) + ((t : ℝ) - 1) / 2)
        (fun t ↦ (t : ℝ)) (u_v v) (uHat_v v)) :
    IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar)
      (piSumPotential (fun _ : V ↦ (halfNormSq : Ebar → ℝ))) (liftedSubgrad f') Finset.univ η_s
      ((blockDiagOp K).adjoint yBar) XPrev xInit T
      (fun t ↦ ((t : ℝ) + 1) * μ / (2 * (∑ s : S, η_s s) * 1) + ((t : ℝ) - 1) / 2)
      (fun t ↦ (t : ℝ))
      (fun t ↦ (WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ u_v v t))
      ((WithLp.equiv 2 (∀ _ : V, Ebar)).symm uHat_v) :=
  distributed_isGradientSlidingSeq_halfNormSq XPrev hgs

end DistributedAlgorithm3

/-! ### 3. General Convex Distributed Convergence (`Corollary 4.2`) -/

section Corollary42

variable {S V Ebar : Type*} [Fintype S] [Fintype V] [Nonempty S] [Nonempty V]
  [NormedAddCommGroup Ebar] [InnerProductSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
  [∀ s, FiniteDimensional ℝ (Y s)]

omit [FiniteDimensional ℝ Ebar] in
private lemma exists_sub_consensusProj_ne_zero_of_nontrivial [Nontrivial Ebar]
    (hcard : 2 ≤ Fintype.card V) :
    ∃ Z : PiLp 2 (fun _ : V ↦ Ebar),
      (1 - consensusProj (V := V) (Ebar := Ebar)) Z ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := exists_ne (0 : Ebar)
  have hlt : 1 < Fintype.card V := by omega
  obtain ⟨v₀, v₁, hne⟩ := Fintype.one_lt_card_iff.1 hlt
  let Z : PiLp 2 (fun _ : V ↦ Ebar) :=
    (WithLp.equiv 2 (∀ _ : V, Ebar)).symm (fun v ↦ if v = v₀ then e else 0)
  refine ⟨Z, fun h0 ↦ he ?_⟩
  have hconst := (sub_consensusProj_eq_zero_iff Z).1 h0 v₀ v₁
  simpa [Z, hne.symm] using hconst

/-- **Corollary 4.2, part (1) (`\label{cor:main1}`, `main_v2.tex` lines 1171–1181, global
`\widehat{a}_1`-similar case)**:
taking Euclidean `l_2` norms, `w_x(x) = \frac{1}{2}\|x\|^2`, `w_{y_s}(y_s) = \frac{1}{2}\|y_s\|^2`,
`y_s^{init} = 0`, `\rho_s = \|K_s\| / \sum_{s'} \|K_{s'}\|`, `R_s = \widehat{R}_s^{ccv}` (1a) or
`\widehat{R}_s^{prj}` (1b), and `N \ge \frac{2\sqrt{3}\overline{r} A \sqrt{D^X}}{\epsilon}`
with `T \ge \lfloor 4 M^2 (N + 1) / (\overline{r} S_\kappa^2) \rfloor`:
* **(1a)** the ergodic output `X^{erg}` is an `(\epsilon, \epsilon / \xi)`-solution;
* **(1b)** if `\widehat{a}_1 > 0`, the projected output `\Pi X^{erg}` is an
  `(\epsilon(1 + 1/\xi), 0)`-solution. -/
theorem distributed_general_convex_convergence_global [Nontrivial Ebar]
    (hcardV : 2 ≤ Fintype.card V)
    {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {μ M_f D_X aHat1 ε ξ lam : ℝ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {xInit Xstar : PiLp 2 (fun _ : V ↦ Ebar)} {N T : ℕ} {r N_s : S → ℕ}
    {u_gs : ℕ → ℕ → PiLp 2 (fun _ : V ↦ Ebar)}
    {X Xhat : ℤ → PiLp 2 (fun _ : V ↦ Ebar)} {y : ∀ s, ℤ → Y s}
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    (hK : HasConsensusKernel (blockDiagOp K))
    (hsim : IsGlobalFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f aHat1 K)
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hxInit : xInit ∈ liftedConvexSet (V := V) Xbar)
    (hDX_pos : 0 < D_X)
    (hDX : bregmanDivergence (piSumPotential (fun _ : V ↦ halfNormSq)) Xstar xInit ≤ D_X)
    (hε : 0 < ε) (hξ : 0 < ξ) (hlam : 0 ≤ lam)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hK_pos : ∀ s, 0 < ‖K s‖)
    (hT : 1 ≤ T)
    (hT_low :
      let ρ : S → ℝ := fun s ↦ ‖K s‖ / ∑ s' : S, ‖K s'‖
      let D_y : S → ℝ := fun _ ↦ (1 / 2 : ℝ) * lam ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let rBar := ∑ s' : S, (r s' : ℝ) * ρ s'
      let M := Real.sqrt (Fintype.card V) * M_f
      ⌊4 * M ^ 2 * (N + 1 : ℝ) / (rBar * S_κ ^ 2)⌋ ≤ (T : ℤ))
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = (0 : Y s))
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let ρ : S → ℝ := fun s' ↦ ‖K s'‖ / ∑ s'' : S, ‖K s''‖
      let D_y : S → ℝ := fun _ ↦ (1 / 2 : ℝ) * lam ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let η := S_κ * Real.sqrt (8 / (3 * D_X))
      let τ_s : ℝ := 2 * ‖K s‖ ^ 2 / (ρ s * η)
      let g_s : Y s := -(((r s : ℝ))⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s))
      let Rstar_s := TauCeti.fenchelConjugate (innerₗ (Y s))
        (scaledDualNormEReal (normSeminorm ℝ (Y s)) lam)
      y s (i_s : ℤ) ∈ erealEffDom Rstar_s ∧
        ∀ y_s ∈ erealEffDom Rstar_s,
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar_s (y s (i_s : ℤ))).toReal +
            τ_s * bregmanDivergence halfNormSq (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar_s y_s).toReal +
            τ_s * bregmanDivergence halfNormSq y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      let ρ : S → ℝ := fun s' ↦ ‖K s'‖ / ∑ s'' : S, ‖K s''‖
      let D_y : S → ℝ := fun _ ↦ (1 / 2 : ℝ) * lam ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let η := S_κ * Real.sqrt (8 / (3 * D_X))
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar)
          (piSumPotential (fun _ : V ↦ halfNormSq)) (liftedSubgrad f') Finset.univ
          (fun s ↦ η * ρ s) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ))) :
    let ρ : S → ℝ := fun s ↦ ‖K s‖ / ∑ s' : S, ‖K s'‖
    let rBar : ℝ := ∑ s : S, (r s : ℝ) * ρ s
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))
    let pF_all := normSeminorm ℝ (PiLp 2 Y)
    let σ_K := minNonzeroSingularVal pE pF_all (blockDiagOp K)
    let xErg := (ergodicOutput N r (fun _ ↦ 1) Xhat y).1
    (lam = (ξ + aHat1) / σ_K →
      2 * Real.sqrt 3 * rBar * ((∑ s : S, ‖K s‖) / σ_K * (ξ + aHat1)) * Real.sqrt D_X / ε ≤
        (N : ℝ) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        ε (ε / ξ) xErg) ∧
    (0 < aHat1 → lam = (1 + ξ) * aHat1 / σ_K →
      2 * Real.sqrt 3 * rBar * ((1 + ξ) * (∑ s : S, ‖K s‖) * aHat1 / σ_K) * Real.sqrt D_X / ε ≤
        (N : ℝ) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        (ε * (1 + 1 / ξ)) 0 (consensusProj (V := V) (Ebar := Ebar) xErg)) := by
  intro ρ rBar pE pF_all σ_K xErg
  have h1_ne := exists_sub_consensusProj_ne_zero_of_nontrivial (Ebar := Ebar) hcardV
  let wX := piSumPotential (fun _ : V ↦ (halfNormSq : Ebar → ℝ))
  let R : ∀ s, Y s → EReal := fun s ↦ scaledDualNormEReal (normSeminorm ℝ (Y s)) lam
  let Rstar : ∀ s, Y s → EReal := fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)
  let D_y : S → ℝ := fun _ ↦ (1 / 2 : ℝ) * lam ^ 2
  have hpE : IsDefiniteSeminorm pE := isDefiniteSeminorm_normSeminorm
  have hpF : ∀ s, IsDefiniteSeminorm (normSeminorm ℝ (Y s)) :=
    fun _ ↦ isDefiniteSeminorm_normSeminorm
  have hpF_all : IsDefiniteSeminorm pF_all := isDefiniteSeminorm_normSeminorm
  have hwX : IsDistanceGeneratingFun (liftedConvexSet (V := V) Xbar) pE 1 wX := by
    change IsDistanceGeneratingFun {X : PiLp 2 (fun _ : V ↦ Ebar) | ∀ v, X v ∈ Xbar}
      (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) 1 (piSumPotential (fun _ : V ↦ halfNormSq))
    exact isDistanceGeneratingFun_piSumPotential fun _ ↦ isDistanceGeneratingFun_halfNormSq hXbar
  have hF := isSubgradBregmanBounded_liftedObj hf
  have hR : ∀ s, IsProperConvexLsc (R s) :=
    fun s ↦ isProperConvexLsc_scaledDualNormEReal (hpF s) hlam
  have hR0 : ∀ s, R s 0 = 0 := fun s ↦ by
    simp [R, scaledDualNormEReal_apply, innerDualNorm_zero]
  have hRstar : ∀ s, IsProperConvexLsc (Rstar s) := fun s ↦ (hR s).fenchelConjugate
  have hRstar_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal) := by
    intro s
    have hcongr : Set.EqOn (fun _ ↦ (0 : ℝ)) (fun u ↦ (Rstar s u).toReal)
        (erealEffDom (Rstar s)) := by
      intro u hu
      rw [erealEffDom_fenchelConjugate_scaledDualNormEReal (hpF s) hlam] at hu
      dsimp only [Rstar, R]
      rw [fenchelConjugate_scaledDualNormEReal (hpF s) hlam]
      split_ifs with hnot
      · simp
      · exact False.elim (hnot hu)
    exact (convexOn_const (0 : ℝ) (convex_erealEffDom (hRstar s).2.1 (hRstar s).1.2)).congr hcongr
  have hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s))
      (normSeminorm ℝ (Y s)) 1 (halfNormSq : Y s → ℝ) := fun s ↦
    isDistanceGeneratingFun_halfNormSq (convex_erealEffDom (hRstar s).2.1 (hRstar s).1.2)
  have hyInit : ∀ s, (0 : Y s) ∈ erealEffDom (Rstar s) := fun s ↦ by
    rw [erealEffDom_fenchelConjugate_scaledDualNormEReal (hpF s) hlam]
    simp [hlam]
  have hS_K_pos : 0 < ∑ s' : S, ‖K s'‖ :=
    Finset.sum_pos (fun s _ ↦ hK_pos s) Finset.univ_nonempty
  have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ div_pos (hK_pos s) hS_K_pos
  have hDy : ∀ s, ∀ y_s ∈ erealEffDom (Rstar s),
      bregmanDivergence (halfNormSq : Y s → ℝ) y_s 0 ≤ D_y s :=
    fun s y_s hy_s ↦ sup_bregmanDivergence_halfNormSq_scaledDualNorm hlam hy_s
  have hlam_pos_imp_Sκ : 0 < lam →
      let S_κ := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
        Real.sqrt (D_y s')
      S_κ = (∑ s' : S, ‖K s'‖) * (lam / Real.sqrt 2) ∧
        ∀ s, ρ s = dualAdjointOpNorm pE (normSeminorm ℝ (Y s)) (K s) * Real.sqrt (D_y s) / S_κ := by
    intro hlam_p
    have hsqrt_dy : Real.sqrt ((1 / 2 : ℝ) * lam ^ 2) = lam / Real.sqrt 2 := by
      rw [show (1 / 2 : ℝ) * lam ^ 2 = (lam / Real.sqrt 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring]
      exact Real.sqrt_sq (by positivity)
    have hS_eq : (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
        Real.sqrt (D_y s')) = (∑ s' : S, ‖K s'‖) * (lam / Real.sqrt 2) := by
      dsimp only [pE, D_y]
      simp_rw [dualAdjointOpNorm_normSeminorm, hsqrt_dy, ← Finset.sum_mul]
    refine ⟨hS_eq, fun s ↦ ?_⟩
    rw [hS_eq]
    dsimp only [pE, D_y, ρ]
    rw [dualAdjointOpNorm_normSeminorm, hsqrt_dy]
    have hq_ne : lam / Real.sqrt 2 ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ hq_ne]
  have hgap_of_bound : ∀ {A : ℝ}, 0 < lam →
      (∑ s' : S, ‖K s'‖) * lam = A →
      2 * Real.sqrt 3 * rBar * A * Real.sqrt D_X / ε ≤ (N : ℝ) →
      (⨆ Y' : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)},
        (realDualityGap (liftedObj f) K Rstar
          (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal) ∧
        xErg ∈ liftedConvexSet (V := V) Xbar ∧
        ∀ s, (ergodicOutput N r (fun _ ↦ 1) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
    intro A hlam_p hA_eq hN_low
    obtain ⟨hS_eq, hρ_eq⟩ := hlam_pos_imp_Sκ hlam_p
    have hdual' : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
        let S_κ := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        let η := S_κ * Real.sqrt (8 / (3 * D_X))
        let τ_s : ℝ := 2 * dualAdjointOpNorm pE (normSeminorm ℝ (Y s)) (K s) ^ 2 / (ρ s * η)
        let g_s : Y s := -(((r s : ℝ))⁻¹ •
          K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s))
        y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
          ∀ y_s ∈ erealEffDom (Rstar s),
            ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
              τ_s * bregmanDivergence (halfNormSq : Y s → ℝ) (y s (i_s : ℤ))
                (y s ((i_s : ℤ) - 1)) ≤
            ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
              τ_s * bregmanDivergence (halfNormSq : Y s → ℝ) y_s (y s ((i_s : ℤ) - 1)) := by
      intro s i_s hi_s
      dsimp only [pE, Rstar, R, D_y, ρ]
      simpa only [dualAdjointOpNorm_normSeminorm] using hdual s i_s hi_s
    have hgs' : ∀ k ∈ Finset.range (N + 1),
        let S_κ := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        let η := S_κ * Real.sqrt (8 / (3 * D_X))
        X (k : ℤ) = u_gs k T ∧
          IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar) wX (liftedSubgrad f') Finset.univ
            (fun s ↦ η * ρ s) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
            (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
            (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ)) := by
      intro k hk
      dsimp only [pE, wX, D_y, ρ]
      simpa only [dualAdjointOpNorm_normSeminorm] using hgs_primal k hk
    have hT' :
        let S_κ := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        let rBar' := ∑ s' : S, (r s' : ℝ) * ρ s'
        ⌊4 * (Real.sqrt (Fintype.card V) * M_f) ^ 2 * (N + 1 : ℝ) / (rBar' * S_κ ^ 2)⌋ ≤
          (T : ℤ) := by
      dsimp only [pE, D_y, ρ]
      simpa only [dualAdjointOpNorm_normSeminorm] using hT_low
    have hopt := mtpdhg_opt_rate_bound hpE hpF hF hwX hRstar_conv
      (fun s ↦ (hRstar s).1.2) hwY hxInit hyInit hXstar_mem hDX_pos hDX hDy hρ_pos
      hρ_eq hT hT' hrNs hinitX hinitY hdual' hgs'
    dsimp only at hopt
    have hS_pos : 0 < (∑ s' : S, ‖K s'‖) * (lam / Real.sqrt 2) := by positivity
    have hrBar_pos : 0 < rBar := by
      refine Finset.sum_pos (fun s _ ↦ ?_) Finset.univ_nonempty
      exact mul_pos (Nat.cast_pos.2 (hrNs s).1) (hρ_pos s)
    have hrate_eq : 2 * Real.sqrt 6 * rBar *
        (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')) * Real.sqrt D_X =
        2 * Real.sqrt 3 * rBar * A * Real.sqrt D_X := by
      rw [hS_eq, ← hA_eq]
      have h6_eq : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      rw [h6_eq]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp
    have hrate_le_eps : (2 * Real.sqrt 6 * rBar *
        (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')) * Real.sqrt D_X) / (N + 1 : ℝ) ≤ ε := by
      rw [hrate_eq]
      have h1 : 2 * Real.sqrt 3 * rBar * A * Real.sqrt D_X ≤ (N : ℝ) * ε := by
        rwa [div_le_iff₀ hε] at hN_low
      have hN_lt : (N : ℝ) < (N : ℝ) + 1 := by linarith
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hN1_pos]
      nlinarith
    have hΘ_pos : (0 : ℝ) < ∑ k ∈ Finset.range (N + 1), (1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; positivity
    have herg := mul_realDualityGap_ergodic_le_sum (N := N) hF.convexOn K
      (fun s ↦ (hRstar s).2.1) (fun s ↦ (hRstar s).1.2)
      (xHat := fun k ↦ Xhat (k : ℤ)) (yBar := fun k ↦ dualGlobalVec r y k)
      (θ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hΘ_pos
      (fun k hk ↦ by
        obtain ⟨-, hgs⟩ := hgs' k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))
        have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, ((t : ℝ) + 1) :=
          Finset.sum_pos (fun t _ ↦ by positivity) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
        exact hgs.mem_domain hF.convexOn.1 (fun t _ ↦ by positivity) hlam_pos)
      (fun k hk s ↦ by
        obtain ⟨hr, -, hEq⟩ := hrNs s
        have hdiv : k / r s < N_s s :=
          (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
        simpa only [dualGlobalVec_apply, dualBlockGlobalVal_apply] using
          (hdual' s (k / r s) (Finset.mem_range.2 hdiv)).1)
    have hxErg_mem : xErg ∈ liftedConvexSet (V := V) Xbar := by
      simpa only [xErg, ergodicOutput_def, one_smul] using herg.1
    have hyErg_dom : ∀ s, (ergodicOutput N r (fun _ ↦ 1) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
      intro s; simpa only [ergodicOutput_def, one_smul] using herg.2.1 s
    have hgap_ereal :
        (⨆ Y' : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)},
          (realDualityGap (liftedObj f) K Rstar
            (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal) := by
      refine iSup_le fun Y' ↦ ?_
      have hY' := le_iSup (fun U' : PiLp 2 Y ↦
        erealDualityGap (liftedObj f) K Rstar
          (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, U')) Y'.1
      have heq_real :
          (realDualityGap (liftedObj f) K Rstar
            (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, Y'.1) : EReal) =
            erealDualityGap (liftedObj f) K Rstar
              (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, Y'.1) :=
        (erealDualityGap_eq_coe_realDualityGap (liftedObj f) K Rstar
          (fun s ↦ (hRstar s).1.2 _) hyErg_dom (fun s ↦ (hRstar s).1.2 _) Y'.2).symm
      rw [heq_real]
      exact hY'.trans (hopt.trans (EReal.coe_le_coe_iff.2 hrate_le_eps))
    exact ⟨hgap_ereal, hxErg_mem, hyErg_dom⟩
  have hσ_pos : 0 < σ_K :=
    minNonzeroSingularVal_pos hpE hpF_all (let ⟨Z, hZ⟩ := h1_ne; ⟨Z, by
      change (((blockDiagOp K).adjoint ∘L _ ∘L blockDiagOp K) Z) ≠ 0
      rw [hK.adjoint_comp_moorePenrose_comp_self]; exact hZ⟩)
  obtain ⟨g', hg', ha_bound⟩ := hsim
  have haHat_nn : 0 ≤ aHat1 :=
    le_trans (innerDualNorm_nonneg hpE _) (ha_bound Xstar hXstar_mem hXstar_ker)
  refine ⟨fun hlam1 hN1 ↦ ?_, fun ha1_pos hlam2 hN2 ↦ ?_⟩
  · have hlam_p : 0 < lam := by rw [hlam1]; positivity
    have hA_eq : (∑ s' : S, ‖K s'‖) * lam = (∑ s : S, ‖K s‖) / σ_K * (ξ + aHat1) := by
      rw [hlam1]; ring
    obtain ⟨hgap, hxErg_mem, hyErg_dom⟩ := hgap_of_bound hlam_p hA_eq hN1
    have hgen := isEpsDeltaSolution_of_general_penalty hXbar hg'
      hpE hpF_all (innerDualNorm_normSeminorm_piLp_le_sum) hK h1_ne hR hR0 ha_bound
      hXstar_mem hXstar_ker hXstar_min hxErg_mem hyErg_dom hξ hgap
    refine hgen.1 fun s y_s ↦ ?_
    dsimp only [R]; rw [hlam1, scaledDualNormEReal_apply]
  · have hlam_p : 0 < lam := by rw [hlam2]; positivity
    have hA_eq : (∑ s' : S, ‖K s'‖) * lam = (1 + ξ) * (∑ s : S, ‖K s‖) * aHat1 / σ_K := by
      rw [hlam2]; ring
    obtain ⟨hgap, hxErg_mem, hyErg_dom⟩ := hgap_of_bound hlam_p hA_eq hN2
    have hgen := isEpsDeltaSolution_of_general_penalty hXbar hg'
      hpE hpF_all (innerDualNorm_normSeminorm_piLp_le_sum) hK h1_ne hR hR0 ha_bound
      hXstar_mem hXstar_ker hXstar_min hxErg_mem hyErg_dom hξ hgap
    refine hgen.2 ha1_pos fun s y_s ↦ ?_
    dsimp only [R]; rw [hlam2, scaledDualNormEReal_apply]

/-- **Corollary 4.2, part (2) (`\label{cor:main1}`, `main_v2.tex` lines 1182–1188, orthogonal
`\{(a_s, K_s)\}`-similar case)**:
taking Euclidean `l_2` norms, `w_x(x) = \frac{1}{2}\|x\|^2`, `w_{y_s}(y_s) = \frac{1}{2}\|y_s\|^2`,
`y_s^{init} = 0`, `R_s = R_s^{ccv}` (2a) or `R_s^{prj}` (2b), `\rho_s` proportional to
`\|K_s\| lam_s`, and `N \ge \frac{2\sqrt{3}\overline{r} A \sqrt{D^X}}{\epsilon}` with
`T \ge \lfloor 4 M^2 (N + 1) / (\overline{r} S_\kappa^2) \rfloor`:
* **(2a)** `X^{erg}` is an `(\epsilon, \epsilon / \xi)`-solution;
* **(2b)** if `a_s > 0` for all `s`, `\Pi X^{erg}` is an `(\epsilon(1 + 1/\xi), 0)`-solution. -/
theorem distributed_general_convex_convergence_block
    {Xbar : Set Ebar} (hXbar : Convex ℝ Xbar)
    {μ M_f D_X ε ξ : ℝ} {a lam : S → ℝ}
    {f : V → Ebar → ℝ} {f' : V → Ebar → Ebar}
    {K : ∀ s, PiLp 2 (fun _ : V ↦ Ebar) →L[ℝ] Y s}
    {xInit Xstar : PiLp 2 (fun _ : V ↦ Ebar)} {N T : ℕ} {r N_s : S → ℕ}
    {u_gs : ℕ → ℕ → PiLp 2 (fun _ : V ↦ Ebar)}
    {X Xhat : ℤ → PiLp 2 (fun _ : V ↦ Ebar)} {y : ∀ s, ℤ → Y s}
    (hf : ∀ v, IsSubgradBregmanBounded Xbar (normSeminorm ℝ Ebar) μ M_f (f v) (f' v))
    (hK : HasConsensusKernel (blockDiagOp K))
    (hK_ne : ∀ s, ∃ Z : PiLp 2 (fun _ : V ↦ Ebar),
      ((K s).adjoint ∘L (K s ∘L (K s).adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L K s) Z ≠ 0)
    (hsim : IsBlockFunctionSimilar Xbar (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) f a K)
    (hXstar_mem : Xstar ∈ liftedConvexSet (V := V) Xbar)
    (hXstar_ker : ∀ s, K s Xstar = 0)
    (hXstar_min : ∀ X' ∈ liftedConvexSet (V := V) Xbar, (∀ s, K s X' = 0) →
      liftedObj f Xstar ≤ liftedObj f X')
    (hxInit : xInit ∈ liftedConvexSet (V := V) Xbar)
    (hDX_pos : 0 < D_X)
    (hDX : bregmanDivergence (piSumPotential (fun _ : V ↦ halfNormSq)) Xstar xInit ≤ D_X)
    (hε : 0 < ε) (hξ : 0 < ξ) (hlam : ∀ s, 0 ≤ lam s)
    (hrNs : ∀ s, 1 ≤ r s ∧ 1 ≤ N_s s ∧ N + 1 = r s * N_s s)
    (hK_pos : ∀ s, 0 < ‖K s‖)
    (hT : 1 ≤ T)
    (hT_low :
      let D_y : S → ℝ := fun s ↦ (1 / 2 : ℝ) * lam s ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let ρ : S → ℝ := fun s ↦ ‖K s‖ * Real.sqrt (D_y s) / S_κ
      let rBar := ∑ s' : S, (r s' : ℝ) * ρ s'
      let M := Real.sqrt (Fintype.card V) * M_f
      ⌊4 * M ^ 2 * (N + 1 : ℝ) / (rBar * S_κ ^ 2)⌋ ≤ (T : ℤ))
    (hinitX : ∀ k' : ℤ, k' < 0 → X k' = xInit ∧ Xhat k' = xInit)
    (hinitY : ∀ s, ∀ i' : ℤ, i' < 0 → y s i' = (0 : Y s))
    (hdual : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
      let D_y : S → ℝ := fun s' ↦ (1 / 2 : ℝ) * lam s' ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let ρ : S → ℝ := fun s' ↦ ‖K s'‖ * Real.sqrt (D_y s') / S_κ
      let η := S_κ * Real.sqrt (8 / (3 * D_X))
      let τ_s : ℝ := 2 * ‖K s‖ ^ 2 / (ρ s * η)
      let g_s : Y s := -(((r s : ℝ))⁻¹ •
        K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s))
      let Rstar_s := TauCeti.fenchelConjugate (innerₗ (Y s))
        (scaledDualNormEReal (normSeminorm ℝ (Y s)) (lam s))
      y s (i_s : ℤ) ∈ erealEffDom Rstar_s ∧
        ∀ y_s ∈ erealEffDom Rstar_s,
          ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar_s (y s (i_s : ℤ))).toReal +
            τ_s * bregmanDivergence halfNormSq (y s (i_s : ℤ)) (y s ((i_s : ℤ) - 1)) ≤
          ⟪g_s, y_s⟫_ℝ + (Rstar_s y_s).toReal +
            τ_s * bregmanDivergence halfNormSq y_s (y s ((i_s : ℤ) - 1)))
    (hgs_primal : ∀ k ∈ Finset.range (N + 1),
      let D_y : S → ℝ := fun s' ↦ (1 / 2 : ℝ) * lam s' ^ 2
      let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
      let ρ : S → ℝ := fun s' ↦ ‖K s'‖ * Real.sqrt (D_y s') / S_κ
      let η := S_κ * Real.sqrt (8 / (3 * D_X))
      X (k : ℤ) = u_gs k T ∧
        IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar)
          (piSumPotential (fun _ : V ↦ halfNormSq)) (liftedSubgrad f') Finset.univ
          (fun s ↦ η * ρ s) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
          (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
          (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ))) :
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))
    let σ_s : S → ℝ := fun s ↦ minNonzeroSingularVal pE (normSeminorm ℝ (Y s)) (K s)
    let D_y : S → ℝ := fun s ↦ (1 / 2 : ℝ) * lam s ^ 2
    let S_κ := ∑ s' : S, ‖K s'‖ * Real.sqrt (D_y s')
    let ρ : S → ℝ := fun s ↦ ‖K s‖ * Real.sqrt (D_y s) / S_κ
    let rBar : ℝ := ∑ s : S, (r s : ℝ) * ρ s
    let xErg := (ergodicOutput N r (fun _ ↦ 1) Xhat y).1
    ((∀ s, lam s = (ξ + a s) / σ_s s) →
      2 * Real.sqrt 3 * rBar * (∑ s : S, (ξ + a s) * (‖K s‖ / σ_s s)) * Real.sqrt D_X / ε ≤
        (N : ℝ) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        ε (ε / ξ) xErg) ∧
    ((∀ s, 0 < a s) → (∀ s, lam s = (1 + ξ) * a s / σ_s s) →
      2 * Real.sqrt 3 * rBar * ((1 + ξ) * ∑ s : S, a s * (‖K s‖ / σ_s s)) * Real.sqrt D_X / ε ≤
        (N : ℝ) →
      IsEpsDeltaSolution (liftedConvexSet (V := V) Xbar) (liftedObj f) pE Xstar
        (ε * (1 + 1 / ξ)) 0 (consensusProj (V := V) (Ebar := Ebar) xErg)) := by
  intro pE σ_s D_y S_κ ρ rBar xErg
  let wX := piSumPotential (fun _ : V ↦ (halfNormSq : Ebar → ℝ))
  let R : ∀ s, Y s → EReal := fun s ↦ scaledDualNormEReal (normSeminorm ℝ (Y s)) (lam s)
  let Rstar : ∀ s, Y s → EReal := fun s ↦ TauCeti.fenchelConjugate (innerₗ (Y s)) (R s)
  have hpE : IsDefiniteSeminorm pE := isDefiniteSeminorm_normSeminorm
  have hpF : ∀ s, IsDefiniteSeminorm (normSeminorm ℝ (Y s)) :=
    fun _ ↦ isDefiniteSeminorm_normSeminorm
  have hwX : IsDistanceGeneratingFun (liftedConvexSet (V := V) Xbar) pE 1 wX := by
    change IsDistanceGeneratingFun {X : PiLp 2 (fun _ : V ↦ Ebar) | ∀ v, X v ∈ Xbar}
      (normSeminorm ℝ (PiLp 2 (fun _ : V ↦ Ebar))) 1 (piSumPotential (fun _ : V ↦ halfNormSq))
    exact isDistanceGeneratingFun_piSumPotential fun _ ↦ isDistanceGeneratingFun_halfNormSq hXbar
  have hF := isSubgradBregmanBounded_liftedObj hf
  have hR : ∀ s, IsProperConvexLsc (R s) :=
    fun s ↦ isProperConvexLsc_scaledDualNormEReal (hpF s) (hlam s)
  have hR0 : ∀ s, R s 0 = 0 := fun s ↦ by
    simp [R, scaledDualNormEReal_apply, innerDualNorm_zero]
  have hRstar : ∀ s, IsProperConvexLsc (Rstar s) := fun s ↦ (hR s).fenchelConjugate
  have hRstar_conv : ∀ s, ConvexOn ℝ (erealEffDom (Rstar s)) (fun u ↦ (Rstar s u).toReal) := by
    intro s
    have hcongr : Set.EqOn (fun _ ↦ (0 : ℝ)) (fun u ↦ (Rstar s u).toReal)
        (erealEffDom (Rstar s)) := by
      intro u hu
      rw [erealEffDom_fenchelConjugate_scaledDualNormEReal (hpF s) (hlam s)] at hu
      dsimp only [Rstar, R]
      rw [fenchelConjugate_scaledDualNormEReal (hpF s) (hlam s)]
      split_ifs with hnot
      · simp
      · exact False.elim (hnot hu)
    exact (convexOn_const (0 : ℝ) (convex_erealEffDom (hRstar s).2.1 (hRstar s).1.2)).congr hcongr
  have hwY : ∀ s, IsDistanceGeneratingFun (erealEffDom (Rstar s))
      (normSeminorm ℝ (Y s)) 1 (halfNormSq : Y s → ℝ) := fun s ↦
    isDistanceGeneratingFun_halfNormSq (convex_erealEffDom (hRstar s).2.1 (hRstar s).1.2)
  have hyInit : ∀ s, (0 : Y s) ∈ erealEffDom (Rstar s) := fun s ↦ by
    rw [erealEffDom_fenchelConjugate_scaledDualNormEReal (hpF s) (hlam s)]
    simp [hlam s]
  have hDy : ∀ s, ∀ y_s ∈ erealEffDom (Rstar s),
      bregmanDivergence (halfNormSq : Y s → ℝ) y_s 0 ≤ D_y s :=
    fun s y_s hy_s ↦ sup_bregmanDivergence_halfNormSq_scaledDualNorm (hlam s) hy_s
  have hσ_pos : ∀ s, 0 < σ_s s := fun s ↦ minNonzeroSingularVal_pos hpE (hpF s) (hK_ne s)
  obtain ⟨horth, g', hg', ha_bound⟩ := hsim
  have ha_nn : ∀ s, 0 ≤ a s := fun s ↦
    le_trans (innerDualNorm_nonneg hpE _) (ha_bound s Xstar hXstar_mem hXstar_ker)
  have hgap_of_bound : ∀ {A : ℝ}, (∀ s, 0 < lam s) →
      (∑ s : S, ‖K s‖ * lam s) = A →
      2 * Real.sqrt 3 * rBar * A * Real.sqrt D_X / ε ≤ (N : ℝ) →
      (⨆ Y' : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)},
        (realDualityGap (liftedObj f) K Rstar
          (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal) ∧
        xErg ∈ liftedConvexSet (V := V) Xbar ∧
        ∀ s, (ergodicOutput N r (fun _ ↦ 1) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
    intro A hlam_p hA_eq hN_low
    have hsqrt_dy : ∀ s, Real.sqrt (D_y s) = lam s / Real.sqrt 2 := fun s ↦ by
      dsimp only [D_y]
      rw [show (1 / 2 : ℝ) * lam s ^ 2 = (lam s / Real.sqrt 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring]
      exact Real.sqrt_sq (div_nonneg (hlam s) (Real.sqrt_nonneg 2))
    have hS_eq : S_κ = A / Real.sqrt 2 := by
      dsimp only [S_κ]
      simp_rw [hsqrt_dy, ← mul_div_assoc, ← Finset.sum_div, hA_eq]
    have hS_pos : 0 < S_κ := by
      refine Finset.sum_pos (fun s _ ↦ ?_) Finset.univ_nonempty
      rw [hsqrt_dy]; exact mul_pos (hK_pos s) (div_pos (hlam_p s) (Real.sqrt_pos.2 (by norm_num)))
    have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ by
      dsimp only [ρ]; rw [hsqrt_dy]
      exact div_pos (mul_pos (hK_pos s) (div_pos (hlam_p s) (Real.sqrt_pos.2 (by norm_num)))) hS_pos
    have hρ_eq : ∀ s,
        let S_κ' := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        ρ s = dualAdjointOpNorm pE (normSeminorm ℝ (Y s)) (K s) * Real.sqrt (D_y s) / S_κ' := by
      intro s; dsimp only [pE, ρ]; simp only [dualAdjointOpNorm_normSeminorm]; rfl
    have hdual' : ∀ s, ∀ i_s ∈ Finset.range (N_s s),
        let S_κ' := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        let η := S_κ' * Real.sqrt (8 / (3 * D_X))
        let τ_s : ℝ := 2 * dualAdjointOpNorm pE (normSeminorm ℝ (Y s)) (K s) ^ 2 / (ρ s * η)
        let g_s : Y s := -(((r s : ℝ))⁻¹ •
          K s (multiTimescaleExtrap r (fun _ _ ↦ 1) (fun _ ↦ 1) X Xhat s i_s))
        y s (i_s : ℤ) ∈ erealEffDom (Rstar s) ∧
          ∀ y_s ∈ erealEffDom (Rstar s),
            ⟪g_s, y s (i_s : ℤ)⟫_ℝ + (Rstar s (y s (i_s : ℤ))).toReal +
              τ_s * bregmanDivergence (halfNormSq : Y s → ℝ) (y s (i_s : ℤ))
                (y s ((i_s : ℤ) - 1)) ≤
            ⟪g_s, y_s⟫_ℝ + (Rstar s y_s).toReal +
              τ_s * bregmanDivergence (halfNormSq : Y s → ℝ) y_s (y s ((i_s : ℤ) - 1)) := by
      intro s i_s hi_s
      dsimp only [pE, Rstar, R, D_y, ρ]
      simpa only [dualAdjointOpNorm_normSeminorm] using hdual s i_s hi_s
    have hgs' : ∀ k ∈ Finset.range (N + 1),
        let S_κ' := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        let η := S_κ' * Real.sqrt (8 / (3 * D_X))
        X (k : ℤ) = u_gs k T ∧
          IsGradientSlidingSeq (liftedConvexSet (V := V) Xbar) wX (liftedSubgrad f') Finset.univ
            (fun s ↦ η * ρ s) ((blockDiagOp K).adjoint (dualGlobalVec r y k))
            (fun s ↦ X ((k : ℤ) - (r s : ℤ))) (X ((k : ℤ) - 1)) T
            (fun t ↦ (t : ℝ) / 2) (fun t ↦ (t : ℝ) + 1) (u_gs k) (Xhat (k : ℤ)) := by
      intro k hk
      dsimp only [pE, wX, D_y, ρ]
      simpa only [dualAdjointOpNorm_normSeminorm] using hgs_primal k hk
    have hT' :
        let S_κ' := ∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')
        let rBar' := ∑ s' : S, (r s' : ℝ) * ρ s'
        ⌊4 * (Real.sqrt (Fintype.card V) * M_f) ^ 2 * (N + 1 : ℝ) / (rBar' * S_κ' ^ 2)⌋ ≤
          (T : ℤ) := by
      dsimp only [pE, D_y, ρ]
      simpa only [dualAdjointOpNorm_normSeminorm] using hT_low
    have hopt := mtpdhg_opt_rate_bound hpE hpF hF hwX hRstar_conv
      (fun s ↦ (hRstar s).1.2) hwY hxInit hyInit hXstar_mem hDX_pos hDX hDy hρ_pos
      hρ_eq hT hT' hrNs hinitX hinitY hdual' hgs'
    dsimp only at hopt
    have hrate_eq : 2 * Real.sqrt 6 * rBar *
        (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')) * Real.sqrt D_X =
        2 * Real.sqrt 3 * rBar * A * Real.sqrt D_X := by
      dsimp only [pE]
      simp_rw [dualAdjointOpNorm_normSeminorm]
      change 2 * Real.sqrt 6 * rBar * S_κ * Real.sqrt D_X = _
      rw [hS_eq]
      have h6_eq : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      rw [h6_eq]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp
    have hrate_le_eps : (2 * Real.sqrt 6 * rBar *
        (∑ s' : S, dualAdjointOpNorm pE (normSeminorm ℝ (Y s')) (K s') *
          Real.sqrt (D_y s')) * Real.sqrt D_X) / (N + 1 : ℝ) ≤ ε := by
      rw [hrate_eq]
      have h1 : 2 * Real.sqrt 3 * rBar * A * Real.sqrt D_X ≤ (N : ℝ) * ε := by
        rwa [div_le_iff₀ hε] at hN_low
      have hN_lt : (N : ℝ) < (N : ℝ) + 1 := by linarith
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hN1_pos]
      nlinarith
    have hΘ_pos : (0 : ℝ) < ∑ k ∈ Finset.range (N + 1), (1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; positivity
    have herg := mul_realDualityGap_ergodic_le_sum (N := N) hF.convexOn K
      (fun s ↦ (hRstar s).2.1) (fun s ↦ (hRstar s).1.2)
      (xHat := fun k ↦ Xhat (k : ℤ)) (yBar := fun k ↦ dualGlobalVec r y k)
      (θ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hΘ_pos
      (fun k hk ↦ by
        obtain ⟨-, hgs⟩ := hgs' k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))
        have hlam_pos : 0 < ∑ t ∈ Finset.Icc 1 T, ((t : ℝ) + 1) :=
          Finset.sum_pos (fun t _ ↦ by positivity) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
        exact hgs.mem_domain hF.convexOn.1 (fun t _ ↦ by positivity) hlam_pos)
      (fun k hk s ↦ by
        obtain ⟨hr, -, hEq⟩ := hrNs s
        have hdiv : k / r s < N_s s :=
          (Nat.div_lt_iff_lt_mul hr).2 (by rw [mul_comm, ← hEq]; omega)
        simpa only [dualGlobalVec_apply, dualBlockGlobalVal_apply] using
          (hdual' s (k / r s) (Finset.mem_range.2 hdiv)).1)
    have hxErg_mem : xErg ∈ liftedConvexSet (V := V) Xbar := by
      simpa only [xErg, ergodicOutput_def, one_smul] using herg.1
    have hyErg_dom : ∀ s, (ergodicOutput N r (fun _ ↦ 1) Xhat y).2 s ∈ erealEffDom (Rstar s) := by
      intro s; simpa only [ergodicOutput_def, one_smul] using herg.2.1 s
    have hgap_ereal :
        (⨆ Y' : {Y' : PiLp 2 Y // ∀ s, Y' s ∈ erealEffDom (Rstar s)},
          (realDualityGap (liftedObj f) K Rstar
            (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, Y'.1) : EReal)) ≤ (ε : EReal) := by
      refine iSup_le fun Y' ↦ ?_
      have hY' := le_iSup (fun U' : PiLp 2 Y ↦
        erealDualityGap (liftedObj f) K Rstar
          (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, U')) Y'.1
      have heq_real :
          (realDualityGap (liftedObj f) K Rstar
            (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, Y'.1) : EReal) =
            erealDualityGap (liftedObj f) K Rstar
              (ergodicOutput N r (fun _ ↦ 1) Xhat y) (Xstar, Y'.1) :=
        (erealDualityGap_eq_coe_realDualityGap (liftedObj f) K Rstar
          (fun s ↦ (hRstar s).1.2 _) hyErg_dom (fun s ↦ (hRstar s).1.2 _) Y'.2).symm
      rw [heq_real]
      exact hY'.trans (hopt.trans (EReal.coe_le_coe_iff.2 hrate_le_eps))
    exact ⟨hgap_ereal, hxErg_mem, hyErg_dom⟩
  refine ⟨fun hlam1 hN1 ↦ ?_, fun ha_pos hlam2 hN2 ↦ ?_⟩
  · have hlam_p : ∀ s, 0 < lam s := fun s ↦ by
      rw [hlam1 s]; have := hσ_pos s; have := ha_nn s; positivity
    have hA_eq : ∑ s : S, ‖K s‖ * lam s = ∑ s : S, (ξ + a s) * (‖K s‖ / σ_s s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hlam1 s]; ring
    obtain ⟨hgap, hxErg_mem, hyErg_dom⟩ := hgap_of_bound hlam_p hA_eq hN1
    have horth_pen := isEpsDeltaSolution_of_orthogonal_penalty hXbar hg' hpE hpF hK horth hK_ne
      hR hR0 ha_bound hXstar_mem hXstar_ker hXstar_min hxErg_mem hyErg_dom hξ hgap
    refine horth_pen.1 fun s y_s ↦ ?_
    dsimp only [R]; rw [hlam1 s, scaledDualNormEReal_apply]
  · have hlam_p : ∀ s, 0 < lam s := fun s ↦ by
      rw [hlam2 s]; have := hσ_pos s; have := ha_pos s; positivity
    have hA_eq : ∑ s : S, ‖K s‖ * lam s = (1 + ξ) * ∑ s : S, a s * (‖K s‖ / σ_s s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hlam2 s]; ring
    obtain ⟨hgap, hxErg_mem, hyErg_dom⟩ := hgap_of_bound hlam_p hA_eq hN2
    have horth_pen := isEpsDeltaSolution_of_orthogonal_penalty hXbar hg' hpE hpF hK horth hK_ne
      hR hR0 ha_bound hXstar_mem hXstar_ker hXstar_min hxErg_mem hyErg_dom hξ hgap
    refine horth_pen.2 ha_pos fun s y_s ↦ ?_
    dsimp only [R]; rw [hlam2 s, scaledDualNormEReal_apply]

end Corollary42

/-! ### 4. Genuine 3-Agent Counterexample for Omitted `‖K_s‖` Factor -/

section LiteralRhoCounterexample

private lemma smul_innerSL_adjoint_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (u : E) (y : ℝ) :
    (c • innerSL ℝ u).adjoint y = (c * y) • u := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, smul_eq_mul,
    innerSL_apply_apply, RCLike.inner_apply, conj_trivial, inner_smul_right, real_inner_comm]
  ring

private lemma smul_innerSL_comp_adjoint_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c₁ c₂ : ℝ} {u₁ u₂ : E}
    (h : ⟪u₁, u₂⟫_ℝ = 0) :
    (c₁ • innerSL ℝ u₁) ∘L (c₂ • innerSL ℝ u₂).adjoint = 0 := by
  ext
  simp only [ContinuousLinearMap.comp_apply, zero_apply,
    smul_innerSL_adjoint_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_smul_right, h, mul_zero]

private lemma norm_smul_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} {u : E} (hc : 0 ≤ c) (hu : ‖u‖ = 1) :
    ‖c • innerSL ℝ u‖ = c := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm u x).trans_eq (by rw [hu, one_mul])) hc
  · have h := ContinuousLinearMap.le_opNorm (c • innerSL ℝ u) u
    rw [hu, mul_one, smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, Real.norm_eq_abs, abs_of_nonneg hc] at h
    exact h

private lemma smul_innerSL_blockProj_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : ℝ} {u : E}
    (hc : c ≠ 0) (hu : ‖u‖ = 1) (x : E) :
    ((c • innerSL ℝ u).adjoint ∘L
      ((c • innerSL ℝ u) ∘L (c • innerSL ℝ u).adjoint).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _) ∘L (c • innerSL ℝ u)) x =
      ⟪u, x⟫_ℝ • u := by
  let T : E →L[ℝ] ℝ := c • innerSL ℝ u
  let A : ℝ →L[ℝ] ℝ := T ∘L T.adjoint
  let B : ℝ →L[ℝ] ℝ := (c ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hA : ∀ y : ℝ, A y = c ^ 2 * y := fun y ↦ by
    change (c • innerSL ℝ u) ((c • innerSL ℝ u).adjoint y) = c ^ 2 * y
    rw [smul_innerSL_adjoint_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  have hB : ∀ y : ℝ, B y = (c ^ 2)⁻¹ * y := fun y ↦ by
    simp only [B, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hmp : LinearMap.IsMoorePenroseInverse (A : ℝ →ₗ[ℝ] ℝ) (B : ℝ →ₗ[ℝ] ℝ) :=
    { comp_comp_self := LinearMap.ext fun y ↦ by
        change A (B (A y)) = A y
        rw [hA, hB, hA, ← mul_assoc, mul_inv_cancel₀ hc2, one_mul]
      comp_comp_self' := LinearMap.ext fun y ↦ by
        change B (A (B y)) = B y
        rw [hB, hA, hB, ← mul_assoc, inv_mul_cancel₀ hc2, one_mul]
      isSymmetric_comp := fun y z ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hA, hB,
          RCLike.inner_apply, conj_trivial]
        ring
      isSymmetric_comp' := fun y z ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hA, hB,
          RCLike.inner_apply, conj_trivial]
        ring }
  have hmp_eq : A.moorePenrose (Submodule.isClosed_of_finiteDimensional _) = B :=
    ((A.eq_moorePenrose_iff_isMoorePenroseInverse (Submodule.isClosed_of_finiteDimensional _) B).1
      hmp).symm
  change T.adjoint (A.moorePenrose (Submodule.isClosed_of_finiteDimensional _) (T x)) = ⟪u, x⟫_ℝ • u
  rw [hmp_eq, hB]
  dsimp only [T]
  rw [smul_innerSL_adjoint_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  congr 1
  rw [show c * ((c ^ 2)⁻¹ * (c * ⟪u, x⟫_ℝ)) = (c ^ 2 * (c ^ 2)⁻¹) * ⟪u, x⟫_ℝ by ring,
    mul_inv_cancel₀ hc2, one_mul]

private lemma minNonzeroSingularVal_smul_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : ℝ} {u : E}
    (hc : 0 < c) (hu : ‖u‖ = 1) :
    minNonzeroSingularVal (normSeminorm ℝ E) (normSeminorm ℝ ℝ) (c • innerSL ℝ u) = c := by
  rw [minNonzeroSingularVal_def]
  have hset : {r : ℝ | ∃ X : E,
      ((c • innerSL ℝ u).adjoint ∘L
        ((c • innerSL ℝ u) ∘L (c • innerSL ℝ u).adjoint).moorePenrose
          (Submodule.isClosed_of_finiteDimensional _) ∘L (c • innerSL ℝ u)) X ≠ 0 ∧
      r = innerDualNorm (normSeminorm ℝ ℝ) ((c • innerSL ℝ u) X) /
        normSeminorm ℝ E (((c • innerSL ℝ u).adjoint ∘L
          ((c • innerSL ℝ u) ∘L (c • innerSL ℝ u).adjoint).moorePenrose
            (Submodule.isClosed_of_finiteDimensional _) ∘L (c • innerSL ℝ u)) X)} = {c} := by
    ext r
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨X, hne, rfl⟩
      rw [smul_innerSL_blockProj_apply hc.ne' hu] at hne ⊢
      have hux : ⟪u, X⟫_ℝ ≠ 0 := fun h0 ↦ hne (by simp [h0])
      rw [innerDualNorm_normSeminorm, coe_normSeminorm, smul_apply,
        smul_eq_mul, innerSL_apply_apply, norm_smul, hu, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_pos hc, mul_div_cancel_right₀ _ (abs_ne_zero.2 hux)]
    · rintro rfl
      refine ⟨u, ?_, ?_⟩
      · rw [smul_innerSL_blockProj_apply hc.ne' hu, real_inner_self_eq_norm_sq, hu, one_pow,
          one_smul]
        exact fun h0 ↦ by simp [h0] at hu
      · rw [smul_innerSL_blockProj_apply hc.ne' hu, innerDualNorm_normSeminorm, coe_normSeminorm,
          smul_apply, smul_eq_mul, innerSL_apply_apply,
          real_inner_self_eq_norm_sq, hu, one_pow, mul_one, one_smul, hu, div_one,
          Real.norm_eq_abs, abs_of_pos hc]
  rw [hset, csInf_singleton]

/-- **Genuine 3-agent counterexample to omitting `‖K_s‖` in `Corollary 4.2(2)` and
`Corollary 4.4(2)`**:
on `V = Fin 3`, `Ebar = ℝ` with the orthonormal basis `{u₀, u₁}` of the consensus-orthogonal
complement `(1, 1, 1)ᗮ`, the two rank-1 operators `K 0 = innerSL ℝ u₀` and
`K 1 = 100 • innerSL ℝ u₁`, and linear local objectives `f v x = (u₀ v + 199 * u₁ v) * x` on
`Xbar = [-1, 1]` satisfy `HasConsensusKernel (blockDiagOp K)`, pairwise orthogonality
`K s ∘L (K s').adjoint = 0`, `‖K 0‖ = σ_0 = 1`, `‖K 1‖ = σ_1 = 100`, and
`IsBlockFunctionSimilar Xbar pE f ![1, 199] K`. For `ξ = 1`, in both cases (2a) and (2b) the
literal distribution `ρ^{lit}` (omitting `‖K_s‖`) differs from the repaired distribution
`ρ^* ∝ ‖K_s‖ √(D_s^y)` and strictly violates `∑_s ‖K_s‖^2 D_s^y / ρ_s = A^2 / 2`, whereas `ρ^*`
attains exact equality. -/
theorem cor_main1_block_literal_rho_counterexample :
    let u₀ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) :=
      (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
    let u₁ : PiLp 2 (fun _ : Fin 3 ↦ ℝ) :=
      (WithLp.equiv 2 (∀ _ : Fin 3, ℝ)).symm
        ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)]
    let K : Fin 2 → PiLp 2 (fun _ : Fin 3 ↦ ℝ) →L[ℝ] ℝ :=
      ![innerSL ℝ u₀, (100 : ℝ) • innerSL ℝ u₁]
    let Xbar : Set ℝ := Set.Icc (-1) 1
    let a : Fin 2 → ℝ := ![1, 199]
    let ξ : ℝ := 1
    let f : Fin 3 → ℝ → ℝ := fun v x ↦ (u₀ v + 199 * u₁ v) * x
    let pE := normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ))
    let σ : Fin 2 → ℝ := fun s ↦ minNonzeroSingularVal pE (normSeminorm ℝ ℝ) (K s)
    let lam_ccv : Fin 2 → ℝ := fun s ↦ (ξ + a s) / σ s
    let D_y_ccv : Fin 2 → ℝ := fun s ↦ (1 / 2 : ℝ) * lam_ccv s ^ 2
    let ρ_lit_ccv : Fin 2 → ℝ := fun s ↦ lam_ccv s / ∑ s' : Fin 2, lam_ccv s'
    let ρ_opt_ccv : Fin 2 → ℝ :=
      fun s ↦ ‖K s‖ * Real.sqrt (D_y_ccv s) / ∑ s' : Fin 2, ‖K s'‖ * Real.sqrt (D_y_ccv s')
    let A_ccv : ℝ := ∑ s : Fin 2, (ξ + a s) * (‖K s‖ / σ s)
    let lam_prj : Fin 2 → ℝ := fun s ↦ (1 + ξ) * a s / σ s
    let D_y_prj : Fin 2 → ℝ := fun s ↦ (1 / 2 : ℝ) * lam_prj s ^ 2
    let ρ_lit_prj : Fin 2 → ℝ := fun s ↦ (a s / σ s) / ∑ s' : Fin 2, (a s' / σ s')
    let ρ_opt_prj : Fin 2 → ℝ :=
      fun s ↦ ‖K s‖ * Real.sqrt (D_y_prj s) / ∑ s' : Fin 2, ‖K s'‖ * Real.sqrt (D_y_prj s')
    let A_prj : ℝ := (1 + ξ) * ∑ s : Fin 2, a s * (‖K s‖ / σ s)
    HasConsensusKernel (blockDiagOp K) ∧
      (∀ s s' : Fin 2, s ≠ s' → K s ∘L (K s').adjoint = 0) ∧
      (‖K 0‖ = 1 ∧ ‖K 1‖ = 100) ∧
      (σ 0 = 1 ∧ σ 1 = 100) ∧
      IsBlockFunctionSimilar Xbar pE f a K ∧
      (ρ_lit_ccv ≠ ρ_opt_ccv ∧
        A_ccv ^ 2 / 2 < ∑ s : Fin 2, ‖K s‖ ^ 2 * D_y_ccv s / ρ_lit_ccv s ∧
        ∑ s : Fin 2, ‖K s‖ ^ 2 * D_y_ccv s / ρ_opt_ccv s = A_ccv ^ 2 / 2) ∧
      (ρ_lit_prj ≠ ρ_opt_prj ∧
        A_prj ^ 2 / 2 < ∑ s : Fin 2, ‖K s‖ ^ 2 * D_y_prj s / ρ_lit_prj s ∧
        ∑ s : Fin 2, ‖K s‖ ^ 2 * D_y_prj s / ρ_opt_prj s = A_prj ^ 2 / 2) := by
  intro u₀ u₁ K Xbar a ξ f pE σ lam_ccv D_y_ccv ρ_lit_ccv ρ_opt_ccv A_ccv
    lam_prj D_y_prj ρ_lit_prj ρ_opt_prj A_prj
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hu₀0 : u₀ 0 = 1 / Real.sqrt 2 := by simp [u₀]
  have hu₀1 : u₀ 1 = -(1 / Real.sqrt 2) := by simp [u₀]
  have hu₀2 : u₀ 2 = 0 := by simp [u₀]
  have hu₁0 : u₁ 0 = 1 / Real.sqrt 6 := by simp [u₁]
  have hu₁1 : u₁ 1 = 1 / Real.sqrt 6 := by simp [u₁]
  have hu₁2 : u₁ 2 = -(2 / Real.sqrt 6) := by simp [u₁]
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hu₀0, hu₀1, hu₀2]
      simp only [Real.norm_eq_abs, sq_abs, neg_sq, div_pow, hs2_sq]
      norm_num
    nlinarith [norm_nonneg u₀]
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hu₁0, hu₁1, hu₁2]
      simp only [Real.norm_eq_abs, sq_abs, neg_sq, div_pow, hs6_sq]
      norm_num
    nlinarith [norm_nonneg u₁]
  have hu₀u₁ : ⟪u₀, u₁⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three, hu₀0, hu₀1, hu₀2, hu₁0, hu₁1, hu₁2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hu₁u₀ : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu₀u₁
  have hK0 : K 0 = (1 : ℝ) • innerSL ℝ u₀ := by simp [K]
  have hK1 : K 1 = (100 : ℝ) • innerSL ℝ u₁ := by simp [K]
  have hker : HasConsensusKernel (blockDiagOp K) := by
    intro X
    have h0_eval : ⟪u₀, X⟫_ℝ = (X 0 - X 1) / Real.sqrt 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, hu₀0, hu₀1, hu₀2]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have h1_eval : ⟪u₁, X⟫_ℝ = (X 0 + X 1 - 2 * X 2) / Real.sqrt 6 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, hu₁0, hu₁1, hu₁2]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    constructor
    · intro hX
      have hk0 : K 0 X = 0 := by
        simpa only [blockDiagOp_apply, PiLp.zero_apply] using
          congrArg (fun W : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ W 0) hX
      have hk1 : K 1 X = 0 := by
        simpa only [blockDiagOp_apply, PiLp.zero_apply] using
          congrArg (fun W : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ W 1) hX
      rw [hK0, one_smul, innerSL_apply_apply, h0_eval, div_eq_zero_iff] at hk0
      rw [hK1, smul_apply, smul_eq_mul, innerSL_apply_apply, h1_eval,
        mul_eq_zero, div_eq_zero_iff] at hk1
      have h01 : X 0 = X 1 := by
        rcases hk0 with h | h
        · linarith
        · exact absurd h hs2_pos.ne'
      have h12 : X 1 = X 2 := by
        rcases hk1 with h | (h | h)
        · norm_num at h
        · linarith
        · exact absurd h hs6_pos.ne'
      intro v v'
      fin_cases v <;> fin_cases v' <;> simp [h01, h12]
    · intro hconst
      ext s
      fin_cases s
      · change K 0 X = 0
        rw [hK0, one_smul, innerSL_apply_apply, h0_eval, hconst 0 1, sub_self, zero_div]
      · change K 1 X = 0
        rw [hK1, smul_apply, smul_eq_mul, innerSL_apply_apply, h1_eval,
          hconst 0 2, hconst 1 2]
        ring
  have horth : ∀ s s' : Fin 2, s ≠ s' → K s ∘L (K s').adjoint = 0 := by
    intro s s' hne
    fin_cases s <;> fin_cases s'
    · exact absurd rfl hne
    · change K 0 ∘L (K 1).adjoint = 0
      rw [hK0, hK1]; exact smul_innerSL_comp_adjoint_eq_zero hu₀u₁
    · change K 1 ∘L (K 0).adjoint = 0
      rw [hK1, hK0]; exact smul_innerSL_comp_adjoint_eq_zero hu₁u₀
    · exact absurd rfl hne
  have h100_pos : (0 : ℝ) < 100 := by norm_num
  have h199_pos : (0 : ℝ) < 199 := by norm_num
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = 199 := by simp [a]
  have hnorm0 : ‖K 0‖ = 1 := by
    rw [hK0]; exact norm_smul_innerSL zero_le_one hu₀_norm
  have hnorm1 : ‖K 1‖ = 100 := by
    rw [hK1]; exact norm_smul_innerSL h100_pos.le hu₁_norm
  have hσ0 : σ 0 = 1 := by
    dsimp only [σ, pE]; rw [hK0]
    exact minNonzeroSingularVal_smul_innerSL zero_lt_one hu₀_norm
  have hσ1 : σ 1 = 100 := by
    dsimp only [σ, pE]; rw [hK1]
    exact minNonzeroSingularVal_smul_innerSL h100_pos hu₁_norm
  have hsim : IsBlockFunctionSimilar Xbar pE f a K := by
    refine ⟨horth, fun v _ ↦ u₀ v + 199 * u₁ v, fun v x' _ x _ ↦ ?_, fun s X' _ _ ↦ ?_⟩
    · dsimp only [f]; rw [RCLike.inner_apply, conj_trivial]; exact le_of_eq (by ring)
    · have hlifted : liftedSubgrad (fun v _ ↦ u₀ v + 199 * u₁ v) X' = u₀ + (199 : ℝ) • u₁ := by
        ext v; simp only [liftedSubgrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hlifted]
      fin_cases s
      · dsimp only [pE]
        change innerDualNorm (normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ)))
          (((K 0).adjoint ∘L (K 0 ∘L (K 0).adjoint).moorePenrose
            (Submodule.isClosed_of_finiteDimensional _) ∘L K 0) (u₀ + (199 : ℝ) • u₁)) ≤ a 0
        rw [hK0, smul_innerSL_blockProj_apply one_ne_zero hu₀_norm, innerDualNorm_normSeminorm,
          inner_add_right, real_inner_self_eq_norm_sq, hu₀_norm, one_pow, inner_smul_right,
          hu₀u₁, mul_zero, add_zero, one_smul, hu₀_norm, ha0]
      · dsimp only [pE]
        change innerDualNorm (normSeminorm ℝ (PiLp 2 (fun _ : Fin 3 ↦ ℝ)))
          (((K 1).adjoint ∘L (K 1 ∘L (K 1).adjoint).moorePenrose
            (Submodule.isClosed_of_finiteDimensional _) ∘L K 1) (u₀ + (199 : ℝ) • u₁)) ≤ a 1
        rw [hK1, smul_innerSL_blockProj_apply h100_pos.ne' hu₁_norm, innerDualNorm_normSeminorm,
          inner_add_right, hu₁u₀, zero_add, inner_smul_right, real_inner_self_eq_norm_sq, hu₁_norm,
          one_pow, mul_one, norm_smul, hu₁_norm, mul_one, Real.norm_eq_abs,
          abs_of_pos h199_pos, ha1]
  -- Case (2a): constraint-violation penalty `lam_ccv`
  have hlam_c0 : lam_ccv 0 = 2 := by
    dsimp only [lam_ccv, ξ]; rw [ha0, hσ0]; norm_num
  have hlam_c1 : lam_ccv 1 = 2 := by
    dsimp only [lam_ccv, ξ]; rw [ha1, hσ1]; norm_num
  have hsum_lam_c : ∑ s' : Fin 2, lam_ccv s' = 4 := by
    rw [Fin.sum_univ_two, hlam_c0, hlam_c1]; norm_num
  have hρ_lit_c0 : ρ_lit_ccv 0 = 1 / 2 := by
    dsimp only [ρ_lit_ccv]; rw [hlam_c0, hsum_lam_c]; norm_num
  have hρ_lit_c1 : ρ_lit_ccv 1 = 1 / 2 := by
    dsimp only [ρ_lit_ccv]; rw [hlam_c1, hsum_lam_c]; norm_num
  have hDy_c0 : D_y_ccv 0 = 2 := by
    dsimp only [D_y_ccv]; rw [hlam_c0]; norm_num
  have hDy_c1 : D_y_ccv 1 = 2 := by
    dsimp only [D_y_ccv]; rw [hlam_c1]; norm_num
  have hρ_opt_c0 : ρ_opt_ccv 0 = 1 / 101 := by
    dsimp only [ρ_opt_ccv]
    rw [Fin.sum_univ_two, hnorm0, hnorm1, hDy_c0, hDy_c1]
    exact (div_eq_div_iff (ne_of_gt (by positivity)) (by norm_num)).2 (by ring)
  have hρ_opt_c1 : ρ_opt_ccv 1 = 100 / 101 := by
    dsimp only [ρ_opt_ccv]
    rw [Fin.sum_univ_two, hnorm0, hnorm1, hDy_c0, hDy_c1]
    exact (div_eq_div_iff (ne_of_gt (by positivity)) (by norm_num)).2 (by ring)
  have hA_c : A_ccv = 202 := by
    dsimp only [A_ccv, ξ]
    rw [Fin.sum_univ_two, ha0, ha1, hnorm0, hnorm1, hσ0, hσ1]
    norm_num
  have hne_c : ρ_lit_ccv ≠ ρ_opt_ccv := by
    intro h
    have h0 := congrFun h 0
    rw [hρ_lit_c0, hρ_opt_c0] at h0
    norm_num at h0
  -- Case (2b): projected penalty `lam_prj`
  have hlam_p0 : lam_prj 0 = 2 := by
    dsimp only [lam_prj, ξ]; rw [ha0, hσ0]; norm_num
  have hlam_p1 : lam_prj 1 = 199 / 50 := by
    dsimp only [lam_prj, ξ]; rw [ha1, hσ1]; norm_num
  have hDy_p0 : D_y_prj 0 = 2 := by
    dsimp only [D_y_prj]; rw [hlam_p0]; norm_num
  have hDy_p1 : D_y_prj 1 = 39601 / 5000 := by
    dsimp only [D_y_prj]; rw [hlam_p1]; norm_num
  have hsqrt_Dy_p0 : Real.sqrt (D_y_prj 0) = 2 / Real.sqrt 2 := by
    rw [hDy_p0, eq_div_iff hs2_pos.ne', ← sq, hs2_sq]
  have hsqrt_Dy_p1 : Real.sqrt (D_y_prj 1) = (199 / 50 : ℝ) / Real.sqrt 2 := by
    rw [hDy_p1, show (39601 / 5000 : ℝ) = ((199 / 50 : ℝ) / Real.sqrt 2) ^ 2 by
      rw [div_pow, hs2_sq]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hρ_lit_p0 : ρ_lit_prj 0 = 100 / 299 := by
    dsimp only [ρ_lit_prj]; rw [Fin.sum_univ_two, ha0, ha1, hσ0, hσ1]; norm_num
  have hρ_lit_p1 : ρ_lit_prj 1 = 199 / 299 := by
    dsimp only [ρ_lit_prj]; rw [Fin.sum_univ_two, ha0, ha1, hσ0, hσ1]; norm_num
  have hρ_opt_p0 : ρ_opt_prj 0 = 1 / 200 := by
    dsimp only [ρ_opt_prj]
    rw [Fin.sum_univ_two, hnorm0, hnorm1, hsqrt_Dy_p0, hsqrt_Dy_p1]
    exact (div_eq_div_iff (ne_of_gt (by positivity)) (by norm_num)).2 (by ring)
  have hρ_opt_p1 : ρ_opt_prj 1 = 199 / 200 := by
    dsimp only [ρ_opt_prj]
    rw [Fin.sum_univ_two, hnorm0, hnorm1, hsqrt_Dy_p0, hsqrt_Dy_p1]
    exact (div_eq_div_iff (ne_of_gt (by positivity)) (by norm_num)).2 (by ring)
  have hA_p : A_prj = 400 := by
    dsimp only [A_prj, ξ]
    rw [Fin.sum_univ_two, ha0, ha1, hnorm0, hnorm1, hσ0, hσ1]
    norm_num
  have hne_p : ρ_lit_prj ≠ ρ_opt_prj := by
    intro h
    have h0 := congrFun h 0
    rw [hρ_lit_p0, hρ_opt_p0] at h0
    norm_num at h0
  refine ⟨hker, horth, ⟨hnorm0, hnorm1⟩, ⟨hσ0, hσ1⟩, hsim,
    ⟨hne_c, ?_, ?_⟩, ⟨hne_p, ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two, hnorm0, hnorm1, hDy_c0, hDy_c1, hρ_lit_c0, hρ_lit_c1, hA_c]
    norm_num
  · rw [Fin.sum_univ_two, hnorm0, hnorm1, hDy_c0, hDy_c1, hρ_opt_c0, hρ_opt_c1, hA_c]
    norm_num
  · rw [Fin.sum_univ_two, hnorm0, hnorm1, hDy_p0, hDy_p1, hρ_lit_p0, hρ_lit_p1, hA_p]
    norm_num
  · rw [Fin.sum_univ_two, hnorm0, hnorm1, hDy_p0, hDy_p1, hρ_opt_p0, hρ_opt_p1, hA_p]
    norm_num

end LiteralRhoCounterexample

end Papers.arxiv_2506_15387
